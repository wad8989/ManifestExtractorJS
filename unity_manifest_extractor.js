// unity_manifest_extractor.js
//
// Standalone parser that extracts a Unity legacy AssetBundleManifest
// (the "UnityFS" master manifest listing every AssetBundle in a build,
// e.g. webgl.bin / android.bin / ios.bin) into plain JSON:
//   { bundle_count, bundles: [{ name, hash, dependencies: [name, ...] }] }
//
// This is NOT an Addressables catalog parser (different Unity subsystem,
// different binary format, magic 0x0DE38942). This handles the older,
// simpler UnityFS AssetBundleManifest format (magic "UnityFS\0").
//
// Works two ways:
//   Node CLI:   node unity_manifest_extractor.js path-or-url > out.json
//   Browser:    <script src="unity_manifest_extractor.js"></script>
//               UnityManifestExtractor.parse(url)            -> Promise<{ bundle_count, bundles }>
//               UnityManifestExtractor.parseBuffer(bytes)     -> { bundle_count, bundles }  (sync, bytes already in hand)
//
// Supports block compression types: none (0), LZ4 (2), LZ4HC (3).
// LZMA (1) is not implemented (rare for WebGL/mobile builds) and throws.
//
// Format reverse-engineered against this repo's read-only@ignore/webgl.bin
// and cross-validated byte-for-byte against a UnityPy reference extraction.

(function (root, factory) {
  if (typeof module === "object" && module.exports) {
    module.exports = factory();
  } else {
    root.UnityManifestExtractor = factory();
  }
})(typeof self !== "undefined" ? self : this, function () {
  "use strict";

  // ---------------------------------------------------------------------
  // Byte reader: explicit endianness per call, tracks position, supports
  // the header's forced big-endian region vs. the rest of the file which
  // follows the endian flag stored in the header.
  // ---------------------------------------------------------------------
  class Reader {
    constructor(bytes, pos) {
      this.view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
      this.bytes = bytes;
      this.pos = pos || 0;
    }
    u8() { const v = this.view.getUint8(this.pos); this.pos += 1; return v; }
    i16(be) { const v = this.view.getInt16(this.pos, !be); this.pos += 2; return v; }
    u32(be) { const v = this.view.getUint32(this.pos, !be); this.pos += 4; return v; }
    i32(be) { const v = this.view.getInt32(this.pos, !be); this.pos += 4; return v; }
    // 64-bit values as JS numbers (safe: real offsets/sizes here are far below 2^53)
    i64(be) {
      const hi = be ? this.view.getInt32(this.pos, false) : this.view.getInt32(this.pos + 4, true);
      const lo = be ? this.view.getUint32(this.pos + 4, false) : this.view.getUint32(this.pos, true);
      this.pos += 8;
      return hi * 4294967296 + lo;
    }
    bytes_(n) { const b = this.bytes.subarray(this.pos, this.pos + n); this.pos += n; return b; }
    cstr() {
      let end = this.pos;
      while (this.bytes[end] !== 0) end++;
      const s = new TextDecoder("utf-8").decode(this.bytes.subarray(this.pos, end));
      this.pos = end + 1;
      return s;
    }
    align(n) { n = n || 4; this.pos += (n - (this.pos % n)) % n; }
    alignedString(be) {
      const n = this.i32(be);
      const s = new TextDecoder("utf-8").decode(this.bytes_(n));
      this.align(4);
      return s;
    }
  }

  // ---------------------------------------------------------------------
  // Pure-JS LZ4 raw block decompressor (the format Unity uses inside
  // UnityFS containers — not the LZ4 "frame" format).
  // ---------------------------------------------------------------------
  function lz4DecompressBlock(input, outputSize) {
    const output = new Uint8Array(outputSize);
    let ip = 0, op = 0;
    while (ip < input.length) {
      const token = input[ip++];
      let literalLen = token >> 4;
      if (literalLen === 15) {
        let b;
        do { b = input[ip++]; literalLen += b; } while (b === 255);
      }
      output.set(input.subarray(ip, ip + literalLen), op);
      ip += literalLen;
      op += literalLen;
      if (ip >= input.length) break; // last literal run has no following match
      const offset = input[ip] | (input[ip + 1] << 8);
      ip += 2;
      let matchLen = token & 0x0f;
      if (matchLen === 15) {
        let b;
        do { b = input[ip++]; matchLen += b; } while (b === 255);
      }
      matchLen += 4;
      let matchPos = op - offset;
      for (let i = 0; i < matchLen; i++) output[op++] = output[matchPos++];
    }
    return output;
  }

  function decompressBlock(chunk, uncompressedSize, compressionType) {
    if (compressionType === 0) return chunk;
    if (compressionType === 2 || compressionType === 3) return lz4DecompressBlock(chunk, uncompressedSize);
    throw new Error(
      "Unsupported block compression type " + compressionType + " (LZMA is not implemented in this tool)."
    );
  }

  // ---------------------------------------------------------------------
  // UnityFS container: header -> blocksInfo (compressed) -> data blocks
  // (each independently compressed) -> named CAB entries.
  // ---------------------------------------------------------------------
  function parseUnityFS(bytes) {
    const r = new Reader(bytes, 0);
    const sig = r.cstr();
    if (sig !== "UnityFS") throw new Error('Not a UnityFS bundle (magic was "' + sig + '").');

    const version = r.u32(true);
    r.cstr(); // unity engine version placeholder, e.g. "5.x.x"
    const unityRevision = r.cstr();
    r.i64(true); // bundleSize (unused here)
    const compressedBlocksInfoSize = r.i32(true);
    const uncompressedBlocksInfoSize = r.i32(true);
    const flags = r.i32(true);

    if (version >= 7) r.align(16);

    const blocksInfoCompType = flags & 0x3f;
    const blocksInfoCompressed = r.bytes_(compressedBlocksInfoSize);
    const blocksInfo = decompressBlock(blocksInfoCompressed, uncompressedBlocksInfoSize, blocksInfoCompType);

    const bi = new Reader(blocksInfo, 16); // skip 16-byte content hash
    const blockCount = bi.u32(true);
    const blocks = [];
    for (let i = 0; i < blockCount; i++) {
      const uncompressedSize = bi.i32(true);
      const compressedSize = bi.i32(true);
      const blockFlags = bi.i16(true);
      blocks.push({ uncompressedSize, compressedSize, compType: blockFlags & 0x3f });
    }
    const nodeCount = bi.u32(true);
    const nodes = [];
    for (let i = 0; i < nodeCount; i++) {
      const offset = bi.i64(true);
      const size = bi.i64(true);
      bi.u32(true); // node flags (unused)
      const path = bi.cstr();
      nodes.push({ offset, size, path });
    }
    // data section starts right after the (16-byte-aligned) blocksInfo blob;
    // r.pos already sits right after it (r.bytes_() above advanced past it).
    let dataPos = (r.pos + 15) & ~15;

    let totalSize = 0;
    for (const b of blocks) totalSize += b.uncompressedSize;
    const out = new Uint8Array(totalSize);
    let outPos = 0;
    for (const b of blocks) {
      const chunk = bytes.subarray(dataPos, dataPos + b.compressedSize);
      const dec = decompressBlock(chunk, b.uncompressedSize, b.compType);
      out.set(dec, outPos);
      outPos += b.uncompressedSize;
      dataPos += b.compressedSize;
    }

    const entries = nodes.map((n) => ({
      name: n.path,
      bytes: out.subarray(n.offset, n.offset + n.size),
    }));
    return { unityRevision, entries };
  }

  // ---------------------------------------------------------------------
  // SerializedFile metadata: header, type table (typetree blobs skipped
  // structurally, not interpreted), object table. Just enough to locate
  // byte ranges + class IDs of the objects inside a CAB entry.
  //
  // Quirk (verified against real files): the extended v22+ header fields
  // (metadataSize/fileSize/dataOffset/unknown) are read BIG-ENDIAN using
  // the reader's default, and only *after* that does the reader switch to
  // the endianness given by the header's endian flag for everything else
  // (target platform, type table, object table, object payloads).
  // ---------------------------------------------------------------------
  function parseSerializedFile(bytes) {
    const r = new Reader(bytes, 0);
    r.u32(true); r.u32(true); // legacy metadata_size / file_size placeholders
    const version = r.u32(true);
    r.u32(true); // legacy data_offset placeholder
    if (version < 9) throw new Error("SerializedFile format version < 9 is not supported by this tool.");

    const endianBig = !!r.u8();
    r.bytes_(3); // reserved

    let dataOffset;
    if (version >= 22) {
      r.u32(true);         // metadataSize (real)
      r.i64(true);         // fileSize (real)
      dataOffset = r.i64(true);
      r.i64(true);          // unknown
    } else {
      throw new Error("SerializedFile format version < 22 is not implemented by this tool.");
    }

    const BE = endianBig;
    r.cstr(); // unity_version string (endian-agnostic)
    if (version >= 8) r.i32(BE); // target platform
    let enableTypeTree = true;
    if (version >= 13) enableTypeTree = !!r.u8();

    const typeCount = r.i32(BE);
    const types = [];
    for (let i = 0; i < typeCount; i++) {
      const classId = r.i32(BE);
      if (version >= 16) r.u8(); // is_stripped_type
      let scriptTypeIndex = -1;
      if (version >= 17) scriptTypeIndex = r.i16(BE);
      if (version >= 13) {
        if (classId === 114) r.bytes_(16); // script_id (Hash128), MonoBehaviour only
        r.bytes_(16); // old_type_hash (Hash128)
      }
      if (enableTypeTree) {
        if (version >= 12 || version === 10) {
          const nodeCount = r.i32(BE);
          const stringBufferSize = r.i32(BE);
          const nodeStructSize = version >= 19 ? 32 : 24;
          r.bytes_(nodeCount * nodeStructSize);
          r.bytes_(stringBufferSize);
        } else {
          throw new Error("Old-style (non-blob) typetree format is not implemented by this tool.");
        }
        if (version >= 21) {
          // is_ref_type is always false for the main type table
          const depCount = r.i32(BE);
          r.bytes_(depCount * 4);
        }
      }
      types.push({ classId, scriptTypeIndex });
    }

    const objectCount = r.i32(BE);
    const objects = [];
    for (let i = 0; i < objectCount; i++) {
      r.align(4);
      const pathId = r.i64(BE);
      let byteStart;
      if (version >= 22) byteStart = r.i64(BE);
      else byteStart = r.u32(BE);
      byteStart += dataOffset;
      const byteSize = r.u32(BE);
      const typeId = r.i32(BE);
      if (version < 16) throw new Error("SerializedFile format version < 16 object table is not implemented.");
      const classId = types[typeId].classId;
      objects.push({ pathId, byteStart, byteSize, classId });
    }

    return { version, endian: BE ? ">" : "<", types, objects };
  }

  // ---------------------------------------------------------------------
  // AssetBundleManifest object payload:
  //   string m_Name
  //   List<Pair<int,string>>              AssetBundleNames
  //   List<Pair<int,Pair<string,int>>>    AssetBundlesWithVariant  (not seen populated; throws if non-empty)
  //   List<Pair<int,AssetBundleInfo>>     AssetBundleInfos { Hash128 AssetBundleHash; int[] AssetBundleDependencies }
  // ---------------------------------------------------------------------
  function parseAssetBundleManifestObject(cabBytes, obj, endian) {
    const be = endian === ">";
    const r = new Reader(cabBytes, obj.byteStart);

    r.alignedString(be); // m_Name (unused)

    const namesCount = r.i32(be);
    const names = {};
    for (let i = 0; i < namesCount; i++) {
      const key = r.i32(be);
      names[key] = r.alignedString(be);
    }

    const variantCount = r.i32(be);
    if (variantCount !== 0) {
      throw new Error(
        "AssetBundlesWithVariant is non-empty (" + variantCount + " entries) — " +
        "this tool's layout for that field is unverified for this file, aborting rather than risk silent corruption."
      );
    }

    const infosCount = r.i32(be);
    const infos = {};
    for (let i = 0; i < infosCount; i++) {
      const key = r.i32(be);
      const hashBytes = r.bytes_(16);
      let hash = "";
      for (const b of hashBytes) hash += b.toString(16).padStart(2, "0");
      const depCount = r.i32(be);
      const deps = [];
      for (let d = 0; d < depCount; d++) deps.push(r.i32(be));
      infos[key] = { hash, deps };
    }

    const consumed = r.pos - obj.byteStart;
    if (consumed !== obj.byteSize) {
      throw new Error(
        "Parsed " + consumed + " bytes but object declares byteSize " + obj.byteSize +
        " — layout mismatch, output would be unreliable."
      );
    }

    const bundles = Object.keys(names).map((k) => {
      const idx = Number(k);
      const info = infos[idx] || { hash: null, deps: [] };
      return {
        name: names[idx],
        hash: info.hash,
        dependencies: info.deps.map((d) => names[d] || String(d)),
      };
    });
    bundles.sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
    return bundles;
  }

  // ---------------------------------------------------------------------
  // Public entry point.
  // ---------------------------------------------------------------------
  const CLASS_ID_ASSET_BUNDLE_MANIFEST = 290;

  function parseBuffer(arrayBufferOrUint8Array) {
    const bytes =
      arrayBufferOrUint8Array instanceof Uint8Array
        ? arrayBufferOrUint8Array
        : new Uint8Array(arrayBufferOrUint8Array);

    const { unityRevision, entries } = parseUnityFS(bytes);

    for (const entry of entries) {
      const sf = parseSerializedFile(entry.bytes);
      const manifestObj = sf.objects.find((o) => o.classId === CLASS_ID_ASSET_BUNDLE_MANIFEST);
      if (manifestObj) {
        const bundles = parseAssetBundleManifestObject(entry.bytes, manifestObj, sf.endian);
        return { unityRevision, bundle_count: bundles.length, bundles };
      }
    }

    throw new Error(
      "No AssetBundleManifest object (class id 290) found in any CAB entry. " +
      "This file may be a regular content AssetBundle (textures/prefabs/etc.), not a manifest — " +
      "this tool only extracts the manifest, not arbitrary asset types."
    );
  }

  // Fetches bytes from a URL and parses them. Works in the browser (fetch)
  // and in Node 18+ (global fetch). Cross-origin URLs are subject to the
  // server's CORS policy same as any other fetch — that's not bypassable
  // from here, and failures surface as a normal rejected promise.
  async function parse(url, fetchOptions) {
    const res = await fetch(url, fetchOptions);
    if (!res.ok) {
      throw new Error("Fetch failed: " + res.status + " " + res.statusText + " (" + url + ")");
    }
    const buf = await res.arrayBuffer();
    return parseBuffer(new Uint8Array(buf));
  }

  const api = { parse, parseBuffer, parseUnityFS, parseSerializedFile };

  // Node CLI: accepts a local path or an http(s) URL as the source.
  if (typeof require === "function" && typeof module !== "undefined" && require.main === module) {
    const fs = require("fs");
    const inPath = process.argv[2];
    const outPath = process.argv[3];
    if (!inPath) {
      console.error("Usage: node unity_manifest_extractor.js <path-or-url-to-unityfs-bin> [out.json]");
      process.exit(1);
    }

    const emit = (result) => {
      const json = JSON.stringify(result, null, 2);
      if (outPath) {
        fs.writeFileSync(outPath, json);
        console.error("wrote " + outPath + " (" + result.bundle_count + " bundles)");
      } else {
        process.stdout.write(json);
      }
    };

    if (/^https?:\/\//i.test(inPath)) {
      parse(inPath).then(emit).catch((e) => {
        console.error(e.message);
        process.exit(1);
      });
    } else {
      const buf = fs.readFileSync(inPath);
      emit(parseBuffer(new Uint8Array(buf)));
    }
  }

  return api;
});
