# ezimg compliance

[LAWS.bend](../LAWS.bend) lists every behavior `ezimg` guarantees against ISO/IEC 15948 / W3C PNG and ISO/IEC 10918-1 / ITU-T T.81 + JFIF (ITU-T T.871). Each law under [laws/](../laws/) is proved under [proofs/](../proofs/) (`bend PROOF.bend` prints `ALL PROOFS CHECK`). Design notes live in [docs/rfc/ezimg-spec.md](rfc/ezimg-spec.md).

## Pixel format & safety

- `Raster` holds `(width, height, samples)` with row-major `U32` samples packed `0xAARRGGBB` (JPEG decodes with alpha `255`; grayscale repeats intensity across R/G/B).
- `checked_raster(w, h, px)` validates `px` has exactly `w * h` samples.
- All pixel helpers (`count`, `get`, `set`, `crop`, `blit`, `map`) index row-by-row using natural numbers so no size or offset overflows `U32`.

## PNG

- **Decode (`decode_png`):** reads non-interlaced 8-bit colour types 0, 2, 3, 4, and 6; refuses everything else.
- **Encode (`encode_png`):** writes colour type 2 (RGB) or 6 (RGBA) for rasters under `2^28` samples, using filter type `None` and stored (uncompressed) DEFLATE blocks.

## JPEG

- **Decode (`decode_jpeg`):** reads sequential 8-bit Huffman frames (`SOF0` / `SOF1`, single or multi-scan), libjpeg-style RGB/YCbCr detection (Adobe APP14 / component IDs), and libjpeg-turbo triangle upsampling for 4:2:2, 4:2:0, and 4:4:0 chroma. Refuses progressive, lossless, and arithmetic frames.
- **Encode (`encode_jpeg`, `encode_jpeg_q`, `encode_jpeg_with`):** writes baseline sequential JPEG (default quality 75, 4:2:0 chroma; optional 4:4:4 or single-channel grayscale), flattening alpha onto white. Refuses zero/oversized dimensions (> 65535), > `2^31` samples, or mismatched sample counts.

Full codec conformance is not claimed.
