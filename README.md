![ezimg](https://raw.githubusercontent.com/Emerging-Patterns/.github/main/assets/banners/ezimg.png)

# ezimg

PNG and JPEG decoding, encoding, and pixel raster helpers for [Bend 2](https://github.com/bendlang/bend).

See [docs/compliance.md](docs/compliance.md) for supported formats and encoding details.

## Install

### Bend (without ez)

Import directly from the Bend hub (`bend` fetches it on first run):

<!-- x-release-please-start-version -->
```bend
import emerging-ezimg@1.6.0.0/main.bend as Img
```
<!-- x-release-please-end -->

<!-- x-release-please-start-version -->
Or pin by content hash using <https://hub.bend-lang.com/name/emerging-ezimg@1.6.0.0>.
<!-- x-release-please-end -->

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

```bash
ez add Emerging-Patterns/ezimg
```

## Usage

<!-- x-release-please-start-version -->
```bend
import emerging-ezimg@1.6.0.0/main.bend as Img

def main() -> U32:
  Img.width(Img.raster(2, 3, [0, 1, 2, 3, 4, 5]))
```
<!-- x-release-please-end -->
