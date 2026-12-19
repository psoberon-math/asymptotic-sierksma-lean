# PNT+ compatibility extraction

This is a 13-file dependency closure for the upstream theorem `MediumPNT`, adapted to the certificate’s pinned setup. Keep this third-party proof separate from the project’s prime-gap deduction and affine counting theorems.

## Source and attribution

- Upstream: [AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd).
- Immutable commit: [`2e6b8d28eafa94b4ef12bcc8e96283be74492dc7`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/commit/2e6b8d28eafa94b4ef12bcc8e96283be74492dc7).
- Main source: [MediumPNT.lean at that commit](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/2e6b8d28eafa94b4ef12bcc8e96283be74492dc7/PrimeNumberTheoremAnd/MediumPNT.lean), Git blob `e4bfe358d62e9deecf6e83b25abba856582e4d83`.
- `source-manifest.json` pins all 13 input paths and Git blob identifiers; the original Lean files total 535,083 bytes.

Preserve `LICENSE.upstream` and `CITATION.upstream.cff` byte-for-byte from the pinned upstream `LICENSE` and `CITATION.cff`. The upstream code is Apache-2.0; its citation describes the project organized by Alex Kontorovich and Terence Tao. Retain each source file’s authorship and copyright notices. There is no upstream `NOTICE` file at this revision. The third-party license does not establish a license for the private certificate repository.

The extractor, compatibility changes, prime-gap deduction, and affine application have separate project provenance. Do not attribute the imported analytic proof to the certificate authors or the compatibility changes to upstream. This port was assisted by ChatGPT/Codex; human review and release authorization remain separate requirements.

## Layout and extraction contract

The intended installed location is `third_party/pnt/`. Its `extract.py` reads `source-manifest.json` and the untouched files under the sibling tree `upstream/PrimeNumberTheoremAnd/`. It writes generated Lean files to `PrimeNumberTheoremAnd/` and a SHA-256/count/patch record to `extraction-report.json`.

Before transformation, each original is checked using Git’s exact blob identifier: `SHA1("blob " + decimal_byte_length + NUL + contents)`. `python3 extract.py --check` verifies that the generated files and report match a fresh extraction without rewriting them. Regenerate; do not hand-edit generated Lean files.

The recorded transformations are:

1. Remove Architect metadata imports and blueprint attributes, preserving line breaks within removed attributes. Convert blueprint documentation commands into ordinary comments and remove the unsupported `lang.lemmaCmd` option.
2. In `MellinCalculus.lean`, replace `Integrable.piecewise Smeas.nullMeasurableSet` with the pinned API’s `Integrable.piecewise Smeas`.
3. In `ZetaBounds.lean`, replace two occurrences of `ENNReal.addLECancellable_iff_ne_top` with `ENNReal.addLECancellable_iff_ne`.
4. Add a source/modification/license notice while preserving existing notices.

No theorem is replaced with an axiom or admitted proof. Architect is not a proof dependency of this extraction. The compatibility build uses Lean `leanprover/lean4:v4.35.0-rc2`, Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`, and the certificate’s exact transitive dependency manifest.

## Reproduce in a temporary workspace

These commands obtain a fresh immutable checkout and perform extraction outside the certificate. Set `CERT` after installing this port. Network access is needed for Git fetch only; extraction is offline.

```bash
CERT="/absolute/path/to/Lean Certificates/asymptotic-sierksma"
PORT="$CERT/third_party/pnt"
REPRO="$(mktemp -d)"
git init -q "$REPRO/checkout"
git -C "$REPRO/checkout" remote add origin https://github.com/AlexKontorovich/PrimeNumberTheoremAnd.git
git -C "$REPRO/checkout" -c protocol.version=2 fetch --depth=1 --filter=blob:none origin 2e6b8d28eafa94b4ef12bcc8e96283be74492dc7
git -C "$REPRO/checkout" checkout --detach FETCH_HEAD
python3 - "$PORT" "$REPRO" <<'PY'
from pathlib import Path
import json, shutil, subprocess, sys
port, work = map(Path, sys.argv[1:])
out, checkout = work / "port", work / "checkout"
out.mkdir()
for name in ("extract.py", "source-manifest.json"):
    shutil.copy2(port / name, out / name)
manifest = json.loads((out / "source-manifest.json").read_text())
assert subprocess.check_output(
    ["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True
).strip() == manifest["commit"]
for entry in manifest["files"]:
    dst = out / "upstream" / entry["path"]
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(checkout / entry["path"], dst)
for src, dst in (("LICENSE", "LICENSE.upstream"), ("CITATION.cff", "CITATION.upstream.cff")):
    shutil.copy2(checkout / src, out / dst)
    assert (out / dst).read_bytes() == (port / dst).read_bytes()
PY
python3 "$REPRO/port/extract.py"
python3 "$REPRO/port/extract.py" --check
diff -r "$PORT/PrimeNumberTheoremAnd" "$REPRO/port/PrimeNumberTheoremAnd"
cmp "$PORT/extraction-report.json" "$REPRO/port/extraction-report.json"
```

The following build reuses already provisioned, pinned dependencies. All new PNT build outputs stay in the temporary workspace; it does not copy old PNT artifacts.

```bash
cp "$CERT/lean-toolchain" "$CERT/lake-manifest.json" "$REPRO/port/"
mkdir -p "$REPRO/port/.lake"
ln -s "$CERT/.lake/packages" "$REPRO/port/.lake/packages"
cat > "$REPRO/port/lakefile.toml" <<'TOML'
name = "PNTCompatibility"
allowNonModules = true
[leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "065356127b1dc0016f66b7283ce0ce2c4055aa55"
[[lean_lib]]
name = "PrimeNumberTheoremAnd"
TOML
(cd "$REPRO/port" && lake build PrimeNumberTheoremAnd.MediumPNT)
cat > "$REPRO/port/PNTAudit.lean" <<'LEAN'
import PrimeNumberTheoremAnd.MediumPNT
#print axioms MediumPNT
#print axioms GenStrengthPNT
#print axioms LogDerivZetaBoundedAndHolo99
LEAN
(cd "$REPRO/port" && lake env lean PNTAudit.lean)
```

## Validation scope

Both the compatibility workspace and an independent fresh-checkout extraction completed the 3,680-job build of `PrimeNumberTheoremAnd.MediumPNT`, exit 0, under the unchanged certificate pins. The fresh extraction verified all 13 upstream blobs, matched every generated file and the extraction report byte-for-byte, and passed `extract.py --check`. Its fresh audit also exited 0; the three displayed declarations report only `propext`, `Classical.choice`, and `Quot.sound`.

These checks cover the imported analytic dependency. The preceding-prime theorem and unconditional affine endpoint have separate independent `AffineAsymptoticChallenge`/`Solution` build, axiom-audit, and official Comparator checks; see [AFFINE.md](../../AFFINE.md) for their recorded results. Dependency checks do not replace those endpoint checks. This port does not authorize public release or Palomar submission.
