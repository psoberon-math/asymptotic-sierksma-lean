#!/usr/bin/env python3
"""Reproduce the pinned PNT+ extraction offline, or verify it with --check.

The manifest's Git blob IDs authenticate every original source file. Fixed
replacement counts make the metadata removal and three API edits explicit.
No mathematical declaration is added or removed by this script.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
# Counts: blueprint attributes, blueprint comments, Architect imports, syntax options.
METADATA_COUNTS = {
    "PrimeNumberTheoremAnd/MediumPNT.lean": (39, 10, 1, 1),
    "PrimeNumberTheoremAnd/MellinCalculus.lean": (20, 13, 1, 1),
    "PrimeNumberTheoremAnd/SmoothExistence.lean": (1, 1, 1, 1),
    "PrimeNumberTheoremAnd/ZetaBounds.lean": (38, 8, 1, 1),
    "PrimeNumberTheoremAnd/ZetaConj.lean": (3, 2, 1, 0),
    "PrimeNumberTheoremAnd/Auxiliary.lean": (0, 0, 0, 0),
    "PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean": (0, 0, 0, 0),
    "PrimeNumberTheoremAnd/EulerMaclaurin.lean": (0, 0, 0, 0),
    "PrimeNumberTheoremAnd/Fourier.lean": (0, 0, 0, 0),
    "PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean": (0, 0, 0, 0),
    "PrimeNumberTheoremAnd/ResidueCalcOnRectangles.lean": (10, 3, 1, 0),
    "PrimeNumberTheoremAnd/Sobolev.lean": (0, 0, 0, 0),
    "PrimeNumberTheoremAnd/Rectangle.lean": (1, 2, 1, 0),
}


def comment_end(source: str, start: int) -> int:
    """Return the end of a nested Lean block comment, or fail explicitly."""
    if source[start:start + 2] != "/-":
        raise ValueError(f"Expected block-comment opener at offset {start}")
    depth = 1
    cursor = start + 2
    while cursor < len(source):
        pair = source[cursor:cursor + 2]
        if pair == "/-":
            depth += 1
            cursor += 2
        elif pair == "-/":
            depth -= 1
            cursor += 2
            if depth == 0:
                return cursor
        else:
            cursor += 1
    raise ValueError(f"Unclosed block comment at offset {start}")


def string_end(source: str, start: int) -> int:
    """Skip a quoted Lean string, respecting escaped characters."""
    cursor = start + 1
    while cursor < len(source):
        if source[cursor] == "\\":
            cursor += 2
        elif source[cursor] == '"':
            return cursor + 1
        else:
            cursor += 1
    raise ValueError(f"Unclosed quoted string at offset {start}")


def attribute_end(source: str, start: int) -> int:
    """Find the matching ], ignoring nested comments and quoted strings."""
    if not source.startswith("@[blueprint", start):
        raise ValueError(f"Expected blueprint attribute at offset {start}")
    depth = 1
    cursor = start + 2
    while cursor < len(source):
        pair = source[cursor:cursor + 2]
        if pair == "/-":
            cursor = comment_end(source, cursor)
            continue
        if pair == "--":
            newline = source.find("\n", cursor)
            cursor = len(source) if newline == -1 else newline + 1
            continue
        char = source[cursor]
        if char == '"':
            cursor = string_end(source, cursor)
            continue
        if char == "[":
            depth += 1
        elif char == "]":
            depth -= 1
            if depth == 0:
                return cursor + 1
        cursor += 1
    raise ValueError(f"Unclosed blueprint attribute at offset {start}")


def replace_exact(source: str, old: str, new: str, expected: int) -> str:
    count = source.count(old)
    if count != expected:
        raise ValueError(f"Expected {expected} occurrences of {old!r}, found {count}")
    return source.replace(old, new)


def transform(source: str, path: str) -> tuple[str, int, list[str]]:
    attributes = 0
    while "@[blueprint" in source:
        start = source.index("@[blueprint")
        end = attribute_end(source, start)
        # Preserve newline count so removed metadata cannot merge declarations.
        source = source[:start] + re.sub(r"[^\n]", "", source[start:end]) + source[end:]
        attributes += 1
    source, comments = re.subn(r"^blueprint_comment[ \t]*/--", "/-", source, flags=re.M)
    source, imports = re.subn(r"^(public )?import Architect[^\n]*\n", "\n", source, flags=re.M)
    source, options = re.subn(r"^set_option lang\.lemmaCmd true[^\n]*\n", "\n", source, flags=re.M)
    counts = (attributes, comments, imports, options)
    if counts != METADATA_COUNTS[path]:
        raise ValueError(f"Metadata count mismatch in {path}: {counts}")
    patches = []
    if path == "PrimeNumberTheoremAnd/MellinCalculus.lean":
        source = replace_exact(source, "Integrable.piecewise Smeas.nullMeasurableSet",
                               "Integrable.piecewise Smeas", 1)
        patches.append("MellinOfSmooth1a: pinned Integrable.piecewise takes MeasurableSet")
    if path == "PrimeNumberTheoremAnd/ZetaBounds.lean":
        source = replace_exact(source, "ENNReal.addLECancellable_iff_ne_top",
                               "ENNReal.addLECancellable_iff_ne", 2)
        patches.append("Two uses: ENNReal.addLECancellable_iff_ne_top renamed to pinned addLECancellable_iff_ne")
    return source, attributes, patches


def write_or_check(path: Path, content: bytes, check: bool) -> None:
    if check:
        if not path.is_file() or path.read_bytes() != content:
            raise ValueError(f"Generated contents differ: {path.relative_to(ROOT)}")
    elif not path.is_file() or path.read_bytes() != content:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify without writing any files")
    check = parser.parse_args().check
    manifest = json.loads((ROOT / "source-manifest.json").read_text(encoding="utf-8"))
    paths = [entry["path"] for entry in manifest["files"]]
    if len(paths) != len(set(paths)) or set(paths) != set(METADATA_COUNTS):
        raise ValueError("Manifest must contain exactly the thirteen expected source paths")
    report = []
    outputs = []
    for entry in manifest["files"]:
        path = entry["path"]
        raw = (ROOT / "upstream" / path).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        if blob != entry["git_blob"]:
            raise ValueError(f"Upstream Git blob mismatch: {path}")
        source, attributes, patches = transform(raw.decode("utf-8"), path)
        notice = f'''/-
Derived from AlexKontorovich/PrimeNumberTheoremAnd, commit {manifest['commit']}.
Upstream source: {path}
Modified for the pinned Lean 4.35.0-rc2 certificate: blueprint metadata removed;
see source-manifest.json and extract.py for the exact compatibility changes.
Original attribution notices are preserved. License: Apache-2.0 (LICENSE.upstream).
-/
'''
        output = (notice + source).encode("utf-8")
        outputs.append((ROOT / path, output))
        report.append(dict(entry, sha256_upstream=hashlib.sha256(raw).hexdigest(),
                           sha256_extracted=hashlib.sha256(output).hexdigest(),
                           blueprint_attributes=attributes, proof_patches=patches))
    # Verify every original before writing any generated source.
    for path, output in outputs:
        write_or_check(path, output, check)
    encoded_report = (json.dumps(report, indent=2) + "\n").encode("utf-8")
    write_or_check(ROOT / "extraction-report.json", encoded_report, check)
    action = "checked byte-for-byte" if check else "extracted"
    print(f"Verified and {action} {len(report)} upstream files and the report.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, UnicodeDecodeError, ValueError, KeyError) as error:
        print(f"Extraction failed: {error}", file=sys.stderr)
        sys.exit(1)
