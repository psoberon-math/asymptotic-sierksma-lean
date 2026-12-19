# Lean certificate for Asymptotically sharp bounds for the number of Tverberg partitions

The paper is [arXiv:2612.22686v1](https://arxiv.org/abs/2612.22686v1) (Aleksey Lopez and Pablo Soberón).

## What the default Comparator checks

- `uniform_affine_sierksma` and `uniform_affine_sandwich`: the lower bound with one absolute base for all dimensions and all numbers of parts, and the matching factorial upper benchmark for the minimum.
- `sharp_continuous_primePower_sandwich`: the continuous prime-power case, including powers of two, with loss (16^n) and the same upper benchmark.
- Two attainment statements: the minima are attained by a genuine affine configuration or continuous map, respectively.

The Challenge uses only Mathlib and counts unordered partitions of the original vertex labels. Since (n=(d+1)(r-1)\le 2dr), the absolute-base lower bounds imply the paper's (\exp(-O(dr))) form. The topological selection lemma and the arbitrary-equivariant-map statement are outside this submission's scope.

## Verify the standalone directory

Use the toolchain in `lean-toolchain` and the committed lockfile. On Linux with Bubblewrap, run:

```bash
bash scripts/verify.sh
```

This checks the Lean source limits, fetches the pinned Mathlib cache, runs Comparator with its sandboxed Solution build, and replays the proof with Lean, NanoDa and con-ron. The concrete definitions in the Challenge are fixed; only the five theorem proofs are holes. Challenge holes are intentional; none may be used by the Solution. Proof modules and vendored PNT+ files were copied unchanged from the existing certificate; only the entry point and release materials are new.

## Release checklist

1. Confirm the human formalizer attribution and the responsible maintainers. Fill `project.authors` and `project.responsible_maintainers` in `formalization.yaml`. The source authors are already credited separately.
2. Obtain rights-holder approval of a root license. Add the corresponding `LICENSE` and set the exact same license in `formalization.yaml`. Do not reuse the Palomar template or PNT+ license as if it covered the whole project. Preserve their original notices.
3. Export **only this directory** (for example with `git archive <private-commit>:palomar-release/asymptotic-sierksma`) into a clean new repository without the private repository's history. Do not make the private monorepo or its prep branch public.
4. Verify the exact licensed export, including metadata, and commit it. The owner can then publish the separate repository and submit its exact full 40-character commit SHA to Palomar. Project path is the new repository root; Comparator and metadata use their default filenames.

See the [Palomar submission guide](https://palomar-registry.org/how-to-submit).
