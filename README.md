# Distinguishing slice disks with the same boundary kernel

**Yukun Ge** · Dyson School of Design Engineering, Imperial College London

[Read the 37-page preprint](BoundaryKernels_v9_2.pdf) · [LaTeX source](BoundaryKernels_v9_2.tex) · [Lean results and hypotheses](Formalization.md) · [Citation](CITATION.cff)

Preprint v9.2, December 2026. Partial formal verification in Lean 4. The manuscript has not been peer reviewed.

## What the boundary kernel misses

Can two slice disks kill exactly the same boundary loops and still remain distinct after local knotting? This preprint proposes an affirmative answer to [Question 1.6 of Meier and Miller](https://arxiv.org/abs/2503.09870).

The example uses two disks for the square knot. A representation of the knot group into the symmetric group $S_3$ extends over the first disk and fails to extend over the second. The kernel records which loops become trivial. It does not determine which representations extend.

![Based paths and meridian loops. The path gamma goes from the new component to the old one.](Figure1.png)

*Figure 1, page 5.* The path $\gamma$ fixes the direction of the band word. Reversing the word alone changes the count in this example.

## A short route through the argument

1. Read Proposition A and its proof on pages 1–2. The proposed extension would force $a \equiv 2(1-a) \pmod{3}$, which has no solution.
2. Compare the group model in [V9Pair.lean](BoundaryKernels/V9Pair.lean) with the [formal disk construction](BoundaryKernels/V9Disk.lean). Appendix T on page 37 states the required inputs.
3. Inspect the [square-knot example](ReadSquare.lean) or its [recorded output](ReadSquare.txt). The sharp result gives six failures of extension for the second model and a least detecting group order of six.

## Scope of the verification

| Part of the paper | What to check |
| --- | --- |
| Proposition A | [ReadV9.lean](ReadV9.lean) checks the group calculation and the disk construction with specified geometric inputs. |
| Section 7.1 | [V9Height.lean](BoundaryKernels/V9Height.lean) and [V9Split.lean](BoundaryKernels/V9Split.lean) prove the detection and splitting implications in the stated module models. |
| Geometric inputs and limits | [Formalization.md](Formalization.md) lists the hypotheses. The marked trefoil product disk, the interpretation of general locally flat local knotting, the Floer arguments and the full statements of Theorems 1.1 and 1.3 still require arguments outside Lean. |

The question concerns the distinction between disks for a fixed knot. The square knot already bounds a ribbon disk. The slice–ribbon conjecture remains a separate question.

## Reproduce the checks

Run commands from the repository root. [Recorded Lean statements](PaperIndex.txt) and the [audit transcript](verification.txt) can be read without installing Lean.

### Finite calculations

Use Python 3.10 or later and Bash. The checks compare finite group computations and polynomial identities with the archived outputs, including two generated Lean source files.

```sh
bash checks.sh
```

### Lean proofs

The formal supplement is version 9.0.0. It uses [Lean 4.19.0](lean-toolchain) and [pinned Mathlib dependencies](lake-manifest.json). With elan, Lake, Git, curl, Bash and GNU coreutils installed, run the following commands before modifying the source files.

```sh
sha256sum --check SHA256SUMS
bash verify.sh --fetch
```

The first build needs network access. After fetching the dependencies, use `bash verify.sh` for a local rerun. The script builds the project, audits the transitive axioms and replays the Lean declarations. The Python checks are independent of this build.

### Manuscript

Run pdfLaTeX three times to resolve the cross-references. All figures and references are in the source file.

```sh
mkdir -p build
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -output-directory=build BoundaryKernels_v9_2.tex
done
```

## Citation and disclosure

Yukun Ge, *Distinguishing slice disks with the same boundary kernel*, preprint v9.2 (2026). Please include the commit identifier when referring to a specific proof or calculation.

OpenAI's ChatGPT assisted with the mathematical arguments, manuscript preparation, Lean proofs and Python checks. Page 37 of the preprint includes the disclosure.
