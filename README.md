# A Linear Upper Bound for Ropelength of Knots (Lean 4)

**Yes.** There exists an absolute constant $C > 0$ such that for every nontrivial tame knot $K \subset \mathbb{R}^3$,

$$\operatorname{Rop}(K) \le C \cdot \operatorname{cr}(K),$$

ruling out any sequence of tame knots whose ropelength-to-crossing-number ratio tends to infinity (`Diao.ropelength` and `Diao.no_superlinear`). More strongly (`Diao.thick_representatives`), every regular knot diagram with $n \ge 1$ crossings admits a regular $C^{1,1}$ representative of uniformly positive normal-tube radius $\rho > 0$ inside a cube of side $B n^{1/3}$ (volume $O(n)$) with length divided by $\rho$ at most $C n$.

This answers Yuanan Diao's linear ropelength question ([Oberwolfach Report 22/2013, §§5–6, p. 1327](https://ems.press/content/serial-article-files/46453#page=15)) for all nontrivial tame knots, sharpening the $O(n \log^5 n)$ upper bound of [Diao, Ernst, Pór, and Ziegler (2019)](https://doi.org/10.1142/S0218216519500858) (links in their Question 9.2 are not addressed here).

- **Preprint (PDF):** [PAPER.pdf](PAPER.pdf) · [doi:10.5281/zenodo.25455414](https://doi.org/10.5281/zenodo.25455414)
- **Archive Page:** [aliuyar.dev/math/diao-linear-ropelength/](https://aliuyar.dev/math/diao-linear-ropelength/)
- **Author:** Ali Uyar ([ORCID 0009-0005-7490-8446](https://orcid.org/0009-0005-7490-8446))

## Formal Statements and Core Definitions

All definitions live in genuine Euclidean three-space (`Space := EuclideanSpace ℝ (Fin 3)` in [`Diao/Length.lean`](Diao/Length.lean)):

- **Ambient isotopy & tameness:** [`Diao/Rope.lean`](Diao/Rope.lean) defines `Isotopic K J` via a time-preserving homeomorphism $H : [0,1] \times \mathbb{R}^3 \simeq_t [0,1] \times \mathbb{R}^3$ with $H(0, x) = (0, x)$ and $H_1(K) = J$; [`Diao/Diagram.lean`](Diao/Diagram.lean) defines `Tame K` via `TauCeti.SimplePolygon ℝ Space`.
- **Nontriviality:** [`Diao/Planar.lean`](Diao/Planar.lean) defines the round unit circle `round d := {x : Space | ⟪d, x⟫_ℝ = 0 ∧ ‖x‖ = 1}`; [`Diao/Unknot.lean`](Diao/Unknot.lean) proves `Tame.knotted_iff` and `round_statement`.
- **Crossing number:** [`Diao/Diagram.lean`](Diao/Diagram.lean) defines `cr K` as the minimum crossing count over all regular polygonal projections (no triple points, no vertices at crossings, transverse double fibers).
- **Normal-tube thickness & ropelength:** [`Diao/Rope.lean`](Diao/Rope.lean) defines `thickness` as the supremum over radii $r > 0$ of embedded open normal tubes and `Rop K` as the infimum of $\ell(\gamma) / \tau(\gamma)$ over ambient-isotopic regular $C^{1,1}$ representatives; `Diao.Tame.ratios_nonempty` proves the infimum is taken over a nonempty set for every tame knot.

| Theorem | Location | Statement |
| --- | --- | --- |
| `Diao.ropelength` | [`Diao.lean`](Diao.lean#L203-L206) | `∃ C > 0, ∀ K, Tame K → (¬ ∃ d ≠ 0, Isotopic K (round d)) → Rop K ≤ C * cr K` |
| `Diao.no_superlinear` | [`Diao.lean`](Diao.lean#L208) | `¬ Superlinear` (rules out any sequence with `Rop (K n) / cr (K n) → ∞`) |
| `Diao.linear_bound` | [`Diao.lean`](Diao.lean#L192-L200) | `LinearBound` (`∃ C > 0, ∀ K, Tame K → Knotted K → Rop K ≤ C * cr K`) |
| `Diao.thick_representatives` | [`Diao.lean`](Diao.lean#L170-L190) | Regular $C^{1,1}$ representative of uniform closed normal radius $\rho > 0$ in a cube of side $B n^{1/3}$ with length/$\rho \le C n$ |
| `Diao.packing` | [`Diao.lean`](Diao.lean#L155-L168) | Global uniform-separation directed-arc cover in a cube of side $B n^{1/3}$ |

## Verification Status

See [VERIFICATION.md](VERIFICATION.md) for the complete verification report, run digests, reproduction commands, and definition-by-definition comparison with Diao (2013), Diao–Ernst–Pór–Ziegler (2019), and Klotz (2026).

- **Clean Lean 4.37.0 rebuild:** After `lake clean diao`, `lake --no-cache --wfail --no-ansi build Diao` rebuilt all 284 modules of `Diao` (12,821 Lake jobs) and `Diao.Paving` rebuilt the remaining module — **285 Lean files (36,991 lines)**, exit 0, zero warnings, zero forbidden tokens (`sorry`, `admit`, `axiom`, `opaque`, `native_decide`, etc.).
- **Independent external kernel replay (Nanoda 0.4.31):** `lean4export` 3.1.0 exported `Diao.ropelength` and its full dependency cone (`690,562,393` bytes, `12,788,024` lines, SHA-256 `a8f09f8704bb34f4004c20f14a46c29fee5c5aefb2577933295cfc063d4f82c1`). `nanoda_bin` 0.4.31 printed `Diao.ropelength` with `C : Real` outside `forall (K : Set Diao.Space)`, reported **`Checked 81925 declarations with no errors`**, and exited 0 with unpermitted axioms configured as hard errors.
- **Axioms:** Exclusively `[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero `Lean.trustCompiler`.
- **Architecture & scope:** `Diao.lean` derives the main theorems unconditionally via `Material.opening` in [`Diao/Encore.lean`](Diao/Encore.lean) (thickened diagram + rigid-germ invariance-of-domain ambient isotopy, avoiding 3D Schoenflies). The unused file `Diao/Paving.lean` is not imported by `Diao.lean` and does not appear in the Nanoda export. Uses the requested $C^{1,1}$ normal-tube and regular polygonal crossing-number definitions (no separate equivalence to $C^\infty$-only definitions is formalized; links are not addressed). Independent human peer review is pending.

## Reproducing the Build and Verification

With [Elan](https://github.com/leanprover/elan) and Git installed, `lean-toolchain` pins Lean 4.37.0 and `lake-manifest.json` pins Mathlib (`v4.37.0`) and [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/9c8134debbbd9deaa4c9e0b0bf056a122a438d8a):

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake clean diao
lake --wfail build Diao
lake env leanchecker --fresh -v Diao
```

To rebuild `PAPER.pdf`:

```sh
tectonic PAPER.tex
```

## Disclosure & License

An AI coding agent operated by Ali Uyar assisted with the mathematical argument, Lean 4 formalization, testing, and exposition. Independent human peer review is pending. Code is released under the [MIT License](LICENSE); the preprint text is licensed under CC BY 4.0.
