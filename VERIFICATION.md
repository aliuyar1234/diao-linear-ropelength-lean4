# Verification of Diao’s Linear Ropelength Bound

**Lean 4.37.0 and Nanoda 0.4.31 independently verified [Diao.ropelength](Diao.lean#L203-L206) at the unchanged proof sources ([v1.0.0](https://github.com/aliuyar1234/diao-linear-ropelength-lean4/releases/tag/v1.0.0)).** One real \(C>0\) satisfies \(\operatorname{Rop}(K)\le C\operatorname{cr}(K)\) for every nontrivial tame knot in ℝ³. The theorem uses the normal tube radius and the minimum crossing number over regular polygonal diagrams.

The checks on 20 December 2026 establish the formal statement at the unchanged proof commit. The comparison with the literature is a separate reading of the definitions.

## The fresh export contains the main proof

All 285 Lean files are byte-identical to the verified proof tree (`335f7aade6246f8c224cc5f1fe0ecbeb19db90c2`). All ten dependency checkouts were clean at their [manifest](lake-manifest.json) revisions. The build reused their outputs. After `lake clean diao`, neither `Diao.olean` nor its module directory remained.

Lean 4.37.0 rebuilt 284 modules for `Diao` (12,821 Lake jobs). The separate `Diao.Paving` target built the remaining module. Both builds exited 0 with warnings treated as errors.

After `import Diao`, Lean reported:

```text
Diao.ropelength :
  ∃ C > 0,
    ∀ (K : Set Diao.Space), Diao.Tame K → (¬∃ d, d ≠ 0 ∧ Diao.Isotopic K (Diao.round d)) → Diao.Rop K ≤ C * ↑(Diao.cr K)
'Diao.ropelength' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lean4export` 3.1.0 exported just this theorem and its dependencies. Name 37603 is `Diao`; name 504827 extends it by `ropelength`. The final record has both a type and a proof term:

```json
{"thm":{"all":[504827],"levelParams":[],"name":504827,"type":9690595,"value":12199586}}
```

Nanoda 0.4.31 printed the theorem with `C : Real` outside `forall (K : Set Diao.Space)`, reported `Checked 81925 declarations with no errors` and exited 0. Its configuration made any unlisted axiom a hard error. The export contained exactly the three axioms above, with no `sorryAx` or `Lean.trustCompiler`.

| Run identifier | Value |
| --- | --- |
| Lean release, Linux x86-64 | `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| `nanoda_bin` SHA-256 | `5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe` |
| NDJSON size | 690,562,393 bytes, 12,788,024 lines |
| NDJSON SHA-256 before and after replay | `a8f09f8704bb34f4004c20f14a46c29fee5c5aefb2577933295cfc063d4f82c1` |

The export includes [Material.opening](Diao/Encore.lean#L71) and [the construction through `linear_bound`](Diao.lean#L146-L201). The unused [Paving.cuts](Diao/Paving.lean#L87-L95) assumes `Paving`; compiling that file does not prove its premise. Neither occurs in the export. The replay does not certify every step of the manuscript’s Proposition 5.1. Lean also built `no_superlinear`, which was outside this single-theorem export.

## The quantifiers and geometry match the knot question

**Scope.** [Diao, §§5–6, p. 1327](https://ems.press/content/serial-article-files/46453#page=15) asks for a general linear upper bound and whether infinitely many knots can grow faster. [Klotz, v1, p. 3](https://arxiv.org/pdf/2611.14234#page=3) reports the earlier logarithmic factor. Here the same \(C>0\) works for every eligible \(K\), with no logarithm or additive term. [Question.lean](Diao/Question.lean#L18-L42) proves equivalence to excluding a sequence whose ratio tends to infinity. It does not require distinct terms, so the exclusion covers distinct families too. [Question 9.2 of Diao, Ernst, Pór and Ziegler](https://arxiv.org/pdf/0912.3282#page=51) also asks about links. This theorem concerns knots only.

**Knot type.** The sources speak of knot types without spelling out a predicate for tameness. In [Euclidean 3-space](Diao/Length.lean#L19), [Isotopic](Diao/Rope.lean#L25-L27) uses a time-preserving homeomorphism of the whole space times the unit interval, starting at the identity. [Tame](Diao/Diagram.lean#L22-L28) means ambient isotopic to a simple closed polygon. The knot is its image, with no chosen orientation. [Tame.knotted_iff](Diao/Unknot.lean#L67-L81) identifies nonplanarity up to isotopy with exclusion of the [round unit circle](Diao/Planar.lean#L23) in any plane through the origin.

**Crossings.** [Diagrams](Diao/Diagram.lean#L30-L81) range over all simple polygons in the isotopy class and all regular [orthogonal projections](Diao/Height.lean#L21-L22). Regularity excludes triple points and double points at vertices. `Diagram.transverse` verifies transversality. The finite count uses distinct projected double points, once per crossing, rather than both preimages. [Tame.minimal, cr_le and cr_pos](Diao/Diagram.lean#L169-L189) give an attained minimum and positivity for nontrivial knots. This implements Diao’s “minimum crossing number” in the polygonal convention. The development does not separately identify it with a second minimum defined using smooth diagrams.

**Ropelength.** [Rope.lean](Diao/Rope.lean#L44-L56) takes the infimum of length divided by thickness over embeddings of the parameter circle of period \(L>0\) in the same ambient isotopy class. The derivative \(v=f'\) is Lipschitz and nowhere zero. Length is \(\int_0^L\|v(s)\|\,ds\). Thickness is the supremum of radii \(r>0\) for which \((s,u)\mapsto f(s)+u\) embeds the open normal disk bundle, \(u\perp v(s),\ \|u\|<r\). [Positivity and boundedness](Diao/Rope.lean#L90-L195) and [nonempty ratios](Diao.lean#L127-L142) rule out a zero denominator or empty infimum. The constructed closed tube supplies a [lower bound on this radius](Diao/Rope.lean#L125-L133).

[Diao, §1, pp. 1325–26](https://ems.press/content/serial-article-files/46453#page=13) says “smooth”, divides by thickness and specifies radius. The printed “tangent plane” and empty *union* of disks for all pairs cannot literally define a positive normal radius. [Diao et al., v1, p. 2](https://arxiv.org/pdf/0912.3282#page=2) specify disjoint **normal** disks at distinct points, C¹,¹ curves and normalization by scaling to unit thickness. The theorem uses the requested C¹,¹ class; it does not prove a separate comparison to an infimum restricted to C∞ curves.

[Klotz, §3.1, p. 18](https://arxiv.org/pdf/2611.14234#page=18) gives the embedded-tube and infimum convention used here. For the three-point and minimum language on Klotz’s first page, see Cantarella, Kusner and Sullivan, [Lemma 2](https://arxiv.org/pdf/math/0103224#page=4) and [Theorem 7](https://arxiv.org/pdf/math/0103224#page=7). The equivalence of thickness definitions and existence of a minimizer are external results. The proof needs neither.

## Reproduce the check at the proof commit

Run in the repository root of a clean checkout, using the pinned Lean toolchain and `jq`. On a new checkout, fetch the dependencies with `lake exe cache get` first. The digest and record numbers identify this run; check the named theorem and the checker’s exit status on a new export.

```sh
set -eu
unset LEAN_PATH LEAN_SRC_PATH LAKE_ARTIFACT_CACHE
export LEAN_NUM_THREADS=1
git rev-parse HEAD
lean --version
lake clean diao
test ! -e .lake/build/lib/lean/Diao.olean
test ! -e .lake/build/lib/lean/Diao
lake --no-cache --wfail --no-ansi build Diao
lake --no-cache --wfail --no-ansi build Diao.Paving
lake env lean --stdin <<'LEAN'
module
import Diao
#check Diao.ropelength
#print axioms Diao.ropelength
set_option pp.funBinderTypes true
#print Diao.Space
#print Diao.Isotopic
#print Diao.Polygonal
#print Polygon.IsSimple
#print Diao.Tame
#print Diao.round
#print Diao.radii
#print Diao.thickness
#print Diao.ratios
#print Diao.Rop
#print Diao.height
#print Diao.foot
#print Diao.Diagram
#print Polygon.IsRegularProjection
#print Polygon.doublePoints
#print Diao.Diagram.knot
#print Diao.Diagram.visits
#print Diao.Diagram.crossings
#print Diao.Diagram.n
#print Diao.counts
#print Diao.cr
#print Diao.LinearBound
#print Diao.Superlinear
LEAN

out="$PWD/.lake/build"
nd="$out/main.ndjson"
lake env leanexport Diao -- Diao.ropelength > "$nd"
head -1 "$nd"
wc -lc "$nd"
sha256sum "$nd"
LC_ALL=C grep -E '"pre":0,"str":"Diao"|"str":"ropelength"|^\{"axiom":' "$nd"
tail -1 "$nd"
jq -cn --arg p "$nd" '{use_stdin:false,export_file_path:$p,
  permitted_axioms:["propext","Classical.choice","Quot.sound"],
  unpermitted_axiom_hard_error:true,num_threads:1,nat_extension:true,string_extension:true,
  pp_declars:["Diao.ropelength"],pp_to_stdout:true,print_success_message:true}' > "$out/nanoda.json"
lake env nanoda_bin "$out/nanoda.json"
sha256sum "$nd"
```
