# Bang’s affine plank conjecture by integration

**Contributors** · Alexey Balitskiy and Dmitry Krachun

For every finite cover of a real convex body by closed planks, the sum of the relative widths of the planks is at least one. Each relative width uses the width of the body in the direction of that plank. The result allows coincident endpoints and arbitrary finite dimension.

## The conjecture and what was known

Bang (Proc. Amer. Math. Soc. 2 (1951), 990–993) proved Tarski's plank conjecture and asked whether the sum of the widths of the planks, each measured relative to the width of the body in the same direction, is at least one. This is the affine plank conjecture. `Challenge.lean` states it in the standard form: a compact convex set with nonempty interior in R^d,
finitely many closed planks {l_i ≤ f_i ≤ u_i} with f_i a nonconstant affine functional, and relative width (u_i − l_i) / (sup_K f_i − inf_K f_i).

Previously known cases: centrally symmetric bodies (Ball, Invent. Math. 104 (1991)); three planks in the plane (Hunter, Proc. Amer. Math. Soc. 117 (1993)); planks with two normal directions (Akopyan, Karasev and Petrov 2019). We found no proof of the general case in the literature as of December 2026.

## Limits of this record

The informal proof is in a manuscript dated 12 December 2026 that has not been refereed or made public. Lean checks the proof of the formal statement. Whether that statement matches the conjecture was assessed by AI agents only.

## Reading the theorem

Start with [Challenge.lean](Challenge.lean). It states `Bang.affinePlank` directly in terms of affine maps on $\mathbb R^d$. Given a convex body $K$, a plank defined by $l_i \le f_i(x) \le u_i$ contributes

$$
\frac{u_i-l_i}{\sup_{x\in K}f_i(x)-\inf_{x\in K}f_i(x)}.
$$

The challenge imports only Mathlib. Its single `sorry` marks the statement to be checked by Comparator. [Solution.lean](Solution.lean) states the same theorem and proves it using `Bang.theorem1` from [the proof](BangByIntegration/Proof.lean). The two modules are compiled separately. The proof and solution contain no placeholders.

[Audit.lean](Audit.lean) derives the equivalent formulation in which the body is a subset of an indexed union of planks. It also prints axiom dependencies. The [verification record](verification.txt) describes the local checks and their scope.

## Reproducing the checks

The project pins Lean and Mathlib to `v4.35.0-rc2`. From the extracted project directory, with elan, Git, Python 3 and Ruby available, run

```sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
lake env lean Audit.lean
```

The warning in `Challenge.lean` is expected. With the build in place, the following commands also compile the audit to an object file and replay the proof modules.

```sh
lake env lean -o .lake/build/lib/lean/Audit.olean Audit.lean
lake env leanchecker -v BangByIntegration Solution Audit
```

For the template’s sandboxed check on Linux, install Bubblewrap (`bwrap`) and run

```sh
./scripts/verify-comparator.sh
```

The script reads [comparator.json](comparator.json) and uses the kernels bundled with the pinned toolchain. CI also builds the API documentation with `(cd docbuild && lake build BangByIntegration:docs)`.

## Correspondence with the manuscript

All names in the table are relative to the namespace `Bang`. The sections in the Lean proof are numbered independently of the manuscript.

| Paper | Lean declarations | Content |
|---|---|---|
| Theorem 1 | `AffinePlankTheorem`, `of_linear`, `affine_iff_linear` | Move the constant part of each affine functional into the two endpoints. |
| §2 | `plank_positive`, `CompactTests` | Normalize by the width of each plank. Use the whole compact body as index space. |
| §4 | `Basic.X`, `H`, `dens`, `W` | Encode the letters by `some false`, `none`, `some true`. Evaluate the independent factors for zero letters using (H3). |
| Proposition 2 | `separate_orthant`, `mass_linear`, `divergent` | Separate the open orthant and prove a linear lower bound for every complete word. |
| Lemma 9 | `Basic.midpoint_integral` | Match quantiles in one dimension. Apply the mean value theorem to the cumulative integral along the midpoint path. |
| Lemma 8 | `Basic.cut_mid`, `tangent` | Iterate the midpoint bound and derive the tangent inequality by halving chords. |
| Lemma 7 | `dens_bound`, `normal_integral`, `along`, `facet` | Use dominated convergence for the moving density and move the other endpoints one at a time. |
| Proposition 3 | `word_bound`, `signed_local`, `proposition3` | Compare the negative logarithmic gradients at the positive and negative parts of a direction. Restore zero letters algebraically. |
| Proposition 4 | `W_parent`, `W_parents`, `line_point`, `line_nonneg`, `axis_sum` | Identify face masses, choose a common maximizer, and compute the exact sum on the axes. |
| Proposition 5 | `Lines.D`, `Lines.L`, `Lines.estimate` | Group diagonal terms by lines and mixed terms by three-by-three slices. |
| Lemma 6 | `Lines.rhs`, `Lines.right_array`, `Lines.solvable` | Solve the line-sum equation by annihilating its kernel and compute the weighted norm. |
| (6.3) | `finite_bound`, `quantitative` | Apply weighted Cauchy–Schwarz and substitute the actual integrals. |
| End of §6 | `compact_tests`, `plank_of_tests`, `affinePlank` | Pass to the limit in the finite sum and enlarge degenerate planks by a common amount tending to zero. |

For the growth estimate, Lean integrates transverse sections along the separating ray to obtain a lower bound of the form b(T − 1). For the gradient comparison it uses one-sided directional derivatives along the relevant chords. The formalization covers Theorem 1 and the indicated intermediate results. The illustrations, numerical examples and explanatory remarks remain informal.

## Provenance and registration

The [project metadata](formalization.yaml) records the mathematical source, automation, review status and the earlier standalone Lean development. Separate Codex agents wrote the target proposition and the proof. Assessing the correspondence between the informal and formal statements remains a mathematical review task.

[Hexagon-note.tex](Hexagon-note.tex) is a proposed byline and disclosure for the manuscript. It is a LaTeX fragment. No paper or public submission is generated by the Lean build.

The formalization uses the [Apache License 2.0](LICENSE). The manuscript and dependencies retain their own licensing terms.

This project follows [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/2891de4c48955af824969a263d31b25e7a9a1406). For registration, review the [Palomar submission instructions](https://palomar-registry.org/how-to-submit), commit the contents of this directory at the root of a public repository, including `.github`, and use the full commit SHA in the [submission form](https://submit.palomar-registry.org/).
