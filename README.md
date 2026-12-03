# Clique decompositions of multipartite graphs: extremal graphs and mutually orthogonal Latin squares

A Lean 4 / Mathlib formalization, for every `r ≥ 3`, of the parts of

> B. Barber, D. Kühn, A. Lo, D. Osthus and A. Taylor, *Clique decompositions of multipartite
> graphs and completion of Latin squares*, J. Combin. Theory Ser. A **151** (2017) 146–201,
> [doi:10.1016/j.jcta.2017.04.005](https://doi.org/10.1016/j.jcta.2017.04.005),
> [arXiv:1603.01043](https://arxiv.org/abs/1603.01043)

that do not depend on the iterative absorption for `K_r`, `r ≥ 4`: the extremal graphs of
Proposition 3.1, and the reduction of Section 3.2 (Theorem 1.4 and Corollary 3.2) from the
completion of partial mutually orthogonal Latin squares to Corollary 1.6. For `r = 3` it completes
the registered entry
[`triangle-decompositions-tripartite`](https://github.com/jtraverso/triangle-decompositions-tripartite)
(Palomar PALOMAR-2026-11-01-000005), required at a pinned commit: Corollary 1.6 for triangles holds
without the extra hypothesis `3/4 ≤ δ` of that entry.

## Main results

The statements are in [`BKLOTGeneralChallenge.lean`](BKLOTGeneralChallenge.lean) (Mathlib-only,
with `sorry`) and are proved in [`BKLOTGeneralSolution.lean`](BKLOTGeneralSolution.lean). An
`r`-partite graph is a `SimpleGraph` on a finite type with `part : V → Fin r`; `FracThresholdLE r δ`,
`ApproxThresholdLE r η δ` and `Cor16 r δ` say that for every `ε > 0` every large `K_r`-divisible
`r`-partite graph with parts of size `n` and minimum partite degree at least `(δ + ε) n` has a
fractional, an `η`-approximate, respectively an exact `K_r`-decomposition.

* `proposition_3_1` (Proposition 3.1): for `r ≥ 3`, `t ≥ 1` and `n = (r - 1)(r + 1) t` there is a
  `K_r`-divisible `r`-partite graph with parts of size `n`, every partite degree equal to
  `(1 - 1/(r+1)) n - 1`, and no fractional (hence no exact) `K_r`-decomposition.
* `proposition_3_1_frac`, `proposition_3_1_cor16`, `proposition_3_1_approx`: `FracThresholdLE r δ`
  and `Cor16 r δ` imply `δ ≥ 1 - 1/(r+1)`; `ApproxThresholdLE r η δ` implies
  `δ ≥ 1 - 1/(r+1) - η` (`0 < η ≤ 1`).
* `corollary_1_6_three`: `FracThresholdLE 3 δ → Cor16 3 δ` (Corollary 1.6 for triangles with no
  hypothesis on `δ`; from the registered `BKLOT.cor16_of_fracThresholdLE` and
  `proposition_3_1_frac`).
* `molsCompletable_of_cor16`: if `α ≥ 1`, `(k + 1) α c + 1/α ≤ 1` and `α c ≤ 1 - δ`, then
  `Cor16 (k + 2) δ` implies that every large sequence of `k` mutually orthogonal partial Latin
  squares in which every row, column and coloured symbol is used at most `(c - ε) n` times
  extends to `k` mutually orthogonal Latin squares (the greedy argument of Section 3.2).
* `corollary_3_2` (`σ_r ≥ (1 - δ)/4` for `r = k + 2 ≥ 3`), `corollary_3_2_full` (`σ_r ≥ 1 - δ`
  when every cell is empty or full), `theorem_1_4_of_cor16` (`c_r = 9/(10⁷ r³)` from Corollary 1.6
  with threshold `1 - 1/(10⁶ r³)`, i.e. from Theorem 1.2 (ii)).
* `theorem_1_4_three`, `theorem_1_4_three_ablp`: completion of partial Latin squares (`k = 1`)
  above the fractional threshold, and unconditionally with usage below `0.231 + 1/20000`.

* `theorem_1_1` (Theorem 1.1 for every `r ≥ 3` under the extra hypothesis
  `1 - 1/(16 r) ≤ δ`): for every `ε > 0` there is `η > 0` such that `ApproxThresholdLE r η δ`
  implies that every large `K_r`-divisible `r`-partite graph with parts of size `n` and minimum
  partite degree at least `(δ + ε) n` has a `K_r`-decomposition; `corollary_1_6_of_approx`
  (`(∀ η > 0, ApproxThresholdLE r η δ) → Cor16 r δ`), and the Latin-square consequences
  `corollary_3_2_of_approx`, `theorem_1_4_of_approx` (the threshold `1 - 1/(10⁶ r³)` of
  Theorem 1.2 (ii) satisfies `1 - 1/(16 r) ≤ δ`).

* `approxThresholdLE_of_fracThresholdLE` (Theorem 1.5, fractional ⇒ approximate, threshold
  form, `r ≥ 3`): `FracThresholdLE r δ → 0 < η → ApproxThresholdLE r η δ`;
  `corollary_1_6` (`1 - 1/(16 r) ≤ δ → FracThresholdLE r δ → Cor16 r δ`);
  `fracThresholdLE_montgomery` (`FracThresholdLE r (1 - 1/(10⁶ r³))`, from the registered
  Montgomery entry); `theorem_1_2_ii` (`Cor16 r (1 - 1/(10⁶ r³))`, i.e. Theorem 1.2 (ii) with the
  `+ ε` margin of `Cor16`); `theorem_1_4` (unconditional Theorem 1.4: `r - 2` MOLS with usage
  below `9/(10⁷ r³)` can be completed, `r = k + 2 ≥ 3`).

The extra hypothesis `1 - 1/(16 r) ≤ δ` replaces the multipartite Hajnal–Szemerédi theorem
(Theorem 6.2) by iterated Hall arguments. The fractional ⇒ approximate transfer is proved without
regularity: fractional decompositions of the graphs induced on balanced samples of a fixed size
`m` (from `FracThresholdLE`, after a divisibility correction) are averaged over all samples, which
gives a fractional `K_r`-packing with weighted codegrees `≤ m/n`; the weighted nibble of the
`r = 3` dependency (`Nibble.fracNibble_leUniform`) rounds it (`BKLOTGen/FAT*.lean`,
`MainFrac.lean`). Not covered: Theorem 1.1 at the optimal density `1 - 1/(r+1)` for `r ≥ 4`, and
Theorem 1.2 (ii) exactly at `1 - 1/(10⁶ r³)` (without the `+ ε`).

No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.

## Structure (`BKLOTGen/`)

| Article | Files |
|---|---|
| definitions | `Defs.lean` |
| §3.1, Proposition 3.1 | `Counting.lean`, `Extremal.lean`, `Thresholds.lean`, `ThresholdsApprox.lean`, `Prop31.lean` |
| Corollary 1.6 for `r = 3` | `Three.lean` |
| §3.2, Theorem 1.4 and Corollary 3.2 | `Greedy.lean`, `Complete.lean`, `MOLS.lean`, `Main.lean` |
| Theorem 1.5 (fractional ⇒ approximate), Theorems 1.2 (ii), 1.4 | `FATSample.lean`, `FATDev.lean`, `FATLocal.lean`, `FATGlobal.lean`, `FATMain.lean`, `MainFrac.lean` |

## Building

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`.

```
lake exe cache get
lake build
```

## License

Apache 2.0. Lean development written with Claude Code (Claude Opus 5.5) under the direction of
Juan Pablo Traverso Gianini.
