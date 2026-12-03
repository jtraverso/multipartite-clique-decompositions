/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Clique decompositions of multipartite graphs: extremal graphs and mutually orthogonal Latin
squares (Barber–Kühn–Lo–Osthus–Taylor, general `r`)

Statements from B. Barber, D. Kühn, A. Lo, D. Osthus and A. Taylor, *Clique decompositions of
multipartite graphs and completion of Latin squares*, J. Combin. Theory Ser. A 151 (2017)
146–201, arXiv:1603.01043, for every `r ≥ 3`.

An `r`-partite graph is a simple graph `G` on a finite type with a map `part : V → Fin r` such
that adjacent vertices lie in different parts. It is `K_r`-divisible if every vertex has the same
number of neighbours in each of the other parts. `FracThresholdLE r δ`, `ApproxThresholdLE r η δ`
and `Cor16 r δ` say that for every `ε > 0` every large `K_r`-divisible `r`-partite graph with parts
of size `n` and minimum partite degree at least `(δ + ε) n` has a fractional `K_r`-decomposition,
an `η`-approximate `K_r`-decomposition (edge-disjoint copies of `K_r` covering all but at most
`η n²` edges), respectively a `K_r`-decomposition. So `FracThresholdLE r δ` is
`δ̂*_{K_r} ≤ δ`, `ApproxThresholdLE r η δ` is `δ̂^η_{K_r} ≤ δ`, and `Cor16 r δ` is the conclusion of
Corollary 1.6 with `δ` in place of `δ̂*_{K_r}`.

* `proposition_3_1`: the extremal graphs of Proposition 3.1 (`K_r`-divisible, all partite degrees
  equal to `(1 - 1/(r+1)) n - 1`, no `K_r`-decomposition and not even a fractional one), and the
  lower bounds `proposition_3_1_frac` (`δ̂*_{K_r} ≥ 1 - 1/(r+1)`), `proposition_3_1_approx`
  (`δ̂^η_{K_r} ≥ 1 - 1/(r+1) - η`) and `proposition_3_1_cor16`.
* `corollary_1_6_three`: Corollary 1.6 for `r = 3` with no extra hypothesis on `δ`.
* `theorem_1_1`, `corollary_1_6_of_approx`: Theorem 1.1 and Corollary 1.6 for every `r ≥ 3`
  under the extra hypothesis `1 - 1/(16 r) ≤ δ`, from the approximate threshold
  (`ApproxThresholdLE r η δ`); `corollary_3_2_of_approx`, `theorem_1_4_of_approx`: the
  Latin-square corollaries with this input.
* `approxThresholdLE_of_fracThresholdLE`: Theorem 1.5 (fractional ⇒ approximate) in threshold
  form; `corollary_1_6`: Corollary 1.6 for every `r ≥ 3` under `1 - 1/(16 r) ≤ δ`;
  `fracThresholdLE_montgomery`: Montgomery's fractional bound `1 - 1/(10⁶ r³)`;
  `theorem_1_2_ii`: Theorem 1.2 (ii) (with the `+ ε` of `Cor16`); `theorem_1_4`: Theorem 1.4,
  unconditionally, for every `r = k + 2 ≥ 3`.
* `molsCompletable_of_cor16`, `corollary_3_2`, `corollary_3_2_full`, `theorem_1_4_of_cor16`:
  the completion of partial mutually orthogonal Latin squares (Section 3.2 of the article) from
  Corollary 1.6 for `K_{k+2}`; `theorem_1_4_three` and `theorem_1_4_three_ablp` for `k = 1`.
-/

@[expose] public section

open SimpleGraph Finset

namespace BKLOT2017General

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of `G` with both endpoints in the vertex set `t`. -/
def edgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (t : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ t

/-- A fractional `K_r`-decomposition of `G`: nonnegative weights on the `r`-cliques such that the
cliques through each edge have total weight one. -/
def IsFracCliqueDecomp (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (w : Finset V → ℝ) :
    Prop :=
  (∀ t, 0 ≤ w t) ∧ ∀ e ∈ G.edgeFinset, ∑ t ∈ G.cliqueFinset r with e ∈ edgesIn G t, w t = 1

/-- A `K_r`-decomposition of `G`: `r`-cliques of `G`, pairwise sharing at most one vertex, whose
edges cover every edge of `G`. -/
def IsCliqueDecomp (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset (Finset V)) :
    Prop :=
  D ⊆ G.cliqueFinset r ∧ (∀ s ∈ D, ∀ t ∈ D, s ≠ t → #(s ∩ t) ≤ 1) ∧
    ∀ e ∈ G.edgeFinset, ∃ t ∈ D, e ∈ edgesIn G t

/-- An `η`-approximate `K_r`-decomposition of `G` (for parts of size `n`): `r`-cliques of `G`,
pairwise sharing at most one vertex, leaving at most `η n²` edges of `G` uncovered. -/
def IsApproxCliqueDecomp (r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset (Finset V))
    (η : ℝ) (n : ℕ) : Prop :=
  D ⊆ G.cliqueFinset r ∧ (∀ s ∈ D, ∀ t ∈ D, s ≠ t → #(s ∩ t) ≤ 1) ∧
    (#(G.edgeFinset.filter fun e => ∀ t ∈ D, e ∉ edgesIn G t) : ℝ) ≤ η * n ^ 2

/-- `G` is `r`-partite with parts `part ⁻¹' {i}`. -/
def IsPartite {r : ℕ} (G : SimpleGraph V) (part : V → Fin r) : Prop :=
  ∀ u v, G.Adj u v → part u ≠ part v

/-- The number of neighbours of `v` in part `i`. -/
def degTo {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (v : V)
    (i : Fin r) : ℕ :=
  #{u | G.Adj v u ∧ part u = i}

/-- `K_r`-divisibility of an `r`-partite graph: every vertex has as many neighbours in each of the
other parts. -/
def IsKrDivisible {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) : Prop :=
  ∀ v i j, i ≠ part v → j ≠ part v → degTo G part v i = degTo G part v j

/-- `G` is a `K_r`-divisible `r`-partite graph with parts of size `n` and minimum partite degree at
least `δ n`. -/
def IsDenseDivisible {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin r) (n : ℕ)
    (δ : ℝ) : Prop :=
  IsPartite G part ∧ IsKrDivisible G part ∧ (∀ i, #{v | part v = i} = n) ∧
    ∀ v (i : Fin r), i ≠ part v → δ * n ≤ (#{u | part u = i ∧ G.Adj v u} : ℝ)

/-- `δ̂*_{K_r} ≤ δ`: for every `ε > 0`, every large `K_r`-divisible `r`-partite graph with parts of
size `n` and minimum partite degree at least `(δ + ε) n` has a fractional `K_r`-decomposition. -/
def FracThresholdLE (r : ℕ) (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (part : W → Fin r) (n : ℕ), n₀ ≤ n →
    IsDenseDivisible G part n (δ + ε) → ∃ w, IsFracCliqueDecomp r G w

/-- `δ̂^η_{K_r} ≤ δ`: for every `ε > 0`, every large `K_r`-divisible `r`-partite graph with parts
of size `n` and minimum partite degree at least `(δ + ε) n` has an `η`-approximate
`K_r`-decomposition. -/
def ApproxThresholdLE (r : ℕ) (η δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (part : W → Fin r) (n : ℕ), n₀ ≤ n →
    IsDenseDivisible G part n (δ + ε) → ∃ D, IsApproxCliqueDecomp r G D η n

/-- The conclusion of Corollary 1.6 with threshold `δ`: for every `ε > 0`, every large
`K_r`-divisible `r`-partite graph with parts of size `n` and minimum partite degree at least
`(δ + ε) n` has a `K_r`-decomposition. -/
def Cor16 (r : ℕ) (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (part : W → Fin r) (n : ℕ), n₀ ≤ n →
    IsDenseDivisible G part n (δ + ε) → ∃ D, IsCliqueDecomp r G D

/-! ### Proposition 3.1: extremal graphs -/

/-- **Proposition 3.1** (Barber–Kühn–Lo–Osthus–Taylor): for every `r ≥ 3` and `t ≥ 1`, with
`n = (r - 1)(r + 1) t`, there is a `K_r`-divisible `r`-partite graph with parts of size `n` in which
every vertex has exactly `(1 - 1/(r+1)) n - 1 = r (r - 1) t - 1` neighbours in each other part,
and which has no `K_r`-decomposition, not even a fractional one. -/
theorem proposition_3_1 (r t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (_ : DecidableRel G.Adj)
      (part : W → Fin r), IsPartite G part ∧ IsKrDivisible G part ∧
      (∀ i, #{v | part v = i} = (r - 1) * (r + 1) * t) ∧
      (∀ v i, i ≠ part v → #{u | part u = i ∧ G.Adj v u} + 1 = r * (r - 1) * t) ∧
      (¬ ∃ D, IsCliqueDecomp r G D) ∧ ¬ ∃ w, IsFracCliqueDecomp r G w := by
  sorry

/-- **Proposition 3.1, fractional threshold**: `δ̂*_{K_r} ≥ 1 - 1/(r+1)`. -/
theorem proposition_3_1_frac {r : ℕ} (hr : 3 ≤ r) {δ : ℝ} (h : FracThresholdLE r δ) :
    1 - 1 / ((r : ℝ) + 1) ≤ δ := by
  sorry

/-- **Proposition 3.1, approximate threshold**: `δ̂^η_{K_r} ≥ 1 - 1/(r+1) - η` for `0 < η ≤ 1`. -/
theorem proposition_3_1_approx {r : ℕ} (hr : 3 ≤ r) {η δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (h : ApproxThresholdLE r η δ) : 1 - 1 / ((r : ℝ) + 1) - η ≤ δ := by
  sorry

/-- **Proposition 3.1, decomposition threshold**: the threshold in Corollary 1.6 is at least
`1 - 1/(r+1)`. -/
theorem proposition_3_1_cor16 {r : ℕ} (hr : 3 ≤ r) {δ : ℝ} (h : Cor16 r δ) :
    1 - 1 / ((r : ℝ) + 1) ≤ δ := by
  sorry

/-! ### Corollary 1.6 for triangles -/

/-- **Corollary 1.6 for `r = 3`** (Barber–Kühn–Lo–Osthus–Taylor): fractional triangle
decompositions above the threshold `δ` give triangle decompositions above `δ`. -/
theorem corollary_1_6_three {δ : ℝ} (h : FracThresholdLE 3 δ) : Cor16 3 δ := by
  sorry

/-! ### Mutually orthogonal Latin squares (Section 3.2) -/

section MOLS

variable {k n : ℕ}

/-- A sequence of `k` mutually orthogonal partial Latin squares of order `n`: `L m i j = some s`
places the symbol `s` of colour `m` in the cell `(i, j)`; no symbol of a colour occurs twice in a
row or in a column, and no two cells carry the same pair of symbols in two colours. -/
def IsPartialMOLS (L : Fin k → Fin n → Fin n → Option (Fin n)) : Prop :=
  (∀ m i j j' s, L m i j = some s → L m i j' = some s → j = j') ∧
    (∀ m i i' j s, L m i j = some s → L m i' j = some s → i = i') ∧
    ∀ m m', m ≠ m' → ∀ i j i' j' s s', L m i j = some s → L m i' j' = some s →
      L m' i j = some s' → L m' i' j' = some s' → i = i' ∧ j = j'

/-- A sequence of `k` mutually orthogonal Latin squares of order `n`. -/
def IsMOLS (T : Fin k → Fin n → Fin n → Fin n) : Prop :=
  (∀ m i j j', T m i j = T m i j' → j = j') ∧ (∀ m i i' j, T m i j = T m i' j → i = i') ∧
    ∀ m m', m ≠ m' → ∀ i j i' j', T m i j = T m i' j' → T m' i j = T m' i' j' → i = i' ∧ j = j'

/-- Every row and every column has at most `b` non-empty cells (cells with a symbol of at least
one colour), and every coloured symbol is used at most `b` times. -/
def MOLSUsageLE (L : Fin k → Fin n → Fin n → Option (Fin n)) (b : ℝ) : Prop :=
  (∀ i, (#{j | ∃ m, (L m i j).isSome} : ℝ) ≤ b) ∧ (∀ j, (#{i | ∃ m, (L m i j).isSome} : ℝ) ≤ b) ∧
    ∀ m s, (#{p : Fin n × Fin n | L m p.1 p.2 = some s} : ℝ) ≤ b

/-- Every cell is either empty or filled in every colour. -/
def IsFull (L : Fin k → Fin n → Fin n → Option (Fin n)) : Prop :=
  ∀ m m' i j, (L m i j).isSome → (L m' i j).isSome

end MOLS

/-- Partial MOLS with usage below `γ` can be completed: for every `ε > 0` and all large `n`, every
sequence of `k` mutually orthogonal partial Latin squares of order `n` with usage at most
`(γ - ε) n` extends to a sequence of mutually orthogonal Latin squares. -/
def MOLSCompletable (k : ℕ) (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ L : Fin k → Fin n → Fin n → Option (Fin n),
    IsPartialMOLS L → MOLSUsageLE L ((γ - ε) * n) →
      ∃ T : Fin k → Fin n → Fin n → Fin n, IsMOLS T ∧ ∀ m i j s, L m i j = some s → T m i j = s

/-- `MOLSCompletable` restricted to partial MOLS in which every cell is empty or full. -/
def FullMOLSCompletable (k : ℕ) (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ L : Fin k → Fin n → Fin n → Option (Fin n),
    IsPartialMOLS L → IsFull L → MOLSUsageLE L ((γ - ε) * n) →
      ∃ T : Fin k → Fin n → Fin n → Fin n, IsMOLS T ∧ ∀ m i j s, L m i j = some s → T m i j = s

/-- **Section 3.2, greedy extension** (Barber–Kühn–Lo–Osthus–Taylor): if `α ≥ 1`,
`(k + 1) α c + 1/α ≤ 1` and `α c ≤ 1 - δ`, then Corollary 1.6 for `K_{k+2}` with threshold `δ`
gives the completion of `k` mutually orthogonal partial Latin squares with usage below `c`. -/
theorem molsCompletable_of_cor16 {k : ℕ} {α c δ : ℝ} (hα : 1 ≤ α)
    (h1 : (k + 1) * α * c + 1 / α ≤ 1) (h2 : α * c ≤ 1 - δ) (h : Cor16 (k + 2) δ) :
    MOLSCompletable k c := by
  sorry

/-- **Corollary 3.2** (Barber–Kühn–Lo–Osthus–Taylor): Corollary 1.6 for `K_r`, `r = k + 2 ≥ 3`,
with threshold `δ` gives the completion of `r - 2` mutually orthogonal partial Latin squares with
usage below `(1 - δ)/4` (`σ_r ≥ (1 - δ̂*_{K_r})/4`). -/
theorem corollary_3_2 {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (h : Cor16 (k + 2) δ) :
    MOLSCompletable k ((1 - δ) / 4) := by
  sorry

/-- **Corollary 3.2, full cells**: if every cell is empty or filled in every colour, the factor
`1/4` can be omitted. -/
theorem corollary_3_2_full {k : ℕ} {δ : ℝ} (h : Cor16 (k + 2) δ) :
    FullMOLSCompletable k (1 - δ) := by
  sorry

/-- **Theorem 1.4 for `r = k + 2 ≥ 4` from Theorem 1.2 (ii)**: Corollary 1.6 for `K_r` with
threshold `1 - 1/(10⁶ r³)` gives the completion of `r - 2` mutually orthogonal partial Latin
squares with usage below `c_r = 9/(10⁷ r³)`. -/
theorem theorem_1_4_of_cor16 {k : ℕ}
    (h : Cor16 (k + 2) (1 - 1 / (10 ^ 6 * ((k : ℝ) + 2) ^ 3))) :
    MOLSCompletable k (9 / (10 ^ 7 * ((k : ℝ) + 2) ^ 3)) := by
  sorry

/-- **Theorem 1.4 / Corollary 3.2 for `r = 3`**: above a fractional triangle decomposition
threshold `δ`, partial Latin squares with usage below `1 - δ` can be completed. -/
theorem theorem_1_4_three {δ : ℝ} (h : FracThresholdLE 3 δ) : MOLSCompletable 1 (1 - δ) := by
  sorry

/-- **Theorem 1.4 for `r = 3`, unconditional**, with the fractional bound of Allsop, Bowtell,
Lesgourgues and Petrova: partial Latin squares with usage at most `(0.231 + 1/20000 - ε) n` can be
completed for all large `n`. -/
theorem theorem_1_4_three_ablp : MOLSCompletable 1 (231 / 1000 + 1 / 20000) := by
  sorry


/-! ### Theorem 1.1 and Corollary 1.6 for `K_r` above `1 - 1/(16 r)` -/

/-- **Theorem 1.1** (Barber–Kühn–Lo–Osthus–Taylor) for `K_r`, `r ≥ 3`, under the extra density
hypothesis `1 - 1/(16 r) ≤ δ`: for every `ε > 0` there is `η > 0` such that, if `δ̂^η_{K_r} ≤ δ`,
every large `K_r`-divisible `r`-partite graph with parts of size `n` and minimum partite degree at
least `(δ + ε) n` has a `K_r`-decomposition. -/
theorem theorem_1_1 {r : ℕ} (hr : 3 ≤ r) {δ : ℝ} (hδ : 1 - 1 / (16 * (r : ℝ)) ≤ δ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ (ApproxThresholdLE r η δ →
      ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
        [DecidableRel G.Adj] (part : W → Fin r) (n : ℕ), n₀ ≤ n →
        IsDenseDivisible G part n (δ + ε) → ∃ D, IsCliqueDecomp r G D) := by
  sorry

/-- **Corollary 1.6 for `K_r` from approximate decompositions** (`r ≥ 3`, `1 - 1/(16 r) ≤ δ`): if
`δ̂^η_{K_r} ≤ δ` for every `η > 0`, then the conclusion of Corollary 1.6 holds with threshold
`δ`. -/
theorem corollary_1_6_of_approx {r : ℕ} (hr : 3 ≤ r) {δ : ℝ} (hδ : 1 - 1 / (16 * (r : ℝ)) ≤ δ)
    (h : ∀ η : ℝ, 0 < η → ApproxThresholdLE r η δ) : Cor16 r δ := by
  sorry

/-- **Corollary 3.2 for `r = k + 2 ≥ 3` from approximate decompositions**: if
`1 - 1/(16 r) ≤ δ` and `δ̂^η_{K_r} ≤ δ` for every `η > 0`, then `r - 2` mutually orthogonal
partial Latin squares with usage below `(1 - δ)/4` can be completed. -/
theorem corollary_3_2_of_approx {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hδ : 1 - 1 / (16 * ((k : ℝ) + 2)) ≤ δ)
    (h : ∀ η : ℝ, 0 < η → ApproxThresholdLE (k + 2) η δ) :
    MOLSCompletable k ((1 - δ) / 4) := by
  sorry

/-- **Theorem 1.4 for `r = k + 2 ≥ 3` from approximate decompositions**: if `δ̂^η_{K_r} ≤
1 - 1/(10⁶ r³)` for every `η > 0` (the approximate form of Theorem 1.2 (ii)), then `r - 2` mutually
orthogonal partial Latin squares with usage below `c_r = 9/(10⁷ r³)` can be completed. -/
theorem theorem_1_4_of_approx {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ η : ℝ, 0 < η → ApproxThresholdLE (k + 2) η (1 - 1 / (10 ^ 6 * ((k : ℝ) + 2) ^ 3))) :
    MOLSCompletable k (9 / (10 ^ 7 * ((k : ℝ) + 2) ^ 3)) := by
  sorry

/-! ### Fractional ⇒ approximate, and the unconditional results -/

/-- **Theorem 1.5 (fractional ⇒ approximate) in threshold form**: for `r ≥ 3`, if
`δ̂*_{K_r} ≤ δ` then `δ̂^η_{K_r} ≤ δ` for every `η > 0`. -/
theorem approxThresholdLE_of_fracThresholdLE {r : ℕ} (hr : 3 ≤ r) {δ : ℝ}
    (h : FracThresholdLE r δ) {η : ℝ} (hη : 0 < η) : ApproxThresholdLE r η δ := by
  sorry

/-- **Corollary 1.6** for `K_r`, `r ≥ 3`, under `1 - 1/(16 r) ≤ δ`: fractional
`K_r`-decompositions above the threshold `δ` give `K_r`-decompositions above `δ`. -/
theorem corollary_1_6 {r : ℕ} (hr : 3 ≤ r) {δ : ℝ} (hδ : 1 - 1 / (16 * (r : ℝ)) ≤ δ)
    (h : FracThresholdLE r δ) : Cor16 r δ := by
  sorry

/-- **Montgomery's theorem** (the fractional input of Theorem 1.2 (ii)):
`δ̂*_{K_r} ≤ 1 - 1/(10⁶ r³)` for `r ≥ 3`. -/
theorem fracThresholdLE_montgomery {r : ℕ} (hr : 3 ≤ r) :
    FracThresholdLE r (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) := by
  sorry

/-- **Theorem 1.2 (ii)** (Barber–Kühn–Lo–Osthus–Taylor, with the `+ ε` of `Cor16`): for
`r ≥ 3` and every `ε > 0`, every large `K_r`-divisible `r`-partite graph with parts of size `n` and
minimum partite degree at least `(1 - 1/(10⁶ r³) + ε) n` has a `K_r`-decomposition. -/
theorem theorem_1_2_ii {r : ℕ} (hr : 3 ≤ r) : Cor16 r (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) := by
  sorry

/-- **Theorem 1.4** (Barber–Kühn–Lo–Osthus–Taylor) for `r = k + 2 ≥ 3`: `r - 2` mutually
orthogonal partial Latin squares of order `n` with usage at most `(9/(10⁷ r³) - ε) n` can be
completed for all large `n`. -/
theorem theorem_1_4 {k : ℕ} (hk : 1 ≤ k) :
    MOLSCompletable k (9 / (10 ^ 7 * ((k : ℝ) + 2) ^ 3)) := by
  sorry

end BKLOT2017General
