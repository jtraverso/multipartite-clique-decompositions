/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Definitions (general `r`)

Verbatim copies of the definitions of `BKLOTGeneralChallenge.lean`, in the namespace `BKLOTGen`.
-/

@[expose] public section

open SimpleGraph Finset

namespace BKLOTGen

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

end BKLOTGen
