/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Lemma111KrAux
public import BKLOTGen.Lemma111KrPot

/-!
# Lemma 11.1 of BKLOT for `K_r`

Let `r = t + 1 ≥ 3`, `1 - 1/(16 r) ≤ δ`, `64 r/ε ≤ k` and `ρ ≤ ε/(2^{t+32} r⁴ k)`. There is
`η > 0` such that, if `δ̂^η_{K_r} ≤ δ` (`ApproxThresholdLE r η δ`), there is `α > 0` such that for
large `n` the following holds. Let `E` be a `K_r`-divisible `r`-partite edge set with classes of
size `n`, partitioned into `k` parts `P i` whose cells have `⌊n/k⌋` or `⌊n/k⌋ + 1` vertices; let
`G₀` consist of edges inside the parts and let `R` consist of crossing edges. Suppose that
(a) degrees into the cells of its own part are balanced up to `α n/k`; (b) `E - G₀` has relative
degree at least `δ + ε` into every cell of another class; (c)–(e) `R` has the degree, codegree and
balance properties of a random subgraph of density `ρ` (with `ρ/2` as lower bound for the degrees
from outside); (f) for `x ∉ U`, `y ∈ U`, `y` misses at most `ρ |U_j|/(8 r)` vertices of
`N_R(x, U_j)` in `E - G₀`. Then there is a set `H` of edges of `E - G₀` inside the parts, of maximum
degree at most `4 r³ ρ n`, such that the crossing edges of `E` together with `H` have a
`K_r`-decomposition.

The proof follows the `r = 3` entry: the balancing graph `B` (Lemma 10.1 for `K_r`,
`Bal.exists_balancingK_asymp`), Lemma 8.1 for `K_r` (`ResKr.lemma81Kr`) on `G₃ = G[P] - R - B`,
the balancing of what is left, and the cover-down of Corollary 9.4 for `K_r` (`cor94Kr`). The
relative density of the links needed by the iterated Hall argument of `cor94Kr` comes from (f).
-/

@[expose] public section

open Finset

namespace BKLOTGen

open ResKr Bal
open BKLOT (dg nbIn codeg edeg crossK before toPart g3 g5 g6 graphOf mem_nbIn dg_mono
  dg_mono_right dg_le_card dg_sdiff_le dg_sdiff_add dg_eq_of_agree dg_le_edeg'
  dg_union_of_disjoint mem_crossK_of not_mem_crossK_of crossK_subset g3_subset mem_g5_cross
  mem_g5_inside mem_g6_cross mem_g6_inside g6_subset edgeFinset_graphOf graphOf_adj mem_before
  edeg_mono edeg_union_le natCast_div_ge dg_crossK_own dg_g3_other)
open Vortex (cls cls_subset part_of_mem_cls)

theorem filter_nbIn_cls {V : Type*} [DecidableEq V] {nc : ℕ} (part : V → Fin nc)
    (H : Finset (Sym2 V)) (x : V) (S : Finset V) (j : Fin nc) :
    (nbIn H x S).filter (fun y => part y = j) = nbIn H x (cls part S j) := by
  ext y
  simp only [mem_filter, mem_nbIn, cls]
  tauto

-- the proof is a long elaboration
set_option maxHeartbeats 8000000 in
/-- **Lemma 11.1 for `K_r`.** -/
theorem lemma111Kr {t : ℕ} (ht : 2 ≤ t) {δ : ℝ} (hδ : 1 - 1 / (16 * ((t : ℝ) + 1)) ≤ δ)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hδε : δ + ε ≤ 1) {k : ℕ}
    (hk : 64 * ((t : ℝ) + 1) / ε ≤ k) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ ε / (2 ^ (t + 32) * ((t : ℝ) + 1) ^ 4 * k)) :
    ∃ η : ℝ, 0 < η ∧ (ApproxThresholdLE (t + 1) η δ →
    ∃ α : ℝ, 0 < α ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (part : V → Fin (t + 1)) (n : ℕ) (E G0 R : Finset (Sym2 V)) (P : ℕ → Finset V)
      (dx : V → ℕ → Fin (t + 1) → ℝ),
      n₀ ≤ n → (∀ j, #(cls part univ j) = n) → (∀ x y, s(x, y) ∈ E → part x ≠ part y) →
      (∀ v j j', j ≠ part v → j' ≠ part v →
        dg E v (cls part univ j) = dg E v (cls part univ j')) →
      (∀ v, ∃ i < k, v ∈ P i) → (∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i')) →
      (∀ i < k, ∀ j, n / k ≤ #(cls part (P i) j) ∧ #(cls part (P i) j) ≤ n / k + 1) →
      G0 ⊆ E \ crossK P k E → R ⊆ crossK P k E →
      (∀ x, ∀ i < k, ∀ j, dx x i j ≤ #(cls part (P i) j)) →
      (∀ i < k, ∀ x ∈ P i, ∀ j j', j ≠ part x → j' ≠ part x →
        (dg E x (cls part (P i) j) : ℝ) ≤ dg E x (cls part (P i) j') + α * n / k) →
      (∀ i < k, ∀ x (j : Fin (t + 1)), j ≠ part x →
        (δ + ε) * #(cls part (P i) j) ≤ dg (E \ G0) x (cls part (P i) j)) →
      (∀ i < k, ∀ x j, (dg R x (cls part (P i) j) : ℝ) ≤ ρ * dx x i j + α * n / k) →
      (∀ i < k, ∀ x, x ∉ P i → ∀ j, j ≠ part x →
        ρ / 2 * #(cls part (P i) j) ≤ (dg R x (cls part (P i) j) : ℝ)) →
      (∀ i < k, ∀ x y, x ≠ y → ∀ j,
        (codeg R x y (cls part (P i) j) : ℝ) ≤ (ρ ^ 2 + α) * (n / k + 1)) →
      (∀ i < k, ∀ x, x ∉ P i → ∀ j j', j ≠ part x → j' ≠ part x →
        (dg R x (cls part (P i) j) : ℝ) ≤ dg R x (cls part (P i) j') + 3 * α * n / k) →
      (∀ i < k, ∀ x y, x ∉ P i → y ∈ P i → ∀ j, j ≠ part x → j ≠ part y →
        (#(nbIn R x (cls part (P i) j)) : ℝ) ≤ dg (E \ G0) y (nbIn R x (cls part (P i) j)) +
          ρ / (8 * ((t : ℝ) + 1)) * #(cls part (P i) j)) →
      ∃ H ⊆ (E \ G0) \ crossK P k E, HasKDecomp (t + 1) (crossK P k E ∪ H) ∧
        ∀ v, (edeg H v : ℝ) ≤ 4 * ((t : ℝ) + 1) ^ 3 * ρ * n) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs1 : 1 ≤ s := by omega
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  set tR : ℝ := ((s + 1 : ℕ) : ℝ) + 1 with htR
  have htR2 : tR = (s : ℝ) + 2 := by rw [htR]; push_cast; ring
  have htR3 : (3 : ℝ) ≤ tR := by rw [htR2]; linarith
  have hstR : (s : ℝ) ≤ tR := by rw [htR2]; linarith
  -- the constants
  have hk' : 64 * tR ≤ (k : ℝ) * ε := by rwa [div_le_iff₀ hε] at hk
  have hkε4 : (k : ℝ) * ε ≤ k * (1 / 4) := mul_le_mul_of_nonneg_left hε4 (Nat.cast_nonneg _)
  have hk768 : (768 : ℝ) ≤ k := by linarith
  have hk1 : 1 ≤ k := by exact_mod_cast (le_trans (by norm_num) hk768 : (1 : ℝ) ≤ k)
  set kR : ℝ := (k : ℝ) with hkR
  have hk0R : (0 : ℝ) < kR := by linarith
  have hkε2 : 8 * ((s : ℝ) + 2) ≤ k * (ε / 2) := by rw [← htR2]; linarith
  have hρ' : ρ * (2 ^ (s + 1 + 32) * tR ^ 4 * kR) ≤ ε := by
    rwa [le_div_iff₀ (by positivity)] at hρ
  have h234 : (2 : ℝ) ^ 34 ≤ 2 ^ (s + 1 + 32) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have htR4 : tR ≤ tR ^ 4 := by
    have h1 : (1 : ℝ) ≤ tR ^ 3 := one_le_pow₀ (by linarith)
    have : tR ^ 4 = tR * tR ^ 3 := by ring
    rw [this]; nlinarith
  have hbig : 2 ^ 40 * tR ≤ 2 ^ (s + 1 + 32) * tR ^ 4 * kR := by
    have h1 : (2 : ℝ) ^ 40 * tR ≤ 2 ^ 34 * tR * 2 ^ 6 := by nlinarith
    have h2 : (2 : ℝ) ^ 34 * tR ≤ 2 ^ (s + 1 + 32) * tR ^ 4 :=
      mul_le_mul h234 htR4 (by linarith) (by positivity)
    have h3 : (2 : ℝ) ^ (s + 1 + 32) * tR ^ 4 * 2 ^ 6 ≤ 2 ^ (s + 1 + 32) * tR ^ 4 * kR :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hρt : tR * ρ ≤ ε / 2 ^ 40 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hbig hρ0.le
    nlinarith
  have hρε : ρ ≤ ε / 2 ^ 40 := by
    have : ρ ≤ tR * ρ := le_mul_of_one_le_left hρ0.le (by linarith)
    linarith
  have hρ1 : ρ ≤ 1 := by
    have : ε / 2 ^ 40 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
    linarith
  have hρρ : ρ ^ 2 ≤ ρ := by nlinarith
  have hρpot : ρ ≤ 1 / (2 ^ (s + 1 + 16) * (((s + 1 : ℕ) : ℝ) + 1) ^ 4 * k) := by
    rw [← htR, ← hkR, le_div_iff₀ (by positivity)]
    have e : (2 : ℝ) ^ (s + 1 + 32) = 2 ^ (s + 1 + 16) * 2 ^ 16 := by rw [← pow_add]
    rw [e] at hρ'
    have h1 : ρ * (2 ^ (s + 1 + 16) * tR ^ 4 * kR) * 2 ^ 16 ≤ ε := by nlinarith
    nlinarith
  set γ₂ : ℝ := ρ ^ 2 / (2 ^ 10 * kR) with hγ₂
  have hγ₂0 : 0 < γ₂ := by positivity
  obtain ⟨γ₁₀, hγ₁₀, nB, hBal⟩ := exists_balancingK_asymp s hs1 k hk1 (ε := ε / 2) (γ₂ := γ₂)
    (by positivity) (by linarith) hkε2 hγ₂0
  set γ₁ : ℝ := min γ₁₀ γ₂ with hγ₁
  have hγ₁0 : 0 < γ₁ := lt_min hγ₁₀ hγ₂0
  have hγ₁γ₂ : γ₁ ≤ γ₂ := min_le_right _ _
  have hγ₁γ₁₀ : γ₁ ≤ γ₁₀ := min_le_left _ _
  obtain ⟨η, hη, h81'⟩ := lemma81Kr (t := s + 1) (by omega) hδ (ε := ε / 2) (γ := γ₁ / 2)
    (by positivity) (by positivity)
  refine ⟨η, hη, fun happ => ?_⟩
  obtain ⟨α₈, hα₈, n₈, h81⟩ := h81' happ
  obtain ⟨nP, hpotE⟩ := pot_estimateK (t := s + 1) hk1 hρ0 hρpot
  set α : ℝ := min (min (α₈ / 8) (γ₁ / 8)) (ρ ^ 2 / 2 ^ 10) with hα
  have hα0 : 0 < α := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hαα₈ : α ≤ α₈ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hαγ₁ : α ≤ γ₁ / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hαρ : α ≤ ρ ^ 2 / 2 ^ 10 := min_le_right _ _
  have hαρ' : α ≤ ρ / 2 ^ 10 := hαρ.trans (by linarith)
  refine ⟨α, hα0, max (max nB n₈) (max nP ⌈2 ^ 12 * tR * kR / (ρ * ε)⌉₊),
    fun V _ _ part n E G0 R P dx hn hpart hE3 hEdiv hcov hdisjP hsize hG0 hRX hdx ha hb hc hc'
      hd he hf => ?_⟩
  classical
  have hnB : nB ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₈ : n₈ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnP : nP ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnbig : ⌈2 ^ 12 * tR * kR / (ρ * ε)⌉₊ ≤ n :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  set nR : ℝ := (n : ℝ) with hnR
  have hnbigR : 2 ^ 12 * tR * kR / (ρ * ε) ≤ nR :=
    (Nat.le_ceil _).trans (by rw [hnR]; exact_mod_cast hnbig)
  have hρε0 : 0 < ρ * ε := by positivity
  have hn0R : 0 < nR := lt_of_lt_of_le (by positivity) hnbigR
  set u : ℝ := nR / kR with hu
  have hnu : nR = u * kR := by rw [hu]; field_simp
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hρuε : 2 ^ 12 * tR ≤ ρ * ε * u := by
    rw [div_le_iff₀ hρε0, hnu] at hnbigR
    have : 2 ^ 12 * tR * kR ≤ ρ * ε * u * kR := by linarith
    exact le_of_mul_le_mul_right this hk0R
  have hρu : 2 ^ 14 * tR ≤ ρ * u := by
    have h1 : ρ * ε * u ≤ ρ * u * (1 / 4) := by
      have := mul_le_mul_of_nonneg_left hε4 (by positivity : (0 : ℝ) ≤ ρ * u)
      linarith
    linarith
  have hu4096 : 2 ^ 12 ≤ u := by
    have : ρ * u ≤ u := mul_le_of_le_one_left hu0 hρ1
    linarith
  have huε : u ≤ ε * nR / (64 * tR) := by
    rw [le_div_iff₀ (by positivity), hnu]
    have := mul_le_mul_of_nonneg_left hk' hu0
    nlinarith
  have hkn : kR ≤ nR / 2 ^ 12 := by
    rw [le_div_iff₀ (by norm_num), hnu]
    have := mul_le_mul_of_nonneg_left hu4096 hk0R.le
    linarith
  have h1n : (1 : ℝ) ≤ ε * nR / 2 ^ 12 := by
    have h1 : 2 ^ 12 * tR ≤ ρ * ε * u := hρuε
    have h2 : ρ * ε * u ≤ ε * nR := by
      have : u ≤ nR := by rw [hu]; exact div_le_self hn0R.le (by linarith)
      have h3 : ρ * (ε * u) ≤ 1 * (ε * nR) :=
        mul_le_mul hρ1 (mul_le_mul_of_nonneg_left this hε.le) (by positivity) (by norm_num)
      linarith
    rw [le_div_iff₀ (by norm_num)]
    linarith
  -- cells
  have hcard_lo : ∀ i < k, ∀ j, u - 1 ≤ (#(cls part (P i) j) : ℝ) := fun i hi j =>
    le_trans (natCast_div_ge n k hk1) (by exact_mod_cast (hsize i hi j).1)
  have hcard_hi : ∀ i < k, ∀ j, (#(cls part (P i) j) : ℝ) ≤ u + 1 := by
    intro i hi j
    have h1 : (#(cls part (P i) j) : ℝ) ≤ ((n / k : ℕ) : ℝ) + 1 := by
      exact_mod_cast (hsize i hi j).2
    have h2 : ((n / k : ℕ) : ℝ) ≤ u := Nat.cast_div_le
    linarith
  have hdx' : ∀ i < k, ∀ x j, dx x i j ≤ u + 1 := fun i hi x j =>
    (hdx x i hi j).trans (hcard_hi i hi j)
  have hαu : α * nR / kR = α * u := by rw [hu]; ring
  -- the part of a vertex
  choose ip hip hvp using hcov
  have hipu : ∀ v i, i < k → v ∈ P i → ip v = i := by
    intro v i hi hv
    by_contra h
    exact disjoint_left.1 (hdisjP _ (hip v) i hi h) (hvp v) hv
  have hcov' : ∀ v, ∃ i < k, v ∈ P i := fun v => ⟨ip v, hip v, hvp v⟩
  have hcl : ∀ j, #(Vortex.cl part j) = n := hpart
  have hdcl : ∀ (X : Finset (Sym2 V)) v j, Vortex.dcl part X v j = dg X v (cls part univ j) :=
    fun _ _ _ => rfl
  have hcardV : Fintype.card V = (s + 1 + 1) * n := card_eq_of_cl part hcl
  -- the graphs `G₁` and `G₂`
  set G1 := E \ G0 with hG1
  set G2 := G1 \ R with hG2
  have hG1E : G1 ⊆ E := sdiff_subset
  have hG2E : G2 ⊆ E := sdiff_subset.trans sdiff_subset
  have hRE : R ⊆ E := hRX.trans (crossK_subset _ _ _)
  have hG23 : ∀ x y, s(x, y) ∈ G2 → part x ≠ part y := fun x y h => hE3 x y (hG2E h)
  have hG2loop : ∀ e ∈ G2, ¬ e.IsDiag := by
    intro e he' hdg
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hdg
      subst hdg
      exact hG23 a a he' rfl
  -- degrees of `G₂` into cells
  have hG2deg : ∀ i < k, ∀ x (j : Fin (s + 1 + 1)), j ≠ part x →
      (δ + ε - ρ) * #(cls part (P i) j) - α * u ≤ dg G2 x (cls part (P i) j) := by
    intro i hi x j hj
    have h1 := hb i hi x j hj
    have h2 := hc i hi x j
    have h4 : (dg G1 x (cls part (P i) j) : ℝ) ≤ dg G2 x (cls part (P i) j) +
        dg R x (cls part (P i) j) := by exact_mod_cast dg_sdiff_le G1 R x _
    have h5 := hdx x i hi j
    have p2 : ρ * dx x i j ≤ ρ * #(cls part (P i) j) := mul_le_mul_of_nonneg_left h5 hρ0.le
    rw [hαu] at h2
    linarith
  have hδ' : 1 - δ ≤ 1 / (16 * tR) := by linarith
  -- Step 2: the balancing graph
  have hEG2 : (graphOf G2).edgeFinset = G2 := edgeFinset_graphOf hG2loop
  obtain ⟨B, hBsub, hBdec, hBdeg, hBloc, hBbal⟩ := hBal V (graphOf G2) part P n hnB
    (fun x y h => hG23 x y (graphOf_adj.1 h).1) hpart (cls_univ_eq_biUnionK part hcov') hdisjP
    hsize (by
      intro i hi x j hj
      have hsplit := card_filter_add_card_filter_not (s := cls part (P i) j)
        (p := fun w => (graphOf G2).Adj x w)
      have hadj : (cls part (P i) j).filter (fun w => (graphOf G2).Adj x w) =
          nbIn G2 x (cls part (P i) j) := by
        refine filter_congr fun w hw => ?_
        rw [graphOf_adj]
        have hpw := part_of_mem_cls hw
        exact ⟨fun h => h.1, fun h => ⟨h, fun hxw => hj (hxw ▸ hpw)⟩⟩
      rw [hadj] at hsplit
      have h1 := hG2deg i hi x j (Ne.symm hj)
      have h2 := hcard_hi i hi j
      have h3 : (#((cls part (P i) j).filter fun w => ¬ (graphOf G2).Adj x w) : ℝ) +
          dg G2 x (cls part (P i) j) = #(cls part (P i) j) := by
        unfold dg; exact_mod_cast (by omega)
      set X : ℝ := (#((cls part (P i) j).filter fun w => ¬ (graphOf G2).Adj x w) : ℝ) with hX
      set C : ℝ := (#(cls part (P i) j) : ℝ) with hC
      have hC0 : 0 ≤ C := Nat.cast_nonneg _
      have hδC : (1 - δ) * C ≤ 1 / (16 * tR) * C := mul_le_mul_of_nonneg_right hδ' hC0
      have hXb : X ≤ (1 / (16 * tR) + ρ) * (u + 1) + α * u := by
        have h6 : (1 / (16 * tR) + ρ) * C ≤ (1 / (16 * tR) + ρ) * (u + 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have h7 : 0 ≤ ε * C := mul_nonneg hε.le hC0
        nlinarith
      have hXt := mul_le_mul_of_nonneg_left hXb (by linarith : (0 : ℝ) ≤ tR)
      have e1 : tR * ((1 / (16 * tR) + ρ) * (u + 1) + α * u) =
          (u + 1) / 16 + tR * ρ * (u + 1) + tR * α * u := by field_simp
      have h8 : tR * ρ * (u + 1) ≤ (u + 1) / 2 ^ 40 := by
        have : tR * ρ ≤ 1 / 2 ^ 40 := hρt.trans (by
          rw [div_le_div_iff_of_pos_right (by norm_num)]; linarith)
        have := mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ u + 1)
        linarith
      have h9 : tR * α * u ≤ tR * ρ * u := by
        have : tR * α ≤ tR * ρ := mul_le_mul_of_nonneg_left (hαρ'.trans (by
          have : ρ / 2 ^ 10 ≤ ρ := by linarith
          exact this)) (by linarith)
        exact mul_le_mul_of_nonneg_right this hu0
      have h10 : tR * ρ * u ≤ (u + 1) / 2 ^ 40 := by
        have : tR * ρ * u ≤ tR * ρ * (u + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      rw [← htR2]
      have h11 : (1 / 4 - ε / 2) * ((n : ℝ) / k + 1) = (1 / 4 - ε / 2) * (u + 1) := rfl
      rw [h11]
      have h12 : (1 / 8) * (u + 1) ≤ (1 / 4 - ε / 2) * (u + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith)
  have hBG2 : B ⊆ G2 := hEG2 ▸ hBsub
  have hBE : B ⊆ E := hBG2.trans hG2E
  have hBR : Disjoint B R := disjoint_left.2 fun e h1 h2 => (mem_sdiff.1 (hBG2 h1)).2 h2
  have hBG0 : Disjoint B G0 := disjoint_left.2 fun e h1 h2 =>
    (mem_sdiff.1 (mem_sdiff.1 (hBG2 h1)).1).2 h2
  have hB3 : ∀ x y, s(x, y) ∈ B → part x ≠ part y := fun x y h => hE3 x y (hBE h)
  have hBdegR : ∀ v (T : Finset V), (dg B v T : ℝ) ≤ γ₂ * nR := fun v T =>
    le_trans (by exact_mod_cast dg_le_edeg' B v T) (hBdeg v)
  -- Step 3: Lemma 8.1 on `G₃ = G[P] - R - B`
  set G3 := g3 P k E R B with hG3
  have hG3E : G3 ⊆ E := g3_subset
  have hG3X : G3 ⊆ crossK P k E := fun e h => (mem_sdiff.1 (mem_sdiff.1 h).1).1
  have hRown : ∀ v j, dg R v (cls part (P (ip v)) j) = 0 := fun v j =>
    dg_crossK_own hRX (hip v) (hvp v) (cls_subset _ _ _)
  have hG3own : ∀ v j, dg G3 v (cls part (P (ip v)) j) = 0 := fun v j =>
    dg_crossK_own hG3X (hip v) (hvp v) (cls_subset _ _ _)
  have hG3id : ∀ v j, dg G3 v (cls part univ j) + dg R v (cls part univ j) +
      dg B v (cls part univ j) + dg (E \ B) v (cls part (P (ip v)) j) =
        dg E v (cls part univ j) := by
    intro v j
    rw [dg_cls_univ_sumK part hcov' hdisjP G3, dg_cls_univ_sumK part hcov' hdisjP R,
      dg_cls_univ_sumK part hcov' hdisjP B, dg_cls_univ_sumK part hcov' hdisjP E]
    have hmem : ip v ∈ range k := mem_range.2 (hip v)
    rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem,
      ← add_sum_erase _ _ hmem, hG3own, hRown]
    have hown := dg_sdiff_add hBE v (cls part (P (ip v)) j)
    have hrest : ∑ i ∈ (range k).erase (ip v), dg G3 v (cls part (P i) j) +
        ∑ i ∈ (range k).erase (ip v), dg R v (cls part (P i) j) +
        ∑ i ∈ (range k).erase (ip v), dg B v (cls part (P i) j) =
        ∑ i ∈ (range k).erase (ip v), dg E v (cls part (P i) j) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hiv, hik⟩ := mem_erase.1 hi
      have hik := mem_range.1 hik
      have hv : v ∉ P i := fun h => hiv (hipu v i hik h).symm
      exact dg_g3_other hdisjP hRE hBE hBR hik hv (cls_subset _ _ _)
    omega
  have hG3idR : ∀ v j, (dg G3 v (cls part univ j) : ℝ) = dg E v (cls part univ j) -
      dg R v (cls part univ j) - dg B v (cls part univ j) -
        dg (E \ B) v (cls part (P (ip v)) j) := by
    intro v j
    have : ((dg G3 v (cls part univ j) + dg R v (cls part univ j) + dg B v (cls part univ j) +
        dg (E \ B) v (cls part (P (ip v)) j) : ℕ) : ℝ) = dg E v (cls part univ j) := by
      exact_mod_cast hG3id v j
    push_cast at this; linarith
  have hRbal : ∀ v j j', j ≠ part v → j' ≠ part v →
      (dg R v (cls part univ j) : ℝ) ≤ dg R v (cls part univ j') + 3 * α * nR := by
    intro v j j' hj hj'
    rw [dg_cls_univ_sumK part hcov' hdisjP R, dg_cls_univ_sumK part hcov' hdisjP R]
    push_cast
    have : ∑ i ∈ range k, (dg R v (cls part (P i) j) : ℝ) ≤
        ∑ i ∈ range k, ((dg R v (cls part (P i) j') : ℝ) + 3 * α * nR / kR) := by
      refine sum_le_sum fun i hi => ?_
      have hik := mem_range.1 hi
      by_cases hv : v ∈ P i
      · have := hipu v i hik hv
        subst this
        rw [hRown, hRown]; push_cast
        have : 0 ≤ 3 * α * nR / kR := by positivity
        linarith
      · exact he i hik v hv j j' hj hj'
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at this
    have h2 : (k : ℝ) * (3 * α * nR / kR) = 3 * α * nR := by rw [← hkR]; field_simp
    linarith
  have hRsum : ∀ v j, (dg R v (cls part univ j) : ℝ) ≤ ρ * nR + ρ * kR + α * nR := by
    intro v j
    rw [dg_cls_univ_sumK part hcov' hdisjP R]
    push_cast
    have : ∑ i ∈ range k, (dg R v (cls part (P i) j) : ℝ) ≤
        ∑ i ∈ range k, (ρ * (u + 1) + α * nR / kR) := sum_le_sum fun i hi => by
      have h1 := hc i (mem_range.1 hi) v j
      have h2 := hdx' i (mem_range.1 hi) v j
      have := mul_le_mul_of_nonneg_left h2 hρ0.le
      linarith
    rw [sum_const, card_range, nsmul_eq_mul] at this
    have h2 : (k : ℝ) * (ρ * (u + 1) + α * nR / kR) = ρ * nR + ρ * kR + α * nR := by
      rw [← hkR, hu]; field_simp
    linarith
  have hEmin : ∀ v j, j ≠ part v → (δ + ε) * nR ≤ dg E v (cls part univ j) := by
    intro v j hj
    rw [dg_cls_univ_sumK part hcov' hdisjP E]
    have h1 : (δ + ε) * nR = ∑ i ∈ range k, (δ + ε) * (#(cls part (P i) j) : ℝ) := by
      rw [← mul_sum]
      congr 1
      have := card_cls_univ_sumK part hcov' hdisjP j
      rw [hpart j] at this
      rw [hnR]
      exact_mod_cast this
    rw [h1]
    push_cast
    refine sum_le_sum fun i hi => ?_
    have h2 := hb i (mem_range.1 hi) v j hj
    have h3 : (dg G1 v (cls part (P i) j) : ℝ) ≤ dg E v (cls part (P i) j) := by
      exact_mod_cast dg_mono hG1E v _
    linarith
  have hαn : α * nR ≤ ρ * nR / 2 ^ 10 := by
    have := mul_le_mul_of_nonneg_right hαρ' hn0R.le
    linarith
  have hρn : ρ * nR ≤ ε * nR / 2 ^ 40 := by
    have := mul_le_mul_of_nonneg_right hρε hn0R.le
    linarith
  have hγ₂u : γ₂ * nR = ρ ^ 2 * u / 2 ^ 10 := by rw [hγ₂, hu]; field_simp
  have hρ2u : ρ ^ 2 * u ≤ ρ * u := mul_le_mul_of_nonneg_right hρρ hu0
  have hun : u ≤ nR := by rw [hu]; exact div_le_self hn0R.le (by linarith)
  have hγ₂n : γ₂ * nR ≤ ρ * nR / 2 ^ 10 := by
    have : ρ * u ≤ ρ * nR := mul_le_mul_of_nonneg_left hun hρ0.le
    linarith
  have hρkR : ρ * kR ≤ ρ * nR / 2 ^ 12 := by
    have := mul_le_mul_of_nonneg_left hkn hρ0.le
    linarith
  obtain ⟨G4, hG4sub, hF1, hG4deg⟩ := h81 V part G3 n hn₈ hcl
    (fun x y h => hE3 x y (hG3E h))
    (by
      intro v j j' hj hj'
      rw [hdcl, hdcl, hG3idR, hG3idR]
      have hE : (dg E v (cls part univ j) : ℝ) = dg E v (cls part univ j') := by
        exact_mod_cast hEdiv v j j' hj hj'
      have hB : (dg B v (cls part univ j) : ℝ) = dg B v (cls part univ j') := by
        exact_mod_cast dg_cls_univ_of_hasKDecomp part hBdec hB3 v hj hj'
      have hown : ((dg (E \ B) v (cls part (P (ip v)) j') + dg B v (cls part (P (ip v)) j') :
          ℕ) : ℝ) = dg E v (cls part (P (ip v)) j') := by exact_mod_cast dg_sdiff_add hBE v _
      have hown' : ((dg (E \ B) v (cls part (P (ip v)) j) + dg B v (cls part (P (ip v)) j) :
          ℕ) : ℝ) = dg E v (cls part (P (ip v)) j) := by exact_mod_cast dg_sdiff_add hBE v _
      push_cast at hown hown'
      have hloc : (dg B v (cls part (P (ip v)) j) : ℝ) = dg B v (cls part (P (ip v)) j') := by
        exact_mod_cast hBloc (ip v) (hip v) v (hvp v) j j' hj hj'
      have ha' := ha (ip v) (hip v) v (hvp v) j' j hj' hj
      have hR := hRbal v j' j hj' hj
      rw [hαu] at ha'
      have h8 : α * u ≤ α * nR := mul_le_mul_of_nonneg_left hun hα0.le
      have h9 : 4 * α * nR ≤ α₈ * nR := by
        have := mul_le_mul_of_nonneg_right hαα₈ hn0R.le
        have : 0 ≤ α₈ * nR := by positivity
        linarith
      linarith)
    (by
      intro v j hj
      rw [hdcl, hG3idR]
      have h2 := hEmin v j hj
      have h3 := hRsum v j
      have h4 := hBdegR v (cls part univ j)
      have h5 : (dg (E \ B) v (cls part (P (ip v)) j) : ℝ) ≤ u + 1 :=
        le_trans (by exact_mod_cast dg_le_card _ _ _) (hcard_hi (ip v) (hip v) j)
      have h6 : u ≤ ε * nR / 192 := huε.trans (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 0 ≤ ε * nR := by positivity
        nlinarith)
      linarith)
  have hG4G3 : G4 ⊆ G3 := hG4sub
  have hG4degR : ∀ v (T : Finset V), (dg G4 v T : ℝ) ≤ γ₁ / 2 * nR := fun v T =>
    le_trans (by exact_mod_cast dg_le_edeg' G4 v T) (hG4deg v)
  have hRG4 : Disjoint R G4 := disjoint_left.2 fun e h1 h2 =>
    (mem_sdiff.1 (mem_sdiff.1 (hG4G3 h2)).1).2 h1
  have hγ₁n : γ₁ * nR ≤ γ₂ * nR := mul_le_mul_of_nonneg_right hγ₁γ₂ hn0R.le
  -- Step 4: the balancing of `G₅`
  set G5 := g5 P k E R B G4 with hG5
  have hcross : ∀ i < k, ∀ x z, x ∉ P i → z ∈ P i → s(x, z) ∈ crossK P k E ∨ s(x, z) ∉ E :=
    fun i hi x z hx hz => by
      by_cases hxz : s(x, z) ∈ E
      · exact Or.inl (mem_crossK_of hdisjP hi hx hz hxz)
      · exact Or.inr hxz
  have hG5cross : ∀ i < k, ∀ v, v ∉ P i → ∀ j, dg G5 v (cls part (P i) j) =
      dg R v (cls part (P i) j) + dg G4 v (cls part (P i) j) := by
    intro i hi v hv j
    rw [← dg_union_of_disjoint hRG4]
    refine dg_eq_of_agree fun z hz => ?_
    rw [mem_g5_cross hRX hBR hG4G3 (hcross i hi v z hv (cls_subset _ _ _ hz)), mem_union]
  have hG5in : ∀ i < k, ∀ v ∈ P i, ∀ j, dg G5 v (cls part (P i) j) +
      dg B v (cls part (P i) j) = dg E v (cls part (P i) j) := by
    intro i hi v hv j
    have : dg G5 v (cls part (P i) j) = dg (E \ B) v (cls part (P i) j) :=
      dg_eq_of_agree fun z hz => by
        rw [mem_g5_inside (not_mem_crossK_of hi hv (cls_subset _ _ _ hz)), mem_sdiff]
    rw [this]; exact dg_sdiff_add hBE v _
  have hF1E : G3 \ G4 ⊆ E := sdiff_subset.trans hG3E
  have hF13 : ∀ x y, s(x, y) ∈ G3 \ G4 → part x ≠ part y := fun x y h => hE3 x y (hF1E h)
  have hBF : B ⊆ E \ (G3 \ G4) := fun e he =>
    mem_sdiff.2 ⟨hBE he, fun h => (mem_sdiff.1 (mem_sdiff.1 h).1).2 he⟩
  obtain ⟨B', hB', hF2, hbal5⟩ := hBbal G5
    (disjoint_left.2 fun e h1 h2 => (mem_sdiff.1 h1).2 h2)
    (by
      intro v j j' hj hj'
      have h1 : dg G5 v (cls part univ j) + dg B v (cls part univ j) =
          dg (E \ (G3 \ G4)) v (cls part univ j) := dg_sdiff_add hBF v _
      have h1' : dg G5 v (cls part univ j') + dg B v (cls part univ j') =
          dg (E \ (G3 \ G4)) v (cls part univ j') := dg_sdiff_add hBF v _
      have h2 := dg_sdiff_add hF1E v (cls part univ j)
      have h2' := dg_sdiff_add hF1E v (cls part univ j')
      have hE := hEdiv v j j' hj hj'
      have hB := dg_cls_univ_of_hasKDecomp part hBdec hB3 v hj hj'
      have hF := dg_cls_univ_of_hasKDecomp part hF1 hF13 v hj hj'
      omega)
    (by
      intro i v j j' hj hj'
      have hik := i.isLt
      have hγ₁n' : γ₁ * nR ≤ γ₁₀ * nR := mul_le_mul_of_nonneg_right hγ₁γ₁₀ hn0R.le
      have hαu' : α * u ≤ γ₁ * nR / 8 := by
        have := mul_le_mul_of_nonneg_left hun hα0.le
        have := mul_le_mul_of_nonneg_right hαγ₁ hn0R.le
        linarith
      by_cases hv : v ∈ P i
      · have h1 := hG5in i hik v hv j
        have h2 := hG5in i hik v hv j'
        have hloc := hBloc i hik v hv j j' hj hj'
        have ha' := ha i hik v hv j j' hj hj'
        rw [hαu] at ha'
        have e1 : (dg G5 v (cls part (P i) j) : ℝ) + dg B v (cls part (P i) j) =
            dg E v (cls part (P i) j) := by exact_mod_cast h1
        have e2 : (dg G5 v (cls part (P i) j') : ℝ) + dg B v (cls part (P i) j') =
            dg E v (cls part (P i) j') := by exact_mod_cast h2
        have e3 : (dg B v (cls part (P i) j) : ℝ) = dg B v (cls part (P i) j') := by
          exact_mod_cast hloc
        have : 0 ≤ γ₁ * nR := by positivity
        linarith
      · rw [hG5cross i hik v hv j, hG5cross i hik v hv j']
        push_cast
        have h1 := he i hik v hv j j' hj hj'
        rw [show 3 * α * nR / kR = 3 * (α * u) by rw [hu]; ring] at h1
        have h2 := hG4degR v (cls part (P i) j)
        have h3 : (0 : ℝ) ≤ dg G4 v (cls part (P i) j') := Nat.cast_nonneg _
        linarith)
  -- Step 5: Corollary 9.4 for `K_r` on `G₆ = (G₅ ∪ B') - G₀`
  set G6 := g6 P k E G0 R B B' G4 with hG6
  have hG6E : G6 ⊆ E := g6_subset hB' hBE
  have hG63 : ∀ x y, s(x, y) ∈ G6 → part x ≠ part y := fun x y h => hE3 x y (hG6E h)
  have hG6cross : ∀ i < k, ∀ x z, x ∉ P i → z ∈ P i →
      (s(x, z) ∈ G6 ↔ s(x, z) ∈ R ∨ s(x, z) ∈ G4 ∨ s(x, z) ∈ B') := fun i hi x z hx hz =>
    mem_g6_cross hRX hG0 hBR hBE hB' hG4G3 (hcross i hi x z hx hz)
  have hG6in : ∀ i < k, ∀ y z, y ∈ P i → z ∈ P i → (s(y, z) ∈ G6 ↔
      s(y, z) ∉ G0 ∧ ((s(y, z) ∈ E ∧ s(y, z) ∉ B) ∨ s(y, z) ∈ B')) := fun i hi y z hy hz =>
    mem_g6_inside (not_mem_crossK_of hi hy hz)
  have hbefore : ∀ i < k, ∀ x ∈ before P i, ∃ a < i, x ∈ P a ∧ x ∉ P i := by
    intro i hi x hx
    obtain ⟨a, ha', hxa⟩ := mem_before.1 hx
    exact ⟨a, ha', hxa, fun h => disjoint_left.1 (hdisjP a (by omega) i hi (by omega)) hxa h⟩
  -- `G₆` and `G₅ ∪ B'` agree on the edges from outside a part
  have hag : ∀ i < k, ∀ x, x ∉ P i → ∀ c : Fin (s + 1 + 1),
      dg G6 x (cls part (P i) c) = dg (G5 ∪ B') x (cls part (P i) c) := by
    intro i hi x hxi c
    refine dg_eq_of_agree fun z hz => ?_
    have hzP := cls_subset _ _ _ hz
    constructor
    · intro h; exact (mem_sdiff.1 h).1
    · intro h
      refine mem_sdiff.2 ⟨h, fun h0 => ?_⟩
      rcases hcross i hi x z hxi hzP with hX | hX
      · exact (mem_sdiff.1 (hG0 h0)).2 hX
      · exact hX (mem_sdiff.1 (hG0 h0)).1
  -- the parameters of the sweep
  set sm : ℕ := ⌊ρ * (u + 1) / (8 * tR) + 3 * γ₂ * nR⌋₊ with hsm
  set Q : ℕ := ⌊ρ * u / (32 * tR)⌋₊ with hQ
  set Db : ℕ := ⌊2 * tR * ρ * nR⌋₊ with hDb
  set qq : ℝ := 2 ^ (s + 1 + 6) * tR ^ 2 * ρ with hqq
  have hQ_hi : (Q : ℝ) ≤ ρ * u / (32 * tR) := Nat.floor_le (by positivity)
  have hQ_lo : ρ * u / (32 * tR) < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hρu32 : 2 ^ 9 ≤ ρ * u / (32 * tR) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hQ_lo' : ρ * u / (64 * tR) ≤ (Q : ℝ) := by
    have : ρ * u / (64 * tR) = ρ * u / (32 * tR) / 2 := by field_simp; ring
    rw [this]; linarith
  have hQpos : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQ_lo'
  have hQ0 : 0 < Q := by exact_mod_cast hQpos
  have hDbR : (Db : ℝ) ≤ 2 * tR * ρ * nR := Nat.floor_le (by positivity)
  have hback : ∀ i < k, ∀ y ∈ P i, dg G6 y (before P i) ≤ Db := by
    intro i hi y hy
    refine Nat.le_floor ?_
    have hsub : nbIn G6 y (before P i) ⊆ nbIn R y univ ∪ nbIn G4 y univ ∪ nbIn B y univ := by
      intro z hz
      obtain ⟨hzb, he'⟩ := mem_nbIn.1 hz
      obtain ⟨a, hai, hza, hzi⟩ := hbefore i hi z hzb
      rw [Sym2.eq_swap] at he'
      rcases (hG6cross i hi z y hzi hy).1 he' with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_nbIn.2 ⟨mem_univ _, by
          rwa [Sym2.eq_swap]⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_nbIn.2 ⟨mem_univ _, by
          rwa [Sym2.eq_swap]⟩))
      · exact mem_union_right _ (mem_nbIn.2 ⟨mem_univ _, by rw [Sym2.eq_swap]; exact hB' h⟩)
    have h1 : dg G6 y (before P i) ≤ dg R y univ + dg G4 y univ + dg B y univ := by
      unfold dg
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    have h2 : (dg R y univ : ℝ) ≤ tR * (ρ * nR + ρ * kR + α * nR) := by
      have h4 : (dg R y univ : ℝ) ≤ ∑ j : Fin (s + 1 + 1), (dg R y (cls part univ j) : ℝ) := by
        exact_mod_cast dg_P_le_sumK part R y univ
      have h5 : ∑ j : Fin (s + 1 + 1), (dg R y (cls part univ j) : ℝ) ≤
          ∑ _j : Fin (s + 1 + 1), (ρ * nR + ρ * kR + α * nR) :=
        sum_le_sum fun j _ => hRsum y j
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
      have e : ((s + 1 + 1 : ℕ) : ℝ) = tR := by rw [htR]; push_cast; ring
      rw [e] at h5
      linarith
    have h6 : (dg G6 y (before P i) : ℝ) ≤ dg R y univ + dg G4 y univ + dg B y univ := by
      exact_mod_cast h1
    have h7 := hG4degR y univ
    have h8 := hBdegR y univ
    have h9 : tR * (ρ * nR + ρ * kR + α * nR) ≤ tR * (ρ * nR * (1 + 1 / 2 ^ 9)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h10 : tR * (ρ * nR) ≥ ρ * nR := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  -- the classes of a neighbourhood
  have hdgcls : ∀ i < k, ∀ x, x ∉ P i → ∀ c : Fin (s + 1 + 1),
      dg R x (cls part (P i) c) ≤ dg G6 x (cls part (P i) c) := by
    intro i hi x hxi c
    unfold dg
    exact card_le_card fun z hz => mem_nbIn.2 ⟨(mem_nbIn.1 hz).1, (hG6cross i hi x z hxi
      (cls_subset _ _ _ (mem_nbIn.1 hz).1)).2 (Or.inl (mem_nbIn.1 hz).2)⟩
  obtain ⟨M, hM, hF3, hMdeg⟩ := cor94Kr (H := G6) part (P := P) (k := k)
    (fun i x => dg G6 x (cls part (P i) (oc (part x) 0))) (s := sm) (s₁ := Q) (Q := Q)
    (q := qq) (by positivity) hdisjP
    (by
      intro i hi x hx y hy
      exact (hG63 x y (mem_nbIn.1 hy).2).symm)
    (by
      intro i hi x hx j hj
      obtain ⟨a, hai, hxa, hxi⟩ := hbefore i hi x hx
      rw [filter_nbIn_cls]
      show dg G6 x (cls part (P i) j) = dg G6 x (cls part (P i) (oc (part x) 0))
      rw [hag i hi x hxi, hag i hi x hxi]
      exact hbal5 a (by omega) i hi hai x hxa j _ hj (oc_ne _ (by omega)))
    (by
      intro i hi x hx v hv j hjx hjv
      obtain ⟨a, hai, hxa, hxi⟩ := hbefore i hi x hx
      have hvi : v ∈ P i := (mem_nbIn.1 hv).1
      set c := cls part (P i) j with hc'
      have hcP : c ⊆ P i := cls_subset _ _ _
      refine Nat.le_floor ?_
      -- the four kinds of non-neighbours
      have hsub : (nbIn G6 x (P i)).filter (fun y => part y = j ∧ s(v, y) ∉ G6) ⊆
          (((nbIn R x c).filter fun y => s(v, y) ∉ G1) ∪ nbIn B v c) ∪
            (nbIn G4 x c ∪ nbIn B x c) := by
        intro y hy
        obtain ⟨hyN, hyj, hvy⟩ := mem_filter.1 hy
        obtain ⟨hyP, hxy⟩ := mem_nbIn.1 hyN
        have hyc : y ∈ c := mem_filter.2 ⟨hyP, hyj⟩
        rcases (hG6cross i hi x y hxi hyP).1 hxy with h | h | h
        · by_cases hvyB : s(v, y) ∈ B
          · exact mem_union_left _ (mem_union_right _ (mem_nbIn.2 ⟨hyc, hvyB⟩))
          · refine mem_union_left _ (mem_union_left _ (mem_filter.2
              ⟨mem_nbIn.2 ⟨hyc, h⟩, fun hG1' => hvy ?_⟩))
            exact (hG6in i hi v y hvi hyP).2 ⟨(mem_sdiff.1 hG1').2,
              Or.inl ⟨(mem_sdiff.1 hG1').1, hvyB⟩⟩
        · exact mem_union_right _ (mem_union_left _ (mem_nbIn.2 ⟨hyc, h⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_nbIn.2 ⟨hyc, hB' h⟩))
      have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add ((card_union_le _ _)) (card_union_le _ _)))
      have hA1 : #((nbIn R x c).filter fun y => s(v, y) ∉ G1) + dg G1 v (nbIn R x c) =
          #(nbIn R x c) := by
        unfold dg BKLOT.nbIn
        rw [add_comm]
        exact card_filter_add_card_filter_not _
      have hfx := hf i hi x v hxi hvi j hjx hjv
      have hcardR : (#((nbIn G6 x (P i)).filter (fun y => part y = j ∧ s(v, y) ∉ G6)) : ℝ) ≤
          #((nbIn R x c).filter fun y => s(v, y) ∉ G1) + dg B v c + (dg G4 x c + dg B x c) := by
        unfold dg; exact_mod_cast hcard
      have hA1R : (#((nbIn R x c).filter fun y => s(v, y) ∉ G1) : ℝ) +
          dg G1 v (nbIn R x c) = #(nbIn R x c) := by exact_mod_cast hA1
      have h1 := hBdegR v c
      have h2 := hG4degR x c
      have h3 := hBdegR x c
      have hcc := hcard_hi i hi j
      have hρc : ρ / (8 * tR) * #c ≤ ρ * (u + 1) / (8 * tR) := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
        exact mul_le_mul_of_nonneg_left hcc hρ0.le
      have hc8 : ρ / (8 * (((s + 1 : ℕ) : ℝ) + 1)) * #c = ρ / (8 * tR) * #c := rfl
      linarith)
    hQ0
    (by
      intro i hi x hx
      obtain ⟨a, hai, hxa, hxi⟩ := hbefore i hi x hx
      have hc0 := oc_ne (part x) (show 0 < s + 1 by omega)
      have h1 := hc' i hi x hxi (oc (part x) 0) hc0
      have h2 := hdgcls i hi x hxi (oc (part x) 0)
      have h3 := hcard_lo i hi (oc (part x) 0)
      have h4 : ρ / 2 * (u - 1) ≤ (dg G6 x (cls part (P i) (oc (part x) 0)) : ℝ) := by
        have : ρ / 2 * (u - 1) ≤ ρ / 2 * #(cls part (P i) (oc (part x) 0)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have h5 : (dg R x (cls part (P i) (oc (part x) 0)) : ℝ) ≤
            dg G6 x (cls part (P i) (oc (part x) 0)) := by exact_mod_cast h2
        linarith
      have hsmR : (sm : ℝ) ≤ ρ * (u + 1) / (8 * tR) + 3 * γ₂ * nR := Nat.floor_le (by positivity)
      rw [Nat.add_sub_cancel]
      have hgoal : ((2 * s * (sm + Q + Q) : ℕ) : ℝ) ≤
          dg G6 x (cls part (P i) (oc (part x) 0)) := by
        push_cast
        have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
        have q1 : (s : ℝ) * (ρ * (u + 1) / (8 * tR)) ≤ ρ * (u + 1) / 8 := by
          have := mul_le_mul_of_nonneg_right hstR (by positivity : (0 : ℝ) ≤ ρ * (u + 1) / (8 * tR))
          have e : tR * (ρ * (u + 1) / (8 * tR)) = ρ * (u + 1) / 8 := by field_simp
          linarith
        have q2 : (s : ℝ) * (ρ * u / (32 * tR)) ≤ ρ * u / 32 := by
          have := mul_le_mul_of_nonneg_right hstR (by positivity : (0 : ℝ) ≤ ρ * u / (32 * tR))
          have e : tR * (ρ * u / (32 * tR)) = ρ * u / 32 := by field_simp
          linarith
        have q3 : (s : ℝ) * (3 * γ₂ * nR) ≤ ρ * u / 2 ^ 10 := by
          rw [show 3 * γ₂ * nR = 3 * (γ₂ * nR) by ring, hγ₂u]
          have h6 : (s : ℝ) * ρ ≤ 1 / 2 ^ 40 := by
            have : (s : ℝ) * ρ ≤ tR * ρ := mul_le_mul_of_nonneg_right hstR hρ0.le
            have : ε / 2 ^ 40 ≤ 1 / 2 ^ 40 := by
              rw [div_le_div_iff_of_pos_right (by norm_num)]; linarith
            linarith
          have e : (s : ℝ) * (3 * (ρ ^ 2 * u / 2 ^ 10)) = 3 * ((s : ℝ) * ρ) * (ρ * u) / 2 ^ 10 := by
            ring
          rw [e]
          have h7 : 3 * ((s : ℝ) * ρ) * (ρ * u) ≤ 3 * (1 / 2 ^ 40) * (ρ * u) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have : 0 ≤ ρ * u := by positivity
          rw [div_le_div_iff_of_pos_right (by norm_num)]
          nlinarith
        have hsm' : (s : ℝ) * sm ≤ s * (ρ * (u + 1) / (8 * tR) + 3 * γ₂ * nR) :=
          mul_le_mul_of_nonneg_left hsmR hs0
        have hQ' : (s : ℝ) * Q ≤ s * (ρ * u / (32 * tR)) := mul_le_mul_of_nonneg_left hQ_hi hs0
        have hρu1 : 0 ≤ ρ * u := by positivity
        nlinarith
      exact_mod_cast hgoal)
    (by
      intro i hi x hx x' hx' hxx'
      obtain ⟨a, hai, hxa, hxi⟩ := hbefore i hi x hx
      obtain ⟨a', hai', hxa', hxi'⟩ := hbefore i hi x' hx'
      have hsub : nbIn G6 x (P i) ∩ nbIn G6 x' (P i) ⊆ (nbIn R x (P i) ∩ nbIn R x' (P i)) ∪
          (nbIn G4 x (P i) ∪ nbIn B x (P i)) ∪ (nbIn G4 x' (P i) ∪ nbIn B x' (P i)) := by
        intro z hz
        obtain ⟨h1, h2⟩ := mem_inter.1 hz
        obtain ⟨hzP, he1⟩ := mem_nbIn.1 h1
        obtain ⟨-, he2⟩ := mem_nbIn.1 h2
        rcases (hG6cross i hi x z hxi hzP).1 he1 with r1 | r1 | r1
        · rcases (hG6cross i hi x' z hxi' hzP).1 he2 with r2 | r2 | r2
          · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨mem_nbIn.2 ⟨hzP, r1⟩,
              mem_nbIn.2 ⟨hzP, r2⟩⟩))
          · exact mem_union_right _ (mem_union_left _ (mem_nbIn.2 ⟨hzP, r2⟩))
          · exact mem_union_right _ (mem_union_right _ (mem_nbIn.2 ⟨hzP, hB' r2⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_nbIn.2 ⟨hzP, r1⟩)))
        · exact mem_union_left _ (mem_union_right _ (mem_union_right _
            (mem_nbIn.2 ⟨hzP, hB' r1⟩)))
      have hcd : codeg G6 x x' (P i) ≤ codeg R x x' (P i) + (dg G4 x (P i) + dg B x (P i)) +
          (dg G4 x' (P i) + dg B x' (P i)) := by
        unfold codeg dg
        refine (card_le_card hsub).trans ?_
        refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_union_le _ _) _)) (card_union_le _ _))
      have hcdR : (codeg R x x' (P i) : ℝ) ≤ tR * ((ρ ^ 2 + α) * (u + 1)) := by
        have h2 : (codeg R x x' (P i) : ℝ) ≤
            ∑ j : Fin (s + 1 + 1), (codeg R x x' (cls part (P i) j) : ℝ) := by
          exact_mod_cast codeg_P_le_sumK part R x x' (P i)
        have h3 : ∑ j : Fin (s + 1 + 1), (codeg R x x' (cls part (P i) j) : ℝ) ≤
            ∑ _j : Fin (s + 1 + 1), (ρ ^ 2 + α) * (u + 1) := sum_le_sum fun j _ =>
          hd i hi x x' hxx' j
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
        have e : ((s + 1 + 1 : ℕ) : ℝ) = tR := by rw [htR]; push_cast; ring
        rw [e] at h3
        linarith
      have hcdR' : (codeg G6 x x' (P i) : ℝ) ≤ 2 * tR * ρ ^ 2 * u := by
        have h1 : (codeg G6 x x' (P i) : ℝ) ≤ codeg R x x' (P i) +
            (dg G4 x (P i) + dg B x (P i)) + (dg G4 x' (P i) + dg B x' (P i)) := by
          exact_mod_cast hcd
        have := hG4degR x (P i); have := hBdegR x (P i)
        have := hG4degR x' (P i); have := hBdegR x' (P i)
        have hα2 : tR * (α * (u + 1)) ≤ tR * (ρ ^ 2 * (u + 1) / 2 ^ 10) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have := mul_le_mul_of_nonneg_right hαρ (by linarith : (0 : ℝ) ≤ u + 1)
          linarith
        have hρ2 : 0 ≤ ρ ^ 2 := by positivity
        have hu1 : tR * (ρ ^ 2 * (u + 1)) ≤ tR * (ρ ^ 2 * u * (1 + 1 / 2 ^ 12)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          have : u + 1 ≤ u * (1 + 1 / 2 ^ 12) := by nlinarith
          have := mul_le_mul_of_nonneg_left this hρ2
          linarith
        have h3 : ρ ^ 2 * u ≤ tR * (ρ ^ 2 * u) := le_mul_of_one_le_left (by positivity)
          (by linarith)
        nlinarith
      rw [Nat.add_sub_cancel]
      have hP2 : (2 : ℝ) ^ (s + 1 + 6) = 2 ^ s * 2 ^ 7 := by rw [← pow_add]
      have hkey : (codeg G6 x x' (P i) : ℝ) ≤ 2 ^ 7 * tR ^ 2 * ρ * Q := by
        have h1 : tR ^ 2 * ρ * (ρ * u / (64 * tR)) ≤ tR ^ 2 * ρ * Q :=
          mul_le_mul_of_nonneg_left hQ_lo' (by positivity)
        have e : tR ^ 2 * ρ * (ρ * u / (64 * tR)) = tR * ρ ^ 2 * u / 64 := by field_simp
        nlinarith
      have h2 : (2 : ℝ) ^ s * (codeg G6 x x' (P i) : ℝ) ≤ 2 ^ s * (2 ^ 7 * tR ^ 2 * ρ * Q) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
      calc (2 : ℝ) ^ s * (1 / (Q : ℝ)) * (codeg G6 x x' (P i) : ℝ) =
            2 ^ s * (codeg G6 x x' (P i) : ℝ) / Q := by ring
        _ ≤ qq := by
          rw [div_le_iff₀ hQpos, hqq, hP2]
          nlinarith)
    (by
      intro i hi
      refine pot_lt_of_exp (D := (s + 1 + 1) * n) (T := Db) (by positivity) (fun x hx => ?_)
        (fun y hy => hback i hi y hy) ?_
      · rw [← hcardV]; exact card_le_univ _
      · have ha1 : (#(before P i) : ℝ) ≤ tR * nR := by
          have : #(before P i) ≤ (s + 1 + 1) * n := hcardV ▸ card_le_univ _
          have e : (((s + 1 + 1) * n : ℕ) : ℝ) = tR * nR := by rw [htR, hnR]; push_cast; ring
          rw [← e]; exact_mod_cast this
        have hb1 : (((s + 1 + 1) * n : ℕ) : ℝ) ≤ tR * nR := by
          rw [htR, hnR]; push_cast; ring_nf; exact le_refl _
        refine hpotE n hnP _ _ qq Db Q (Nat.cast_nonneg _) ha1 (Nat.cast_nonneg _) hb1
          (by positivity) (le_refl _) hDbR ?_
        have : ρ * nR / (64 * tR * kR) = ρ * u / (32 * tR) / 2 := by rw [hu]; field_simp; ring
        rw [← htR, ← hkR, this]
        linarith)
  -- Step 6: the decomposition
  obtain ⟨hHsub, hHdec⟩ := assemble111K hRX hG0 hBR hBE hBG0 hB' hG4G3 hcov' hdisjP hF1 hF2 hM
    hF3
  refine ⟨_, hHsub, hHdec, fun v => ?_⟩
  have hMv : edeg ((range k).biUnion M) v ≤ edeg (M (ip v)) v := by
    unfold edeg
    refine card_le_card fun e he => ?_
    obtain ⟨he1, hve⟩ := mem_filter.1 he
    obtain ⟨i, hi, hei⟩ := mem_biUnion.1 he1
    have hi := mem_range.1 hi
    have := hipu v i hi ((hM i hi).2 e hei v hve)
    subst this
    exact mem_filter.2 ⟨hei, hve⟩
  have hMd : (edeg (M (ip v)) v : ℝ) ≤ tR ^ 2 * Db := by
    have h1 := edeg_le_sum_dg part (M (ip v)) v
    have h2 : ∀ j : Fin (s + 1 + 1), dg (M (ip v)) v (cls part univ j) ≤ s * Db := by
      intro j
      have := hMdeg (ip v) (hip v) v (cls part univ j)
      rw [Nat.add_sub_cancel] at this
      exact this.trans (Nat.mul_le_mul_left _ (hback (ip v) (hip v) v (hvp v)))
    have h3 : edeg (M (ip v)) v ≤ (s + 1 + 1) * (s * Db) := by
      refine h1.trans ?_
      calc ∑ j : Fin (s + 1 + 1), dg (M (ip v)) v (cls part univ j) ≤
            ∑ _j : Fin (s + 1 + 1), s * Db := sum_le_sum fun j _ => h2 j
        _ = (s + 1 + 1) * (s * Db) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h4 : (edeg (M (ip v)) v : ℝ) ≤ ((s + 1 + 1 : ℕ) : ℝ) * (s * Db) := by exact_mod_cast h3
    have e : ((s + 1 + 1 : ℕ) : ℝ) = tR := by rw [htR]; push_cast; ring
    rw [e] at h4
    have h5 : tR * ((s : ℝ) * Db) ≤ tR * (tR * Db) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstR (Nat.cast_nonneg _))
        (by linarith)
    nlinarith
  have hH1 : edeg ((B \ B') \ crossK P k E) v ≤ edeg B v :=
    edeg_mono (sdiff_subset.trans sdiff_subset) v
  have hU := edeg_union_le ((B \ B') \ crossK P k E) ((range k).biUnion M) v
  have hBv := hBdeg v
  have h1 : (edeg ((B \ B') \ crossK P k E ∪ (range k).biUnion M) v : ℝ) ≤
      edeg B v + edeg (M (ip v)) v := by exact_mod_cast (by omega)
  have h2 : γ₂ * nR ≤ ρ * nR := by linarith
  have h3 : tR ^ 2 * (Db : ℝ) ≤ tR ^ 2 * (2 * tR * ρ * nR) :=
    mul_le_mul_of_nonneg_left hDbR (by positivity)
  have h4 : ρ * nR ≤ tR ^ 3 * (ρ * nR) := by
    have : (1 : ℝ) ≤ tR ^ 3 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_left (by positivity) this
  nlinarith

end BKLOTGen
