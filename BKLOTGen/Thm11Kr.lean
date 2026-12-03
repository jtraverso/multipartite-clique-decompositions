/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Lemma112Kr
public import BKLOTGen.FinalAbsKr

/-!
# Theorem 1.1 and Corollary 1.6 of BKLOT for `K_r` (under `1 - 1/(16 r) ≤ δ`)

For `r = t + 1 ≥ 3` and `1 - 1/(16 r) ≤ δ`: for every `ε > 0` there is `η > 0` such that, if
`δ̂^η_{K_r} ≤ δ` (`ApproxThresholdLE r η δ`), every large `K_r`-divisible `r`-partite graph with
parts of size `n` and minimum partite degree at least `(δ + ε) n` has a `K_r`-decomposition
(`theorem11Kr`). Consequently, if `ApproxThresholdLE r η δ` holds for every `η > 0`, the conclusion
of Corollary 1.6 holds with threshold `δ` (`cor16_of_approxKr`).

The proof follows §11 as in the `r = 3` entry: a partition sequence with reserves (Corollary 7.5
for `r` classes), absorbers for every balanced edge set inside the parts of the last level (Lemma
6.6 for `K_r`), the iteration of Lemma 11.1 for `K_r` along the partition sequence (Lemma 11.2),
and absorption of what is left. The hypothesis `1 - 1/(16 r) ≤ δ` replaces the multipartite
Hajnal–Szemerédi theorem (perfect `K_{r-1}`-matchings come from iterated Hall).
-/

@[expose] public section

open Finset

namespace BKLOTGen

open BKLOT (dg nbIn codeg edeg crossE crossK insideE graphOf graphOf_adj edgeFinset_graphOf
  dg_sdiff_add dg_edgeFinset natCast_div_ge dg_le_card)
open Vortex (cls cls_subset part_of_mem_cls)

namespace Vortex

variable {W : Type} [Fintype W] [DecidableEq W] {nc : ℕ} {part : W → Fin nc}
  {G : SimpleGraph W} [DecidableRel G.Adj] {n k ℓ : ℕ} {α ε ρ γ : ℝ} {Pt : ℕ → ℕ → Finset W}
  {R : ℕ → Finset (Sym2 W)}

/-- The non-neighbours of `x` in a class, in the graph of crossing edges of level `1` minus
`R₁`. -/
theorem Cor75Hyp.nonnbr_cross
    (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε) (ρ := ρ) (γ := γ) Pt R)
    (hnc : 0 < nc) (h0 : Pt 0 0 = univ) (hℓ : 1 ≤ ℓ) (x : W) (i : Fin nc) (hi : i ≠ part x) :
    (#(univ.filter fun w => part w = i ∧
        ¬ (graphOf (crossE Pt k 1 G.edgeFinset \ R 1)).Adj x w) : ℝ) ≤
      (n - #((cls part univ i).filter (G.Adj x))) + (n / k + 2) + (ρ + α) * n := by
  classical
  have hk0 := h.k_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hcov1 : ∀ v, ∃ r < k, v ∈ Pt 1 r := fun v => by
    obtain ⟨r, hr, hv⟩ := (h.hlev 1 hℓ).2 v
    exact ⟨r, by simpa using hr, hv⟩
  have hdisj1 : ∀ r < k, ∀ r' < k, r ≠ r' → Disjoint (Pt 1 r) (Pt 1 r') :=
    fun r hr r' hr' hrr => (h.hlev 1 hℓ).1 r (by simpa using hr) r' (by simpa using hr') hrr
  obtain ⟨tx, htx, hxt⟩ := hcov1 x
  have hsub : (univ.filter fun w => part w = i ∧
      ¬ (graphOf (crossE Pt k 1 G.edgeFinset \ R 1)).Adj x w) ⊆
      ((cls part univ i).filter fun w => ¬ G.Adj x w) ∪ cls part (Pt 1 tx) i ∪
        nbIn (R 1) x (cls part univ i) := by
    intro w hw
    obtain ⟨hwi, hna⟩ := mem_filter.1 hw |>.2
    have hwc : w ∈ cls part univ i := mem_filter.2 ⟨mem_univ _, hwi⟩
    by_cases hG : G.Adj x w
    · by_cases hR : s(x, w) ∈ R 1
      · exact mem_union_right _ (BKLOT.mem_nbIn.2 ⟨hwc, hR⟩)
      · have hxw : x ≠ w := fun h' => hi (by rw [← hwi, h'])
        by_cases hX : s(x, w) ∈ crossE Pt k 1 G.edgeFinset
        · exact absurd (graphOf_adj.2 ⟨mem_sdiff.2 ⟨hX, hR⟩, hxw⟩) hna
        · have hGe : s(x, w) ∈ G.edgeFinset := by
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hG
          have : ∃ t < k ^ 1, ∀ v ∈ s(x, w), v ∈ Pt 1 t := by
            by_contra hcon
            push Not at hcon
            exact hX (mem_filter.2 ⟨hGe, fun t ht hall => by
              obtain ⟨v, hv, hvn⟩ := hcon t ht
              exact hvn (hall v hv)⟩)
          obtain ⟨t, ht, hall⟩ := this
          have := h.part_unique hℓ ht (by simpa using htx) (hall x (Sym2.mem_mk_left _ _)) hxt
          subst this
          exact mem_union_left _ (mem_union_right _ (mem_filter.2
            ⟨hall w (Sym2.mem_mk_right _ _), hwi⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hwc, hG⟩))
  have h1 := card_le_card hsub
  have h2 := card_union_le (((cls part univ i).filter fun w => ¬ G.Adj x w) ∪
    cls part (Pt 1 tx) i) (nbIn (R 1) x (cls part univ i))
  have h3 := card_union_le ((cls part univ i).filter fun w => ¬ G.Adj x w) (cls part (Pt 1 tx) i)
  have h4 : #((cls part univ i).filter fun w => ¬ G.Adj x w) +
      #((cls part univ i).filter (G.Adj x)) = n := by
    rw [add_comm, card_filter_add_card_filter_not, h.hn i]
  have h5 : (#(cls part (Pt 1 tx) i) : ℝ) ≤ n / k + 2 := by
    obtain ⟨N, hN, -⟩ := h.hsize 1 hℓ tx (by simpa using htx)
    have := (h.size_bounds hnc h0 1 hℓ tx (by simpa using htx) N hN).2
    rw [hN i]
    simpa using this
  have h6 : (dg (R 1) x (cls part univ i) : ℝ) ≤ (ρ + α) * n := by
    rw [dg_cls_univ_sumK part hcov1 hdisj1]
    push_cast
    have hx0 : x ∈ Pt 0 0 := by rw [h0]; exact mem_univ _
    have hb : ∀ r ∈ range k, (dg (R 1) x (cls part (Pt 1 r) i) : ℝ) ≤
        (ρ + α) * #(cls part (Pt 1 r) i) := by
      intro r hr
      have := cor75_i h (q := 0) (by omega) (i := 0) (by simp) hx0 (mem_range.1 hr) i
      simp only [mul_zero, zero_add] at this
      have h7 : (dg (crossE Pt k 1 G.edgeFinset) x (cls part (Pt 1 r) i) : ℝ) ≤
          #(cls part (Pt 1 r) i) := by exact_mod_cast dg_le_card _ _ _
      have := h.hρ0
      nlinarith
    have hsum : ∑ r ∈ range k, (#(cls part (Pt 1 r) i) : ℝ) = n := by
      have := card_cls_univ_sumK part hcov1 hdisj1 i
      rw [h.hn i] at this
      exact_mod_cast this.symm
    calc ∑ r ∈ range k, (dg (R 1) x (cls part (Pt 1 r) i) : ℝ)
        ≤ ∑ r ∈ range k, (ρ + α) * (#(cls part (Pt 1 r) i) : ℝ) := sum_le_sum hb
      _ = (ρ + α) * n := by rw [← mul_sum, hsum]
  have h8 : (#(univ.filter fun w => part w = i ∧
      ¬ (graphOf (crossE Pt k 1 G.edgeFinset \ R 1)).Adj x w) : ℝ) ≤
      #((cls part univ i).filter fun w => ¬ G.Adj x w) + #(cls part (Pt 1 tx) i) +
        dg (R 1) x (cls part univ i) := by
    unfold dg; exact_mod_cast (by omega)
  have h9 : (#((cls part univ i).filter fun w => ¬ G.Adj x w) : ℝ) =
      n - #((cls part univ i).filter (G.Adj x)) := by
    have : ((#((cls part univ i).filter fun w => ¬ G.Adj x w) +
      #((cls part univ i).filter (G.Adj x)) : ℕ) : ℝ) = n := by exact_mod_cast h4
    push_cast at this; linarith
  linarith

end Vortex

-- the choice of the constants is a long elaboration
set_option maxHeartbeats 8000000 in
/-- **Theorem 1.1 for `K_r`** (Barber–Kühn–Lo–Osthus–Taylor), under `1 - 1/(16 r) ≤ δ`. -/
theorem theorem11Kr {t : ℕ} (ht : 2 ≤ t) {δ : ℝ} (hδ : 1 - 1 / (16 * ((t : ℝ) + 1)) ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ (ApproxThresholdLE (t + 1) η δ →
      ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
        [DecidableRel G.Adj] (part : W → Fin (t + 1)) (n : ℕ), n₀ ≤ n →
        IsDenseDivisible G part n (δ + ε) → ∃ D, IsCliqueDecomp (t + 1) G D) := by
  have hT3 : (3 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (2 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  by_cases hδε1 : 1 < δ + ε
  · -- the degree condition cannot hold
    refine ⟨1, one_pos, fun _ => ⟨1, fun W _ _ G _ part n hn hDD => ?_⟩⟩
    exfalso
    obtain ⟨-, -, hcls, hmin⟩ := hDD
    have hne : (univ.filter fun v => part v = 0).Nonempty := by
      rw [← card_pos, hcls 0]; omega
    obtain ⟨v, hv⟩ := hne
    have hpv : part v = 0 := (mem_filter.1 hv).2
    have h01 : (1 : Fin (t + 1)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    have h1 := hmin v 1 (by rw [hpv]; exact h01)
    have h2 : #(univ.filter fun u => part u = 1 ∧ G.Adj v u) ≤ n := by
      rw [← hcls 1]
      exact card_le_card fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.1⟩
    have h3 : (δ + ε) * n ≤ n := h1.trans (by exact_mod_cast h2)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  push Not at hδε1
  -- the constants
  obtain ⟨ε₁, hε₁⟩ : ∃ x : ℝ, x = min ε (1 / 4) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; exact lt_min hε (by norm_num)
  have hε₁ε : ε₁ ≤ ε := by rw [hε₁]; exact min_le_left _ _
  have hε₁4 : ε₁ ≤ 1 / 4 := by rw [hε₁]; exact min_le_right _ _
  have hδε₁ : δ + ε₁ ≤ 1 := by linarith
  obtain ⟨k, hkdef⟩ : ∃ x : ℕ, x = ⌈256 * ((t : ℝ) + 1) / ε₁⌉₊ + 16 := ⟨_, rfl⟩
  have hkT : 256 * ((t : ℝ) + 1) / ε₁ ≤ (k : ℝ) := by
    rw [hkdef]; push_cast; linarith [Nat.le_ceil (256 * ((t : ℝ) + 1) / ε₁)]
  have hk : 256 / ε₁ ≤ (k : ℝ) := by
    refine le_trans ?_ hkT
    rw [div_le_div_iff_of_pos_right hε₁0]; linarith
  have hk16 : 16 ≤ k := by rw [hkdef]; omega
  have hk0 : 0 < k := by omega
  have hkR : (16 : ℝ) ≤ k := by exact_mod_cast hk16
  obtain ⟨ρ, hρdef⟩ : ∃ x : ℝ,
      x = ε₁ / (2 ^ (t + 40) * ((t : ℝ) + 1) ^ 4 * (k : ℝ) ^ 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; positivity
  have hden : (2 : ℝ) ^ 40 ≤ 2 ^ (t + 40) * ((t : ℝ) + 1) ^ 4 * (k : ℝ) ^ 2 := by
    have h1 : (2 : ℝ) ^ 40 ≤ 2 ^ (t + 40) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    have h4 : (0 : ℝ) ≤ 2 ^ (t + 40) := by positivity
    have h5 : (2 : ℝ) ^ (t + 40) ≤ 2 ^ (t + 40) * ((t : ℝ) + 1) ^ 4 := le_mul_of_one_le_right h4 h2
    have h6 : (2 : ℝ) ^ (t + 40) * ((t : ℝ) + 1) ^ 4 ≤
        2 ^ (t + 40) * ((t : ℝ) + 1) ^ 4 * (k : ℝ) ^ 2 :=
      le_mul_of_one_le_right (by positivity) h3
    linarith
  have hρ40 : ρ ≤ ε₁ / 2 ^ 40 := by
    rw [hρdef]; exact div_le_div_of_nonneg_left hε₁0.le (by positivity) hden
  have hρ32 : ρ ≤ 1 / 32 := hρ40.trans (by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith)
  obtain ⟨η, hη, h112'⟩ := lemma112Kr ht hδ hε₁0 hε₁4 hδε₁ hkT hρ0 (le_of_eq hρdef)
  refine ⟨η, hη, fun happ => ?_⟩
  obtain ⟨α₀, hα₀, M₀, h112⟩ := h112' happ
  obtain ⟨α, hαdef⟩ : ∃ x : ℝ, x = min α₀ (ρ / 128) / 2 := ⟨_, rfl⟩
  have hα0 : 0 < α := by
    rw [hαdef]; have := lt_min hα₀ (by positivity : 0 < ρ / 128); positivity
  have hαα₀ : α ≤ α₀ := by
    have := min_le_left α₀ (ρ / 128); rw [hαdef]; linarith
  have hαρ : α ≤ ρ / 128 := by
    have := min_le_right α₀ (ρ / 128); rw [hαdef]; linarith
  have hαε : α ≤ ε₁ := by
    have : ρ / 128 ≤ ε₁ := by
      have : ε₁ / 2 ^ 40 ≤ ε₁ := div_le_self hε₁0.le (by norm_num)
      linarith
    linarith
  -- the size of the parts of the last level
  set nc : ℝ := ((t + 1 : ℕ) : ℝ) with hnc
  have hnc1 : (1 : ℝ) ≤ nc := by rw [hnc]; push_cast; linarith
  obtain ⟨Mbig, hMbig⟩ : ∃ x : ℕ, x = ⌈2 ^ 25 * (nc * (k : ℝ) ^ 6) / α ^ 4 +
    (600 * 16 ^ 5 * ((k : ℝ) + 1) / (α / (4 * nc * k)) ^ 10 + 3) + (2 * (k : ℝ) + 128 / α + 2) +
      M₀ + 4⌉₊ := ⟨_, rfl⟩
  have hMbigR : 2 ^ 25 * (nc * (k : ℝ) ^ 6) / α ^ 4 + (600 * 16 ^ 5 * ((k : ℝ) + 1) /
      (α / (4 * nc * k)) ^ 10 + 3) + (2 * (k : ℝ) + 128 / α + 2) + M₀ + 4 ≤ Mbig := by
    rw [hMbig]; exact Nat.le_ceil _
  have ht1 : 0 ≤ 2 ^ 25 * (nc * (k : ℝ) ^ 6) / α ^ 4 := by positivity
  have ht2 : 0 ≤ 600 * 16 ^ 5 * ((k : ℝ) + 1) / (α / (4 * nc * k)) ^ 10 := by positivity
  have ht3 : 0 ≤ 128 / α := by positivity
  have hM0 : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg _
  have hMpos : 0 < Mbig := by
    have : (0 : ℝ) < Mbig := by linarith
    exact_mod_cast this
  obtain ⟨B₀, hB₀⟩ : ∃ x : ℕ, x = (t + 1) * (k * Mbig + k + 2) := ⟨_, rfl⟩
  obtain ⟨aB, haB⟩ : ∃ x : ℕ, x = absBoundK t B₀ (B₀ ^ 2) (B₀ ^ 2) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ x : ℕ, x = 2 ^ (B₀ ^ 2) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ x : ℕ, x = ⌈16 * (P2 : ℝ) * aB ^ 2 / (ε₁ * Mbig)⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Cabs, hCabs⟩ : ∃ x : ℕ, x = θ + aB + P2 * aB := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀⟩ : ∃ x : ℕ, x = ⌈(k : ℝ) * Mbig + 64 * k * Cabs / ε₁ +
    (2 * t * Cabs + aB + B₀ + 2 * t + 8) / ε₁ + 2 ^ 12 / ε₁⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨N₀, fun W _ _ G _ part n hn hDD => ?_⟩
  classical
  obtain ⟨hG3, hdivK, hcls, hmin⟩ := hDD
  have hnR : (k : ℝ) * Mbig + 64 * k * Cabs / ε₁ + (2 * t * Cabs + aB + B₀ + 2 * t + 8) / ε₁ +
      2 ^ 12 / ε₁ < n := by
    have h1 := Nat.le_ceil ((k : ℝ) * Mbig + 64 * k * Cabs / ε₁ +
      (2 * t * Cabs + aB + B₀ + 2 * t + 8) / ε₁ + 2 ^ 12 / ε₁)
    have h2 : ((N₀ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    rw [hN₀] at h2; push_cast at h2
    linarith
  have hq1 : 0 ≤ 64 * (k : ℝ) * Cabs / ε₁ := by positivity
  have hq2 : 0 ≤ (2 * (t : ℝ) * Cabs + aB + B₀ + 2 * t + 8) / ε₁ := by positivity
  have hq3 : 0 ≤ (2 : ℝ) ^ 12 / ε₁ := by positivity
  have hn0R : (0 : ℝ) < n := by
    have : (0 : ℝ) < (k : ℝ) * Mbig := by
      have : (0 : ℝ) < Mbig := by exact_mod_cast hMpos
      positivity
    linarith
  have hn0 : 0 < n := by exact_mod_cast hn0R
  -- the hypotheses in the form of Corollary 7.5
  have hclsU : ∀ j, #(cls part univ j) = n := hcls
  have hdegG : ∀ v (j : Fin (t + 1)), j ≠ part v →
      (δ + ε) * n ≤ #((cls part univ j).filter (G.Adj v)) := by
    intro v j hj
    have := hmin v j hj
    have e : (univ.filter fun u => part u = j ∧ G.Adj v u) =
        (cls part univ j).filter (G.Adj v) := by
      ext u; simp [cls]
    rw [← e]; exact this
  have hdivG : ∀ v (j j' : Fin (t + 1)), j ≠ part v → j' ≠ part v →
      #((cls part univ j).filter (G.Adj v)) = #((cls part univ j').filter (G.Adj v)) := by
    intro v j j' hj hj'
    have e : ∀ c : Fin (t + 1), #((cls part univ c).filter (G.Adj v)) = degTo G part v c := by
      intro c
      unfold degTo
      congr 1
      ext u; simp [cls, and_comm]
    rw [e, e]
    exact hdivK v j j' hj hj'
  have hδ34 : (3 / 4 : ℝ) ≤ δ := by
    have : 1 / (16 * ((t : ℝ) + 1)) ≤ 1 / 48 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hdeg34 : ∀ v (j : Fin (t + 1)), j ≠ part v →
      (3 / 4 + ε₁) * n ≤ #((cls part univ j).filter (G.Adj v)) := by
    intro v j hj
    have := hdegG v j hj
    have p : (3 / 4 + ε₁) * (n : ℝ) ≤ (δ + ε) * n :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  -- the number of levels
  set ℓ : ℕ := Nat.log k (n / Mbig) with hℓdef
  have hk1 : 1 < k := by omega
  have hnM : 1 ≤ n / Mbig := by
    rw [Nat.le_div_iff_mul_le hMpos, one_mul]
    have : (Mbig : ℝ) ≤ n := by
      have : (Mbig : ℝ) ≤ k * Mbig := le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
      linarith
    exact_mod_cast this
  have hpowle : k ^ ℓ ≤ n / Mbig := Nat.pow_log_le_self k (by omega)
  have hpowlt : n / Mbig < k ^ (ℓ + 1) := Nat.lt_pow_succ_log_self hk1 _
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef]
    refine Nat.le_log_of_pow_le hk1 ?_
    rw [pow_one, Nat.le_div_iff_mul_le hMpos]
    have : (k : ℝ) * Mbig ≤ n := by linarith
    exact_mod_cast this
  have hkℓ0 : (0 : ℝ) < (k : ℝ) ^ ℓ := by positivity
  have hlow : (Mbig : ℝ) ≤ (n : ℝ) / k ^ ℓ := by
    rw [le_div_iff₀ hkℓ0]
    have : k ^ ℓ * Mbig ≤ n := by
      have := Nat.mul_le_mul_right Mbig hpowle
      exact this.trans (Nat.div_mul_le_self n Mbig)
    have : ((k ^ ℓ * Mbig : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at this; linarith
  have hhigh : (n : ℝ) / k ^ ℓ ≤ k * Mbig + k := by
    rw [div_le_iff₀ hkℓ0]
    have h1 : n < (n / Mbig + 1) * Mbig := by
      have := Nat.lt_div_mul_add (a := n) hMpos
      rw [add_mul, one_mul]; exact this
    have h2 : n / Mbig + 1 ≤ k ^ (ℓ + 1) := hpowlt
    have h3 : (n : ℝ) < ((n / Mbig + 1 : ℕ) : ℝ) * Mbig := by exact_mod_cast h1
    have h4 : ((n / Mbig + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ (ℓ + 1) := by exact_mod_cast h2
    have h5 : ((n / Mbig + 1 : ℕ) : ℝ) * Mbig ≤ (k : ℝ) ^ (ℓ + 1) * Mbig :=
      mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
    rw [pow_succ] at h5
    have hkk : (0 : ℝ) ≤ (k : ℝ) ^ ℓ * k := by positivity
    have hMb : (0 : ℝ) ≤ Mbig := Nat.cast_nonneg _
    nlinarith only [h3, h5, hkk, hMb]
  -- Corollary 7.5
  obtain ⟨Pt, R, h0, h⟩ := Vortex.exists_cor75 part G (n := n) (k := k) (ℓ := ℓ) (α := α)
    (ε := ε₁) (ρ := ρ) hk16 hα0 hαε hαρ hρ0 hρ32 hclsU hn0 (by omega) hdivG hdeg34
    (by linarith) (by linarith) (by linarith)
  have hG3' : ∀ x y, G.Adj x y → part x ≠ part y := hG3
  have hGloop : ∀ e ∈ crossE Pt k 1 G.edgeFinset \ R 1, ¬ e.IsDiag := by
    intro e he hd
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hd
      subst hd
      have := (mem_filter.1 (mem_sdiff.1 he).1).1
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
      exact this.ne rfl
  set G' := graphOf (crossE Pt k 1 G.edgeFinset \ R 1) with hG'
  have hG'E : G'.edgeFinset = crossE Pt k 1 G.edgeFinset \ R 1 := edgeFinset_graphOf hGloop
  -- the class sizes of the parts
  have hsizes : ∀ q < ℓ, ∀ i < k ^ q, ∀ j, M₀ ≤ #(cls part (Pt q i) j) := by
    intro q hq i hi j
    obtain ⟨N, hN, -⟩ := h.hsize q hq.le i hi
    have hb := (h.size_bounds (by omega) h0 q hq.le i hi N hN).1
    have hkq : (n : ℝ) / k ^ ℓ ≤ n / k ^ q :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (pow_le_pow_right₀ (by linarith) hq.le)
    rw [hN j]
    have : (M₀ : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hfinal : ∀ p < k ^ ℓ, #(Pt ℓ p) ≤ B₀ := by
    intro p hp
    obtain ⟨N, hN, -⟩ := h.hsize ℓ le_rfl p hp
    have hb := (h.size_bounds (by omega) h0 ℓ le_rfl p hp N hN).2
    rw [Vortex.card_eq_mul_cls hN, hB₀]
    have : (N : ℝ) ≤ k * Mbig + k + 2 := by linarith
    have : N ≤ k * Mbig + k + 2 := by exact_mod_cast this
    exact Nat.mul_le_mul_left _ this
  -- the absorbers
  have hne : (univ.filter fun v => part v = 0).Nonempty := by
    rw [← card_pos, hcls 0]; exact hn0
  obtain ⟨w₀, -⟩ := hne
  set s : ℕ := ⌊(1 / (16 * ((t : ℝ) + 1)) - ε₁ / 2) * (n : ℝ)⌋₊ with hs
  have hnk : (n : ℝ) / k ≤ ε₁ * n / 256 := by
    rw [div_le_iff₀ (by linarith)]
    have := (div_le_iff₀ hε₁0).1 hk
    have := mul_le_mul_of_nonneg_right this hn0R.le
    linarith
  have hρα : (ρ + α) * n ≤ ε₁ * n / 64 := by
    have h2 : ρ + α ≤ ε₁ / 64 := by
      have : ε₁ / 2 ^ 40 ≤ ε₁ / 128 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
      linarith
    have := mul_le_mul_of_nonneg_right h2 hn0R.le
    linarith
  have h2n : (2 : ℝ) ≤ ε₁ * n / 64 := by
    have h1 : 2 ^ 12 / ε₁ ≤ (n : ℝ) := by linarith
    have := (div_le_iff₀ hε₁0).1 h1
    linarith
  have hnon : ∀ x (i : Fin (t + 1)), i ≠ part x →
      #(univ.filter fun w => part w = i ∧ ¬ G'.Adj x w) ≤ s := by
    intro x i hi
    refine Nat.le_floor ?_
    have h1 := h.nonnbr_cross (by omega) h0 hℓ1 x i hi
    have h2 := hdegG x i hi
    have p : (1 - 1 / (16 * ((t : ℝ) + 1)) + ε₁) * (n : ℝ) ≤ (δ + ε) * n :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have e : (1 / (16 * ((t : ℝ) + 1)) - ε₁ / 2) * (n : ℝ) =
        n - (1 - 1 / (16 * ((t : ℝ) + 1)) + ε₁) * n + ε₁ * n / 2 := by ring
    rw [e]
    linarith
  have hsR : (s : ℝ) ≤ (n : ℝ) / (16 * ((t : ℝ) + 1)) := by
    have h1 : s ≤ ⌊(n : ℝ) / (16 * ((t : ℝ) + 1))⌋₊ := Nat.floor_le_floor (by
      have : (1 / (16 * ((t : ℝ) + 1)) - ε₁ / 2) * (n : ℝ) ≤ 1 / (16 * ((t : ℝ) + 1)) * n := by
        have : 0 ≤ ε₁ / 2 * (n : ℝ) := by positivity
        nlinarith
      calc (1 / (16 * ((t : ℝ) + 1)) - ε₁ / 2) * (n : ℝ) ≤ 1 / (16 * ((t : ℝ) + 1)) * n := this
        _ = (n : ℝ) / (16 * ((t : ℝ) + 1)) := by ring)
    have h2 := Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) / (16 * ((t : ℝ) + 1)))
    have h3 : (s : ℝ) ≤ (⌊(n : ℝ) / (16 * ((t : ℝ) + 1))⌋₊ : ℝ) := by exact_mod_cast h1
    linarith
  have hts : 2 * (t : ℝ) * s ≤ n / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hsR (by positivity : (0 : ℝ) ≤ 2 * t)
    have h2 : 2 * (t : ℝ) * ((n : ℝ) / (16 * ((t : ℝ) + 1))) ≤ n / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hTle : k ^ ℓ ≤ n / Mbig := hpowle
  have hθR : 16 * (P2 : ℝ) * aB ^ 2 / (ε₁ * Mbig) ≤ θ := by
    rw [hθ]; push_cast; linarith [Nat.le_ceil (16 * (P2 : ℝ) * aB ^ 2 / (ε₁ * Mbig))]
  have hθ0 : 0 < θ := by rw [hθ]; omega
  have hroom : 2 * t * (θ + aB + P2 * aB) + 2 * (k ^ ℓ * P2) * aB ^ 2 / θ + aB <
      n - 2 * t * s - 2 * t - B₀ := by
    have hdiv : ((2 * (k ^ ℓ * P2) * aB ^ 2 / θ : ℕ) : ℝ) ≤ ε₁ * n / 8 := by
      refine le_trans Nat.cast_div_le ?_
      have hθpos : (0 : ℝ) < θ := by exact_mod_cast hθ0
      rw [div_le_iff₀ hθpos]
      have hT : ((k ^ ℓ : ℕ) : ℝ) * Mbig ≤ n := by
        have : k ^ ℓ * Mbig ≤ n :=
          (Nat.mul_le_mul_right Mbig hTle).trans (Nat.div_mul_le_self n Mbig)
        exact_mod_cast this
      have hMR : (0 : ℝ) < Mbig := by exact_mod_cast hMpos
      have hθ' : 16 * (P2 : ℝ) * aB ^ 2 ≤ θ * (ε₁ * Mbig) := by
        rwa [div_le_iff₀ (by positivity)] at hθR
      push_cast
      have hk' : (0 : ℝ) ≤ ((k : ℝ) ^ ℓ) := by positivity
      push_cast at hT
      have q1 : 2 * ((k : ℝ) ^ ℓ * P2) * aB ^ 2 ≤ (k : ℝ) ^ ℓ * (θ * (ε₁ * Mbig)) / 8 := by
        have := mul_le_mul_of_nonneg_left hθ' hk'
        nlinarith only [this]
      have q2 : (k : ℝ) ^ ℓ * (θ * (ε₁ * Mbig)) ≤ θ * ε₁ * n := by
        have hθε : (0 : ℝ) ≤ θ * ε₁ := by positivity
        have := mul_le_mul_of_nonneg_left hT hθε
        nlinarith only [this]
      linarith
    have hreal : ((2 * t * (θ + aB + P2 * aB) + 2 * (k ^ ℓ * P2) * aB ^ 2 / θ + aB +
        2 * t * s + 2 * t + B₀ : ℕ) : ℝ) < n := by
      push_cast
      have hC : 2 * (t : ℝ) * ((θ : ℝ) + aB + P2 * aB) + aB + B₀ + 2 * t + 8 < ε₁ * n := by
        have h1 : (2 * (t : ℝ) * Cabs + aB + B₀ + 2 * t + 8) / ε₁ < n := by linarith
        rw [div_lt_iff₀ hε₁0] at h1
        rw [hCabs] at h1; push_cast at h1
        linarith
      push_cast at hdiv
      have : ε₁ * (n : ℝ) ≤ n / 4 := by nlinarith
      linarith
    have := Nat.cast_lt.1 hreal
    omega
  rw [hP2] at hroom
  rw [haB] at hroom
  obtain ⟨A, hAG', hAdec, hAdeg, hAbs⟩ := exists_final_absorbersK ht G' part w₀ hcls hnon (Pt ℓ)
    (fun p hp p' hp' hpp => (h.hlev ℓ le_rfl).1 p hp p' hp' hpp) hfinal G.edgeFinset
    (fun x y hxy => hG3' x y (by rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hxy))
    hθ0 hroom
  rw [hG'E] at hAG'
  have hAX : ∀ e ∈ A, e ∈ crossE Pt k 1 G.edgeFinset ∧ e ∉ R 1 := fun e he =>
    ⟨(mem_sdiff.1 (hAG' he)).1, (mem_sdiff.1 (hAG' he)).2⟩
  have hAG : A ⊆ G.edgeFinset := fun e he => (mem_filter.1 (hAX e he).1).1
  have hAdegR : ∀ v, (edeg A v : ℝ) ≤ ε₁ / 64 * n / k := by
    intro v
    have h1 : (edeg A v : ℝ) ≤ Cabs := by
      rw [hCabs, haB, hP2]; exact_mod_cast hAdeg v
    have h2 : 64 * (k : ℝ) * Cabs / ε₁ < n := by linarith
    rw [div_lt_iff₀ hε₁0] at h2
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < k)]
    have p := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 64 * k)
    linarith
  -- Lemma 11.2
  have hdegG₁ : ∀ v (j : Fin (t + 1)), j ≠ part v →
      (δ + ε₁) * n ≤ #((cls part univ j).filter (G.Adj v)) := fun v j hj =>
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (hdegG v j hj)
  obtain ⟨L, hLA, hLin, hdec⟩ := h112 W G part n ℓ α _ Pt R A hαα₀ h h0 hG3' hdegG₁
    hsizes hAG hAX hAdec hAdegR
  -- the leftover is balanced and absorbed
  have hA3 : ∀ x y, s(x, y) ∈ A → part x ≠ part y := fun x y hxy =>
    hG3' x y (by
      have := hAG hxy; rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this)
  have hLbal : ∀ v j j', j ≠ part v → j' ≠ part v →
      dg L v (cls part univ j) = dg L v (cls part univ j') := by
    intro v j j' hj hj'
    have hGb : dg G.edgeFinset v (cls part univ j) = dg G.edgeFinset v (cls part univ j') := by
      rw [dg_edgeFinset, dg_edgeFinset]; exact hdivG v j j' hj hj'
    have h1 := dg_balance_sdiffK part hAG v hGb
      (dg_cls_univ_of_hasKDecomp part hAdec hA3 v hj hj')
    have hD3 : ∀ x y, s(x, y) ∈ (G.edgeFinset \ A) \ L → part x ≠ part y := fun x y hxy =>
      hG3' x y (by
        have := (mem_sdiff.1 (mem_sdiff.1 hxy).1).1
        rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this)
    have h2 := dg_cls_univ_of_hasKDecomp part hdec hD3 v hj hj'
    have h3 := dg_sdiff_add (sdiff_subset : (G.edgeFinset \ A) \ L ⊆ G.edgeFinset \ A) v
      (cls part univ j)
    have h4 := dg_sdiff_add (sdiff_subset : (G.edgeFinset \ A) \ L ⊆ G.edgeFinset \ A) v
      (cls part univ j')
    rw [Finset.sdiff_sdiff_eq_self hLA] at h3 h4
    omega
  have hAL : Disjoint A L := disjoint_left.2 fun e h1 h2 => (mem_sdiff.1 (hLA h2)).2 h1
  have hAbsL := hAbs L (hLA.trans sdiff_subset) hLin hLbal hAL
  have hall : G.edgeFinset = ((G.edgeFinset \ A) \ L) ∪ (A ∪ L) := by
    ext e
    simp only [mem_union, mem_sdiff]
    constructor
    · intro he; tauto
    · rintro (⟨⟨he, -⟩, -⟩ | he | he)
      · exact he
      · exact hAG he
      · exact (mem_sdiff.1 (hLA he)).1
  have hfin : HasKDecomp (t + 1) G.edgeFinset := by
    rw [hall]
    refine hdec.union hAbsL (disjoint_left.2 fun e h1 h2 => ?_)
    obtain ⟨h1a, hL⟩ := mem_sdiff.1 h1
    obtain ⟨-, hA⟩ := mem_sdiff.1 h1a
    rcases mem_union.1 h2 with h2 | h2
    · exact hA h2
    · exact hL h2
  exact isCliqueDecomp_of_hasKDecomp G hfin

/-- **Corollary 1.6 for `K_r`** (`r ≥ 3`) under `1 - 1/(16 r) ≤ δ`: if `δ̂^η_{K_r} ≤ δ` for every
`η > 0`, then the conclusion of Corollary 1.6 holds with threshold `δ`. -/
theorem cor16_of_approxKr {r : ℕ} (hr : 3 ≤ r) {δ : ℝ} (hδ : 1 - 1 / (16 * (r : ℝ)) ≤ δ)
    (happ : ∀ η : ℝ, 0 < η → ApproxThresholdLE r η δ) : Cor16 r δ := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  intro ε hε
  have hδ' : 1 - 1 / (16 * ((t : ℝ) + 1)) ≤ δ := by push_cast at hδ; exact hδ
  obtain ⟨η, hη, h⟩ := theorem11Kr (t := t) (by omega) hδ' hε
  exact h (happ η hη)

end BKLOTGen
