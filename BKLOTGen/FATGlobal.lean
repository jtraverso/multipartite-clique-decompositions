/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.FATLocal
public import BKLOT.Vendor.ATPLib.Internal.WeightedBoundedEdges

/-!
# Fractional ⇒ approximate: averaging over the samples and the weighted nibble

Given, for every sample `σ` of a set `Gd` of samples, weights `wσ σ` on the `r`-cliques of `G`
inside `σ` with loads `[e ∈ Lσ σ]` (`FATLocal.local_frac`), the average
`Wt K = (∑_{σ ∈ Gd} wσ σ K) / Nr` (`Nr = (m/n)² #samples`, the number of samples containing a
fixed edge) is a fractional `K_r`-packing of `G` with loads `≤ 1` and weighted codegrees
`≤ m/n` (`load_le_one`, `codeg_le`) on the hypergraph `{edgesIn G K}` with vertex set `Sym2 W`.
The weighted nibble `Nibble.fracNibble_leUniform` then gives (`global_packing`) a family of
`r`-cliques pairwise sharing at most one vertex and leaving at most

`β e(G) + (θ r² + ξ/m²) n² + C(r,2) β |Sym2 W| + C(r,2) C₀`

edges uncovered, if at most a fraction `θ` of the samples is outside `Gd` and every `Lσ σ` misses
at most `ξ` edges of `G[σ]`.
-/

@[expose] public section

open Finset SimpleGraph

namespace BKLOTGen.FA

set_option linter.unusedSectionVars false

variable {W : Type} [Fintype W] [DecidableEq W] {r : ℕ}

/-- The edges of an `r`-clique: exactly `C(r, 2)`. -/
theorem card_edgesIn_clique {G : SimpleGraph W} [DecidableRel G.Adj] {K : Finset W}
    (hK : K ∈ G.cliqueFinset r) : #(edgesIn G K) = r.choose 2 := by
  have hcl := mem_cliqueFinset_iff.1 hK
  have heq : edgesIn G K = K.offDiag.image Sym2.mk.uncurry := by
    refine subset_antisymm ?_ ?_
    · intro e he
      rw [mem_edgesIn] at he
      obtain ⟨he, hv⟩ := he
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeFinset, mem_edgeSet] at he
        refine mem_image.2 ⟨(x, y), ?_, rfl⟩
        simp only [mem_offDiag]
        exact ⟨hv x (Sym2.mem_mk_left x y), hv y (Sym2.mem_mk_right x y), he.ne⟩
    · intro e he
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 he
      rw [mem_offDiag] at hxy
      change s(x, y) ∈ edgesIn G K
      rw [mem_edgesIn]
      refine ⟨?_, fun v hv => ?_⟩
      · rw [mem_edgeFinset, mem_edgeSet]
        exact hcl.isClique hxy.1 hxy.2.1 hxy.2.2
      · rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact hxy.1
        · exact hxy.2.1
  rw [heq, Sym2.card_image_offDiag, hcl.card_eq]

/-- Two distinct edges span a third vertex. -/
theorem exists_third {a b c d : W} (hcd : c ≠ d) (hne : s(a, b) ≠ s(c, d)) :
    ∃ w ∈ s(c, d), w ∉ ({a, b} : Finset W) := by
  by_contra h
  push_neg at h
  have hc := h c (Sym2.mem_mk_left c d)
  have hd := h d (Sym2.mem_mk_right c d)
  simp only [mem_insert, mem_singleton] at hc hd
  apply hne
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact absurd rfl hcd
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hcd

/-- The number of edges inside a sample. -/
theorem card_inS_le {G : SimpleGraph W} [DecidableRel G.Adj] {part : W → Fin r} {m : ℕ}
    {σ : Fin r → Finset W} (hσ : σ ∈ smp part m) :
    #(G.edgeFinset.filter (InSE part σ)) ≤ (r * m) ^ 2 := by
  set S := univ.filter fun x => x ∈ σ (part x)
  have hS : #S ≤ r * m := by
    have : S ⊆ univ.biUnion σ := fun x hx =>
      mem_biUnion.2 ⟨part x, mem_univ _, (mem_filter.1 hx).2⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    simp [(mem_smp.1 hσ _).2]
  have hsub : G.edgeFinset.filter (InSE part σ) ⊆ S.sym2 := by
    intro e he
    rw [mem_sym2_iff]
    intro x hx
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2 x hx⟩
  refine (card_le_card hsub).trans ?_
  rw [card_sym2, Nat.choose_two_right, Nat.add_sub_cancel]
  apply Nat.div_le_of_le_mul
  calc (#S + 1) * #S ≤ (r * m + 1) * (r * m) := Nat.mul_le_mul (by omega) hS
    _ ≤ 2 * (r * m) ^ 2 := by nlinarith

/-- The number of samples containing an edge `s(a, b)` of a partite graph. -/
theorem cnt_edge (part : W → Fin r) {m n : ℕ} (hn : ∀ i, #(Vortex.cl part i) = n) (hm1 : 1 ≤ m)
    {a b : W} (hab : part a ≠ part b) :
    (#((smp part m).filter fun σ => InSE part σ s(a, b)) : ℝ) =
      (m : ℝ) ^ 2 / n ^ 2 * #(smp part m) := by
  have hnpos : 0 < n := by
    have : 0 < #(Vortex.cl part (part a)) := card_pos.2 ⟨a, by simp [Vortex.cl]⟩
    rwa [hn] at this
  have h := cnt_pair part hn hm1 hab
  have e : ((smp part m).filter fun σ => InSE part σ s(a, b)) =
      (smp part m).filter fun σ => ∀ x ∈ ({a, b} : Finset W), x ∈ σ (part x) := by
    refine filter_congr fun σ _ => ?_
    simp [InSE, Sym2.mem_iff]
  rw [e]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  have : ((n : ℝ) ^ 2 * cnt part m {a, b}) = (m : ℝ) ^ 2 * #(smp part m) := by exact_mod_cast h
  unfold cnt at this
  rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (by positivity)]
  linarith

/-- **The averaged packing and the weighted nibble.** -/
theorem global_packing (hr : 3 ≤ r) (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin r)
    (hG : ∀ u v, G.Adj u v → part u ≠ part v) {n m : ℕ} (hn : ∀ i, #(Vortex.cl part i) = n)
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (Gd : Finset (Fin r → Finset W)) (hGd : Gd ⊆ smp part m)
    (wσ : (Fin r → Finset W) → Finset W → ℝ) (Lσ : (Fin r → Finset W) → Finset (Sym2 W))
    (h0 : ∀ σ ∈ Gd, ∀ K, 0 ≤ wσ σ K)
    (hsupp : ∀ σ ∈ Gd, ∀ K, wσ σ K ≠ 0 → ∀ x ∈ K, x ∈ σ (part x))
    (hLE : ∀ σ ∈ Gd, Lσ σ ⊆ G.edgeFinset)
    (hload : ∀ σ ∈ Gd, ∀ e ∈ G.edgeFinset,
      ∑ K ∈ G.cliqueFinset r with e ∈ edgesIn G K, wσ σ K = if e ∈ Lσ σ then 1 else 0)
    (hLin : ∀ σ ∈ Gd, ∀ e ∈ Lσ σ, InSE part σ e)
    {ξ : ℕ} (hcount : ∀ σ ∈ Gd, #(G.edgeFinset.filter (InSE part σ)) ≤ #(Lσ σ) + ξ)
    {θ : ℝ} (hbad : (#(smp part m \ Gd) : ℝ) ≤ θ * #(smp part m))
    {β γ C₀ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hnib : ∀ (K : Finset (Finset (Sym2 W))) (w : Finset (Sym2 W) → ℝ),
      (∀ T ∈ K, T.Nonempty ∧ #T ≤ r.choose 2) → (∀ T, 0 ≤ w T) →
      (∀ v, Nibble.Slack.wLoad K w v ≤ 1) →
      (∀ x z : Sym2 W, x ≠ z → ∑ T ∈ K.filter (fun T => x ∈ T ∧ z ∈ T), w T ≤ γ) →
      ∃ M : Finset (Finset (Sym2 W)), Hypergraph.IsMatching K M ∧
        (1 - β) * (∑ T ∈ K, w T) - β * (Fintype.card (Sym2 W) : ℝ) - C₀ ≤ (M.card : ℝ))
    (hγ : (m : ℝ) / n ≤ γ) :
    ∃ D : Finset (Finset W), D ⊆ G.cliqueFinset r ∧ (∀ s ∈ D, ∀ t ∈ D, s ≠ t → #(s ∩ t) ≤ 1) ∧
      (#(uncovered G D) : ℝ) ≤ β * #G.edgeFinset + (θ * r ^ 2 + ξ / m ^ 2) * n ^ 2 +
        r.choose 2 * β * Fintype.card (Sym2 W) + r.choose 2 * C₀ := by
  classical
  set E := G.edgeFinset with hEdef
  set CL := G.cliqueFinset r with hCL
  set k₂ := r.choose 2 with hk₂
  have hk₂pos : (0 : ℝ) < k₂ := by
    have : 0 < r.choose 2 := Nat.choose_pos (by omega)
    exact_mod_cast this
  have hnpos : 0 < n := hm1.trans hmn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
  set Ns : ℝ := ((#(smp part m) : ℕ) : ℝ) with hNs
  have hNs0 : 0 < Ns := by
    rw [hNs, card_smp part hn]
    exact_mod_cast pow_pos (Nat.choose_pos hmn) r
  set Nr : ℝ := (m : ℝ) ^ 2 / n ^ 2 * Ns with hNr
  have hNr0 : 0 < Nr := by positivity
  -- the averaged weights
  set Wt : Finset W → ℝ := fun K => (∑ σ ∈ Gd, wσ σ K) / Nr with hWt
  have hWt0 : ∀ K, 0 ≤ Wt K := fun K => div_nonneg (sum_nonneg fun σ hσ => h0 σ hσ K) hNr0.le
  set Hy : Finset (Finset (Sym2 W)) := CL.image (edgesIn G) with hHy
  set wy : Finset (Sym2 W) → ℝ := fun T => ∑ K ∈ CL with edgesIn G K = T, Wt K with hwy
  have hfib : ∀ (P : Finset (Sym2 W) → Prop) [DecidablePred P],
      ∑ T ∈ Hy.filter P, wy T = ∑ K ∈ CL with P (edgesIn G K), Wt K := by
    intro P _
    rw [show ∑ T ∈ Hy.filter P, wy T = ∑ K ∈ CL with edgesIn G K ∈ Hy.filter P, Wt K from
      sum_fiber _ _ _ _]
    refine sum_congr (filter_congr fun K hK => ?_) fun _ _ => rfl
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_image.2 ⟨K, hK, rfl⟩, h⟩⟩
  have hswap : ∀ (P : Finset W → Prop) [DecidablePred P],
      ∑ K ∈ CL with P K, Wt K = (∑ σ ∈ Gd, ∑ K ∈ CL with P K, wσ σ K) / Nr := by
    intro P _
    rw [hWt]
    simp only
    rw [← sum_div, sum_comm]
  -- samples containing an edge
  have hcntE : ∀ e ∈ E, (#((smp part m).filter fun σ => InSE part σ e) : ℝ) = Nr := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := by rwa [hEdef, mem_edgeFinset, mem_edgeSet] at he
      exact cnt_edge part hn hm1 (hG a b hab)
  -- an edge's per-sample load is at most its membership in the sample
  have hloadσ : ∀ σ ∈ Gd, ∀ e ∈ E,
      ∑ K ∈ CL with e ∈ edgesIn G K, wσ σ K ≤ if InSE part σ e then 1 else 0 := by
    intro σ hσ e he
    rw [hload σ hσ e he]
    by_cases hL : e ∈ Lσ σ
    · rw [if_pos hL, if_pos (hLin σ hσ e hL)]
    · rw [if_neg hL]; split_ifs <;> norm_num
  have hsumσ : ∀ e ∈ E, ∑ σ ∈ Gd, (if InSE part σ e then (1 : ℝ) else 0) ≤ Nr := by
    intro e he
    rw [← hcntE e he, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_card (filter_subset_filter _ hGd)
  -- loads
  have hwload : ∀ v, Nibble.Slack.wLoad Hy wy v ≤ 1 := by
    intro v
    unfold Nibble.Slack.wLoad
    rw [hfib (fun T => v ∈ T), hswap]
    by_cases hv : v ∈ E
    · rw [div_le_one hNr0]
      exact (sum_le_sum fun σ hσ => hloadσ σ hσ v hv).trans (hsumσ v hv)
    · have : ∀ σ ∈ Gd, ∑ K ∈ CL with v ∈ edgesIn G K, wσ σ K = 0 := fun σ _ =>
        sum_eq_zero fun K hK => absurd (mem_edgesIn.1 (mem_filter.1 hK).2).1 hv
      rw [sum_congr rfl this, sum_const_zero, zero_div]; norm_num
  -- codegrees
  have hcod : ∀ x z : Sym2 W, x ≠ z →
      ∑ T ∈ Hy.filter (fun T => x ∈ T ∧ z ∈ T), wy T ≤ γ := by
    intro x z hxz
    rw [hfib (fun T => x ∈ T ∧ z ∈ T), hswap]
    by_cases hx : x ∈ E
    · by_cases hz : z ∈ E
      · induction x using Sym2.ind with
        | _ a b =>
        induction z using Sym2.ind with
        | _ c d =>
          have hcd : c ≠ d := (by rwa [hEdef, mem_edgeFinset, mem_edgeSet] at hz : G.Adj c d).ne
          have hab : G.Adj a b := by rwa [hEdef, mem_edgeFinset, mem_edgeSet] at hx
          obtain ⟨w, hw, hwab⟩ := exists_third hcd hxz
          -- per sample
          have hper : ∀ σ ∈ Gd, ∑ K ∈ CL with (s(a, b) ∈ edgesIn G K ∧ s(c, d) ∈ edgesIn G K),
              wσ σ K ≤ if (∀ y ∈ insert w ({a, b} : Finset W), y ∈ σ (part y)) then 1 else 0 := by
            intro σ hσ
            split_ifs with hin
            · calc ∑ K ∈ CL with (s(a, b) ∈ edgesIn G K ∧ s(c, d) ∈ edgesIn G K), wσ σ K
                  ≤ ∑ K ∈ CL with s(a, b) ∈ edgesIn G K, wσ σ K := by
                    refine sum_le_sum_of_subset_of_nonneg (fun K hK => ?_)
                      fun K _ _ => h0 σ hσ K
                    rw [mem_filter] at hK ⊢
                    exact ⟨hK.1, hK.2.1⟩
                _ ≤ 1 := (hloadσ σ hσ _ hx).trans (by split_ifs <;> norm_num)
            · refine (sum_eq_zero fun K hK => ?_).le
              by_contra hne
              apply hin
              have hs := hsupp σ hσ K hne
              rw [mem_filter] at hK
              intro y hy
              simp only [mem_insert, mem_singleton] at hy
              rcases hy with hy | hy | hy <;> subst hy
              · exact hs _ ((mem_edgesIn.1 hK.2.2).2 _ hw)
              · exact hs _ ((mem_edgesIn.1 hK.2.1).2 _ (Sym2.mem_mk_left _ _))
              · exact hs _ ((mem_edgesIn.1 hK.2.1).2 _ (Sym2.mem_mk_right _ _))
          rw [div_le_iff₀ hNr0]
          refine (sum_le_sum hper).trans ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          have h1 : #(Gd.filter fun σ => ∀ y ∈ insert w ({a, b} : Finset W), y ∈ σ (part y)) ≤
              cnt part m (insert w {a, b}) := card_le_card (filter_subset_filter _ hGd)
          have h2 := cnt_insert_le part hn hmn hwab
          have h3 : (n : ℝ) ^ 2 * cnt part m {a, b} = (m : ℝ) ^ 2 * Ns := by
            rw [hNs]; exact_mod_cast cnt_pair part hn hm1 (hG a b hab)
          have h1r : (#(Gd.filter fun σ => ∀ y ∈ insert w ({a, b} : Finset W),
              y ∈ σ (part y)) : ℝ) ≤ cnt part m (insert w {a, b}) := by exact_mod_cast h1
          have h2r : (n : ℝ) * cnt part m (insert w {a, b}) ≤ m * cnt part m {a, b} := by
            exact_mod_cast h2
          -- `cnt (insert w {a,b}) ≤ (m/n) Nr ≤ γ Nr`
          have hc : (cnt part m (insert w {a, b}) : ℝ) ≤ (m / n) * Nr := by
            rw [hNr]
            have hcab : (cnt part m {a, b} : ℝ) = (m : ℝ) ^ 2 / n ^ 2 * Ns := by
              field_simp; linarith
            rw [← hcab, div_mul_eq_mul_div, le_div_iff₀ hnr]
            linarith
          calc _ ≤ (cnt part m (insert w {a, b}) : ℝ) := h1r
            _ ≤ (m / n) * Nr := hc
            _ ≤ γ * Nr := mul_le_mul_of_nonneg_right hγ hNr0.le
      · have : ∀ σ ∈ Gd, ∑ K ∈ CL with (x ∈ edgesIn G K ∧ z ∈ edgesIn G K), wσ σ K = 0 :=
          fun σ _ => sum_eq_zero fun K hK => absurd (mem_edgesIn.1 (mem_filter.1 hK).2.2).1 hz
        rw [sum_congr rfl this, sum_const_zero, zero_div]
        exact (by positivity : (0 : ℝ) ≤ m / n).trans hγ
    · have : ∀ σ ∈ Gd, ∑ K ∈ CL with (x ∈ edgesIn G K ∧ z ∈ edgesIn G K), wσ σ K = 0 :=
        fun σ _ => sum_eq_zero fun K hK => absurd (mem_edgesIn.1 (mem_filter.1 hK).2.1).1 hx
      rw [sum_congr rfl this, sum_const_zero, zero_div]
      exact (by positivity : (0 : ℝ) ≤ m / n).trans hγ
  -- hyperedges
  have hsize : ∀ T ∈ Hy, T.Nonempty ∧ #T ≤ k₂ := by
    intro T hT
    obtain ⟨K, hK, rfl⟩ := mem_image.1 hT
    rw [card_edgesIn_clique hK]
    refine ⟨card_pos.1 ?_, le_rfl⟩
    rw [card_edgesIn_clique hK]
    exact Nat.choose_pos (by omega)
  obtain ⟨M, hM, hMcard⟩ := hnib Hy wy hsize (fun T => sum_nonneg fun K _ => hWt0 K) hwload hcod
  -- the total weight
  have hθ0 : 0 ≤ θ := by
    have : (0 : ℝ) ≤ θ * Ns := (Nat.cast_nonneg _).trans hbad
    exact nonneg_of_mul_nonneg_left this hNs0
  have htot : ((#E : ℝ) - (θ * r ^ 2 + ξ / m ^ 2) * n ^ 2) / k₂ ≤ ∑ T ∈ Hy, wy T := by
    have h1 : ∑ T ∈ Hy, wy T = ∑ K ∈ CL, Wt K := by
      have := hfib (fun _ => True)
      simpa using this
    have h2 : ∑ K ∈ CL, Wt K = (∑ σ ∈ Gd, ∑ K ∈ CL, wσ σ K) / Nr := by
      have := hswap (fun _ => True)
      simpa using this
    -- per sample: `#Lσ ≤ k₂ ∑_K wσ`
    have h3 : ∀ σ ∈ Gd, (#(Lσ σ) : ℝ) ≤ k₂ * ∑ K ∈ CL, wσ σ K := by
      intro σ hσ
      have e1 : (#(Lσ σ) : ℝ) = ∑ e ∈ E, ∑ K ∈ CL with e ∈ edgesIn G K, wσ σ K := by
        rw [sum_congr rfl fun e he => hload σ hσ e he, ← sum_filter, sum_const, nsmul_eq_mul,
          mul_one, filter_mem_eq_inter, inter_eq_right.2 (hLE σ hσ)]
      have e2 : ∑ e ∈ E, ∑ K ∈ CL with e ∈ edgesIn G K, wσ σ K =
          ∑ K ∈ CL, ∑ e ∈ E with e ∈ edgesIn G K, wσ σ K :=
        sum_comm' (fun e K => by simp only [mem_filter]; tauto)
      rw [e1, e2, mul_sum]
      refine sum_le_sum fun K hK => ?_
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (h0 σ hσ K)
      have : #(E.filter fun e => e ∈ edgesIn G K) ≤ k₂ := by
        rw [filter_mem_eq_inter]
        exact (card_le_card inter_subset_right).trans (card_edgesIn_clique_le G hK)
      exact_mod_cast this
    -- all samples together
    have h4 : ∑ σ ∈ smp part m, #(E.filter (InSE part σ)) =
        ∑ e ∈ E, #((smp part m).filter fun σ => InSE part σ e) := by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm
    have h4r : (#E : ℝ) * Nr = ∑ σ ∈ smp part m, (#(E.filter (InSE part σ)) : ℝ) := by
      have : ∑ e ∈ E, (#((smp part m).filter fun σ => InSE part σ e) : ℝ) = #E * Nr := by
        rw [sum_congr rfl hcntE, sum_const, nsmul_eq_mul]
      rw [← this]
      exact_mod_cast h4.symm
    have h5 := sum_sdiff hGd (f := fun σ => (#(E.filter (InSE part σ)) : ℝ))
    have h6 : ∑ σ ∈ smp part m \ Gd, (#(E.filter (InSE part σ)) : ℝ) ≤
        θ * Ns * ((r : ℝ) * m) ^ 2 := by
      calc ∑ σ ∈ smp part m \ Gd, (#(E.filter (InSE part σ)) : ℝ)
          ≤ ∑ _σ ∈ smp part m \ Gd, ((r : ℝ) * m) ^ 2 := by
            refine sum_le_sum fun σ hσ => ?_
            exact_mod_cast card_inS_le (mem_sdiff.1 hσ).1
        _ = #(smp part m \ Gd) * ((r : ℝ) * m) ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ θ * Ns * ((r : ℝ) * m) ^ 2 := mul_le_mul_of_nonneg_right hbad (by positivity)
    have h7 : ∑ σ ∈ Gd, (#(E.filter (InSE part σ)) : ℝ) ≤
        k₂ * ∑ σ ∈ Gd, ∑ K ∈ CL, wσ σ K + Ns * ξ := by
      calc ∑ σ ∈ Gd, (#(E.filter (InSE part σ)) : ℝ)
          ≤ ∑ σ ∈ Gd, (k₂ * ∑ K ∈ CL, wσ σ K + ξ) := by
            refine sum_le_sum fun σ hσ => ?_
            have := hcount σ hσ
            have h' : (#(E.filter (InSE part σ)) : ℝ) ≤ #(Lσ σ) + ξ := by exact_mod_cast this
            linarith [h3 σ hσ]
        _ = k₂ * ∑ σ ∈ Gd, ∑ K ∈ CL, wσ σ K + #Gd * ξ := by
            rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        _ ≤ k₂ * ∑ σ ∈ Gd, ∑ K ∈ CL, wσ σ K + Ns * ξ := by
            have : (#Gd : ℝ) ≤ Ns := by rw [hNs]; exact_mod_cast card_le_card hGd
            nlinarith [(Nat.cast_nonneg ξ : (0 : ℝ) ≤ ξ)]
    have key : (θ * r ^ 2 + ξ / m ^ 2) * n ^ 2 * Nr = (θ * r ^ 2 * m ^ 2 + ξ) * Ns := by
      rw [hNr]; field_simp
    rw [h1, h2, div_le_div_iff₀ hk₂pos hNr0]
    have : (#E : ℝ) * Nr ≤ k₂ * ∑ σ ∈ Gd, ∑ K ∈ CL, wσ σ K + Ns * ξ +
        θ * Ns * ((r : ℝ) * m) ^ 2 := by
      rw [h4r, ← h5]; linarith
    nlinarith
  -- the cliques of the matching
  have hpre : ∀ T ∈ Hy, ∃ K ∈ CL, edgesIn G K = T := fun T hT => by
    obtain ⟨K, hK, rfl⟩ := mem_image.1 hT
    exact ⟨K, hK, rfl⟩
  set f : Finset (Sym2 W) → Finset W := fun T =>
    if h : ∃ K ∈ CL, edgesIn G K = T then h.choose else ∅ with hf
  have hf1 : ∀ T ∈ Hy, f T ∈ CL ∧ edgesIn G (f T) = T := by
    intro T hT
    have h := hpre T hT
    simp only [hf, dif_pos h]
    exact h.choose_spec
  have hMH : ∀ T ∈ M, T ∈ Hy := fun T hT => hM.subset hT
  refine ⟨M.image f, fun K hK => ?_, fun s hs t ht hst => ?_, ?_⟩
  · obtain ⟨T, hT, rfl⟩ := mem_image.1 hK
    exact (hf1 T (hMH T hT)).1
  · obtain ⟨T, hT, rfl⟩ := mem_image.1 hs
    obtain ⟨T', hT', rfl⟩ := mem_image.1 ht
    have hTT : T ≠ T' := fun h => hst (h ▸ rfl)
    have hdisj := hM.disjoint T hT T' hT' hTT
    by_contra hlt
    push_neg at hlt
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 hlt
    rw [mem_inter] at hu hv
    have hcl := mem_cliqueFinset_iff.1 (hf1 T (hMH T hT)).1
    have hadj : G.Adj u v := hcl.isClique hu.1 hv.1 huv
    have he1 : s(u, v) ∈ edgesIn G (f T) := by
      rw [mem_edgesIn, mem_edgeFinset, mem_edgeSet]
      refine ⟨hadj, fun y hy => ?_⟩
      rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact hu.1
      · exact hv.1
    have he2 : s(u, v) ∈ edgesIn G (f T') := by
      rw [mem_edgesIn, mem_edgeFinset, mem_edgeSet]
      refine ⟨hadj, fun y hy => ?_⟩
      rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact hu.2
      · exact hv.2
    rw [(hf1 T (hMH T hT)).2] at he1
    rw [(hf1 T' (hMH T' hT')).2] at he2
    exact disjoint_left.1 hdisj he1 he2
  · -- uncovered edges
    set B := M.biUnion id with hB
    have hBE : B ⊆ E := by
      intro e he
      obtain ⟨T, hT, heT⟩ := mem_biUnion.1 he
      rw [id, ← (hf1 T (hMH T hT)).2] at heT
      exact (mem_edgesIn.1 heT).1
    have hBcard : #B = k₂ * #M := by
      rw [hB, card_biUnion (t := id) fun T hT T' hT' h => hM.disjoint T hT T' hT' h]
      have hT2 : ∀ T ∈ M, #(id T) = k₂ := fun T hT => by
        simp only [id]
        rw [← (hf1 T (hMH T hT)).2, card_edgesIn_clique (hf1 T (hMH T hT)).1]
      rw [sum_congr rfl hT2, sum_const, smul_eq_mul, mul_comm]
    have hunc : uncovered G (M.image f) ⊆ E \ B := by
      intro e he
      unfold uncovered at he
      rw [mem_filter] at he
      refine mem_sdiff.2 ⟨he.1, fun heB => ?_⟩
      obtain ⟨T, hT, heT⟩ := mem_biUnion.1 heB
      rw [id, ← (hf1 T (hMH T hT)).2] at heT
      exact he.2 _ (mem_image.2 ⟨T, hT, rfl⟩) heT
    have hc1 : (#(uncovered G (M.image f)) : ℝ) ≤ #E - k₂ * #M := by
      have h := card_le_card hunc
      rw [card_sdiff_of_subset hBE, hBcard] at h
      have h' : k₂ * #M ≤ #E := hBcard ▸ card_le_card hBE
      have : (#(uncovered G (M.image f)) : ℝ) ≤ ((#E - k₂ * #M : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub h'] at this
      push_cast at this
      exact this
    set err := (θ * r ^ 2 + ξ / m ^ 2) * n ^ 2 with herr
    have herr0 : 0 ≤ err := by positivity
    have hS : (#E : ℝ) - err ≤ k₂ * ∑ T ∈ Hy, wy T := by
      have := mul_le_mul_of_nonneg_left htot hk₂pos.le
      rwa [mul_div_cancel₀ _ hk₂pos.ne'] at this
    have hβ' : 0 ≤ 1 - β := by linarith
    have hM' : (1 - β) * (#E - err) - k₂ * β * Fintype.card (Sym2 W) - k₂ * C₀ ≤ k₂ * #M := by
      have := mul_le_mul_of_nonneg_left hMcard hk₂pos.le
      have h2 := mul_le_mul_of_nonneg_left hS hβ'
      nlinarith
    have : β * err ≥ 0 := mul_nonneg hβ0 herr0
    nlinarith

end BKLOTGen.FA
