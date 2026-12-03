/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.StarFamKr
public import BKLOTGen.Lemma81KrNum
public import BKLOTGen.Defs
public import BKLOT.Bridge81

/-!
# Lemma 8.1 for `K_r`: the core

* `exists_approx_packingKr`: from `ApproxThresholdLE (t+1) η δ`, every large `K_{t+1}`-divisible
  `(t+1)`-partite edge set with minimum partite degree `(δ + ε) n` contains edge-disjoint
  `(t+1)`-cliques covering all but `η n²` of its edges;
* `core81Kr`: given the reserve `R` (robust), the divisibility correction `H₁`, the approximate
  decomposition `D` of `G' = G - R - H₁` and a set `B` outside of which the leftover has degree
  `≤ θ`, the kept cliques and the star families of `exists_star_families` decompose `G - H` with
  explicit degree bounds for `H` at vertices inside and outside `B`.
-/

@[expose] public section

open Finset

namespace BKLOTGen.ResKr

set_option linter.unusedSectionVars false

/-! ### Classes other than `p` -/

/-- The `i`-th class different from `p`. -/
def oc {t : ℕ} (p : Fin (t + 1)) (i : ℕ) : Fin (t + 1) :=
  if h : i < t then p.succAbove ⟨i, h⟩ else p

theorem oc_ne {t : ℕ} (p : Fin (t + 1)) {i : ℕ} (hi : i < t) : oc p i ≠ p := by
  unfold oc
  rw [dif_pos hi]
  exact Fin.succAbove_ne p _

theorem oc_inj {t : ℕ} (p : Fin (t + 1)) {i i' : ℕ} (hi : i < t) (hi' : i' < t)
    (h : oc p i = oc p i') : i = i' := by
  unfold oc at h
  rw [dif_pos hi, dif_pos hi'] at h
  exact congrArg Fin.val (Fin.succAbove_right_injective h)

theorem exists_oc {t : ℕ} (p j : Fin (t + 1)) (hj : j ≠ p) : ∃ i < t, oc p i = j := by
  obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hj
  refine ⟨z.1, z.2, ?_⟩
  unfold oc
  rw [dif_pos z.2]
  exact hz

/-! ### Degrees into classes -/

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem dclK_sdiff_add {nc : ℕ} (part : W → Fin nc) {G R : Finset (Sym2 W)} (h : R ⊆ G) (v : W)
    (j : Fin nc) : Vortex.dcl part (G \ R) v j + Vortex.dcl part R v j = Vortex.dcl part G v j := by
  unfold Vortex.dcl
  have h1 : (Vortex.cl part j).filter (fun w => s(v, w) ∈ G \ R) =
      ((Vortex.cl part j).filter fun w => s(v, w) ∈ G).filter (fun w => ¬ s(v, w) ∈ R) := by
    ext w
    simp only [mem_filter, mem_sdiff, and_assoc]
  have h2 : (Vortex.cl part j).filter (fun w => s(v, w) ∈ R) =
      ((Vortex.cl part j).filter fun w => s(v, w) ∈ G).filter (fun w => s(v, w) ∈ R) := by
    ext w
    simp only [mem_filter]
    constructor
    · rintro ⟨hw, hr⟩; exact ⟨⟨hw, h hr⟩, hr⟩
    · rintro ⟨⟨hw, -⟩, hr⟩; exact ⟨hw, hr⟩
  rw [h1, h2, add_comm, card_filter_add_card_filter_not]

theorem dclK_le {nc : ℕ} (part : W → Fin nc) (G : Finset (Sym2 W)) {n : ℕ}
    (hn : ∀ j, #(Vortex.cl part j) = n) (v : W) (j : Fin nc) : Vortex.dcl part G v j ≤ n :=
  (hn j) ▸ card_le_card (filter_subset _ _)

theorem card_nonnbrK {nc : ℕ} (part : W → Fin nc) (G : Finset (Sym2 W)) {n : ℕ}
    (hn : ∀ j, #(Vortex.cl part j) = n) (v : W) (j : Fin nc) :
    #((Vortex.cl part j).filter fun y => s(v, y) ∉ G) + Vortex.dcl part G v j = n := by
  rw [← hn j, add_comm]
  exact card_filter_add_card_filter_not _

/-! ### The approximate decomposition -/

/-- **Approximate decompositions from the approximate threshold.** -/
theorem exists_approx_packingKr {t : ℕ} {η δ : ℝ} (happ : ApproxThresholdLE (t + 1) η δ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (part : W → Fin (t + 1))
      (G' : Finset (Sym2 W)) (n : ℕ), n₀ ≤ n → (∀ j, #(Vortex.cl part j) = n) →
      (∀ x y, s(x, y) ∈ G' → part x ≠ part y) →
      (∀ v j j', j ≠ part v → j' ≠ part v →
        Vortex.dcl part G' v j = Vortex.dcl part G' v j') →
      (∀ v j, j ≠ part v → (δ + ε) * n ≤ Vortex.dcl part G' v j) →
      ∃ D : Finset (Finset W), (∀ s ∈ D, #s = t + 1) ∧
        (∀ s ∈ D, ∀ s' ∈ D, s ≠ s' → Disjoint (kE s) (kE s')) ∧ (∀ s ∈ D, kE s ⊆ G') ∧
        (#(G' \ D.biUnion kE) : ℝ) ≤ η * (n : ℝ) ^ 2 := by
  obtain ⟨n₀, h⟩ := happ ε hε
  refine ⟨n₀, fun W _ _ part G' n hn hcl hG hdiv hmin => ?_⟩
  classical
  have hloop : ∀ e ∈ G', ¬ e.IsDiag := by
    intro e he hd
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.mk_isDiag_iff] at hd
      subst hd
      exact hG u u he rfl
  set Gs := BKLOT.graphOf G'
  have hEG : Gs.edgeFinset = G' := BKLOT.edgeFinset_graphOf hloop
  have hdeg : ∀ v (i : Fin (t + 1)), #{u | Gs.Adj v u ∧ part u = i} = Vortex.dcl part G' v i := by
    intro v i
    unfold Vortex.dcl Vortex.cl
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and, BKLOT.graphOf_adj, Gs]
    constructor
    · rintro ⟨⟨h, -⟩, hu⟩; exact ⟨hu, h⟩
    · rintro ⟨hu, h⟩
      exact ⟨⟨h, fun hvu => hG v u h (hvu ▸ rfl)⟩, hu⟩
  have hDD : IsDenseDivisible Gs part n (δ + ε) := by
    refine ⟨fun u v h => hG u v (BKLOT.graphOf_adj.1 h).1, fun v i j hi hj => ?_,
      fun i => hcl i, fun v i hi => ?_⟩
    · unfold degTo
      rw [hdeg, hdeg]
      exact hdiv v i j hi hj
    · have := hmin v i hi
      rw [← hdeg v i] at this
      calc (δ + ε) * n ≤ (#{u | Gs.Adj v u ∧ part u = i} : ℝ) := this
        _ = (#{u | part u = i ∧ Gs.Adj v u} : ℝ) := by
          congr 2; ext u; simp [and_comm]
  obtain ⟨D, hDc, hDp, hDu⟩ := h W Gs part n hn hDD
  have hcl' : ∀ s ∈ D, Gs.IsNClique (t + 1) s := fun s hs =>
    SimpleGraph.mem_cliqueFinset_iff.1 (hDc hs)
  refine ⟨D, fun s hs => (hcl' s hs).card_eq, fun s hs s' hs' hss' => ?_, fun s hs => ?_, ?_⟩
  · refine disjoint_left.2 fun e he he' => ?_
    obtain ⟨u, hu, w, hw, huw, rfl⟩ := mem_kE.1 he
    have hu' := mem_of_mem_kE he' (Sym2.mem_mk_left u w)
    have hw' := mem_of_mem_kE he' (Sym2.mem_mk_right u w)
    have h2 : 1 < #(s ∩ s') := one_lt_card.2 ⟨u, mem_inter.2 ⟨hu, hu'⟩, w, mem_inter.2 ⟨hw, hw'⟩, huw⟩
    have := hDp s hs s' hs' hss'
    omega
  · intro e he
    obtain ⟨u, hu, w, hw, huw, rfl⟩ := mem_kE.1 he
    exact (BKLOT.graphOf_adj.1 ((hcl' s hs).isClique (mem_coe.2 hu) (mem_coe.2 hw) huw)).1
  · refine le_trans ?_ hDu
    rw [hEG]
    refine Nat.cast_le.2 (card_le_card fun e he => ?_)
    obtain ⟨heG, heD⟩ := mem_sdiff.1 he
    refine mem_filter.2 ⟨heG, fun s hs hes => heD (mem_biUnion.2 ⟨s, hs, ?_⟩)⟩
    have hes' := (mem_filter.1 hes).2
    induction e using Sym2.ind with
    | _ u w =>
      have huw : u ≠ w := fun h => hloop _ heG (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
      exact mem_kE_of (hes' u (Sym2.mem_mk_left u w)) (hes' w (Sym2.mem_mk_right u w)) huw

/-! ### The core -/

/-- **The core of Lemma 8.1 for `K_r`.** -/
theorem core81Kr {t : ℕ} (ht : 1 ≤ t) (part : W → Fin (t + 1)) {G R H₁ : Finset (Sym2 W)}
    {D : Finset (Finset W)} {B : Finset W} {n s₀ A d θ bR bH : ℕ} {ρ : ℝ} (h0 : 0 < ρ)
    (h1 : ρ ≤ 1)
    (hG3 : ∀ x y, s(x, y) ∈ G → part x ≠ part y)
    (hnon : ∀ v j, j ≠ part v → n ≤ Vortex.dcl part G v j + s₀)
    (hcl : ∀ j, #(Vortex.cl part j) = n)
    (hbal : ∀ v j j', j ≠ part v → j' ≠ part v →
      Vortex.dcl part G v j ≤ Vortex.dcl part G v j' + A)
    (hRG : R ⊆ G) (hrob : Robust G R ρ (t - 1) d) (hH₁ : H₁ ⊆ G \ R)
    (hD : ∀ s ∈ D, #s = t + 1) (hDd : ∀ s ∈ D, ∀ s' ∈ D, s ≠ s' → Disjoint (kE s) (kE s'))
    (hDG : ∀ s ∈ D, kE s ⊆ (G \ R) \ H₁)
    (hB : ∀ v ∉ B, BKLOT.edeg (((G \ R) \ H₁) \ D.biUnion kE) v ≤ θ)
    (hm : 4 * ((t - 1) * s₀) + #B + s₀ ≤ n)
    (hρd : 4 * (((t - 1) * #B : ℕ) : ℝ) ≤ ρ ^ (t - 1) * d)
    (hR : ∀ v j, Vortex.dcl part R v j ≤ bR) (hH : ∀ v j, Vortex.dcl part H₁ v j ≤ bH) :
    ∃ H ⊆ G, HasKDecomp (t + 1) (G \ H) ∧
      (∀ v ∉ B, BKLOT.edeg H v ≤ (t + 1) * (bR + bH) + θ + (t + 1) * #B) ∧
      ∀ v ∈ B, BKLOT.edeg H v ≤ #B + t * (#B + A + (t - 1) * d) := by
  classical
  set G' := (G \ R) \ H₁ with hG'
  set Wf : W → ℕ → Finset W := fun v i =>
    (Vortex.cl part (oc (part v) i)).filter fun w => s(v, w) ∈ G ∧ w ∉ B with hWf
  have hmemWf : ∀ v i w, w ∈ Wf v i ↔ part w = oc (part v) i ∧ s(v, w) ∈ G ∧ w ∉ B := by
    intro v i w
    simp [hWf, Vortex.cl]
  have hne : (range t).Nonempty := ⟨0, mem_range.2 ht⟩
  have hmin : ∀ v, ∃ i₀ ∈ range t, ∀ i ∈ range t, #(Wf v i₀) ≤ #(Wf v i) := fun v =>
    exists_min_image _ _ hne
  choose i₀ hi₀ hi₀min using hmin
  set m : W → ℕ := fun v => #(Wf v (i₀ v)) with hmdef
  have hm_le : ∀ v, ∀ i < t, m v ≤ #(Wf v i) := fun v i hi => hi₀min v i (mem_range.2 hi)
  have hWf_le : ∀ v i, #(Wf v i) ≤ Vortex.dcl part G v (oc (part v) i) := by
    intro v i
    unfold Vortex.dcl
    exact card_le_card fun w hw => mem_filter.2 ⟨(mem_filter.1 hw).1, (mem_filter.1 hw).2.1⟩
  have hWf_ge : ∀ v i, Vortex.dcl part G v (oc (part v) i) ≤ #(Wf v i) + #B := by
    intro v i
    unfold Vortex.dcl
    refine (card_le_card fun w hw => ?_).trans (card_union_le (Wf v i) B)
    by_cases hwB : w ∈ B
    · exact mem_union_right _ hwB
    · exact mem_union_left _ (mem_filter.2 ⟨(mem_filter.1 hw).1, (mem_filter.1 hw).2, hwB⟩)
  have hmB : ∀ b, 4 * ((t - 1) * s₀) ≤ m b := by
    intro b
    have h1 := hWf_ge b (i₀ b)
    have h2 := hnon b (oc (part b) (i₀ b)) (oc_ne _ (mem_range.1 (hi₀ b)))
    show 4 * ((t - 1) * s₀) ≤ #(Wf b (i₀ b))
    omega
  -- the trimmed classes
  have hWt : ∀ v i, ∃ T ⊆ Wf v i, i < t → #T = m v := by
    intro v i
    by_cases hi : i < t
    · obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (hm_le v i hi)
      exact ⟨T, hT, fun _ => hTc⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hi⟩
  choose Wt hWtsub hWtc using hWt
  have hWtmem : ∀ v i w, w ∈ Wt v i → part w = oc (part v) i ∧ s(v, w) ∈ G ∧ w ∉ B :=
    fun v i w hw => (hmemWf v i w).1 (hWtsub v i hw)
  -- the star families
  obtain ⟨F, hF, hFd⟩ := exists_star_families h0 h1 hrob B Wt m (s := s₀) (t := t)
    (fun b _ i hi => hWtc b i hi)
    (fun b _ i hi i' hi' hii' => disjoint_left.2 fun w hw hw' => hii' (oc_inj (part b) hi hi'
      ((hWtmem b i w hw).1.symm.trans (hWtmem b i' w hw').1)))
    (fun b _ i hi i' hi' hii' v hv => by
      have hpv := (hWtmem b i v hv).1
      have hne' : oc (part b) i' ≠ part v := by
        rw [hpv]
        exact fun h => hii' (oc_inj (part b) hi' hi h).symm
      have h1 := card_nonnbrK part G hcl v (oc (part b) i')
      have h2 := hnon v _ hne'
      have h3 : #((Wt b i').filter fun y => s(v, y) ∉ G) ≤
          #((Vortex.cl part (oc (part b) i')).filter fun y => s(v, y) ∉ G) :=
        card_le_card fun y hy => mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,
          (hWtmem b i' y (mem_filter.1 hy).1).1⟩, (mem_filter.1 hy).2⟩
      omega)
    ht (by omega) (fun b _ => hmB b) hρd
  -- the family
  set Dk := D.filter fun s => Disjoint s B with hDk
  have hRG' : Disjoint R G' := disjoint_left.2 fun e heR heG =>
    (mem_sdiff.1 (mem_sdiff.1 heG).1).2 heR
  have hG'G : G' ⊆ G := sdiff_subset.trans sdiff_subset
  have hfp := starFam_props (G := G) (R := R) (G' := G') (t := t) (D := Dk) (B := B) (F := F)
    (Wt := Wt) (fun s hs => hD s (mem_filter.1 hs).1)
    (fun s hs s' hs' => hDd s (mem_filter.1 hs).1 s' (mem_filter.1 hs').1)
    (fun s hs => hDG s (mem_filter.1 hs).1) (fun s hs => (mem_filter.1 hs).2) hRG' hRG hG'G
    (fun b hb => (hF b hb).1) hFd (fun b _ i _ w hw => ⟨(hWtmem b i w hw).2.2, (hWtmem b i w hw).2.1⟩)
  set fam := starFam Dk B F with hfam
  set X := fam.biUnion kE with hX
  refine ⟨G \ X, sdiff_subset, ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [Finset.sdiff_sdiff_eq_self hfp.2]
    exact ⟨fam, hfp.1⟩
  · -- a vertex outside `B`
    have hXD : ∀ s ∈ D, Disjoint s B → kE s ⊆ X := fun s hs hsB =>
      kE_subset_starFam (mem_starFam.2 (Or.inl (mem_filter.2 ⟨hs, hsB⟩)))
    have hsplit : ∀ e ∈ G, e ∈ R ∨ e ∈ H₁ ∨ e ∈ G' := by
      intro e he
      by_cases hR' : e ∈ R
      · exact Or.inl hR'
      · by_cases hH' : e ∈ H₁
        · exact Or.inr (Or.inl hH')
        · exact Or.inr (Or.inr (mem_sdiff.2 ⟨mem_sdiff.2 ⟨he, hR'⟩, hH'⟩))
    have hsub := nbr_nonB_subset (H₁ := H₁) hXD hsplit v
    have hbad := card_bad_le (D := D) (B := B) hv hD hDd
    have hRs : #(nbr R v) ≤ (t + 1) * bR := by
      rw [card_nbr_eq_sum_dcl part]
      calc ∑ j, Vortex.dcl part R v j ≤ ∑ _j : Fin (t + 1), bR := sum_le_sum fun j _ => hR v j
        _ = (t + 1) * bR := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hHs : #(nbr H₁ v) ≤ (t + 1) * bH := by
      rw [card_nbr_eq_sum_dcl part]
      calc ∑ j, Vortex.dcl part H₁ v j ≤ ∑ _j : Fin (t + 1), bH := sum_le_sum fun j _ => hH v j
        _ = (t + 1) * bH := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hLs := (card_nbr_le_edeg (G' \ D.biUnion kE) v).trans (hB v hv)
    have c0 := card_le_card hsub
    have c1 := card_union_le (nbr R v ∪ nbr H₁ v ∪ nbr (G' \ D.biUnion kE) v)
      ((D.filter fun s => v ∈ s ∧ ¬ Disjoint s B).biUnion id)
    have c2 := card_union_le (nbr R v ∪ nbr H₁ v) (nbr (G' \ D.biUnion kE) v)
    have c3 := card_union_le (nbr R v) (nbr H₁ v)
    have he := edeg_le_card_nbr (G \ X) v
    rw [mul_add]
    omega
  · -- a vertex of `B`
    have hvB : ∀ C ∈ F v, ∀ w ∈ C, w ∉ B := by
      intro C hC w hw
      obtain ⟨i, hi, hwi⟩ := mem_upTo.1 ((hF v hv).1.sub C hC hw)
      exact (hWtmem v i w hwi).2.2
    have hsub := nbr_B_subset (G := G) (X := X) (B := B) (t := t) (v := v) (Wf v) (F v)
      (fun w hw hwB => by
        obtain ⟨i, hi, hoc⟩ := exists_oc (part v) (part w) (fun h => hG3 v w hw h.symm)
        exact ⟨i, hi, (hmemWf v i w).2 ⟨hoc.symm, hw, hwB⟩⟩)
      (fun C hC w hw => kE_subset_starFam (mem_starFam.2 (Or.inr ⟨v, hv, C, hC, rfl⟩))
        (mem_kE_of (mem_insert_self v C) (mem_insert_of_mem hw)
          (fun h => hvB C hC w hw (h ▸ hv))))
    have hcls : ∀ i ∈ range t, #(Wf v i \ (F v).biUnion id) ≤ #B + A + (t - 1) * d := by
      intro i hi
      have hi' := mem_range.1 hi
      have h1 := card_sdiff_pfam_le (hWtsub v i) (fun C hC => (hF v hv).1.one C hC i hi')
        (hF v hv).1.disj
      have h2 := (hF v hv).2
      have h3 := hWf_le v i
      have h4 := hbal v (oc (part v) i) (oc (part v) (i₀ v)) (oc_ne _ hi')
        (oc_ne _ (mem_range.1 (hi₀ v)))
      have h5 := hWf_ge v (i₀ v)
      show #(Wf v i \ (F v).biUnion id) ≤ #B + A + (t - 1) * d
      have h6 : m v = #(Wf v (i₀ v)) := rfl
      omega
    have hsum : #((range t).biUnion fun i => Wf v i \ (F v).biUnion id) ≤
        t * (#B + A + (t - 1) * d) := by
      calc #((range t).biUnion fun i => Wf v i \ (F v).biUnion id)
          ≤ ∑ i ∈ range t, #(Wf v i \ (F v).biUnion id) := card_biUnion_le
        _ ≤ ∑ _i ∈ range t, (#B + A + (t - 1) * d) := sum_le_sum hcls
        _ = t * (#B + A + (t - 1) * d) := by rw [sum_const, card_range, smul_eq_mul]
    have he := edeg_le_card_nbr (G \ X) v
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    omega

end BKLOTGen.ResKr
