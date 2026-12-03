/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.NearCliqueKr
public import BKLOTGen.Cor93Kr
public import BKLOTGen.DivRemovalKr

/-!
# Lemma 8.1 for `K_r`: star families and the degree bookkeeping

The combinatorial skeleton of the proof of Lemma 8.1 of Barber–Kühn–Lo–Osthus–Taylor for `K_r`
(`r = t + 1`), independent of the parameters:

* `exists_star_families`: the vertices `b ∈ B` of large leftover degree are processed one after
  the other; for each, `exists_near_clique_family` gives an almost perfect family of disjoint
  transversal `t`-cliques of the reserve `R` on the (trimmed) classes `Wt b i`, avoiding the
  edges already used (`Δ ≤ (t - 1) |B|`);
* `starFam_props`: the kept cliques `D` (not touching `B`) together with the cliques `{b} ∪ C`
  form a `K_{t+1}`-decomposition of their union, which lies in `G`;
* `nbr_nonB_subset`, `card_bad_le`, `nbr_B_subset`, `card_sdiff_pfam_le`: the uncovered edges at
  a vertex outside `B` lie in the reserve, the divisibility correction, the leftover, or in one of
  at most `|B|` discarded cliques; at a vertex of `B` they go to `B` or are missed by the family.
-/

@[expose] public section

open Finset

namespace BKLOTGen.ResKr

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem mem_kE_mk {C : Finset V} {a b : V} : s(a, b) ∈ kE C ↔ a ∈ C ∧ b ∈ C ∧ a ≠ b := by
  constructor
  · intro h
    refine ⟨mem_of_mem_kE h (Sym2.mem_mk_left a b), mem_of_mem_kE h (Sym2.mem_mk_right a b),
      fun hab => ?_⟩
    obtain ⟨u, -, v, -, huv, he⟩ := mem_kE.1 h
    subst hab
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact huv (h1.trans h2.symm)
  · rintro ⟨ha, hb, hab⟩
    exact mem_kE_of ha hb hab

/-- The neighbours of `u` along the edges of `F`. -/
def nbr (F : Finset (Sym2 V)) (u : V) : Finset V := univ.filter fun w => s(u, w) ∈ F

theorem mem_nbr {F : Finset (Sym2 V)} {u w : V} : w ∈ nbr F u ↔ s(u, w) ∈ F := by
  simp [nbr]

/-- In a family of disjoint `t`-sets a vertex has at most `t - 1` neighbours. -/
theorem card_nbr_biUnion_kE_le {𝒜 : Finset (Finset V)} {t : ℕ} (hcard : ∀ C ∈ 𝒜, #C = t)
    (hdisj : (𝒜 : Set (Finset V)).PairwiseDisjoint id) (w : V) :
    #(univ.filter fun c => s(w, c) ∈ 𝒜.biUnion kE) ≤ t - 1 := by
  by_cases h : ∃ C ∈ 𝒜, w ∈ C
  · obtain ⟨C, hC, hwC⟩ := h
    calc #(univ.filter fun c => s(w, c) ∈ 𝒜.biUnion kE) ≤ #(C.erase w) := by
          refine card_le_card fun c hc => ?_
          obtain ⟨C', hC', he⟩ := mem_biUnion.1 (mem_filter.1 hc).2
          obtain ⟨hw', hc', hwc⟩ := mem_kE_mk.1 he
          have hCC : C' = C := by
            by_contra hne
            exact disjoint_left.1 (hdisj hC' hC hne) hw' hwC
          subst hCC
          exact mem_erase.2 ⟨fun h => hwc h.symm, hc'⟩
      _ = t - 1 := by rw [card_erase_of_mem hwC, hcard C hC]
  · push Not at h
    have : (univ.filter fun c => s(w, c) ∈ 𝒜.biUnion kE) = ∅ := by
      refine filter_eq_empty_iff.2 fun c _ hc => ?_
      obtain ⟨C', hC', he⟩ := mem_biUnion.1 hc
      exact h C' hC' (mem_kE_mk.1 he).1
    rw [this, card_empty]
    exact Nat.zero_le _

theorem IsPFam.mono {W : ℕ → Finset V} {F F' : Finset (Sym2 V)} {k : ℕ} {𝒜 : Finset (Finset V)}
    (h : IsPFam W F k 𝒜) (hF : F ⊆ F') : IsPFam W F' k 𝒜 :=
  ⟨h.card, h.sub, h.one, fun C hC => (h.clique C hC).trans hF, h.disj⟩

/-- **The star families of Lemma 8.1.** -/
theorem exists_star_families {E R : Finset (Sym2 V)} {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1)
    {J d s t : ℕ} (hrob : Robust E R ρ J d) (B : Finset V) (Wt : V → ℕ → Finset V) (m : V → ℕ)
    (hW : ∀ b ∈ B, ∀ i < t, #(Wt b i) = m b)
    (hWd : ∀ b ∈ B, ∀ i < t, ∀ i' < t, i ≠ i' → Disjoint (Wt b i) (Wt b i'))
    (hs : ∀ b ∈ B, ∀ i < t, ∀ i' < t, i ≠ i' → ∀ v ∈ Wt b i,
      #((Wt b i').filter fun y => s(v, y) ∉ E) ≤ s)
    (ht1 : 1 ≤ t) (htJ : t ≤ J + 1) (hm : ∀ b ∈ B, 4 * ((t - 1) * s) ≤ m b)
    (hD : 4 * (((t - 1) * #B : ℕ) : ℝ) ≤ ρ ^ J * d) :
    ∃ F : V → Finset (Finset V),
      (∀ b ∈ B, IsPFam (Wt b) R t (F b) ∧ m b ≤ #(F b) + (t - 1) * d) ∧
      ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → ∀ C ∈ F b, ∀ C' ∈ F b', Disjoint (kE C) (kE C') := by
  suffices key : ∀ S ⊆ B, ∃ F : V → Finset (Finset V),
      (∀ b ∈ S, IsPFam (Wt b) R t (F b) ∧ m b ≤ #(F b) + (t - 1) * d) ∧
      ∀ b ∈ S, ∀ b' ∈ S, b ≠ b' → ∀ C ∈ F b, ∀ C' ∈ F b', Disjoint (kE C) (kE C') from
    key B subset_rfl
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => ∅, by simp, by simp⟩
  | insert v S hvS ih =>
    intro hSB
    obtain ⟨F, hF, hFd⟩ := ih ((subset_insert v S).trans hSB)
    have hvB : v ∈ B := hSB (mem_insert_self v S)
    set M := S.biUnion fun b => (F b).biUnion kE with hM
    have hMdeg : ∀ w, #(univ.filter fun c => s(w, c) ∈ M) ≤ (t - 1) * #B := by
      intro w
      calc #(univ.filter fun c => s(w, c) ∈ M)
          ≤ #(S.biUnion fun b => univ.filter fun c => s(w, c) ∈ (F b).biUnion kE) := by
            refine card_le_card fun c hc => ?_
            obtain ⟨b, hb, he⟩ := mem_biUnion.1 (mem_filter.1 hc).2
            exact mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨mem_univ _, he⟩⟩
        _ ≤ ∑ b ∈ S, #(univ.filter fun c => s(w, c) ∈ (F b).biUnion kE) := card_biUnion_le
        _ ≤ ∑ _b ∈ S, (t - 1) := sum_le_sum fun b hb =>
            card_nbr_biUnion_kE_le (hF b hb).1.card (hF b hb).1.disj w
        _ = (t - 1) * #S := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ (t - 1) * #B :=
            Nat.mul_le_mul_left _ (card_le_card ((subset_insert v S).trans hSB))
    obtain ⟨𝒜, h𝒜, hcnt⟩ := exists_near_clique_family h0 h1 hrob (Wt v) (hW v hvB) (hWd v hvB)
      (hs v hvB) ht1 htJ (hm v hvB) hMdeg hD
    have hMv : ∀ C ∈ 𝒜, Disjoint (kE C) M := fun C hC =>
      disjoint_left.2 fun e he heM => (mem_sdiff.1 (h𝒜.clique C hC he)).2 heM
    have hFM : ∀ b ∈ S, ∀ C ∈ F b, kE C ⊆ M := fun b hb C hC e he =>
      mem_biUnion.2 ⟨b, hb, mem_biUnion.2 ⟨C, hC, he⟩⟩
    have hupd : ∀ b ∈ S, Function.update F v 𝒜 b = F b := fun b hb =>
      Function.update_of_ne (by rintro rfl; exact hvS hb) _ _
    refine ⟨Function.update F v 𝒜, fun b hb => ?_, fun b hb b' hb' hbb' C hC C' hC' => ?_⟩
    · rcases mem_insert.1 hb with rfl | hb
      · rw [Function.update_self]
        exact ⟨h𝒜.mono sdiff_subset, hcnt⟩
      · rw [hupd b hb]
        exact hF b hb
    · by_cases hbv : b = v <;> by_cases hbv' : b' = v
      · exact absurd (hbv.trans hbv'.symm) hbb'
      · subst hbv
        have hb2 : b' ∈ S := (mem_insert.1 hb').resolve_left hbv'
        rw [Function.update_self] at hC
        rw [hupd b' hb2] at hC'
        exact (hMv C hC).mono_right (hFM b' hb2 C' hC')
      · subst hbv'
        have hb2 : b ∈ S := (mem_insert.1 hb).resolve_left hbv
        rw [Function.update_self] at hC'
        rw [hupd b hb2] at hC
        exact ((hMv C' hC').mono_right (hFM b hb2 C hC)).symm
      · have hb2 : b ∈ S := (mem_insert.1 hb).resolve_left hbv
        have hb2' : b' ∈ S := (mem_insert.1 hb').resolve_left hbv'
        rw [hupd b hb2] at hC
        rw [hupd b' hb2'] at hC'
        exact hFd b hb2 b' hb2' hbb' C hC C' hC'

/-! ### The decomposition -/

/-- The family of cliques: the kept cliques `D` and the stars `{b} ∪ C`. -/
def starFam (D : Finset (Finset V)) (B : Finset V) (F : V → Finset (Finset V)) :
    Finset (Finset V) :=
  D ∪ B.biUnion fun b => (F b).image (insert b)

theorem mem_starFam {D : Finset (Finset V)} {B : Finset V} {F : V → Finset (Finset V)}
    {s : Finset V} : s ∈ starFam D B F ↔ s ∈ D ∨ ∃ b ∈ B, ∃ C ∈ F b, insert b C = s := by
  simp [starFam]

theorem kE_subset_starFam {D : Finset (Finset V)} {B : Finset V} {F : V → Finset (Finset V)}
    {s : Finset V} (hs : s ∈ starFam D B F) : kE s ⊆ (starFam D B F).biUnion kE :=
  subset_biUnion_of_mem kE hs

/-- **The decomposition of Lemma 8.1.** -/
theorem starFam_props {G R G' : Finset (Sym2 V)} {t : ℕ} {D : Finset (Finset V)}
    {B : Finset V} {F : V → Finset (Finset V)} {Wt : V → ℕ → Finset V}
    (hD : ∀ s ∈ D, #s = t + 1) (hDd : ∀ s ∈ D, ∀ s' ∈ D, s ≠ s' → Disjoint (kE s) (kE s'))
    (hDG : ∀ s ∈ D, kE s ⊆ G') (hDB : ∀ s ∈ D, Disjoint s B)
    (hRG' : Disjoint R G') (hRG : R ⊆ G) (hG'G : G' ⊆ G)
    (hF : ∀ b ∈ B, IsPFam (Wt b) R t (F b))
    (hFd : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → ∀ C ∈ F b, ∀ C' ∈ F b', Disjoint (kE C) (kE C'))
    (hWt : ∀ b ∈ B, ∀ i < t, ∀ w ∈ Wt b i, w ∉ B ∧ s(b, w) ∈ G) :
    IsKDecomp (t + 1) ((starFam D B F).biUnion kE) (starFam D B F) ∧
      (starFam D B F).biUnion kE ⊆ G := by
  have hCB : ∀ b ∈ B, ∀ C ∈ F b, ∀ w ∈ C, w ∉ B ∧ s(b, w) ∈ G := by
    intro b hb C hC w hw
    obtain ⟨i, hi, hwi⟩ := mem_upTo.1 ((hF b hb).sub C hC hw)
    exact hWt b hb i hi w hwi
  have hbC : ∀ b ∈ B, ∀ C ∈ F b, b ∉ C := fun b hb C hC h => (hCB b hb C hC b h).1 hb
  have hstarE : ∀ b ∈ B, ∀ C ∈ F b, ∀ e ∈ kE (insert b C),
      (∃ w ∈ C, e = s(b, w)) ∨ e ∈ kE C := by
    intro b hb C hC e he
    rcases KTData.kE_insert_cases he with ⟨w, hw, -, rfl⟩ | ⟨u, hu, w, hw, huw, rfl⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr (mem_kE_of hu hw huw)
  have hDS : ∀ s ∈ D, ∀ b ∈ B, ∀ C ∈ F b, Disjoint (kE s) (kE (insert b C)) := by
    intro s hs b hb C hC
    refine disjoint_left.2 fun e he he' => ?_
    rcases hstarE b hb C hC e he' with ⟨w, hw, rfl⟩ | heC
    · exact disjoint_left.1 (hDB s hs) (mem_of_mem_kE he (Sym2.mem_mk_left b w)) hb
    · exact disjoint_left.1 hRG' ((hF b hb).clique C hC heC) (hDG s hs he)
  have hSS : ∀ b ∈ B, ∀ C ∈ F b, ∀ b' ∈ B, ∀ C' ∈ F b', insert b C ≠ insert b' C' →
      Disjoint (kE (insert b C)) (kE (insert b' C')) := by
    intro b hb C hC b' hb' C' hC' hne
    refine disjoint_left.2 fun e he he' => ?_
    rcases hstarE b hb C hC e he with ⟨w, hw, rfl⟩ | heC
    · have hb2 := mem_of_mem_kE he' (Sym2.mem_mk_left b w)
      have hw2 := mem_of_mem_kE he' (Sym2.mem_mk_right b w)
      have hbb : b = b' := by
        rcases mem_insert.1 hb2 with h | h
        · exact h
        · exact absurd hb (hCB b' hb' C' hC' b h).1
      subst hbb
      have hCC : C ≠ C' := fun h => hne (by rw [h])
      rcases mem_insert.1 hw2 with h | h
      · exact hbC b hb C hC (h ▸ hw)
      · exact disjoint_left.1 ((hF b hb).disj hC hC' hCC) hw h
    · rcases hstarE b' hb' C' hC' e he' with ⟨w, hw, rfl⟩ | heC'
      · exact (hCB b hb C hC b' (mem_of_mem_kE heC (Sym2.mem_mk_left b' w))).1 hb'
      · by_cases hbb : b = b'
        · subst hbb
          have hCC : C ≠ C' := fun h => hne (by rw [h])
          obtain ⟨u, hu, w, hw, huw, rfl⟩ := mem_kE.1 heC
          exact disjoint_left.1 ((hF b hb).disj hC hC' hCC) hu
            (mem_of_mem_kE heC' (Sym2.mem_mk_left u w))
        · exact disjoint_left.1 (hFd b hb b' hb' hbb C hC C' hC') heC heC'
  refine ⟨⟨fun s hs => ?_, fun s hs s' hs' hss' => ?_, rfl⟩, ?_⟩
  · rcases mem_starFam.1 hs with hs | ⟨b, hb, C, hC, rfl⟩
    · exact hD s hs
    · rw [card_insert_of_notMem (hbC b hb C hC), (hF b hb).card C hC]
  · rcases mem_starFam.1 hs with hs | ⟨b, hb, C, hC, rfl⟩ <;>
      rcases mem_starFam.1 hs' with hs' | ⟨b', hb', C', hC', rfl⟩
    · exact hDd s hs s' hs' hss'
    · exact hDS s hs b' hb' C' hC'
    · exact (hDS s' hs' b hb C hC).symm
    · exact hSS b hb C hC b' hb' C' hC' hss'
  · refine biUnion_subset.2 fun s hs => ?_
    rcases mem_starFam.1 hs with hs | ⟨b, hb, C, hC, rfl⟩
    · exact (hDG s hs).trans hG'G
    · intro e he
      rcases hstarE b hb C hC e he with ⟨w, hw, rfl⟩ | heC
      · exact (hCB b hb C hC w hw).2
      · exact hRG ((hF b hb).clique C hC heC)

/-! ### Degrees -/

/-- Edge degree is at most the number of neighbours. -/
theorem edeg_le_card_nbr (H : Finset (Sym2 V)) (x : V) : BKLOT.edeg H x ≤ #(nbr H x) := by
  unfold BKLOT.edeg
  calc #{e ∈ H | x ∈ e} ≤ #((nbr H x).image fun y => s(x, y)) := by
        refine card_le_card fun e he => ?_
        obtain ⟨heH, hxe⟩ := mem_filter.1 he
        have hmk := Sym2.other_spec hxe
        refine mem_image.2 ⟨Sym2.Mem.other hxe, mem_nbr.2 ?_, hmk⟩
        rw [hmk]
        exact heH
    _ ≤ _ := card_image_le

theorem card_nbr_le_edeg (H : Finset (Sym2 V)) (x : V) : #(nbr H x) ≤ BKLOT.edeg H x :=
  BKLOT.card_nbrs_le_edeg H x

theorem card_nbr_eq_sum_dcl {nc : ℕ} (part : V → Fin nc) (H : Finset (Sym2 V)) (x : V) :
    #(nbr H x) = ∑ j, Vortex.dcl part H x j := by
  rw [card_eq_sum_card_fiberwise (f := part) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun j _ => ?_
  unfold Vortex.dcl Vortex.cl nbr
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and]
  tauto

/-- The uncovered neighbours of a vertex (outside `B` or not). -/
theorem nbr_nonB_subset {G R H₁ G' X : Finset (Sym2 V)} {D : Finset (Finset V)} {B : Finset V}
    (hX : ∀ s ∈ D, Disjoint s B → kE s ⊆ X) (hsplit : ∀ e ∈ G, e ∈ R ∨ e ∈ H₁ ∨ e ∈ G')
    (u : V) :
    nbr (G \ X) u ⊆ nbr R u ∪ nbr H₁ u ∪ nbr (G' \ D.biUnion kE) u ∪
      (D.filter fun s => u ∈ s ∧ ¬ Disjoint s B).biUnion id := by
  intro w hw
  obtain ⟨hG, hX'⟩ := mem_sdiff.1 (mem_nbr.1 hw)
  simp only [mem_union, mem_nbr]
  rcases hsplit _ hG with h | h | h
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inl (Or.inr h))
  · by_cases hD : s(u, w) ∈ D.biUnion kE
    · obtain ⟨s, hs, he⟩ := mem_biUnion.1 hD
      by_cases hsB : Disjoint s B
      · exact absurd (hX s hs hsB he) hX'
      · exact Or.inr (mem_biUnion.2 ⟨s, mem_filter.2 ⟨hs, mem_of_mem_kE he (Sym2.mem_mk_left u w),
          hsB⟩, mem_of_mem_kE he (Sym2.mem_mk_right u w)⟩)
    · exact Or.inl (Or.inr (mem_sdiff.2 ⟨h, hD⟩))

/-- At most `|B|` discarded cliques pass through a vertex outside `B`. -/
theorem card_bad_le {D : Finset (Finset V)} {B : Finset V} {u : V} {k : ℕ} (hu : u ∉ B)
    (hD : ∀ s ∈ D, #s = k) (hDd : ∀ s ∈ D, ∀ s' ∈ D, s ≠ s' → Disjoint (kE s) (kE s')) :
    #((D.filter fun s => u ∈ s ∧ ¬ Disjoint s B).biUnion id) ≤ k * #B := by
  have hcard : #(D.filter fun s => u ∈ s ∧ ¬ Disjoint s B) ≤ #B := by
    calc #(D.filter fun s => u ∈ s ∧ ¬ Disjoint s B)
        ≤ #(B.biUnion fun b => D.filter fun s => u ∈ s ∧ b ∈ s) := by
          refine card_le_card fun s hs => ?_
          obtain ⟨hsD, hus, hsB⟩ := mem_filter.1 hs
          obtain ⟨b, hbs, hbB⟩ := not_disjoint_iff.1 hsB
          exact mem_biUnion.2 ⟨b, hbB, mem_filter.2 ⟨hsD, hus, hbs⟩⟩
      _ ≤ ∑ b ∈ B, #(D.filter fun s => u ∈ s ∧ b ∈ s) := card_biUnion_le
      _ ≤ ∑ _b ∈ B, 1 := by
          refine sum_le_sum fun b hb => card_le_one.2 fun s hs s' hs' => ?_
          obtain ⟨hsD, hus, hbs⟩ := mem_filter.1 hs
          obtain ⟨hsD', hus', hbs'⟩ := mem_filter.1 hs'
          by_contra hne
          have hub : u ≠ b := fun h => hu (h ▸ hb)
          exact disjoint_left.1 (hDd s hsD s' hsD' hne) (mem_kE_of hus hbs hub)
            (mem_kE_of hus' hbs' hub)
      _ = #B := by rw [sum_const, smul_eq_mul, mul_one]
  calc #((D.filter fun s => u ∈ s ∧ ¬ Disjoint s B).biUnion id)
      ≤ ∑ s ∈ D.filter (fun s => u ∈ s ∧ ¬ Disjoint s B), #(id s) := card_biUnion_le
    _ = ∑ _s ∈ D.filter (fun s => u ∈ s ∧ ¬ Disjoint s B), k :=
        sum_congr rfl fun s hs => hD s (mem_filter.1 hs).1
    _ = k * #(D.filter fun s => u ∈ s ∧ ¬ Disjoint s B) := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ k * #B := Nat.mul_le_mul_left _ hcard

/-- The uncovered neighbours of a vertex of `B`. -/
theorem nbr_B_subset {G X : Finset (Sym2 V)} {B : Finset V} {t : ℕ} {v : V}
    (Wf : ℕ → Finset V) (𝒜 : Finset (Finset V))
    (hpart : ∀ w, s(v, w) ∈ G → w ∉ B → ∃ i < t, w ∈ Wf i)
    (hcov : ∀ C ∈ 𝒜, ∀ w ∈ C, s(v, w) ∈ X) :
    nbr (G \ X) v ⊆ B ∪ (range t).biUnion fun i => Wf i \ 𝒜.biUnion id := by
  intro w hw
  obtain ⟨hG, hX⟩ := mem_sdiff.1 (mem_nbr.1 hw)
  by_cases hwB : w ∈ B
  · exact mem_union_left _ hwB
  · obtain ⟨i, hi, hwi⟩ := hpart w hG hwB
    refine mem_union_right _ (mem_biUnion.2 ⟨i, mem_range.2 hi, mem_sdiff.2 ⟨hwi, fun h => ?_⟩⟩)
    obtain ⟨C, hC, hwC⟩ := mem_biUnion.1 h
    exact hX (hcov C hC w hwC)

/-- A family of disjoint sets meeting `Wt ⊆ Wf` once each misses at most `|Wf| - |𝒜|`
vertices of `Wf`. -/
theorem card_sdiff_pfam_le {Wf Wt : Finset V} (hsub : Wt ⊆ Wf) {𝒜 : Finset (Finset V)}
    (h1 : ∀ C ∈ 𝒜, #(C ∩ Wt) = 1) (hdisj : (𝒜 : Set (Finset V)).PairwiseDisjoint id) :
    #(Wf \ 𝒜.biUnion id) + #𝒜 ≤ #Wf := by
  have hc : #(𝒜.biUnion fun C => C ∩ Wt) = #𝒜 := by
    rw [card_biUnion]
    · rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_one]
    · intro C hC C' hC' hne
      exact (hdisj hC hC' hne).mono inter_subset_left inter_subset_left
  have hsub2 : (𝒜.biUnion fun C => C ∩ Wt) ⊆ Wf ∩ 𝒜.biUnion id := by
    intro w hw
    obtain ⟨C, hC, hw⟩ := mem_biUnion.1 hw
    exact mem_inter.2 ⟨hsub (mem_inter.1 hw).2, mem_biUnion.2 ⟨C, hC, (mem_inter.1 hw).1⟩⟩
  have := card_sdiff_add_card_inter Wf (𝒜.biUnion id)
  have := card_le_card hsub2
  omega

end BKLOTGen.ResKr
