/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.ReserveKr

/-!
# Hall's theorem with deficiency, and one extension step in a robust reserve

`hall_deficiency`: if every `A ⊆ A₀` has `|N(A)| + d ≥ |A|`, then all but `d` elements of `A₀`
can be matched (Hall's theorem for `T` augmented by `d` universal dummy vertices).

`hall_step`: let `𝒜` be a family of at most `m` pairwise disjoint `j`-sets inside `X`, and `Y` a
set of `m` vertices disjoint from `X`, such that every `w ∈ Y` is `E`-complete to all but `j s`
members of `𝒜` and every `C ∈ 𝒜` to all but `j s` vertices of `Y` (`4 j s ≤ m`). If the reserve
`R` is robust (`ResKr.Robust`) and `M` is a set of used edges of maximum degree `D` with
`4 D ≤ ρ^J d`, then all but `d` members `C` of `𝒜` can be matched to distinct `w ∈ Y` with all
spokes `w c` in `R \ M`. (If Hall failed for `A`, then `B = Y \ N(A)` would be a robustness test
with no complete pair in `R \ M`, so at most `|B| D` complete pairs in `R`.)
-/

@[expose] public section

open Finset

namespace BKLOTGen.ResKr

/-- **Hall's theorem with deficiency**, as a set of matched pairs. -/
theorem hall_deficiency {α β : Type*} [DecidableEq α] [DecidableEq β] (A₀ : Finset α)
    (T : α → Finset β) (d : ℕ) (h : ∀ A ⊆ A₀, #A ≤ #(A.biUnion T) + d) :
    ∃ P : Finset (α × β), (∀ p ∈ P, p.1 ∈ A₀ ∧ p.2 ∈ T p.1) ∧
      (∀ p ∈ P, ∀ p' ∈ P, p.1 = p'.1 → p = p') ∧ (∀ p ∈ P, ∀ p' ∈ P, p.2 = p'.2 → p = p') ∧
      #A₀ ≤ #P + d := by
  classical
  let t : A₀ → Finset (β ⊕ Fin d) := fun a =>
    (T a.1).map Function.Embedding.inl ∪ univ.map Function.Embedding.inr
  have hmem : ∀ a b, Sum.inl b ∈ t a ↔ b ∈ T a.1 := by
    intro a b; simp [t]
  have hall : ∀ s : Finset A₀, #s ≤ #(s.biUnion t) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · simp
    set A : Finset α := s.map (Function.Embedding.subtype _)
    have hsub : (A.biUnion T).map Function.Embedding.inl ∪ univ.map Function.Embedding.inr ⊆
        s.biUnion t := by
      intro x hx
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨b, hb, rfl⟩ := mem_map.1 hx
        obtain ⟨a, ha, hba⟩ := mem_biUnion.1 hb
        obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
        exact mem_biUnion.2 ⟨a', ha', (hmem a' b).2 hba⟩
      · exact mem_biUnion.2 ⟨a₀, ha₀, mem_union_right _ hx⟩
    have hdj : Disjoint ((A.biUnion T).map Function.Embedding.inl)
        (univ.map (Function.Embedding.inr : Fin d ↪ β ⊕ Fin d)) := by
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨b, -, rfl⟩ := mem_map.1 hx
      obtain ⟨i, -, hi⟩ := mem_map.1 hx'
      exact Sum.inr_ne_inl hi
    have hA : A ⊆ A₀ := fun x hx => by
      obtain ⟨a, -, rfl⟩ := mem_map.1 hx
      exact a.2
    have h1 := h A hA
    rw [card_map] at h1
    calc #s ≤ #(A.biUnion T) + d := h1
      _ = #((A.biUnion T).map Function.Embedding.inl ∪ univ.map Function.Embedding.inr) := by
          rw [card_union_of_disjoint hdj, card_map, card_map, card_univ, Fintype.card_fin]
      _ ≤ _ := card_le_card hsub
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  set P : Finset (α × β) := (A₀ ×ˢ A₀.biUnion T).filter
    fun p => ∃ h : p.1 ∈ A₀, f ⟨p.1, h⟩ = Sum.inl p.2 with hP
  have hmP : ∀ p, p ∈ P ↔ ∃ h : p.1 ∈ A₀, f ⟨p.1, h⟩ = Sum.inl p.2 := by
    intro p
    rw [hP, mem_filter, mem_product]
    constructor
    · exact fun h => h.2
    · rintro ⟨h, hf⟩
      refine ⟨⟨h, mem_biUnion.2 ⟨p.1, h, ?_⟩⟩, h, hf⟩
      have := hft ⟨p.1, h⟩
      rw [hf, hmem] at this
      exact this
  refine ⟨P, fun p hp => ?_, fun p hp p' hp' he => ?_, fun p hp p' hp' he => ?_, ?_⟩
  · obtain ⟨h, hf⟩ := (hmP p).1 hp
    have := hft ⟨p.1, h⟩
    rw [hf, hmem] at this
    exact ⟨h, this⟩
  · obtain ⟨h, hf⟩ := (hmP p).1 hp
    obtain ⟨h', hf'⟩ := (hmP p').1 hp'
    have hsub : (⟨p.1, h⟩ : A₀) = ⟨p'.1, h'⟩ := Subtype.ext he
    have : (Sum.inl p.2 : β ⊕ Fin d) = Sum.inl p'.2 := by rw [← hf, ← hf', hsub]
    exact Prod.ext he (Sum.inl_injective this)
  · obtain ⟨h, hf⟩ := (hmP p).1 hp
    obtain ⟨h', hf'⟩ := (hmP p').1 hp'
    have : f ⟨p.1, h⟩ = f ⟨p'.1, h'⟩ := by rw [hf, hf', he]
    have h1 := congrArg Subtype.val (hfinj this)
    exact Prod.ext h1 he
  · set L := A₀.attach.filter fun a => ∃ b, f a = Sum.inl b
    set Rt := A₀.attach.filter fun a => ¬ ∃ b, f a = Sum.inl b
    have hsplit : #L + #Rt = #A₀ := by
      rw [card_filter_add_card_filter_not, card_attach]
    have hRt : #Rt ≤ d := by
      have hs : Rt.image f ⊆ univ.map (Function.Embedding.inr : Fin d ↪ β ⊕ Fin d) := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
        have hna := (mem_filter.1 ha).2
        rcases hfa : f a with b | i
        · exact absurd ⟨b, hfa⟩ hna
        · exact mem_map.2 ⟨i, mem_univ _, rfl⟩
      have := card_le_card hs
      rwa [card_image_of_injective _ hfinj, card_map, card_univ, Fintype.card_fin] at this
    have hL : #L ≤ #P := by
      have hs : L.image Subtype.val ⊆ P.image Prod.fst := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
        obtain ⟨b, hb⟩ := (mem_filter.1 ha).2
        exact mem_image.2 ⟨(a.1, b), (hmP _).2 ⟨a.2, by simpa using hb⟩, rfl⟩
      have := card_le_card hs
      rw [card_image_of_injective _ Subtype.val_injective] at this
      exact this.trans card_image_le
    omega

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At most `|S|` members of a pairwise disjoint family meet `S`. -/
theorem card_meet_le {𝒜 : Finset (Finset V)} (hdisj : (𝒜 : Set (Finset V)).PairwiseDisjoint id)
    (S : Finset V) : #(𝒜.filter fun C => ∃ c ∈ C, c ∈ S) ≤ #S := by
  set 𝒜' := 𝒜.filter fun C => ∃ c ∈ C, c ∈ S
  have h1 : #(𝒜'.biUnion fun C => C ∩ S) = ∑ C ∈ 𝒜', #(C ∩ S) := by
    refine card_biUnion fun C hC C' hC' h => ?_
    exact (hdisj (mem_filter.1 hC).1 (mem_filter.1 hC').1 h).mono inter_subset_left
      inter_subset_left
  have h2 : #(𝒜'.biUnion fun C => C ∩ S) ≤ #S :=
    card_le_card (biUnion_subset.2 fun C _ => inter_subset_right)
  have h3 : #𝒜' ≤ ∑ C ∈ 𝒜', #(C ∩ S) := by
    calc #𝒜' = ∑ _C ∈ 𝒜', 1 := by simp
      _ ≤ _ := sum_le_sum fun C hC => by
          obtain ⟨c, hc, hcS⟩ := (mem_filter.1 hC).2
          exact card_pos.2 ⟨c, mem_inter.2 ⟨hc, hcS⟩⟩
  omega

/-- Counting the pairs of a product satisfying a predicate, by the first coordinate. -/
theorem card_filter_product_fst {A : Finset (Finset V)} {B : Finset V}
    (q : Finset V × V → Prop) [DecidablePred q] :
    #((A ×ˢ B).filter q) = ∑ C ∈ A, #(B.filter fun w => q (C, w)) := by
  rw [card_filter, sum_product]
  exact sum_congr rfl fun C _ => (card_filter _ _).symm

/-- Counting the pairs of a product satisfying a predicate, by the second coordinate. -/
theorem card_filter_product_snd {A : Finset (Finset V)} {B : Finset V}
    (q : Finset V × V → Prop) [DecidablePred q] :
    #((A ×ˢ B).filter q) = ∑ w ∈ B, #(A.filter fun C => q (C, w)) := by
  rw [card_filter, sum_product_right]
  exact sum_congr rfl fun w _ => (card_filter _ _).symm

/-- **One extension step.** -/
theorem hall_step {E R M : Finset (Sym2 V)} {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {J d j s D m : ℕ}
    (hrob : Robust E R ρ J d) (hj1 : 1 ≤ j) (hjJ : j ≤ J)
    {X Y : Finset V} (hXY : Disjoint X Y) (hY : #Y = m)
    {𝒜 : Finset (Finset V)} (hcard : ∀ C ∈ 𝒜, #C = j) (hsub : ∀ C ∈ 𝒜, C ⊆ X)
    (hdisj : (𝒜 : Set (Finset V)).PairwiseDisjoint id) (hle : #𝒜 ≤ m)
    (hw : ∀ w ∈ Y, #(𝒜.filter fun C => ¬ Spk E (C, w)) ≤ j * s)
    (hC : ∀ C ∈ 𝒜, #(Y.filter fun w => ¬ Spk E (C, w)) ≤ j * s)
    (hm : 4 * (j * s) ≤ m)
    (hM : ∀ w, #(univ.filter fun c => s(w, c) ∈ M) ≤ D)
    (hD : 4 * (D : ℝ) ≤ ρ ^ J * d) :
    ∃ P : Finset (Finset V × V), (∀ p ∈ P, p.1 ∈ 𝒜 ∧ p.2 ∈ Y ∧ Spk (R \ M) p) ∧
      (∀ p ∈ P, ∀ p' ∈ P, p.1 = p'.1 → p = p') ∧ (∀ p ∈ P, ∀ p' ∈ P, p.2 = p'.2 → p = p') ∧
      #𝒜 ≤ #P + d := by
  classical
  set T : Finset V → Finset V := fun C => Y.filter fun w => Spk (R \ M) (C, w) with hT
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := hall_deficiency 𝒜 T d (by
    intro A hA
    by_contra hcon
    push_neg at hcon
    set N := A.biUnion T
    have hNY : N ⊆ Y := biUnion_subset.2 fun C _ => filter_subset _ _
    set B := Y \ N
    have hB : #B = m - #N := by rw [card_sdiff_of_subset hNY, hY]
    have hAm : #A ≤ m := (card_le_card hA).trans hle
    have hBd : d < #B := by omega
    have hAd : d < #A := by omega
    have hAB : m < #A + #B := by omega
    -- the test
    have hBdisj : ∀ C ∈ A, Disjoint C B := fun C hC =>
      (hXY.mono (hsub C (hA hC)) sdiff_subset)
    -- dense in `E`
    have hbad1 : #((A ×ˢ B).filter fun p => ¬ Spk E p) ≤ #A * (j * s) := by
      rw [card_filter_product_fst]
      calc _ ≤ ∑ _C ∈ A, j * s := sum_le_sum fun C hCA =>
            (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hC C (hA hCA))
        _ = #A * (j * s) := by rw [sum_const, smul_eq_mul]
    have hbad2 : #((A ×ˢ B).filter fun p => ¬ Spk E p) ≤ #B * (j * s) := by
      rw [card_filter_product_snd]
      calc _ ≤ ∑ _w ∈ B, j * s := sum_le_sum fun w hwB =>
            (card_le_card (filter_subset_filter _ hA)).trans (hw w (sdiff_subset hwB))
        _ = #B * (j * s) := by rw [sum_const, smul_eq_mul]
    have hsum : pc E A B + #((A ×ˢ B).filter fun p => ¬ Spk E p) = #A * #B := by
      rw [pc, card_filter_add_card_filter_not, card_product]
    have hdense : (#A : ℝ) * #B ≤ 2 * pc E A B := by
      have : #A * #B ≤ 2 * pc E A B := by
        rcases le_total #A #B with hle' | hle'
        · have h4 : 4 * (j * s) ≤ 2 * #B := by omega
          have := Nat.mul_le_mul_left #A h4
          nlinarith [hbad1]
        · have h4 : 4 * (j * s) ≤ 2 * #A := by omega
          have := Nat.mul_le_mul_left #B h4
          nlinarith [hbad2]
      exact_mod_cast this
    have hTest : Test E j d A B := ⟨fun C hC => hcard C (hA hC), hdisj.subset hA, hBdisj,
      hAd.le, hBd.le, hdense⟩
    have hR := hrob j hj1 hjJ A B hTest
    -- few complete pairs in `R`
    have hRle : pc R A B ≤ #B * D := by
      rw [pc, card_filter_product_snd]
      calc _ ≤ ∑ _w ∈ B, D := sum_le_sum fun w hwB => by
            have hwN : w ∉ N := (mem_sdiff.1 hwB).2
            have hsub' : (A.filter fun C => Spk R (C, w)) ⊆
                A.filter fun C => ∃ c ∈ C, c ∈ univ.filter fun c => s(w, c) ∈ M := by
              intro C hCf
              obtain ⟨hCA, hCR⟩ := mem_filter.1 hCf
              refine mem_filter.2 ⟨hCA, ?_⟩
              by_contra hno
              push_neg at hno
              refine hwN (mem_biUnion.2 ⟨C, hCA, mem_filter.2 ⟨sdiff_subset hwB, ?_⟩⟩)
              intro c hc
              exact mem_sdiff.2 ⟨hCR c hc, fun hM' => hno c hc (mem_filter.2 ⟨mem_univ _, hM'⟩)⟩
            exact (card_le_card hsub').trans ((card_meet_le (hdisj.subset hA) _).trans (hM w))
        _ = #B * D := by rw [sum_const, smul_eq_mul]
    have hρj : 0 < ρ ^ j := pow_pos h0 j
    have hρJ : ρ ^ J ≤ ρ ^ j := pow_le_pow_of_le_one h0.le h1 hjJ
    have hRle' : (pc R A B : ℝ) ≤ #B * D := by exact_mod_cast hRle
    have hBpos : (0 : ℝ) < #B := by exact_mod_cast (show 0 < #B by omega)
    have hAd' : (d : ℝ) + 1 ≤ #A := by exact_mod_cast hAd
    -- `ρ^j |A| |B| ≤ 2 ρ^j pc_E ≤ 4 pc_R ≤ 4 |B| D ≤ ρ^J d |B|`
    have hk1 : ρ ^ j * ((#A : ℝ) * #B) ≤ 4 * (#B * D) := by
      have := mul_le_mul_of_nonneg_left hdense hρj.le
      nlinarith
    have hk2 : 4 * ((#B : ℝ) * D) ≤ ρ ^ j * d * #B := by
      have := mul_le_mul_of_nonneg_right hD hBpos.le
      have h5 : ρ ^ J * (d : ℝ) * #B ≤ ρ ^ j * d * #B := by
        have : (0 : ℝ) ≤ d * #B := by positivity
        nlinarith
      nlinarith
    have hk3 : ρ ^ j * ((#A : ℝ) * #B) ≤ ρ ^ j * (d * #B) := by nlinarith
    have hk4 : (#A : ℝ) * #B ≤ d * #B := le_of_mul_le_mul_left hk3 hρj
    have hk5 : (#A : ℝ) ≤ d := le_of_mul_le_mul_right hk4 hBpos
    linarith)
  refine ⟨P, fun p hp => ?_, hP2, hP3, hP4⟩
  obtain ⟨hpA, hpT⟩ := hP1 p hp
  exact ⟨hpA, (mem_filter.1 hpT).1, (mem_filter.1 hpT).2⟩

end BKLOTGen.ResKr
