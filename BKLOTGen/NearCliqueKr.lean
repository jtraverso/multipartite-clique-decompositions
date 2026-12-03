/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.HallDefKr
public import BKLOTGen.TransformerKr

/-!
# Almost perfect `K_t`-matchings inside a robust reserve

Let `W 0, …, W (t-1)` be disjoint classes of `m` vertices in which every vertex misses at most `s`
vertices of every other class in `E` (`4 (t-1) s ≤ m`), let `R` be a robust reserve
(`ResKr.Robust E R ρ J d`, `t ≤ J + 1`), and let `M` be a set of used edges of maximum degree `D`
with `4 D ≤ ρ^J d`. Then there is a family of at least `m - (t-1) d` pairwise disjoint transversal
`t`-cliques of `R \ M` (`exists_near_clique_family`): the partial cliques are extended one class
at a time by `ResKr.hall_step`, each step losing at most `d` of them.

This is the replacement, under the density hypothesis `1 - c_r ≤ δ`, of the regularity argument
(Propositions 8.2–8.4 and 8.8) in the proof of Lemma 8.1 of BKLOT: it covers the star of a
high-leftover vertex `v` by cliques `{v} ∪ C`, `C` in the reserve, up to `O(t d)` edges.
-/

@[expose] public section

open Finset

namespace BKLOTGen.ResKr

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The union of the first `k` classes. -/
def upTo (W : ℕ → Finset V) (k : ℕ) : Finset V := (range k).biUnion W

theorem mem_upTo {W : ℕ → Finset V} {k : ℕ} {v : V} : v ∈ upTo W k ↔ ∃ i < k, v ∈ W i := by
  simp [upTo]

/-- A family of pairwise disjoint transversal cliques of `F` on the classes `W 0, …, W (k-1)`. -/
structure IsPFam (W : ℕ → Finset V) (F : Finset (Sym2 V)) (k : ℕ) (𝒜 : Finset (Finset V)) :
    Prop where
  card : ∀ C ∈ 𝒜, #C = k
  sub : ∀ C ∈ 𝒜, C ⊆ upTo W k
  one : ∀ C ∈ 𝒜, ∀ i < k, #(C ∩ W i) = 1
  clique : ∀ C ∈ 𝒜, kE C ⊆ F
  disj : (𝒜 : Set (Finset V)).PairwiseDisjoint id

theorem kE_insert_subset {F : Finset (Sym2 V)} {C : Finset V} {w : V} (hC : kE C ⊆ F)
    (hw : ∀ c ∈ C, s(w, c) ∈ F) : kE (insert w C) ⊆ F := by
  intro e he
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_kE.1 he
  rw [mem_insert] at hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact absurd (hu.trans hv.symm) huv
  · rw [hu]; exact hw v hv
  · rw [hv, Sym2.eq_swap]; exact hw u hu
  · exact hC (mem_kE_of hu hv huv)

/-- The disjointness of classes, for the union of the first `k`. -/
theorem disjoint_upTo {W : ℕ → Finset V} {t k : ℕ} (hk : k < t)
    (hWd : ∀ i < t, ∀ i' < t, i ≠ i' → Disjoint (W i) (W i')) : Disjoint (upTo W k) (W k) := by
  refine disjoint_left.2 fun v hv hvk => ?_
  obtain ⟨i, hi, hvi⟩ := mem_upTo.1 hv
  exact disjoint_left.1 (hWd i (by omega) k hk (by omega)) hvi hvk

/-- The base: singletons of the first class. -/
theorem pfam_one {W : ℕ → Finset V} (F : Finset (Sym2 V)) :
    IsPFam W F 1 ((W 0).image fun v => {v}) := by
  refine ⟨fun C hC => ?_, fun C hC => ?_, fun C hC i hi => ?_, fun C hC => ?_, ?_⟩
  · obtain ⟨v, -, rfl⟩ := mem_image.1 hC; exact card_singleton v
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hC
    exact singleton_subset_iff.2 (mem_upTo.2 ⟨0, by omega, hv⟩)
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hC
    obtain rfl : i = 0 := by omega
    rw [singleton_inter_of_mem hv, card_singleton]
  · obtain ⟨v, -, rfl⟩ := mem_image.1 hC
    intro e he
    obtain ⟨u, hu, w, hw, huw, -⟩ := mem_kE.1 he
    rw [mem_singleton] at hu hw
    exact absurd (hu.trans hw.symm) huw
  · intro C hC C' hC' h
    obtain ⟨v, -, rfl⟩ := mem_image.1 (mem_coe.1 hC)
    obtain ⟨v', -, rfl⟩ := mem_image.1 (mem_coe.1 hC')
    show Disjoint ({v} : Finset V) {v'}
    rw [disjoint_singleton]
    exact fun e => h (by rw [e])

/-- **The extension step.** -/
theorem pfam_step {E R M : Finset (Sym2 V)} {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {J d s D m t k : ℕ}
    (hrob : Robust E R ρ J d) (W : ℕ → Finset V) (hW : ∀ i < t, #(W i) = m)
    (hWd : ∀ i < t, ∀ i' < t, i ≠ i' → Disjoint (W i) (W i'))
    (hs : ∀ i < t, ∀ i' < t, i ≠ i' → ∀ v ∈ W i, #((W i').filter fun y => s(v, y) ∉ E) ≤ s)
    (hk1 : 1 ≤ k) (hkt : k < t) (hkJ : k ≤ J) (hm : 4 * (k * s) ≤ m)
    (hM : ∀ w, #(univ.filter fun c => s(w, c) ∈ M) ≤ D) (hD : 4 * (D : ℝ) ≤ ρ ^ J * d)
    {𝒜 : Finset (Finset V)} (h𝒜 : IsPFam W (R \ M) k 𝒜) (hle : #𝒜 ≤ m) :
    ∃ 𝒜' : Finset (Finset V), IsPFam W (R \ M) (k + 1) 𝒜' ∧ #𝒜' ≤ m ∧ #𝒜 ≤ #𝒜' + d := by
  classical
  have hXY := disjoint_upTo hkt hWd
  -- the `E`-density counts
  have hw : ∀ w ∈ W k, #(𝒜.filter fun C => ¬ Spk E (C, w)) ≤ k * s := by
    intro w hwk
    set S := (range k).biUnion fun i => (W i).filter fun y => s(w, y) ∉ E
    have hsub : (𝒜.filter fun C => ¬ Spk E (C, w)) ⊆ 𝒜.filter fun C => ∃ c ∈ C, c ∈ S := by
      intro C hC
      obtain ⟨hCA, hnot⟩ := mem_filter.1 hC
      refine mem_filter.2 ⟨hCA, ?_⟩
      simp only [Spk, not_forall] at hnot
      obtain ⟨c, hc, hcE⟩ := hnot
      obtain ⟨i, hi, hci⟩ := mem_upTo.1 (h𝒜.sub C hCA hc)
      exact ⟨c, hc, mem_biUnion.2 ⟨i, mem_range.2 hi, mem_filter.2 ⟨hci, hcE⟩⟩⟩
    have hS : #S ≤ k * s := by
      refine card_biUnion_le.trans ?_
      calc _ ≤ ∑ _i ∈ range k, s := sum_le_sum fun i hi =>
            hs k hkt i (by have := mem_range.1 hi; omega)
              (by have := mem_range.1 hi; omega) w hwk
        _ = k * s := by rw [sum_const, card_range, smul_eq_mul]
    exact (card_le_card hsub).trans ((card_meet_le h𝒜.disj S).trans hS)
  have hC : ∀ C ∈ 𝒜, #((W k).filter fun w => ¬ Spk E (C, w)) ≤ k * s := by
    intro C hCA
    have hsub : ((W k).filter fun w => ¬ Spk E (C, w)) ⊆
        C.biUnion fun c => (W k).filter fun w => s(c, w) ∉ E := by
      intro w hw'
      obtain ⟨hwk, hnot⟩ := mem_filter.1 hw'
      simp only [Spk, not_forall] at hnot
      obtain ⟨c, hc, hcE⟩ := hnot
      exact mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨hwk, by rwa [Sym2.eq_swap]⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc _ ≤ ∑ _c ∈ C, s := sum_le_sum fun c hc => by
          obtain ⟨i, hi, hci⟩ := mem_upTo.1 (h𝒜.sub C hCA hc)
          exact hs i (by omega) k hkt (by omega) c hci
      _ = k * s := by rw [sum_const, h𝒜.card C hCA, smul_eq_mul]
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := hall_step h0 h1 hrob hk1 hkJ hXY (hW k hkt) h𝒜.card h𝒜.sub
    h𝒜.disj hle hw hC hm hM hD
  have hwC : ∀ p ∈ P, p.2 ∉ p.1 := fun p hp h =>
    disjoint_left.1 hXY (h𝒜.sub p.1 (hP1 p hp).1 h) (hP1 p hp).2.1
  have hwX : ∀ p ∈ P, p.2 ∉ upTo W k := fun p hp h => disjoint_left.1 hXY h (hP1 p hp).2.1
  have hinj : Set.InjOn (fun p : Finset V × V => insert p.2 p.1) P := by
    intro p hp p' hp' he
    simp only at he
    have h1 : (insert p.2 p.1) ∩ upTo W k = p.1 := by
      rw [insert_inter_of_notMem (hwX p hp), inter_eq_left.2 (h𝒜.sub p.1 (hP1 p hp).1)]
    have h2 : (insert p'.2 p'.1) ∩ upTo W k = p'.1 := by
      rw [insert_inter_of_notMem (hwX p' hp'), inter_eq_left.2 (h𝒜.sub p'.1 (hP1 p' hp').1)]
    exact hP2 p hp p' hp' (by rw [← h1, ← h2, he])
  refine ⟨P.image fun p => insert p.2 p.1, ⟨fun C hC => ?_, fun C hC => ?_, fun C hC i hi => ?_,
    fun C hC => ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hC
    rw [card_insert_of_notMem (hwC p hp), h𝒜.card p.1 (hP1 p hp).1]
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hC
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact mem_upTo.2 ⟨k, by omega, (hP1 p hp).2.1⟩
    · obtain ⟨i, hi, hvi⟩ := mem_upTo.1 (h𝒜.sub p.1 (hP1 p hp).1 hv)
      exact mem_upTo.2 ⟨i, by omega, hvi⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hC
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hik | rfl
    · have hwi : p.2 ∉ W i := fun h =>
        disjoint_left.1 (hWd k hkt i (by omega) (by omega)) (hP1 p hp).2.1 h
      rw [insert_inter_of_notMem hwi]
      exact h𝒜.one p.1 (hP1 p hp).1 i hik
    · have hCk : p.1 ∩ W i = ∅ :=
        disjoint_iff_inter_eq_empty.1 (hXY.mono_left (h𝒜.sub p.1 (hP1 p hp).1))
      rw [insert_inter_of_mem (hP1 p hp).2.1, hCk, insert_empty, card_singleton]
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hC
    obtain ⟨hpA, -, hspk⟩ := hP1 p hp
    exact kE_insert_subset (h𝒜.clique p.1 hpA) hspk
  · intro C hC C' hC' hne
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 hC)
    obtain ⟨p', hp', rfl⟩ := mem_image.1 (mem_coe.1 hC')
    have hpp : p ≠ p' := fun h => hne (by rw [h])
    have h1 : p.1 ≠ p'.1 := fun h => hpp (hP2 p hp p' hp' h)
    have h2 : p.2 ≠ p'.2 := fun h => hpp (hP3 p hp p' hp' h)
    have hdC : Disjoint p.1 p'.1 := h𝒜.disj (hP1 p hp).1 (hP1 p' hp').1 h1
    have hw1 : p.2 ∉ p'.1 := fun h => hwX p hp (h𝒜.sub p'.1 (hP1 p' hp').1 h)
    have hw2 : p'.2 ∉ p.1 := fun h => hwX p' hp' (h𝒜.sub p.1 (hP1 p hp).1 h)
    show Disjoint (insert p.2 p.1) (insert p'.2 p'.1)
    rw [disjoint_insert_left, disjoint_insert_right, mem_insert, not_or]
    exact ⟨⟨h2, hw1⟩, hw2, hdC⟩
  · rw [card_image_of_injOn hinj]
    calc #P = #(P.image Prod.snd) :=
          (card_image_of_injOn fun p hp p' hp' h => hP3 p hp p' hp' h).symm
      _ ≤ #(W k) := card_le_card fun w hw => by
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hw; exact (hP1 p hp).2.1
      _ = m := hW k hkt
  · rw [card_image_of_injOn hinj]; exact hP4

/-- **Almost perfect `K_t`-matchings in a robust reserve.** -/
theorem exists_near_clique_family {E R M : Finset (Sym2 V)} {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1)
    {J d s D m t : ℕ} (hrob : Robust E R ρ J d) (W : ℕ → Finset V) (hW : ∀ i < t, #(W i) = m)
    (hWd : ∀ i < t, ∀ i' < t, i ≠ i' → Disjoint (W i) (W i'))
    (hs : ∀ i < t, ∀ i' < t, i ≠ i' → ∀ v ∈ W i, #((W i').filter fun y => s(v, y) ∉ E) ≤ s)
    (ht1 : 1 ≤ t) (htJ : t ≤ J + 1) (hm : 4 * ((t - 1) * s) ≤ m)
    (hM : ∀ w, #(univ.filter fun c => s(w, c) ∈ M) ≤ D) (hD : 4 * (D : ℝ) ≤ ρ ^ J * d) :
    ∃ 𝒜 : Finset (Finset V), IsPFam W (R \ M) t 𝒜 ∧ m ≤ #𝒜 + (t - 1) * d := by
  have key : ∀ k, 1 ≤ k → k ≤ t → ∃ 𝒜 : Finset (Finset V), IsPFam W (R \ M) k 𝒜 ∧ #𝒜 ≤ m ∧
      m ≤ #𝒜 + (k - 1) * d := by
    intro k hk1 hkt
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · refine ⟨(W 0).image fun v => {v}, pfam_one _, ?_, ?_⟩
        · rw [card_image_of_injective _ (fun a b h => singleton_injective h), hW 0 (by omega)]
        · rw [card_image_of_injective _ (fun a b h => singleton_injective h), hW 0 (by omega)]
          omega
      · obtain ⟨𝒜, h𝒜, hle, hcnt⟩ := ih hk (by omega)
        have hm' : 4 * (k * s) ≤ m :=
          le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right s (by omega))) hm
        obtain ⟨𝒜', h𝒜', hle', hcnt'⟩ := pfam_step h0 h1 hrob W hW hWd hs hk (by omega)
          (by omega) hm' hM hD h𝒜 hle
        refine ⟨𝒜', h𝒜', hle', ?_⟩
        have : (k + 1 - 1) * d = (k - 1) * d + d := by
          rw [show k + 1 - 1 = (k - 1) + 1 by omega, add_mul, one_mul]
        omega
  obtain ⟨𝒜, h𝒜, -, hcnt⟩ := key t ht1 le_rfl
  exact ⟨𝒜, h𝒜, hcnt⟩

end BKLOTGen.ResKr
