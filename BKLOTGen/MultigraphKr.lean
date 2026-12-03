/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.VortexPart
public import BKLOT.Excess

/-!
# Irreducible `K_r`-divisible multigraphs and the excess multigraph (Propositions 10.2, 10.3)

The start of W8 (Section 10 of Barber–Kühn–Lo–Osthus–Taylor for `K_r`, `r = s + 2`).

The vertices of `K_r(k)` are the pairs `(i, j)` (part `i < k`, class `j < r`). A multigraph on them
gives a multiplicity to every pair, read off the ordered pair whose first vertex has the smaller
class. It is `K_r`-divisible if every vertex has the same degree into all other classes, and
irreducible if it is a minimal nonzero divisible multigraph. By Dickson's lemma the irreducible
ones are finitely many (Proposition 10.2, `MGK.exists_bound`) and every divisible multigraph is a
sum of irreducible ones (`MGK.exists_decomp`).

The excess multigraph `EM(H)` (`excessK`) of an edge set `H` on a vertex set split into parts
`P i` gives `w^{i₁}_{j₁} w^{i₂}_{j₂}` the multiplicity `e_H(U^{i₁}_{j₁}, U^{i₂}_{j₂}) - p(i₁, i₂)`;
for `K_r`-divisible `H` it is divisible, and under (P2) it is a sum of at most
`r² k² · 3 D c` irreducible multigraphs (Proposition 10.3, `excessK_decomp`). The generic
counting `BKLOT.eAB`, `BKLOT.eAB_comm`, `BKLOT.eAB_eq_sum`, `BKLOT.eAB_le_of_dg` is used from the
`r = 3` dependency.
-/

@[expose] public section

open Finset

namespace BKLOTGen.Bal

/-- The vertices of `K_r(k)`, `r = s + 2`: part `i`, class `j`. -/
abbrev KV (k s : ℕ) := Fin k × Fin (s + 2)

/-- Multigraphs on `K_r(k)`, as multiplicities of ordered pairs. -/
abbrev MGK (k s : ℕ) := KV k s × KV k s → ℕ

namespace MGK

variable {k s : ℕ}

/-- The multiplicity of the pair `v u`. -/
def val (m : MGK k s) (v u : KV k s) : ℕ :=
  if v.2 < u.2 then m (v, u) else if u.2 < v.2 then m (u, v) else 0

/-- The degree of `v` into class `j`. -/
def deg (m : MGK k s) (v : KV k s) (j : Fin (s + 2)) : ℕ := ∑ i : Fin k, m.val v (i, j)

/-- `K_r`-divisibility. -/
def Divisible (m : MGK k s) : Prop :=
  ∀ v : KV k s, ∀ j j' : Fin (s + 2), j ≠ v.2 → j' ≠ v.2 → m.deg v j = m.deg v j'

/-- Irreducible divisible multigraphs. -/
def Irreducible (m : MGK k s) : Prop :=
  m ≠ 0 ∧ m.Divisible ∧ ∀ m' : MGK k s, m' ≠ 0 → m'.Divisible → m' ≤ m → m' = m

/-- The total multiplicity. -/
def total (m : MGK k s) : ℕ := ∑ e, m e

theorem val_sub {m m' : MGK k s} (v u : KV k s) : (m - m').val v u = m.val v u - m'.val v u := by
  unfold val
  split_ifs <;> simp

theorem val_le {m m' : MGK k s} (h : m' ≤ m) (v u : KV k s) : m'.val v u ≤ m.val v u := by
  unfold val
  split_ifs
  · exact h _
  · exact h _
  · exact le_rfl

theorem deg_sub {m m' : MGK k s} (h : m' ≤ m) (v : KV k s) (j : Fin (s + 2)) :
    (m - m').deg v j = m.deg v j - m'.deg v j := by
  unfold deg
  simp_rw [val_sub]
  exact sum_tsub_distrib _ fun i _ => val_le h _ _

theorem Divisible.sub {m m' : MGK k s} (hm : m.Divisible) (hm' : m'.Divisible) (h : m' ≤ m) :
    (m - m').Divisible := fun v j j' hj hj' => by
  rw [deg_sub h, deg_sub h, hm v j j' hj hj', hm' v j j' hj hj']

theorem Divisible.zero : (0 : MGK k s).Divisible := fun v j j' _ _ => by
  simp [deg, val]

theorem Divisible.add {m m' : MGK k s} (hm : m.Divisible) (hm' : m'.Divisible) :
    (m + m').Divisible := fun v j j' hj hj' => by
  have hv : ∀ u, (m + m').val v u = m.val v u + m'.val v u := fun u => by
    unfold val; split_ifs <;> simp
  have hd : ∀ j, (m + m').deg v j = m.deg v j + m'.deg v j := fun j => by
    unfold deg; simp_rw [hv]; exact sum_add_distrib
  rw [hd, hd, hm v j j' hj hj', hm' v j j' hj hj']

/-- **Proposition 10.2**: there are finitely many irreducible divisible multigraphs. -/
theorem finite_irreducible : {m : MGK k s | m.Irreducible}.Finite := by
  refine WellQuasiOrderedLE.finite_of_isAntichain fun a ha b hb hne hab => hne ?_
  exact hb.2.2 a ha.1 ha.2.1 hab

/-- **Proposition 10.2**: the multiplicities of irreducible multigraphs are bounded. -/
theorem exists_bound (k s : ℕ) : ∃ N : ℕ, ∀ m : MGK k s, m.Irreducible → ∀ e, m e ≤ N := by
  classical
  obtain hfin := (finite_irreducible (k := k) (s := s))
  refine ⟨hfin.toFinset.sup fun m => univ.sup m, fun m hm e => ?_⟩
  calc m e ≤ univ.sup m := le_sup (f := m) (mem_univ e)
    _ ≤ hfin.toFinset.sup fun m => univ.sup m :=
        le_sup (f := fun m : MGK k s => univ.sup m) (hfin.mem_toFinset.2 hm)

theorem total_pos {m : MGK k s} (hm : m ≠ 0) : 0 < m.total := by
  obtain ⟨e, he⟩ : ∃ e, m e ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (funext h)
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero he) (single_le_sum (fun _ _ => Nat.zero_le _)
    (mem_univ e))

theorem total_sub {m m' : MGK k s} (h : m' ≤ m) : (m - m').total = m.total - m'.total := by
  unfold total
  exact sum_tsub_distrib _ fun e _ => h e

theorem total_add (m m' : MGK k s) : (m + m').total = m.total + m'.total :=
  sum_add_distrib

/-- **Every divisible multigraph is a sum of irreducible ones.** -/
theorem exists_decomp : ∀ m : MGK k s, m.Divisible →
    ∃ L : List (MGK k s), (∀ I ∈ L, I.Irreducible) ∧ L.sum = m := by
  classical
  intro m
  induction hT : m.total using Nat.strong_induction_on generalizing m with
  | _ T ih =>
    intro hm
    by_cases hm0 : m = 0
    · exact ⟨[], by simp, by simp [hm0]⟩
    let S : Set (MGK k s) := {m' | m' ≠ 0 ∧ m'.Divisible ∧ m' ≤ m}
    obtain ⟨m₀, ⟨hm₀0, hm₀d, hm₀m⟩, hmin⟩ :=
      (wellFounded_lt (α := MGK k s)).has_min S ⟨m, hm0, hm, le_rfl⟩
    have hirr : m₀.Irreducible := by
      refine ⟨hm₀0, hm₀d, fun m' h0 hd hle => ?_⟩
      by_contra hne
      exact hmin m' ⟨h0, hd, hle.trans hm₀m⟩ (lt_of_le_of_ne hle hne)
    have htot : (m - m₀).total < T := by
      rw [total_sub hm₀m, ← hT]
      have := total_pos hm₀0
      have : m₀.total ≤ m.total := sum_le_sum fun e _ => hm₀m e
      omega
    obtain ⟨L, hL, hsum⟩ := ih _ htot (m - m₀) rfl (hm.sub hm₀d hm₀m)
    refine ⟨m₀ :: L, fun I hI => ?_, ?_⟩
    · rcases List.mem_cons.1 hI with rfl | hI
      · exact hirr
      · exact hL I hI
    · rw [List.sum_cons, hsum]
      funext e
      simp only [Pi.add_apply, Pi.sub_apply]
      exact Nat.add_sub_cancel' (hm₀m e)

theorem length_le_total :
    ∀ {L : List (MGK k s)}, (∀ I ∈ L, I.Irreducible) → L.length ≤ L.sum.total
  | [], _ => Nat.zero_le _
  | I :: L, hL => by
    rw [List.length_cons, List.sum_cons, total_add]
    have h1 := total_pos (hL I List.mem_cons_self).1
    have h2 := length_le_total fun I' hI' => hL I' (List.mem_cons_of_mem I hI')
    omega

end MGK

/-! ### The excess multigraph -/

variable {W : Type*} [Fintype W] [DecidableEq W] {s : ℕ}

open Vortex in
/-- The cell `U^i_j`. -/
def cellK {k : ℕ} (part : W → Fin (s + 2)) (P : ℕ → Finset W) (v : KV k s) : Finset W :=
  cls part (P v.1) v.2

open Vortex

variable (part : W → Fin (s + 2)) (P : ℕ → Finset W)

/-- The least number of edges between two parts over pairs of distinct classes. -/
def pminK (H : Finset (Sym2 W)) (i₁ i₂ : ℕ) : ℕ :=
  ((univ : Finset (Fin (s + 2) × Fin (s + 2))).filter fun jj => jj.1 ≠ jj.2).inf'
    ⟨(0, 1), by simp⟩ fun jj => BKLOT.eAB H (cls part (P i₁) jj.1) (cls part (P i₂) jj.2)

theorem pminK_le (H : Finset (Sym2 W)) (i₁ i₂ : ℕ) {j j' : Fin (s + 2)} (h : j ≠ j') :
    pminK part P H i₁ i₂ ≤ BKLOT.eAB H (cls part (P i₁) j) (cls part (P i₂) j') :=
  inf'_le (f := fun jj : Fin (s + 2) × Fin (s + 2) =>
    BKLOT.eAB H (cls part (P i₁) jj.1) (cls part (P i₂) jj.2))
    (mem_filter.2 ⟨mem_univ (j, j'), h⟩)

theorem pminK_comm (H : Finset (Sym2 W)) (i₁ i₂ : ℕ) :
    pminK part P H i₁ i₂ = pminK part P H i₂ i₁ := by
  apply le_antisymm
  · refine le_inf' _ _ fun jj hjj => ?_
    rw [BKLOT.eAB_comm]
    exact pminK_le part P H i₁ i₂ (Ne.symm (mem_filter.1 hjj).2)
  · refine le_inf' _ _ fun jj hjj => ?_
    rw [BKLOT.eAB_comm]
    exact pminK_le part P H i₂ i₁ (Ne.symm (mem_filter.1 hjj).2)

/-- **The excess multigraph.** -/
def excessK (k : ℕ) (H : Finset (Sym2 W)) : MGK k s := fun vu =>
  if vu.1.2 < vu.2.2 then
    BKLOT.eAB H (cellK part P vu.1) (cellK part P vu.2) - pminK part P H vu.1.1 vu.2.1
  else 0

theorem excessK_val {k : ℕ} (H : Finset (Sym2 W)) {v u : KV k s} (h : v.2 ≠ u.2) :
    (excessK part P k H).val v u =
      BKLOT.eAB H (cellK part P v) (cellK part P u) - pminK part P H v.1 u.1 := by
  unfold MGK.val excessK
  rcases lt_or_gt_of_ne h with hlt | hlt
  · simp only [if_pos hlt]
  · simp only [if_neg (not_lt.2 hlt.le), if_pos hlt]
    rw [BKLOT.eAB_comm, pminK_comm]

/-- **Proposition 10.3, divisibility.** -/
theorem excessK_divisible {k : ℕ} (H : Finset (Sym2 W))
    (hcover : ∀ j : Fin (s + 2), cls part univ j = (range k).biUnion fun i => cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hdiv : ∀ v, ∀ j j', j ≠ part v → j' ≠ part v →
      BKLOT.dg H v (cls part univ j) = BKLOT.dg H v (cls part univ j')) :
    (excessK part P k H).Divisible := by
  intro v j j' hj hj'
  unfold MGK.deg
  rw [Fintype.sum_congr _ _ fun i => excessK_val part P H (u := (i, j)) (Ne.symm hj),
    Fintype.sum_congr _ _ fun i => excessK_val part P H (u := (i, j')) (Ne.symm hj')]
  have hle : ∀ (j : Fin (s + 2)), j ≠ v.2 → ∀ i : Fin k,
      pminK part P H v.1 i ≤ BKLOT.eAB H (cellK part P v) (cellK part P (i, j)) :=
    fun j hj i => pminK_le part P H v.1 i (Ne.symm hj)
  rw [sum_tsub_distrib _ fun i _ => hle j hj i, sum_tsub_distrib _ fun i _ => hle j' hj' i]
  congr 1
  have hsum : ∀ j : Fin (s + 2),
      ∑ i : Fin k, BKLOT.eAB H (cellK part P v) (cellK part P ((i, j) : KV k s)) =
        ∑ a ∈ cellK part P v, BKLOT.dg H a (cls part univ j) := by
    intro j
    simp_rw [BKLOT.eAB_eq_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [hcover j]
    unfold BKLOT.dg
    rw [show BKLOT.nbIn H a ((range k).biUnion fun i => cls part (P i) j) =
      (range k).biUnion fun i => BKLOT.nbIn H a (cls part (P i) j) by
        ext z; simp only [BKLOT.mem_nbIn, mem_biUnion]; tauto]
    rw [card_biUnion]
    · rw [← Fin.sum_univ_eq_sum_range (fun i => #(BKLOT.nbIn H a (cls part (P i) j)))]
      rfl
    · intro i hi i' hi' hne
      exact (hdisjP i (mem_range.1 hi) i' (mem_range.1 hi') hne).mono
        ((BKLOT.nbIn_subset _ _ _).trans (cls_subset _ _ _))
        ((BKLOT.nbIn_subset _ _ _).trans (cls_subset _ _ _))
  rw [hsum j, hsum j']
  refine sum_congr rfl fun a ha => ?_
  have hpa : part a = v.2 := part_of_mem_cls ha
  exact hdiv a j j' (hpa ▸ hj) (hpa ▸ hj')

theorem exists_third (hs : 1 ≤ s) (a b : Fin (s + 2)) : ∃ z : Fin (s + 2), z ≠ a ∧ z ≠ b := by
  by_contra h
  push Not at h
  have hsub : (univ : Finset (Fin (s + 2))) ⊆ {a, b} := fun z _ => by
    rw [mem_insert, mem_singleton]
    by_cases hz : z = a
    · exact Or.inl hz
    · exact Or.inr (h z hz)
  have h1 := card_le_card hsub
  rw [card_univ, Fintype.card_fin] at h1
  have h2 : #({a, b} : Finset (Fin (s + 2))) ≤ 2 := card_le_two
  omega

/-- **(10.1) and (10.2)** for `K_r`. -/
theorem excessK_le {k : ℕ} (hs : 1 ≤ s) (H : Finset (Sym2 W)) {D c : ℕ}
    (hcell : ∀ v : KV k s, #(cellK part P v) ≤ c)
    (hP2 : ∀ (i : Fin k) (v : W) (j j' : Fin (s + 2)), j ≠ part v → j' ≠ part v →
      BKLOT.dg H v (cls part (P i) j) ≤ BKLOT.dg H v (cls part (P i) j') + D)
    (e : KV k s × KV k s) : excessK part P k H e ≤ 3 * (D * c) := by
  obtain ⟨v, u⟩ := e
  unfold excessK
  split_ifs with h
  swap
  · exact Nat.zero_le _
  have hstep : ∀ (i₁ i₂ : Fin k) (x y y' : Fin (s + 2)), y ≠ x → y' ≠ x →
      BKLOT.eAB H (cls part (P i₁) x) (cls part (P i₂) y) ≤
        BKLOT.eAB H (cls part (P i₁) x) (cls part (P i₂) y') + D * c := by
    intro i₁ i₂ x y y' hy hy'
    refine BKLOT.eAB_le_of_dg (hcell (i₁, x)) fun a ha => ?_
    have hpa : part a = x := part_of_mem_cls ha
    exact hP2 i₂ a y y' (hpa ▸ hy) (hpa ▸ hy')
  obtain ⟨jj, hjj, hmin⟩ := exists_mem_eq_inf'
    (s := (univ : Finset (Fin (s + 2) × Fin (s + 2))).filter fun jj => jj.1 ≠ jj.2)
    ⟨(0, 1), by simp⟩
    (fun jj => BKLOT.eAB H (cls part (P v.1) jj.1) (cls part (P u.1) jj.2))
  have hjj' : jj.1 ≠ jj.2 := (mem_filter.1 hjj).2
  obtain ⟨z, hz1, hz2⟩ := exists_third hs v.2 jj.1
  have h1 := hstep v.1 u.1 v.2 u.2 z h.ne' hz1
  have h2 := hstep u.1 v.1 z v.2 jj.1 (Ne.symm hz1) (Ne.symm hz2)
  have h3 := hstep v.1 u.1 jj.1 z jj.2 hz2 (Ne.symm hjj')
  rw [BKLOT.eAB_comm H (cls part (P u.1) z), BKLOT.eAB_comm H (cls part (P u.1) z)] at h2
  have hp : pminK part P H v.1 u.1 =
      BKLOT.eAB H (cls part (P v.1) jj.1) (cls part (P u.1) jj.2) := hmin
  show BKLOT.eAB H (cls part (P v.1) v.2) (cls part (P u.1) u.2) - pminK part P H v.1 u.1 ≤
    3 * (D * c)
  rw [hp]
  generalize D * c = M at *
  omega

/-- **Proposition 10.3 for `K_r`.** -/
theorem excessK_decomp {k : ℕ} (hs : 1 ≤ s) (H : Finset (Sym2 W)) {D c : ℕ}
    (hcover : ∀ j : Fin (s + 2), cls part univ j = (range k).biUnion fun i => cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hdiv : ∀ v, ∀ j j', j ≠ part v → j' ≠ part v →
      BKLOT.dg H v (cls part univ j) = BKLOT.dg H v (cls part univ j'))
    (hcell : ∀ v : KV k s, #(cellK part P v) ≤ c)
    (hP2 : ∀ (i : Fin k) (v : W) (j j' : Fin (s + 2)), j ≠ part v → j' ≠ part v →
      BKLOT.dg H v (cls part (P i) j) ≤ BKLOT.dg H v (cls part (P i) j') + D) :
    ∃ L : List (MGK k s), (∀ I ∈ L, I.Irreducible) ∧ L.sum = excessK part P k H ∧
      L.length ≤ (s + 2) ^ 2 * k ^ 2 * (3 * (D * c)) := by
  obtain ⟨L, hL, hsum⟩ := MGK.exists_decomp _ (excessK_divisible part P H hcover hdisjP hdiv)
  refine ⟨L, hL, hsum, (MGK.length_le_total hL).trans ?_⟩
  rw [hsum]
  unfold MGK.total
  calc ∑ e, excessK part P k H e ≤ (univ : Finset (KV k s × KV k s)).card • (3 * (D * c)) :=
        sum_le_card_nsmul _ _ _ fun e _ => excessK_le part P hs H hcell hP2 e
    _ = (s + 2) ^ 2 * k ^ 2 * (3 * (D * c)) := by
        rw [smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]
        ring

end BKLOTGen.Bal
