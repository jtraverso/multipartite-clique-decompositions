/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.FrameKr

/-!
# The types of the edges of a `K_r`-divisible graph are equally many

For an `r`-partite `K_r`-divisible edge set `G`, the number `ncnt i j` of edges between the classes
`i` and `j` is, by double counting, the sum over the vertices `x` of class `i` of their numbers of
neighbours in class `j` (`ncnt_eq_sum`); by divisibility this does not depend on `j ≠ i`
(`ncnt_eq_of_ne`), and by symmetry all `ncnt i j` (`i ≠ j`) are equal to `hcnt = ncnt 0 (r - 1)`
(`ncnt_eq_hcnt`). Hence the edges of each type can be enumerated onto `range hcnt`
(`exists_idx`), which is what `M_h` needs (with `h = hcnt = e(G) / C(r, 2)`).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

/-- Division with remainder is injective. -/
lemma mul_add_inj_of_lt {m k k' a a' : ℕ} (ha : a < m) (ha' : a' < m)
    (h : m * k + a = m * k' + a') : k = k' ∧ a = a' := by
  have hm : 0 < m := by omega
  have h1 : (m * k + a) / m = k := by rw [Nat.mul_add_div hm, Nat.div_eq_of_lt ha, add_zero]
  have h2 : (m * k' + a') / m = k' := by rw [Nat.mul_add_div hm, Nat.div_eq_of_lt ha', add_zero]
  have h3 : (m * k + a) % m = a := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  have h4 : (m * k' + a') % m = a' := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha']
  exact ⟨by rw [← h1, h, h2], by rw [← h3, h, h4]⟩

namespace KEInput

variable {t : ℕ} (J : KEInput t)

/-- The neighbours of `x` in the class `j`. -/
def nbG (x : ℕ) (j : Fin (t + 1)) : Finset ℕ :=
  (supp J.G).filter fun y => s(x, y) ∈ J.G ∧ J.c y = j

/-- The number of edges between the classes `i` and `j`. -/
def ncnt (i j : Fin (t + 1)) : ℕ := #(J.G.filter fun e => J.typ e = (min i j, max i j))

/-- The common number of edges of each type. -/
def hcnt : ℕ := J.ncnt 0 (Fin.last t)

variable {J}

lemma typ_mk (x y : ℕ) : J.typ s(x, y) = (min (J.c x) (J.c y), max (J.c x) (J.c y)) := by
  unfold typ
  rw [emin_mk, emax_mk]
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, min_comm (J.c y), max_comm (J.c y)]

lemma ncnt_comm (i j : Fin (t + 1)) : J.ncnt i j = J.ncnt j i := by
  unfold ncnt
  rw [min_comm, max_comm]

lemma minmax_eq_iff {a b i j : Fin (t + 1)} (hab : a ≠ b) (hij : i ≠ j)
    (h : (min a b, max a b) = (min i j, max i j)) : (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  simp only [Prod.mk.injEq] at h
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hij with h2 | h2
  · rw [min_eq_left h1.le, max_eq_right h1.le, min_eq_left h2.le, max_eq_right h2.le] at h
    exact Or.inl h
  · rw [min_eq_left h1.le, max_eq_right h1.le, min_eq_right h2.le, max_eq_left h2.le] at h
    exact Or.inr h
  · rw [min_eq_right h1.le, max_eq_left h1.le, min_eq_left h2.le, max_eq_right h2.le] at h
    exact Or.inr ⟨h.2, h.1⟩
  · rw [min_eq_right h1.le, max_eq_left h1.le, min_eq_right h2.le, max_eq_left h2.le] at h
    exact Or.inl ⟨h.2, h.1⟩

lemma ncnt_eq_sum (hv : J.EValid) {i j : Fin (t + 1)} (hij : i ≠ j) :
    J.ncnt i j = ∑ x ∈ (supp J.G).filter (fun x => J.c x = i), #(J.nbG x j) := by
  classical
  unfold ncnt
  rw [← card_sigma]
  symm
  refine card_bij (fun a _ => s(a.1, a.2)) ?_ ?_ ?_
  · rintro ⟨x, y⟩ ha
    simp only [mem_sigma, mem_filter, nbG] at ha
    obtain ⟨⟨-, hx⟩, -, hxy, hy⟩ := ha
    exact mem_filter.2 ⟨hxy, by rw [typ_mk, hx, hy]⟩
  · rintro ⟨x, y⟩ ha ⟨x', y'⟩ ha' h
    simp only [mem_sigma, mem_filter, nbG] at ha ha'
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (ha.1.2.symm.trans ha'.2.2.2) hij
  · intro e he
    obtain ⟨heG, het⟩ := mem_filter.1 he
    induction e using Sym2.ind with
    | _ p q =>
      have hp : p ∈ supp J.G := mem_supp.2 ⟨_, heG, Sym2.mem_mk_left _ _⟩
      have hq : q ∈ supp J.G := mem_supp.2 ⟨_, heG, Sym2.mem_mk_right _ _⟩
      have heG' : s(q, p) ∈ J.G := by rwa [Sym2.eq_swap]
      rw [typ_mk] at het
      rcases minmax_eq_iff (hv.cross p q heG) hij het with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨p, q⟩, by simp [nbG, hp, hq, heG, h1, h2], rfl⟩
      · exact ⟨⟨q, p⟩, by simp [nbG, hp, hq, heG', h1, h2], Sym2.eq_swap⟩

variable (hv : J.KValid)
include hv

lemma ncnt_eq_of_ne {i j j' : Fin (t + 1)} (hj : j ≠ i) (hj' : j' ≠ i) :
    J.ncnt i j = J.ncnt i j' := by
  rw [ncnt_eq_sum hv.toEValid hj.symm, ncnt_eq_sum hv.toEValid hj'.symm]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hxs, hxc⟩ := mem_filter.1 hx
  have hj1 : j ≠ J.c x := by rw [hxc]; exact hj
  have hj1' : j' ≠ J.c x := by rw [hxc]; exact hj'
  unfold nbG
  rw [← card_edges_cls hj1, ← card_edges_cls hj1']
  exact hv.div x hxs j j' hj1 hj1'

lemma ncnt_eq_hcnt (ht : 1 ≤ t) {i j : Fin (t + 1)} (hij : i ≠ j) : J.ncnt i j = J.hcnt := by
  have hl : Fin.last t ≠ 0 := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_last, Fin.val_zero] at this
    omega
  unfold hcnt
  by_cases hi : i = 0
  · subst hi
    exact ncnt_eq_of_ne hv hij.symm hl
  · rw [ncnt_eq_of_ne hv hij.symm (Ne.symm hi), ncnt_comm]
    exact ncnt_eq_of_ne hv hi hl

/-- **The types of edges are equally many.** -/
theorem card_typ_eq (ht : 1 ≤ t) {p : Fin (t + 1) × Fin (t + 1)} (hp : p ∈ typs t) :
    #(J.G.filter fun e => J.typ e = p) = J.hcnt := by
  obtain ⟨a, b⟩ := p
  have hlt : a < b := (mem_filter.1 hp).2
  have h := ncnt_eq_hcnt hv ht hlt.ne
  unfold ncnt at h
  rwa [min_eq_left hlt.le, max_eq_right hlt.le] at h

/-- **An enumeration of the edges of each type onto `range hcnt`.** -/
theorem exists_idx (ht : 1 ≤ t) : ∃ idx : Sym2 ℕ → ℕ, (∀ e ∈ J.G, idx e < J.hcnt) ∧
    (∀ e ∈ J.G, ∀ e' ∈ J.G, J.typ e = J.typ e' → idx e = idx e' → e = e') ∧
    (∀ p ∈ typs t, ∀ k < J.hcnt, ∃ e ∈ J.G, J.typ e = p ∧ idx e = k) := by
  classical
  let eqv : ∀ p, p ∈ typs t → J.G.filter (fun e => J.typ e = p) ≃ Fin J.hcnt := fun p hp =>
    (J.G.filter fun e => J.typ e = p).equivFinOfCardEq (card_typ_eq hv ht hp)
  let idx : Sym2 ℕ → ℕ := fun e =>
    if he : e ∈ J.G then
      (eqv (J.typ e) (typ_mem hv.toEValid he) ⟨e, mem_filter.2 ⟨he, rfl⟩⟩ : ℕ)
    else 0
  have spec : ∀ e (he : e ∈ J.G) p (hp : p ∈ typs t) (hep : J.typ e = p),
      idx e = eqv p hp ⟨e, mem_filter.2 ⟨he, hep⟩⟩ := by
    intro e he p hp hep
    subst hep
    simp only [idx, he, ↓reduceDIte]
  refine ⟨idx, fun e he => ?_, fun e he e' he' hte hi => ?_, fun p hp k hk => ?_⟩
  · rw [spec e he _ (typ_mem hv.toEValid he) rfl]
    exact Fin.isLt _
  · rw [spec e he _ (typ_mem hv.toEValid he) rfl,
      spec e' he' _ (typ_mem hv.toEValid he) hte.symm] at hi
    exact congrArg Subtype.val ((eqv (J.typ e) (typ_mem hv.toEValid he)).injective (Fin.ext hi))
  · obtain ⟨⟨e, he⟩, hk'⟩ := (eqv p hp).surjective ⟨k, hk⟩
    obtain ⟨heG, het⟩ := mem_filter.1 he
    refine ⟨e, heG, het, ?_⟩
    rw [spec e heG p hp het, hk']

end KEInput

end BKLOTGen
