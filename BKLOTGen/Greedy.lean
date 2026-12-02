/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# The greedy extension of Section 3.2

Partial cliques of an `r`-partite graph with parts `ι × Fin n` (one vertex per part) are encoded
as partial maps `g c : ι → Option (Fin n)`, one for each cell `c` of a finite set `C`. Two of them
are edge-disjoint when they agree (on defined coordinates) in at most one part (`Agree`). The
usage of a vertex `(a, x)` is the number of cells `c ∈ C` with `g c a = some x`.

`greedy`: if all usages are at most `θ` and `|C| + θ (|ι| - 1) (θ - 1) < θ n`, then every missing
coordinate can be filled, one at a time, by a vertex of usage `< θ` that creates no common edge
with another cell (as in the proof of Theorem 1.4 of the article). All usages stay at most `θ`.
-/

@[expose] public section

open Finset

namespace BKLOTGen

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Number of cells of `C` using the vertex `(a, x)`. -/
def use (C : Finset κ) (g : κ → ι → Option (Fin n)) (a : ι) (x : Fin n) : ℕ :=
  #{c ∈ C | g c a = some x}

/-- The set of parts where `g c` is defined and agrees with `g c'`. -/
def agreeSet (g : κ → ι → Option (Fin n)) (c c' : κ) : Finset ι :=
  {a | (g c a).isSome ∧ g c a = g c' a}

lemma agreeSet_comm (g : κ → ι → Option (Fin n)) (c c' : κ) :
    agreeSet g c c' = agreeSet g c' c := by
  ext a
  simp only [agreeSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2 ▸ h1, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2 ▸ h1, h2.symm⟩

/-- Distinct cells share at most one vertex. -/
def Agree (C : Finset κ) (g : κ → ι → Option (Fin n)) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → #(agreeSet g c c') ≤ 1

/-- `g` extends `g₀`. -/
def Ext (g₀ g : κ → ι → Option (Fin n)) : Prop :=
  ∀ c a x, g₀ c a = some x → g c a = some x

lemma Ext.refl (g : κ → ι → Option (Fin n)) : Ext g g := fun _ _ _ h => h

lemma Ext.trans {g₀ g₁ g₂ : κ → ι → Option (Fin n)} (h₁ : Ext g₀ g₁) (h₂ : Ext g₁ g₂) :
    Ext g₀ g₂ := fun c a x h => h₂ c a x (h₁ c a x h)

/-- The missing coordinates of the cells of `C`. -/
def holes (C : Finset κ) (g : κ → ι → Option (Fin n)) : Finset (κ × ι) :=
  (C ×ˢ univ).filter fun p => g p.1 p.2 = none

/-- The single-coordinate update. -/
def upd (g : κ → ι → Option (Fin n)) (c : κ) (j : ι) (x : Fin n) : κ → ι → Option (Fin n) :=
  fun c₁ a => if c₁ = c ∧ a = j then some x else g c₁ a

lemma upd_of_ne {g : κ → ι → Option (Fin n)} {c c₁ : κ} {j a : ι} {x : Fin n}
    (h : ¬ (c₁ = c ∧ a = j)) : upd g c j x c₁ a = g c₁ a := by
  simp [upd, h]

lemma sum_use_le (C : Finset κ) (g : κ → ι → Option (Fin n)) (j : ι) :
    ∑ x, use C g j x ≤ #C := by
  unfold use
  calc ∑ x : Fin n, #{c ∈ C | g c j = some x}
      = ∑ x : Fin n, ∑ c ∈ C, if g c j = some x then 1 else 0 := by
        simp only [card_filter]
    _ = ∑ c ∈ C, ∑ x : Fin n, if g c j = some x then 1 else 0 := sum_comm
    _ ≤ ∑ _c ∈ C, 1 := sum_le_sum fun c _ => by
        rw [← card_filter]
        refine card_le_one.2 fun a ha b hb => ?_
        simp only [mem_filter, mem_univ, true_and] at ha hb
        rw [ha] at hb
        exact Option.some.inj hb
    _ = #C := by simp

/-- The number of vertices of large usage. -/
lemma card_big_le (C : Finset κ) (g : κ → ι → Option (Fin n)) (j : ι) (θ : ℕ) :
    θ * #{x | θ ≤ use C g j x} ≤ #C := by
  calc θ * #{x | θ ≤ use C g j x} = ∑ x ∈ ({x | θ ≤ use C g j x} : Finset _), θ := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ ({x | θ ≤ use C g j x} : Finset _), use C g j x :=
        sum_le_sum fun x hx => (mem_filter.1 hx).2
    _ ≤ ∑ x, use C g j x := sum_le_sum_of_subset (subset_univ _)
    _ ≤ #C := sum_use_le C g j

/-- The conflicting vertices for filling coordinate `j` of `c`. -/
def conflicts (C : Finset κ) (g : κ → ι → Option (Fin n)) (c : κ) (j : ι) : Finset (Fin n) :=
  ({a | (g c a).isSome} : Finset ι).biUnion fun a =>
    ((C.erase c).filter fun c' => g c' a = g c a).biUnion fun c' => (g c' j).toFinset

lemma card_conflicts_le {C : Finset κ} {g : κ → ι → Option (Fin n)} {c : κ} {j : ι} {θ : ℕ}
    (hc : c ∈ C) (hj : g c j = none) (hU : ∀ a x, use C g a x ≤ θ) :
    #(conflicts C g c j) ≤ (Fintype.card ι - 1) * (θ - 1) := by
  unfold conflicts
  refine card_biUnion_le.trans ?_
  have hA : #({a | (g c a).isSome} : Finset ι) ≤ Fintype.card ι - 1 := by
    have : ({a | (g c a).isSome} : Finset ι) ⊆ univ.erase j := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      refine mem_erase.2 ⟨?_, mem_univ _⟩
      rintro rfl; simp [hj] at ha
    exact (card_le_card this).trans (by rw [card_erase_of_mem (mem_univ _), card_univ])
  calc ∑ a ∈ ({a | (g c a).isSome} : Finset ι),
        #(((C.erase c).filter fun c' => g c' a = g c a).biUnion fun c' => (g c' j).toFinset)
      ≤ ∑ _a ∈ ({a | (g c a).isSome} : Finset ι), (θ - 1) := by
        refine sum_le_sum fun a ha => ?_
        simp only [mem_filter, mem_univ, true_and] at ha
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ha
        refine card_biUnion_le.trans ?_
        refine (sum_le_sum fun c' _ => (show #(g c' j).toFinset ≤ 1 by
          rw [Option.card_toFinset]; cases g c' j <;> simp)).trans ?_
        rw [sum_const, smul_eq_mul, mul_one]
        have h1 : #((C.erase c).filter fun c' => g c' a = g c a) = use C g a y - 1 := by
          unfold use
          simp only [hy]
          rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨hc, hy⟩)]
        have := hU a y
        omega
    _ = #({a | (g c a).isSome} : Finset ι) * (θ - 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ (Fintype.card ι - 1) * (θ - 1) := Nat.mul_le_mul_right _ hA

/-- One greedy step. -/
lemma greedy_step {C : Finset κ} {g : κ → ι → Option (Fin n)} {θ : ℕ}
    (hA : Agree C g) (hU : ∀ a x, use C g a x ≤ θ)
    (hcount : #C + θ * ((Fintype.card ι - 1) * (θ - 1)) < θ * n)
    {c : κ} {j : ι} (hc : c ∈ C) (hj : g c j = none) :
    ∃ x : Fin n, Ext g (upd g c j x) ∧ Agree C (upd g c j x) ∧
      (∀ a y, use C (upd g c j x) a y ≤ θ) ∧
      holes C (upd g c j x) = (holes C g).erase (c, j) := by
  -- a good vertex
  have hbad : #(({x | θ ≤ use C g j x} : Finset (Fin n)) ∪ conflicts C g c j) < n := by
    have h1 := card_big_le C g j θ
    have h2 := card_conflicts_le hc hj hU
    have h3 := card_union_le ({x | θ ≤ use C g j x} : Finset (Fin n)) (conflicts C g c j)
    have h4 : θ * #(({x | θ ≤ use C g j x} : Finset (Fin n)) ∪ conflicts C g c j) < θ * n := by
      calc θ * #(({x | θ ≤ use C g j x} : Finset (Fin n)) ∪ conflicts C g c j)
          ≤ θ * (#({x | θ ≤ use C g j x} : Finset (Fin n)) + #(conflicts C g c j)) :=
            Nat.mul_le_mul_left _ h3
        _ = θ * #({x | θ ≤ use C g j x} : Finset (Fin n)) + θ * #(conflicts C g c j) := by ring
        _ ≤ #C + θ * ((Fintype.card ι - 1) * (θ - 1)) :=
            Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)
        _ < θ * n := hcount
    exact Nat.lt_of_mul_lt_mul_left h4
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card
    (t := univ) (s := ({x | θ ≤ use C g j x} : Finset (Fin n)) ∪ conflicts C g c j)
    (by rwa [card_univ, Fintype.card_fin])
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_le] at hx
  obtain ⟨hxu, hxc⟩ := hx
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · -- extension
    intro c₁ a y h
    by_cases h' : c₁ = c ∧ a = j
    · obtain ⟨rfl, rfl⟩ := h'; rw [hj] at h; cases h
    · rw [upd_of_ne h']; exact h
  · -- agreement
    have key : ∀ c' ∈ C, c' ≠ c → #(agreeSet (upd g c j x) c c') ≤ 1 := by
      intro c' hc' hne
      by_cases hcj : g c' j = some x
      · -- then `g c` agrees with `g c'` nowhere
        refine card_le_one.2 fun a ha b hb => ?_
        have hall : ∀ a ∈ agreeSet (upd g c j x) c c', a = j := by
          intro a ha
          by_contra haj
          simp only [agreeSet, mem_filter, mem_univ, true_and] at ha
          rw [upd_of_ne (fun h => haj h.2), upd_of_ne (fun h => hne h.1)] at ha
          apply hxc
          simp only [conflicts, mem_biUnion, mem_filter, mem_univ, true_and, mem_erase]
          exact ⟨a, ha.1, c', ⟨⟨hne, hc'⟩, ha.2.symm⟩, by simp [hcj]⟩
        rw [hall a ha, hall b hb]
      · refine le_trans (card_le_card fun a ha => ?_) (hA c hc c' hc' (Ne.symm hne))
        simp only [agreeSet, mem_filter, mem_univ, true_and] at ha ⊢
        by_cases haj : a = j
        · subst haj
          rw [show upd g c a x c a = some x by simp [upd],
            upd_of_ne (fun h => hne h.1)] at ha
          exact absurd ha.2.symm hcj
        · rwa [upd_of_ne (fun h => haj h.2), upd_of_ne (fun h => hne h.1)] at ha
    intro c₁ hc₁ c₂ hc₂ hne
    by_cases h1 : c₁ = c
    · subst h1; exact key c₂ hc₂ (Ne.symm hne)
    · by_cases h2 : c₂ = c
      · subst h2; rw [agreeSet_comm]; exact key c₁ hc₁ hne
      · have : agreeSet (upd g c j x) c₁ c₂ = agreeSet g c₁ c₂ := by
          ext a
          simp only [agreeSet, mem_filter, mem_univ, true_and]
          rw [upd_of_ne (fun h => h1 h.1), upd_of_ne (fun h => h2 h.1)]
        rw [this]; exact hA c₁ hc₁ c₂ hc₂ hne
  · -- usage
    intro a y
    by_cases hay : a = j ∧ y = x
    · obtain ⟨rfl, rfl⟩ := hay
      have hsub : ({c₁ ∈ C | upd g c a y c₁ a = some y} : Finset κ) ⊆
          insert c ({c₁ ∈ C | g c₁ a = some y} : Finset κ) := by
        intro c₁ h
        simp only [mem_filter] at h
        by_cases h1 : c₁ = c
        · exact mem_insert.2 (Or.inl h1)
        · rw [upd_of_ne (fun h => h1 h.1)] at h
          exact mem_insert_of_mem (mem_filter.2 h)
      unfold use
      refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
      have := hxu; unfold use at this; omega
    · refine le_trans (card_le_card fun c₁ h => ?_) (hU a y)
      simp only [mem_filter] at h ⊢
      refine ⟨h.1, ?_⟩
      by_cases h1 : c₁ = c ∧ a = j
      · obtain ⟨rfl, rfl⟩ := h1
        simp only [upd, and_self, if_true, Option.some.injEq] at h
        exact absurd ⟨rfl, h.2.symm⟩ hay
      · rw [upd_of_ne h1] at h; exact h.2
  · -- holes
    ext ⟨c₁, a⟩
    simp only [holes, mem_filter, mem_product, mem_univ, and_true, mem_erase, ne_eq,
      Prod.mk.injEq]
    by_cases h1 : c₁ = c ∧ a = j
    · obtain ⟨rfl, rfl⟩ := h1; simp [upd]
    · rw [upd_of_ne h1]; tauto

/-- **Greedy extension**: all missing coordinates can be filled. -/
theorem greedy (C : Finset κ) (θ : ℕ)
    (hcount : #C + θ * ((Fintype.card ι - 1) * (θ - 1)) < θ * n) :
    ∀ g : κ → ι → Option (Fin n), Agree C g → (∀ a x, use C g a x ≤ θ) →
      ∃ g', Ext g g' ∧ Agree C g' ∧ (∀ a x, use C g' a x ≤ θ) ∧
        ∀ c ∈ C, ∀ a, (g' c a).isSome := by
  intro g
  induction hN : #(holes C g) using Nat.strong_induction_on generalizing g with
  | _ N ih =>
    intro hA hU
    by_cases hh : (holes C g).Nonempty
    · obtain ⟨⟨c, j⟩, hcj⟩ := hh
      simp only [holes, mem_filter, mem_product, mem_univ, and_true] at hcj
      obtain ⟨x, hE, hA', hU', hH⟩ := greedy_step hA hU hcount hcj.1 hcj.2
      have hlt : #(holes C (upd g c j x)) < N := by
        rw [hH, ← hN]
        exact card_erase_lt_of_mem (by simp [holes, hcj.1, hcj.2])
      obtain ⟨g', hE', hA'', hU'', htot⟩ := ih _ hlt _ rfl hA' hU'
      exact ⟨g', hE.trans hE', hA'', hU'', htot⟩
    · refine ⟨g, Ext.refl g, hA, hU, fun c hc a => ?_⟩
      rw [not_nonempty_iff_eq_empty] at hh
      by_contra hs
      have : (c, a) ∈ holes C g := by
        simp only [holes, mem_filter, mem_product, mem_univ, and_true]
        exact ⟨hc, by simpa using hs⟩
      rw [hh] at this; simp at this

end BKLOTGen
