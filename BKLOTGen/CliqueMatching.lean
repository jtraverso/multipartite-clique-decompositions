/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Perfect `K_t`-matchings in dense balanced `t`-partite graphs (iterated Hall)

Let `W 0, …, W (t-1)` be sets of `m` vertices of a graph `G` such that every vertex of a set
`W i` has at most `s` non-neighbours in every other set `W j`. If `2 (t - 1) s ≤ m`, then the
`W i` can be partitioned into `m` transversal cliques: there are `f p i ∈ W i` (`p < m`), injective
in `p` for every `i`, with `f p i` adjacent to `f p j` for `i ≠ j`.

The cliques are built one class at a time. Given cliques on the first `k` classes, Hall's theorem
matches them to the vertices of the next class `W k`: a partial clique has at least `m - k s`
common neighbours in `W k`, and a vertex of `W k` is a common neighbour of all but at most `k s`
partial cliques, so Hall's condition holds as soon as `2 k s ≤ m`.

This replaces, for dense graphs (density `1 - 1/(2(t-1))`), the multipartite Hajnal–Szemerédi
theorem (Theorem 6.2 of Barber–Kühn–Lo–Osthus–Taylor) in the constructions of transformers and in
the cover-down lemma (see `PLAN_THEOREM_1_1.md`).
-/

@[expose] public section

open Finset

namespace BKLOTGen

variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- Cliques `f p` on the first `k` classes: `f p i ∈ W i`, injective in `p`, and adjacent in
different classes. -/
def IsPartialCliqueMatching {t m k : ℕ} (W : Fin t → Finset α) (hk : k ≤ t)
    (f : Fin m → Fin k → α) : Prop :=
  (∀ p i, f p i ∈ W (Fin.castLE hk i)) ∧ (∀ i, Function.Injective fun p => f p i) ∧
    ∀ p i j, i ≠ j → G.Adj (f p i) (f p j)

variable {G}

/-- The partial cliques that miss a given vertex `y` are at most `k s`. -/
lemma card_bad_le {t m k s : ℕ} {W : Fin t → Finset α} {hk : k ≤ t} {f : Fin m → Fin k → α}
    (hf : IsPartialCliqueMatching G W hk f) (y : α)
    (hy : ∀ i : Fin k, #{x ∈ W (Fin.castLE hk i) | ¬ G.Adj y x} ≤ s) :
    #({p | ∃ i, ¬ G.Adj (f p i) y} : Finset (Fin m)) ≤ k * s := by
  have hsub : ({p | ∃ i, ¬ G.Adj (f p i) y} : Finset (Fin m)) ⊆
      (univ : Finset (Fin k)).biUnion fun i => ({p | ¬ G.Adj (f p i) y} : Finset (Fin m)) := by
    intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    obtain ⟨i, hi⟩ := hp
    exact mem_biUnion.2 ⟨i, mem_univ _, by simpa using hi⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ i : Fin k, #({p | ¬ G.Adj (f p i) y} : Finset (Fin m)) ≤ ∑ _i : Fin k, s := by
        refine sum_le_sum fun i _ => le_trans ?_ (hy i)
        refine card_le_card_of_injOn (fun p => f p i) (fun p hp => ?_)
          (fun p _ q _ h => hf.2.1 i h)
        rw [mem_coe, mem_filter] at hp
        rw [mem_coe, mem_filter]
        exact ⟨hf.1 p i, fun h => hp.2 h.symm⟩
    _ = k * s := by simp

/-- A partial clique has at least `m - k s` common neighbours in a further class. -/
lemma card_good_ge {t m k s : ℕ} {W : Fin t → Finset α} {hk : k ≤ t} {f : Fin m → Fin k → α}
    (hf : IsPartialCliqueMatching G W hk f) (K : Fin t) (hK : k ≤ (K : ℕ))
    (hs : ∀ i j : Fin t, i ≠ j → ∀ v ∈ W i, #{y ∈ W j | ¬ G.Adj v y} ≤ s) (p : Fin m) :
    #(W K) ≤ #{y ∈ W K | ∀ i, G.Adj (f p i) y} + k * s := by
  have hsplit := card_filter_add_card_filter_not (s := W K)
    (fun y => ∀ i, G.Adj (f p i) y)
  have hbad : #{y ∈ W K | ¬ ∀ i, G.Adj (f p i) y} ≤ k * s := by
    have hsub : ({y ∈ W K | ¬ ∀ i, G.Adj (f p i) y} : Finset α) ⊆
        (univ : Finset (Fin k)).biUnion fun i => ({y ∈ W K | ¬ G.Adj (f p i) y} : Finset α) := by
      intro y hy
      simp only [mem_filter, not_forall] at hy
      obtain ⟨hyK, i, hi⟩ := hy
      exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨hyK, hi⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ i : Fin k, #({y ∈ W K | ¬ G.Adj (f p i) y} : Finset α) ≤ ∑ _i : Fin k, s := by
          refine sum_le_sum fun i _ => hs _ _ ?_ _ (hf.1 p i)
          intro h
          have := congrArg Fin.val h
          have := i.isLt
          simp only [Fin.coe_castLE] at *
          omega
      _ = k * s := by simp
  omega

/-- One step: extend the partial cliques by the class `⟨k, hk⟩`. -/
lemma partial_step {t m k s : ℕ} {W : Fin t → Finset α} (hW : ∀ i, #(W i) = m)
    (hs : ∀ i j : Fin t, i ≠ j → ∀ v ∈ W i, #{y ∈ W j | ¬ G.Adj v y} ≤ s)
    (hk : k < t) (hm : 2 * k * s ≤ m) {f : Fin m → Fin k → α}
    (hf : IsPartialCliqueMatching G W hk.le f) :
    ∃ f' : Fin m → Fin (k + 1) → α, IsPartialCliqueMatching G W hk f' := by
  have hks : k * s + k * s ≤ m := by rw [mul_assoc, two_mul] at hm; exact hm
  set K : Fin t := ⟨k, hk⟩ with hKdef
  let T : Fin m → Finset α := fun p => {y ∈ W K | ∀ i, G.Adj (f p i) y}
  have hT : ∀ p, m - k * s ≤ #({y ∈ W K | ∀ i, G.Adj (f p i) y} : Finset α) := by
    intro p
    have := card_good_ge hf K le_rfl hs p
    rw [hW K] at this
    omega
  -- Hall's condition
  have hall : ∀ A : Finset (Fin m), #A ≤ #(A.biUnion T) := by
    intro A
    by_cases hA : #A ≤ m - k * s
    · rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · simp
      · exact hA.trans ((hT p).trans (card_le_card (subset_biUnion_of_mem T hp)))
    · push_neg at hA
      have hsub : W K ⊆ A.biUnion T := by
        intro y hy
        have hbad := card_bad_le hf y (fun i => hs K _ (by
          intro h
          have := congrArg Fin.val h
          have := i.isLt
          simp only [hKdef, Fin.coe_castLE] at *
          omega) y hy)
        obtain ⟨p, hpA, hpB⟩ := exists_mem_notMem_of_card_lt_card
          (s := ({p | ∃ i, ¬ G.Adj (f p i) y} : Finset (Fin m))) (t := A) (by omega)
        simp only [mem_filter, mem_univ, true_and, not_exists, not_not] at hpB
        exact mem_biUnion.2 ⟨p, hpA, mem_filter.2 ⟨hy, hpB⟩⟩
      have hAm : #A ≤ m := by
        have := card_le_univ A
        simpa using this
      calc #A ≤ m := hAm
        _ = #(W K) := (hW K).symm
        _ ≤ #(A.biUnion T) := card_le_card hsub
  obtain ⟨g, hginj, hgT⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).1 hall
  have hgW : ∀ p, g p ∈ W K := fun p => (mem_filter.1 (hgT p)).1
  have hgA : ∀ p i, G.Adj (f p i) (g p) := fun p => (mem_filter.1 (hgT p)).2
  refine ⟨fun p => Fin.snoc (α := fun _ => α) (f p) (g p), ?_, ?_, ?_⟩
  · intro p i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · dsimp only
      rw [Fin.snoc_castSucc]
      exact hf.1 p j
    · dsimp only
      rw [Fin.snoc_last]
      exact hgW p
  · intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · intro p q h
      simp only [Fin.snoc_castSucc] at h
      exact hf.2.1 j h
    · intro p q h
      simp only [Fin.snoc_last] at h
      exact hginj h
  · intro p i j hij
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]
      exact hf.2.2 p i' j' (fun h => hij (by rw [h]))
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact hgA p i'
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact (hgA p j').symm
    · exact absurd rfl hij

/-- Partial cliques on the first `k` classes exist for every `k ≤ t` with `2 (k - 1) s ≤ m`. -/
lemma exists_partial {t m s : ℕ} {W : Fin t → Finset α} (hW : ∀ i, #(W i) = m)
    (hs : ∀ i j : Fin t, i ≠ j → ∀ v ∈ W i, #{y ∈ W j | ¬ G.Adj v y} ≤ s) :
    ∀ k (hk : k ≤ t), 2 * (k - 1) * s ≤ m →
      ∃ f : Fin m → Fin k → α, IsPartialCliqueMatching G W hk f := by
  intro k
  induction k with
  | zero =>
    intro hk _
    exact ⟨fun _ i => i.elim0, fun _ i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
  | succ k ih =>
    intro hk hm
    have hm' : 2 * (k - 1) * s ≤ m := le_trans (by
      apply Nat.mul_le_mul_right; omega) hm
    obtain ⟨f, hf⟩ := ih (by omega) hm'
    exact partial_step hW hs (by omega) (by simpa using hm) hf

/-- **Perfect `K_t`-matchings** (iterated Hall): if every vertex of every `W i` (`|W i| = m`) has
at most `s` non-neighbours in every other `W j` and `2 (t - 1) s ≤ m`, the `W i` are partitioned
into `m` transversal cliques. -/
theorem exists_perfect_clique_matching {t m s : ℕ} (W : Fin t → Finset α) (hW : ∀ i, #(W i) = m)
    (hs : ∀ i j : Fin t, i ≠ j → ∀ v ∈ W i, #{y ∈ W j | ¬ G.Adj v y} ≤ s)
    (hm : 2 * (t - 1) * s ≤ m) :
    ∃ f : Fin m → Fin t → α, (∀ p i, f p i ∈ W i) ∧ (∀ i, Function.Injective fun p => f p i) ∧
      ∀ p i j, i ≠ j → G.Adj (f p i) (f p j) := by
  obtain ⟨f, h1, h2, h3⟩ := exists_partial hW hs t le_rfl hm
  exact ⟨f, fun p i => h1 p i, h2, h3⟩

/-- In a perfect `K_t`-matching every vertex of every `W i` lies in exactly one clique. -/
lemma perfect_clique_matching_surj {t m : ℕ} {W : Fin t → Finset α} (hW : ∀ i, #(W i) = m)
    {f : Fin m → Fin t → α} (h1 : ∀ p i, f p i ∈ W i) (h2 : ∀ i, Function.Injective fun p => f p i)
    (i : Fin t) {y : α} (hy : y ∈ W i) : ∃ p, f p i = y := by
  have himg : (univ : Finset (Fin m)).image (fun p => f p i) = W i := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨p, -, rfl⟩ := mem_image.1 hx
      exact h1 p i
    · rw [card_image_of_injective _ (h2 i), card_univ, Fintype.card_fin, hW i]
  rw [← himg] at hy
  obtain ⟨p, -, hp⟩ := mem_image.1 hy
  exact ⟨p, hp⟩

end BKLOTGen
