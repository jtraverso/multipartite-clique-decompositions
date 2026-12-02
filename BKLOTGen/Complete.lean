/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Counting

/-!
# From clique decompositions to mutually orthogonal Latin squares

The vertex set is `Fin r × Fin n` (part, label). A family `f c : Fin r → Fin n` (`c ∈ C`) of
transversal copies of `K_r`, pairwise sharing at most one vertex, leaves the `r`-partite complement
`compG C f`; every vertex `(a, x)` has `n - #{c ∈ C | f c a = x}` neighbours in each other part, so
`compG C f` is `K_r`-divisible. A `K_r`-decomposition of `compG C f` together with the family `f`
covers every pair of vertices in different parts exactly once (`blocks`), and such a covering of
`K_{k+2}(n)` is the same as `k` mutually orthogonal Latin squares (`mols_of_blocks`): parts
`0, …, k - 1` are the symbols of the `k` colours, part `k` the rows and part `k + 1` the columns.
-/

@[expose] public section

open SimpleGraph Finset

namespace BKLOTGen

variable {r n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The `r`-partite complement of the cliques `f c`, `c ∈ C`. -/
def compG (C : Finset κ) (f : κ → Fin r → Fin n) : SimpleGraph (Fin r × Fin n) where
  Adj u v := u.1 ≠ v.1 ∧ ∀ c ∈ C, ¬ (f c u.1 = u.2 ∧ f c v.1 = v.2)
  symm := ⟨fun u v h => ⟨h.1.symm, fun c hc h' => h.2 c hc ⟨h'.2, h'.1⟩⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

instance (C : Finset κ) (f : κ → Fin r → Fin n) : DecidableRel (compG C f).Adj := fun u v =>
  inferInstanceAs (Decidable (u.1 ≠ v.1 ∧ ∀ c ∈ C, ¬ (f c u.1 = u.2 ∧ f c v.1 = v.2)))

/-- Distinct cliques of the family share at most one vertex. -/
def FAgree (C : Finset κ) (f : κ → Fin r → Fin n) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ a b, a ≠ b → f c a = f c' a → f c b = f c' b → False

lemma compG_degTo {C : Finset κ} {f : κ → Fin r → Fin n} (hF : FAgree C f) (v : Fin r × Fin n)
    {b : Fin r} (hb : b ≠ v.1) :
    #({u : Fin r × Fin n | u.1 = b ∧ (compG C f).Adj v u} : Finset _) =
      n - #{c ∈ C | f c v.1 = v.2} := by
  let S := ({c ∈ C | f c v.1 = v.2} : Finset κ).image (f · b)
  have hSc : #S = #{c ∈ C | f c v.1 = v.2} := by
    refine card_image_of_injOn fun c hc c' hc' h => ?_
    rw [mem_coe, mem_filter] at hc hc'
    by_contra hne
    exact hF c hc.1 c' hc'.1 hne v.1 b (Ne.symm hb) (hc.2.trans hc'.2.symm) h
  have e1 : #({u : Fin r × Fin n | u.1 = b ∧ (compG C f).Adj v u} : Finset _) =
      #({y : Fin n | (compG C f).Adj v (b, y)} : Finset _) := by
    refine card_nbij' (fun u => u.2) (fun y => (b, y)) ?_ ?_ ?_ ?_
    · intro u hu
      rw [mem_coe, mem_filter] at hu
      rw [mem_coe, mem_filter]
      obtain ⟨-, hub, hadj⟩ := hu
      refine ⟨mem_univ _, ?_⟩
      have : u = (b, u.2) := Prod.ext hub rfl
      rw [← this]; exact hadj
    · intro y hy
      rw [mem_coe, mem_filter] at hy
      rw [mem_coe, mem_filter]
      exact ⟨mem_univ _, rfl, hy.2⟩
    · intro u hu
      rw [mem_coe, mem_filter] at hu
      exact Prod.ext hu.2.1.symm rfl
    · intro y _; rfl
  have e2 : ({y : Fin n | (compG C f).Adj v (b, y)} : Finset _) = univ \ S := by
    ext y
    rw [mem_filter, mem_sdiff, mem_image]
    constructor
    · rintro ⟨-, -, hall⟩
      refine ⟨mem_univ _, ?_⟩
      rintro ⟨c, hc, hcy⟩
      rw [mem_filter] at hc
      exact hall c hc.1 ⟨hc.2, hcy⟩
    · rintro ⟨-, hy⟩
      exact ⟨mem_univ _, Ne.symm hb, fun c hc h => hy ⟨c, mem_filter.2 ⟨hc, h.1⟩, h.2⟩⟩
  rw [e1, e2, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hSc]

lemma cast_sub_ge (n u U : ℕ) (h : u ≤ U) : (n : ℝ) - U ≤ ((n - u : ℕ) : ℝ) := by
  by_cases hu : u ≤ n
  · rw [Nat.cast_sub hu]; have : (u : ℝ) ≤ U := by exact_mod_cast h
    linarith
  · push_neg at hu
    have : (n : ℝ) < U := by exact_mod_cast hu.trans_le h
    have : (0 : ℝ) ≤ ((n - u : ℕ) : ℝ) := by positivity
    linarith

lemma compG_isDenseDivisible {C : Finset κ} {f : κ → Fin r → Fin n} (hF : FAgree C f) {U : ℕ}
    (hU : ∀ a x, #{c ∈ C | f c a = x} ≤ U) {δ : ℝ} (hδ : δ * n ≤ n - U) :
    IsDenseDivisible (compG C f) Prod.fst n δ := by
  refine ⟨fun u v h => h.1, fun v i j hi hj => ?_, fun i => ?_, fun v i hi => ?_⟩
  · unfold degTo
    have e : ∀ b, b ≠ v.1 → #({u : Fin r × Fin n | (compG C f).Adj v u ∧ u.1 = b} : Finset _) =
        n - #{c ∈ C | f c v.1 = v.2} := by
      intro b hb
      rw [← compG_degTo hF v hb]; congr 1; ext u; simp [and_comm]
    rw [e i hi, e j hj]
  · have : ({v : Fin r × Fin n | v.1 = i} : Finset _) = {i} ×ˢ univ := by ext ⟨a, x⟩; simp [eq_comm]
    rw [this, card_product, card_singleton, one_mul, card_univ, Fintype.card_fin]
  · rw [compG_degTo hF v hi]
    exact hδ.trans (cast_sub_ge n _ U (hU v.1 v.2))

/-- An `r`-clique of an `r`-partite graph on `Fin r × Fin n` has exactly one vertex in each part. -/
lemma clique_fiber_exists {G : SimpleGraph (Fin r × Fin n)} [DecidableRel G.Adj]
    {t : Finset (Fin r × Fin n)} (ht : t ∈ G.cliqueFinset r) (hpart : ∀ u v, G.Adj u v → u.1 ≠ v.1)
    (a : Fin r) : ∃ x, (a, x) ∈ t := by
  have hc := mem_cliqueFinset_iff.1 ht
  have hinj : Set.InjOn Prod.fst (t : Set (Fin r × Fin n)) := by
    intro u hu v hv h
    by_contra hne
    exact hpart u v (hc.1 hu hv hne) h
  have himg : t.image Prod.fst = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, hc.card_eq, Fintype.card_fin]
  have : a ∈ t.image Prod.fst := himg ▸ mem_univ a
  obtain ⟨⟨a', x⟩, hx, rfl⟩ := mem_image.1 this
  exact ⟨x, hx⟩

lemma clique_fiber_unique {G : SimpleGraph (Fin r × Fin n)} [DecidableRel G.Adj]
    {t : Finset (Fin r × Fin n)} (ht : t ∈ G.cliqueFinset r) (hpart : ∀ u v, G.Adj u v → u.1 ≠ v.1)
    {a : Fin r} {x y : Fin n} (hx : (a, x) ∈ t) (hy : (a, y) ∈ t) : x = y := by
  by_contra hne
  have hc := mem_cliqueFinset_iff.1 ht
  exact hpart _ _ (hc.1 hx hy (by simp [hne])) rfl

/-! ### Mutually orthogonal Latin squares from a covering by blocks -/

/-- Part of the symbols of colour `m`. -/
def symP {k : ℕ} (m : Fin k) : Fin (k + 2) := ⟨m, by omega⟩
/-- Part of the rows. -/
def rowP (k : ℕ) : Fin (k + 2) := ⟨k, by omega⟩
/-- Part of the columns. -/
def colP (k : ℕ) : Fin (k + 2) := ⟨k + 1, by omega⟩

lemma rowP_ne_colP (k : ℕ) : rowP k ≠ colP k := by simp [rowP, colP, Fin.ext_iff]
lemma symP_ne_rowP {k : ℕ} (m : Fin k) : symP m ≠ rowP k := by
  simp only [symP, rowP, ne_eq, Fin.mk.injEq]; omega
lemma symP_ne_colP {k : ℕ} (m : Fin k) : symP m ≠ colP k := by
  simp only [symP, colP, ne_eq, Fin.mk.injEq]; omega
lemma symP_inj {k : ℕ} {m m' : Fin k} (h : symP m = symP m') : m = m' := by
  simp only [symP, Fin.mk.injEq] at h; exact Fin.ext h

/-- A covering of the pairs of `K_{k+2}(n)` by blocks gives `k` mutually orthogonal Latin squares
containing every block. -/
theorem mols_of_blocks {k : ℕ} (Blk : (Fin (k + 2) → Fin n) → Prop)
    (hex : ∀ a b, a ≠ b → ∀ x y, ∃ β, Blk β ∧ β a = x ∧ β b = y)
    (huniq : ∀ a b, a ≠ b → ∀ β β', Blk β → Blk β' → β a = β' a → β b = β' b → β = β') :
    ∃ T : Fin k → Fin n → Fin n → Fin n, IsMOLS T ∧
      ∀ β, Blk β → ∀ m, T m (β (rowP k)) (β (colP k)) = β (symP m) := by
  choose B hB using hex (rowP k) (colP k) (rowP_ne_colP k)
  refine ⟨fun m i j => B i j (symP m), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro m i j j' h
    have := huniq (rowP k) (symP m) (symP_ne_rowP m).symm _ _ (hB i j).1 (hB i j').1
      ((hB i j).2.1.trans (hB i j').2.1.symm) h
    rw [← (hB i j).2.2, ← (hB i j').2.2, this]
  · intro m i i' j h
    have := huniq (colP k) (symP m) (symP_ne_colP m).symm _ _ (hB i j).1 (hB i' j).1
      ((hB i j).2.2.trans (hB i' j).2.2.symm) h
    rw [← (hB i j).2.1, ← (hB i' j).2.1, this]
  · intro m m' hm i j i' j' h h'
    have hne : symP m ≠ symP m' := fun e => hm (symP_inj e)
    have := huniq (symP m) (symP m') hne _ _ (hB i j).1 (hB i' j').1 h h'
    exact ⟨by rw [← (hB i j).2.1, ← (hB i' j').2.1, this],
      by rw [← (hB i j).2.2, ← (hB i' j').2.2, this]⟩
  · intro β hβ m
    have := huniq (rowP k) (colP k) (rowP_ne_colP k) _ _
      (hB (β (rowP k)) (β (colP k))).1 hβ
      (hB (β (rowP k)) (β (colP k))).2.1 (hB (β (rowP k)) (β (colP k))).2.2
    simp only [this]

/-- **Completion step**: a family of transversal cliques, pairwise sharing at most one vertex,
whose complement has a `K_{k+2}`-decomposition, extends to `k` mutually orthogonal Latin
squares. -/
theorem mols_of_decomp {k : ℕ} {C : Finset κ} {f : κ → Fin (k + 2) → Fin n} (hF : FAgree C f)
    {D : Finset (Finset (Fin (k + 2) × Fin n))} (hD : IsCliqueDecomp (k + 2) (compG C f) D) :
    ∃ T : Fin k → Fin n → Fin n → Fin n, IsMOLS T ∧
      ∀ c ∈ C, ∀ m, T m (f c (rowP k)) (f c (colP k)) = f c (symP m) := by
  obtain ⟨hDc, hDp, hDe⟩ := hD
  have hpart : ∀ u v, (compG C f).Adj u v → u.1 ≠ v.1 := fun _ _ h => h.1
  let Blk : (Fin (k + 2) → Fin n) → Prop := fun β =>
    (∃ c ∈ C, β = f c) ∨ ∃ t ∈ D, ∀ a, (a, β a) ∈ t
  have hex : ∀ a b, a ≠ b → ∀ x y, ∃ β, Blk β ∧ β a = x ∧ β b = y := by
    intro a b hab x y
    by_cases hc : ∃ c ∈ C, f c a = x ∧ f c b = y
    · obtain ⟨c, hc, h1, h2⟩ := hc
      exact ⟨f c, Or.inl ⟨c, hc, rfl⟩, h1, h2⟩
    · push_neg at hc
      have hadj : (compG C f).Adj (a, x) (b, y) := ⟨hab, fun c h h' => hc c h h'.1 h'.2⟩
      obtain ⟨t, htD, het⟩ := hDe s((a, x), (b, y)) (by rw [mem_edgeFinset]; exact hadj)
      rw [mem_edgesIn] at het
      have hxt : (a, x) ∈ t := het.2 _ (Sym2.mem_mk_left _ _)
      have hyt : (b, y) ∈ t := het.2 _ (Sym2.mem_mk_right _ _)
      choose β hβ using clique_fiber_exists (hDc htD) hpart
      exact ⟨β, Or.inr ⟨t, htD, hβ⟩, clique_fiber_unique (hDc htD) hpart (hβ a) hxt,
        clique_fiber_unique (hDc htD) hpart (hβ b) hyt⟩
  have huniq : ∀ a b, a ≠ b → ∀ β β', Blk β → Blk β' → β a = β' a → β b = β' b → β = β' := by
    intro a b hab β β' hβ hβ' h1 h2
    -- a block from the family and a block from the decomposition never share two vertices
    have mixed : ∀ c ∈ C, ∀ t ∈ D, ∀ γ : Fin (k + 2) → Fin n, (∀ a, (a, γ a) ∈ t) →
        f c a = γ a → f c b = γ b → False := by
      intro c hc t ht γ hγ e1 e2
      have hadj := (mem_cliqueFinset_iff.1 (hDc ht)).1 (hγ a) (hγ b) (by simp [hab])
      exact hadj.2 c hc ⟨e1, e2⟩
    rcases hβ with ⟨c, hc, rfl⟩ | ⟨t, ht, hγ⟩ <;> rcases hβ' with ⟨c', hc', rfl⟩ | ⟨t', ht', hγ'⟩
    · by_contra hne
      exact hF c hc c' hc' (fun e => hne (by rw [e])) a b hab h1 h2
    · exact (mixed c hc t' ht' β' hγ' h1 h2).elim
    · exact (mixed c' hc' t ht β hγ h1.symm h2.symm).elim
    · have htt : t = t' := by
        by_contra hne
        have hsub : ({(a, β a), (b, β b)} : Finset (Fin (k + 2) × Fin n)) ⊆ t ∩ t' := by
          intro v hv
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact mem_inter.2 ⟨hγ a, by rw [h1]; exact hγ' a⟩
          · exact mem_inter.2 ⟨hγ b, by rw [h2]; exact hγ' b⟩
        have := card_le_card hsub
        rw [card_pair (by simp [hab])] at this
        have := hDp t ht t' ht' hne
        omega
      subst htt
      funext a'
      exact clique_fiber_unique (hDc ht) hpart (hγ a') (hγ' a')
  obtain ⟨T, hT, hTb⟩ := mols_of_blocks Blk hex huniq
  exact ⟨T, hT, fun c hc m => hTb (f c) (Or.inl ⟨c, hc, rfl⟩) m⟩

end BKLOTGen
