/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.ThetaKr
public import BKLOT.ThetaHost

/-!
# Counting in `θ` for `K_r` (Proposition 10.4 of BKLOT)

`mult S` counts the blocks of `S` on each edge of `K_r(k)`. A private vertex of a block has one
neighbour in every other class, all on the other side of its block (`ncnt_base`); a vertex
`w` of `K_r(k)` has one neighbour per block at `w`, labelled by the other endpoint (`ncnt_kv`).
Hence, for a labelled embedding `f` of `θ` into a host (`IsEmb`):
* **10.4(i)**: a copy of `θ(I)` for a divisible `I` is `K_r`-divisible (`dg_J_cls`) and, if `I` is
  constant, locally balanced (`dg_J_cell`);
* **10.4(ii)**: the number of edges between two cells of different classes is the number of
  blocks between their parts plus the multiplicity of the edge (`eAB_J`).
The generic transfer lemmas `BKLOT.dg_image`, `BKLOT.eAB_image`, `BKLOT.dg_image_out` are used from
the `r = 3` dependency.
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen.Bal

namespace ThK

variable {s k : ℕ}

/-- The multigraph counting the blocks of `S` on each edge. -/
def mult (S : Finset ((KV k s × KV k s) × ℕ)) : MGK k s := fun e => #(S.filter fun p => p.1 = e)

/-- The blocks of `S` are on edges with increasing classes. -/
def Ord (S : Finset ((KV k s × KV k s) × ℕ)) : Prop := ∀ p ∈ S, p.1.1.2 < p.1.2.2

theorem Ord.ok {S : Finset ((KV k s × KV k s) × ℕ)} (h : Ord S) : Ok S :=
  fun p hp => (h p hp).ne

theorem Ord.mono {S S' : Finset ((KV k s × KV k s) × ℕ)} (h : Ord S') (hS : S ⊆ S') : Ord S :=
  fun p hp => h p (hS hp)

theorem val_mult {S : Finset ((KV k s × KV k s) × ℕ)} (hS : Ord S) (w u : KV k s) :
    (mult S).val w u = mult S (w, u) + mult S (u, w) := by
  have hz : ∀ v v' : KV k s, ¬ v.2 < v'.2 → mult S (v, v') = 0 := by
    intro v v' h
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp hpe => h ?_)
    have := hS p hp
    rwa [hpe] at this
  unfold MGK.val
  split_ifs with h1 h2
  · rw [hz u w (by omega), Nat.add_zero]
  · rw [hz w u (by omega), Nat.zero_add]
  · rw [hz w u h1, hz u w h2]

/-- The number of `c ≠ x` with `(i, c) = β`. -/
theorem card_filter_lab (x : Fin (s + 2)) (i : Fin k) (β : KV k s) :
    #(univ.filter fun c : Fin (s + 2) => c ≠ x ∧ ((i, c) : KV k s) = β) =
      if i = β.1 ∧ β.2 ≠ x then 1 else 0 := by
  have hset : (univ.filter fun c : Fin (s + 2) => c ≠ x ∧ ((i, c) : KV k s) = β) =
      if i = β.1 ∧ β.2 ≠ x then {β.2} else ∅ := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
    split_ifs with h
    · simp only [mem_singleton]
      constructor
      · exact fun h' => h'.2.2
      · rintro rfl; exact ⟨h.2, h.1, rfl⟩
    · simp only [notMem_empty, iff_false, not_and]
      rintro hc hi rfl
      exact h ⟨hi, hc⟩
  rw [hset]
  split_ifs <;> simp

/-- The neighbours of a private vertex: one of each other class, on the other side. -/
theorem ncnt_base {S : Finset ((KV k s × KV k s) × ℕ)} (hS : Ok S)
    {p : (KV k s × KV k s) × ℕ} (hp : p ∈ S) (q : Bool × Fin (s + 2))
    (Q : ℕ → Prop) [DecidablePred Q] (R : KV k s → Prop) [DecidablePred R]
    (hQ : ∀ y ∈ supp (Th S), ∀ v, glab (k := k) (s := s) y = some v → (Q y ↔ R v)) :
    #((supp (Th S)).filter fun y => s(base p.1 p.2 + off q.1 q.2, y) ∈ Th S ∧ Q y) =
      #(univ.filter fun c => c ≠ q.2 ∧ R ((if !q.1 then p.1.2.1 else p.1.1.1), c)) := by
  have hset : ((supp (Th S)).filter fun y => s(base p.1 p.2 + off q.1 q.2, y) ∈ Th S ∧ Q y) =
      (univ.filter fun b => adjT p.1.1.2 p.1.2.2 (.inr q) b ∧ R (blab p.1 b)).image
        (loc p.1 p.2) := by
    ext y
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hys, hy, hQy⟩
      rw [Sym2.eq_swap] at hy
      obtain ⟨-, u', hu', rfl⟩ := edge_block hy
      exact ⟨u', ⟨hu', (hQ _ hys _ (glab_loc _ _ _)).1 hQy⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hR⟩, rfl⟩
      have hmem : s(base p.1 p.2 + off q.1 q.2, loc p.1 p.2 b) ∈ Th S := by
        rw [← loc_inr p.1 p.2 q]
        exact mk_mem_Th hp hb
      have hys := mem_supp.2 ⟨_, hmem, Sym2.mem_mk_right _ _⟩
      exact ⟨hys, hmem, (hQ _ hys _ (glab_loc _ _ _)).2 hR⟩
  rw [hset, card_image_of_injective _ fun a b h => loc_inj (hS p hp) h]
  exact card_nbr_inr (hS p hp) q.1 q.2 (fun σ c => R ((if σ then p.1.2.1 else p.1.1.1), c))

/-- The neighbours of a vertex of `K_r(k)`. -/
theorem ncnt_kv {S : Finset ((KV k s × KV k s) × ℕ)} (hS : Ord S) (w : KV k s)
    (Q : ℕ → Prop) [DecidablePred Q] (R : KV k s → Prop) [DecidablePred R]
    (hQ : ∀ y ∈ supp (Th S), ∀ v, glab (k := k) (s := s) y = some v → (Q y ↔ R v)) :
    #((supp (Th S)).filter fun y => s(kv w, y) ∈ Th S ∧ Q y) =
      ∑ u ∈ univ.filter R, (mult S).val w u := by
  classical
  set g₁ : (KV k s × KV k s) × ℕ → ℕ := fun p => loc p.1 p.2 (.inr (true, p.1.2.2))
  set g₂ : (KV k s × KV k s) × ℕ → ℕ := fun p => loc p.1 p.2 (.inr (false, p.1.1.2))
  have hg : ∀ (p p' : (KV k s × KV k s) × ℕ) (q q' : Bool × Fin (s + 2)),
      loc p.1 p.2 (.inr q) = loc p'.1 p'.2 (.inr q') → p = p' := by
    intro p p' q q' h
    rw [loc_inr, loc_inr] at h
    obtain ⟨h1, h2, -⟩ := base_inj h
    exact Prod.ext h1 h2
  have hset : ((supp (Th S)).filter fun y => s(kv w, y) ∈ Th S ∧ Q y) =
      (S.filter fun p => p.1.1 = w ∧ R p.1.2).image g₁ ∪
        (S.filter fun p => p.1.2 = w ∧ R p.1.1).image g₂ := by
    ext y
    simp only [mem_filter, mem_union, mem_image]
    constructor
    · rintro ⟨hys, hy, hQy⟩
      obtain ⟨p, hp, ⟨hw, rfl⟩ | ⟨hw, rfl⟩⟩ := edge_kv hy
      · refine Or.inl ⟨p, ⟨hp, hw, ?_⟩, rfl⟩
        rw [← blab_cpy1 p.1]
        exact (hQ _ hys _ (glab_loc _ _ _)).1 hQy
      · refine Or.inr ⟨p, ⟨hp, hw, ?_⟩, rfl⟩
        rw [← blab_cpy0 p.1]
        exact (hQ _ hys _ (glab_loc _ _ _)).1 hQy
    · rintro (⟨p, ⟨hp, rfl, hR⟩, rfl⟩ | ⟨p, ⟨hp, rfl, hR⟩, rfl⟩)
      · have hmem : s(kv p.1.1, g₁ p) ∈ Th S := by
          rw [← loc_false p.1 p.2]
          exact mk_mem_Th hp (adjT_inl.2 rfl)
        have hys := mem_supp.2 ⟨_, hmem, Sym2.mem_mk_right _ _⟩
        exact ⟨hys, hmem, (hQ _ hys _ (glab_loc _ _ _)).2 (by rw [blab_cpy1]; exact hR)⟩
      · have hmem : s(kv p.1.2, g₂ p) ∈ Th S := by
          rw [← loc_true p.1 p.2]
          exact mk_mem_Th hp (adjT_inl.2 rfl)
        have hys := mem_supp.2 ⟨_, hmem, Sym2.mem_mk_right _ _⟩
        exact ⟨hys, hmem, (hQ _ hys _ (glab_loc _ _ _)).2 (by rw [blab_cpy0]; exact hR)⟩
  have hdisj : Disjoint ((S.filter fun p => p.1.1 = w ∧ R p.1.2).image g₁)
      ((S.filter fun p => p.1.2 = w ∧ R p.1.1).image g₂) := by
    refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    obtain ⟨p', hp', h⟩ := mem_image.1 hy'
    have hpp : p' = p := hg _ _ _ _ h
    have h1 := (mem_filter.1 hp).2.1
    have h2 := (mem_filter.1 hp').2.1
    rw [hpp] at h2
    exact (hS p (mem_filter.1 hp).1).ne (by rw [h1, h2])
  rw [hset, card_union_of_disjoint hdisj,
    card_image_of_injOn fun p _ p' _ h => hg _ _ _ _ h,
    card_image_of_injOn fun p _ p' _ h => hg _ _ _ _ h]
  have hf₁ : #(S.filter fun p => p.1.1 = w ∧ R p.1.2) = ∑ u ∈ univ.filter R, mult S (w, u) := by
    rw [card_eq_sum_card_fiberwise (f := fun p => p.1.2) (t := univ.filter R)
      fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.2⟩]
    refine sum_congr rfl fun u hu => congrArg card ?_
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hp, h1, -⟩, h2⟩
      exact ⟨hp, Prod.ext h1 h2⟩
    · rintro ⟨hp, hpe⟩
      exact ⟨⟨hp, by rw [hpe], by rw [hpe]; exact (mem_filter.1 hu).2⟩, by rw [hpe]⟩
  have hf₂ : #(S.filter fun p => p.1.2 = w ∧ R p.1.1) = ∑ u ∈ univ.filter R, mult S (u, w) := by
    rw [card_eq_sum_card_fiberwise (f := fun p => p.1.1) (t := univ.filter R)
      fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.2⟩]
    refine sum_congr rfl fun u hu => congrArg card ?_
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hp, h1, -⟩, h2⟩
      exact ⟨hp, Prod.ext h2 h1⟩
    · rintro ⟨hp, hpe⟩
      exact ⟨⟨hp, by rw [hpe], by rw [hpe]; exact (mem_filter.1 hu).2⟩, by rw [hpe]⟩
  rw [hf₁, hf₂, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => (val_mult hS w u).symm

/-! ### Ordered pairs of adjacent vertices -/

/-- The ordered pairs of adjacent vertices, block by block. -/
theorem pairs_Th {S : Finset ((KV k s × KV k s) × ℕ)} (hS : Ok S)
    (Q₁ Q₂ : ℕ → Prop) [DecidablePred Q₁] [DecidablePred Q₂]
    (R₁ R₂ : KV k s → Prop) [DecidablePred R₁] [DecidablePred R₂]
    (hQ₁ : ∀ y ∈ supp (Th S), ∀ v, glab (k := k) (s := s) y = some v → (Q₁ y ↔ R₁ v))
    (hQ₂ : ∀ y ∈ supp (Th S), ∀ v, glab (k := k) (s := s) y = some v → (Q₂ y ↔ R₂ v)) :
    #((supp (Th S) ×ˢ supp (Th S)).filter fun q => s(q.1, q.2) ∈ Th S ∧ Q₁ q.1 ∧ Q₂ q.2) =
      ∑ p ∈ S, #(univ.filter fun ab : LV s × LV s =>
        adjT p.1.1.2 p.1.2.2 ab.1 ab.2 ∧ R₁ (blab p.1 ab.1) ∧ R₂ (blab p.1 ab.2)) := by
  have hset : ((supp (Th S) ×ˢ supp (Th S)).filter fun q => s(q.1, q.2) ∈ Th S ∧ Q₁ q.1 ∧ Q₂ q.2) =
      S.biUnion fun p => (univ.filter fun ab : LV s × LV s =>
        adjT p.1.1.2 p.1.2.2 ab.1 ab.2 ∧ R₁ (blab p.1 ab.1) ∧
          R₂ (blab p.1 ab.2)).image fun ab => (loc p.1 p.2 ab.1, loc p.1 p.2 ab.2) := by
    ext ⟨x, y⟩
    constructor
    · intro hq
      obtain ⟨hq, hxy, hx, hy⟩ := mem_filter.1 hq
      obtain ⟨hxs, hys⟩ := mem_product.1 hq
      dsimp only at hxs hys hxy hx hy
      obtain ⟨p, hp, hz⟩ := mem_biUnion.1 hxy
      obtain ⟨a, b, hab, hz⟩ := mem_blk.1 hz
      refine mem_biUnion.2 ⟨p, hp, ?_⟩
      rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hxs hx
        rw [h2] at hys hy
        refine mem_image.2 ⟨(a, b), mem_filter.2 ⟨mem_univ _, hab,
          (hQ₁ _ hxs _ (glab_loc _ _ _)).1 hx, (hQ₂ _ hys _ (glab_loc _ _ _)).1 hy⟩, ?_⟩
        rw [h1, h2]
      · rw [h1] at hxs hx
        rw [h2] at hys hy
        refine mem_image.2 ⟨(b, a), mem_filter.2 ⟨mem_univ _, adjT_symm hab,
          (hQ₁ _ hxs _ (glab_loc _ _ _)).1 hx, (hQ₂ _ hys _ (glab_loc _ _ _)).1 hy⟩, ?_⟩
        rw [h1, h2]
    · intro hq
      obtain ⟨p, hp, hq⟩ := mem_biUnion.1 hq
      obtain ⟨⟨a, b⟩, hab, hq⟩ := mem_image.1 hq
      obtain ⟨-, hab, hx, hy⟩ := mem_filter.1 hab
      rw [← hq]
      have hmem := mk_mem_Th hp hab
      have hxs := mem_supp.2 ⟨_, hmem, Sym2.mem_mk_left _ _⟩
      have hys := mem_supp.2 ⟨_, hmem, Sym2.mem_mk_right _ _⟩
      exact mem_filter.2 ⟨mem_product.2 ⟨hxs, hys⟩, hmem,
        (hQ₁ _ hxs _ (glab_loc _ _ _)).2 hx, (hQ₂ _ hys _ (glab_loc _ _ _)).2 hy⟩
  rw [hset, card_biUnion]
  · refine sum_congr rfl fun p hp => card_image_of_injective _ fun ab ab' h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (loc_inj (hS p hp) h1) (loc_inj (hS p hp) h2)
  · intro p hp p' hp' hne
    refine disjoint_left.2 fun q hq hq' => hne ?_
    obtain ⟨ab, hab, rfl⟩ := mem_image.1 hq
    obtain ⟨ab', -, h⟩ := mem_image.1 hq'
    have h := And.intro (congrArg Prod.fst h) (congrArg Prod.snd h)
    have hab := (mem_filter.1 hab).2.1
    -- one of the two local vertices is private
    have key : ∀ (q : Bool × Fin (s + 2)) (a' : LV s),
        loc p'.1 p'.2 a' = loc p.1 p.2 (.inr q) → p' = p := by
      intro q a' h
      rw [loc_inr] at h
      exact (priv_eq h.symm).1
    rcases ab with ⟨a | qa, b⟩
    · rw [adjT_inl] at hab
      subst hab
      exact (key _ _ h.2).symm
    · exact (key _ _ h.1).symm

theorem sum_LV (f : LV s → ℕ) :
    ∑ a : LV s, f a = f (.inl false) + f (.inl true) +
      (∑ x, f (.inr (false, x)) + ∑ x, f (.inr (true, x))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- **(10.4)** for one block: the ordered pairs labelled `α`, `β` (different classes). -/
theorem blockCount {e : KV k s × KV k s} (he : e.1.2 ≠ e.2.2) {α β : KV k s}
    (hc : α.2 ≠ β.2) :
    #(univ.filter fun ab : LV s × LV s => adjT e.1.2 e.2.2 ab.1 ab.2 ∧
        blab e ab.1 = α ∧ blab e ab.2 = β) =
      (if e.1.1 = α.1 ∧ e.2.1 = β.1 then 1 else 0) + (if e.1.1 = β.1 ∧ e.2.1 = α.1 then 1 else 0) +
        (if e = (α, β) then 1 else 0) + (if e = (β, α) then 1 else 0) := by
  -- count by the first vertex
  have hsplit : #(univ.filter fun ab : LV s × LV s => adjT e.1.2 e.2.2 ab.1 ab.2 ∧
      blab e ab.1 = α ∧ blab e ab.2 = β) = ∑ a : LV s, if blab e a = α then
        #(univ.filter fun b => adjT e.1.2 e.2.2 a b ∧ blab e b = β) else 0 := by
    rw [card_filter, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun a => ?_
    rw [card_filter]
    split_ifs with ha
    · refine Fintype.sum_congr _ _ fun b => ?_
      simp [ha]
    · simp [ha]
  rw [hsplit, sum_LV]
  have hin : ∀ (σ : Bool) (x : Fin (s + 2)),
      #(univ.filter fun b => adjT e.1.2 e.2.2 (.inr (σ, x)) b ∧ blab e b = β) =
        if (if !σ then e.2.1 else e.1.1) = β.1 ∧ β.2 ≠ x then 1 else 0 := by
    intro σ x
    rw [show #(univ.filter fun b => adjT e.1.2 e.2.2 (.inr (σ, x)) b ∧ blab e b = β) = _ from
      card_nbr_inr he σ x (fun τ c => ((if τ then e.2.1 else e.1.1), c) = β)]
    exact card_filter_lab x _ β
  have hout : ∀ σ : Bool, (∑ x, if blab e (.inr (σ, x)) = α then
      #(univ.filter fun b => adjT e.1.2 e.2.2 (.inr (σ, x)) b ∧ blab e b = β) else 0) =
        if (if σ then e.2.1 else e.1.1) = α.1 ∧ (if !σ then e.2.1 else e.1.1) = β.1 then 1
          else 0 := by
    intro σ
    rw [sum_eq_single α.2]
    · rw [hin, blab_inr]
      by_cases h1 : (if σ then e.2.1 else e.1.1) = α.1
      · have : ((if σ then e.2.1 else e.1.1, α.2) : KV k s) = α := Prod.ext h1 rfl
        rw [if_pos this]
        by_cases h2 : (if !σ then e.2.1 else e.1.1) = β.1
        · rw [if_pos ⟨h2, Ne.symm hc⟩, if_pos ⟨h1, h2⟩]
        · rw [if_neg (fun h => h2 h.1), if_neg (fun h => h2 h.2)]
      · have : ((if σ then e.2.1 else e.1.1, α.2) : KV k s) ≠ α := fun h =>
          h1 (congrArg Prod.fst h)
        rw [if_neg this, if_neg (fun h => h1 h.1)]
    · intro x _ hx
      rw [blab_inr, if_neg (fun h => hx (congrArg Prod.snd h))]
    · intro h; exact absurd (mem_univ _) h
  have hout0 : (∑ x, if blab e (.inr (false, x)) = α then
      #(univ.filter fun b => adjT e.1.2 e.2.2 (.inr (false, x)) b ∧ blab e b = β) else 0) =
        if e.1.1 = α.1 ∧ e.2.1 = β.1 then 1 else 0 := hout false
  have hout1 : (∑ x, if blab e (.inr (true, x)) = α then
      #(univ.filter fun b => adjT e.1.2 e.2.2 (.inr (true, x)) b ∧ blab e b = β) else 0) =
        if e.1.1 = β.1 ∧ e.2.1 = α.1 then 1 else 0 :=
    (hout true).trans (if_congr and_comm rfl rfl)
  have hl0 : (if blab e (.inl false) = α then
      #(univ.filter fun b => adjT e.1.2 e.2.2 (.inl false) b ∧ blab e b = β) else 0) =
        if e = (α, β) then 1 else 0 := by
    rw [show #(univ.filter fun b => adjT e.1.2 e.2.2 (.inl false) b ∧ blab e b = β) = _ from
      card_nbr_inl false (fun τ c => ((if τ then e.2.1 else e.1.1), c) = β), blab_false]
    by_cases h1 : e.1 = α
    · have hc1 : e = (α, β) ↔ e.2 = β := ⟨fun h => by rw [h], fun h => Prod.ext h1 h⟩
      rw [if_pos h1]
      simp only [Bool.not_false, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte, Prod.mk.eta,
        hc1]
    · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.fst h))]
  have hl1 : (if blab e (.inl true) = α then
      #(univ.filter fun b => adjT e.1.2 e.2.2 (.inl true) b ∧ blab e b = β) else 0) =
        if e = (β, α) then 1 else 0 := by
    rw [show #(univ.filter fun b => adjT e.1.2 e.2.2 (.inl true) b ∧ blab e b = β) = _ from
      card_nbr_inl true (fun τ c => ((if τ then e.2.1 else e.1.1), c) = β), blab_true]
    by_cases h1 : e.2 = α
    · have hc1 : e = (β, α) ↔ e.1 = β := ⟨fun h => by rw [h], fun h => Prod.ext h h1⟩
      rw [if_pos h1]
      simp only [Bool.not_true, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte, Prod.mk.eta,
        hc1]
    · rw [if_neg h1, if_neg (fun h => h1 (congrArg Prod.snd h))]
  rw [hl0, hl1, hout0, hout1]
  ring

/-- The number of blocks between the parts `i` and `i'`. -/
def Epart (M : MGK k s) (i i' : Fin k) : ℕ :=
  ∑ e ∈ univ.filter (fun e : KV k s × KV k s => e.1.1 = i ∧ e.2.1 = i'), M e +
    ∑ e ∈ univ.filter (fun e : KV k s × KV k s => e.1.1 = i' ∧ e.2.1 = i), M e

theorem sum_blocks (S : Finset ((KV k s × KV k s) × ℕ)) (f : KV k s × KV k s → ℕ) :
    ∑ p ∈ S, f p.1 = ∑ e, mult S e * f e := by
  rw [← sum_fiberwise S Prod.fst (fun p => f p.1)]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, smul_eq_mul]
  rfl

/-- **(10.4)**: the ordered pairs of adjacent vertices labelled `α`, `β` (different classes) are
the blocks between the two parts plus the blocks on the edge `αβ`. -/
theorem pairs_count {S : Finset ((KV k s × KV k s) × ℕ)} (hS : Ord S) {α β : KV k s}
    (hc : α.2 ≠ β.2) :
    ∑ p ∈ S, #(univ.filter fun ab : LV s × LV s =>
        adjT p.1.1.2 p.1.2.2 ab.1 ab.2 ∧ blab p.1 ab.1 = α ∧ blab p.1 ab.2 = β) =
      Epart (mult S) α.1 β.1 + (mult S).val α β := by
  set h : KV k s × KV k s → ℕ := fun e =>
    (if e.1.1 = α.1 ∧ e.2.1 = β.1 then 1 else 0) + (if e.1.1 = β.1 ∧ e.2.1 = α.1 then 1 else 0) +
      (if e = (α, β) then 1 else 0) + (if e = (β, α) then 1 else 0) with hh
  calc _ = ∑ p ∈ S, h p.1 := sum_congr rfl fun p hp' => blockCount (hS p hp').ne hc
    _ = ∑ e, mult S e * h e := sum_blocks S h
    _ = _ := by
      simp only [hh, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
        mem_univ, if_true]
      rw [← sum_filter, ← sum_filter, val_mult hS]
      unfold Epart
      omega

/-! ### The blocks of a range of multiplicities -/

/-- The edges of `K_r(k)`, with increasing classes. -/
def kE : Finset (KV k s × KV k s) := univ.filter fun e => e.1.2 < e.2.2

/-- The blocks `(e, c)` with `lo e ≤ c < hi e`. -/
def bl (lo hi : MGK k s) : Finset ((KV k s × KV k s) × ℕ) :=
  kE.biUnion fun e => (Ico (lo e) (hi e)).image fun c => (e, c)

theorem mem_bl {lo hi : MGK k s} {p : (KV k s × KV k s) × ℕ} :
    p ∈ bl lo hi ↔ p.1.1.2 < p.1.2.2 ∧ lo p.1 ≤ p.2 ∧ p.2 < hi p.1 := by
  obtain ⟨e, c⟩ := p
  simp only [bl, kE, mem_biUnion, mem_filter, mem_univ, true_and, mem_image, mem_Ico,
    Prod.mk.injEq]
  constructor
  · rintro ⟨e', he', c', hc', rfl, rfl⟩
    exact ⟨he', hc'⟩
  · rintro ⟨he, hc⟩
    exact ⟨e, he, c, hc, rfl, rfl⟩

theorem ord_bl (lo hi : MGK k s) : Ord (bl lo hi) := fun _ hp => (mem_bl.1 hp).1

theorem mult_bl (lo hi : MGK k s) (e : KV k s × KV k s) :
    mult (bl lo hi) e = if e.1.2 < e.2.2 then hi e - lo e else 0 := by
  unfold mult
  split_ifs with he
  · rw [← Nat.card_Ico (lo e) (hi e)]
    refine card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p hp p' hp' h => ?_) (fun c hc => ?_)
    · obtain ⟨hp1, hpe⟩ := mem_filter.1 hp
      obtain ⟨-, h1, h2⟩ := mem_bl.1 hp1
      rw [hpe] at h1 h2
      exact mem_Ico.2 ⟨h1, h2⟩
    · exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm) h
    · exact ⟨(e, c), mem_filter.2 ⟨mem_bl.2 ⟨he, (mem_Ico.1 hc).1, (mem_Ico.1 hc).2⟩, rfl⟩, rfl⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp hpe => he ?_)
    rw [← hpe]
    exact (mem_bl.1 hp).1

theorem val_mult_bl (lo hi : MGK k s) (w u : KV k s) :
    (mult (bl lo hi)).val w u = (hi - lo).val w u := by
  unfold MGK.val
  simp only [mult_bl, Pi.sub_apply]
  split_ifs <;> first | rfl | omega

theorem bl_disjoint {lo mid hi : MGK k s} : Disjoint (bl lo mid) (bl mid hi) := by
  refine disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨-, -, h1⟩ := mem_bl.1 hp
  obtain ⟨-, h2, -⟩ := mem_bl.1 hp'
  omega

theorem bl_union {lo mid hi : MGK k s} (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) :
    bl lo mid ∪ bl mid hi = bl lo hi := by
  ext p
  simp only [mem_union, mem_bl]
  have h1 : lo p.1 ≤ mid p.1 := h₁ p.1
  have h2 : mid p.1 ≤ hi p.1 := h₂ p.1
  constructor
  · intro h; omega
  · intro h; omega

theorem bl_mono {lo hi lo' hi' : MGK k s} (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') :
    bl lo hi ⊆ bl lo' hi' := by
  intro p hp
  rw [mem_bl] at hp ⊢
  have h1 : lo' p.1 ≤ lo p.1 := h₁ p.1
  have h2 : hi p.1 ≤ hi' p.1 := h₂ p.1
  omega

theorem card_bl_le (N : ℕ) :
    #(bl (k := k) (s := s) 0 (fun _ => N)) ≤ (s + 2) ^ 2 * k ^ 2 * N := by
  unfold bl
  refine card_biUnion_le.trans ?_
  calc ∑ e ∈ kE, #((Ico ((0 : MGK k s) e) N).image fun c => (e, c))
      ≤ ∑ _e ∈ kE (k := k) (s := s), N := sum_le_sum fun e _ => card_image_le.trans (by simp)
    _ ≤ ∑ _e ∈ (univ : Finset (KV k s × KV k s)), N := sum_le_sum_of_subset (subset_univ _)
    _ = (s + 2) ^ 2 * k ^ 2 * N := by
        rw [sum_const, smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
        ring

/-! ### Copies in a host -/

variable {W : Type*} [Fintype W] [DecidableEq W] (part : W → Fin (s + 2)) (P : ℕ → Finset W)

/-- A labelled embedding of the blocks `S₀` of `θ` into the host. -/
structure IsEmb (S₀ : Finset ((KV k s × KV k s) × ℕ)) (f : ℕ → W) : Prop where
  inj : ∀ x ∈ supp (Th S₀), ∀ y ∈ supp (Th S₀), f x = f y → x = y
  lab : ∀ x ∈ supp (Th S₀), ∀ v, glab (k := k) (s := s) x = some v → f x ∈ cellK part P v

variable {part P}

theorem supp_cases {S : Finset ((KV k s × KV k s) × ℕ)} {x : ℕ} (hx : x ∈ supp (Th S)) :
    (∃ w : KV k s, x = kv w) ∨
      ∃ p ∈ S, ∃ q : Bool × Fin (s + 2), x = base p.1 p.2 + off q.1 q.2 := by
  obtain ⟨z, hz, hxz⟩ := mem_supp.1 hx
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 hz
  obtain ⟨a, b, -, rfl⟩ := mem_blk.1 hz
  have key : ∀ u : LV s, x = loc p.1 p.2 u → (∃ w : KV k s, x = kv w) ∨
      ∃ p ∈ S, ∃ q : Bool × Fin (s + 2), x = base p.1 p.2 + off q.1 q.2 := by
    intro u hu
    rcases u with σ | q
    · cases σ
      · exact Or.inl ⟨_, hu⟩
      · exact Or.inl ⟨_, hu⟩
    · exact Or.inr ⟨p, hp, q, hu⟩
  rcases Sym2.mem_iff.1 hxz with rfl | rfl
  · exact key a rfl
  · exact key b rfl

theorem glab_some {S : Finset ((KV k s × KV k s) × ℕ)} {x : ℕ} (hx : x ∈ supp (Th S)) :
    ∃ v, glab (k := k) (s := s) x = some v := by
  rcases supp_cases hx with ⟨w, rfl⟩ | ⟨p, -, q, rfl⟩
  · exact ⟨w, glab_kv w⟩
  · exact ⟨_, glab_base p.1 p.2 q⟩

variable {S₀ : Finset ((KV k s × KV k s) × ℕ)} {f : ℕ → W}

theorem IsEmb.mono (hf : IsEmb part P S₀ f) {S : Finset ((KV k s × KV k s) × ℕ)} (hS : S ⊆ S₀) :
    ∀ x ∈ supp (Th S), ∀ y ∈ supp (Th S), f x = f y → x = y :=
  fun x hx y hy => hf.inj x (supp_mono (Th_mono hS) hx) y (supp_mono (Th_mono hS) hy)

/-- Membership of the image of a labelled vertex in a cell. -/
theorem IsEmb.mem_cell_iff (hf : IsEmb part P S₀ f)
    (hcell : ∀ v v' : KV k s, v ≠ v' → Disjoint (cellK part P v) (cellK part P v'))
    {S : Finset ((KV k s × KV k s) × ℕ)} (hS : S ⊆ S₀) (α : KV k s) :
    ∀ y ∈ supp (Th S), ∀ v, glab (k := k) (s := s) y = some v →
      (f y ∈ cellK part P α ↔ v = α) := by
  intro y hy v hv
  have hfy := hf.lab y (supp_mono (Th_mono hS) hy) v hv
  constructor
  · intro h
    by_contra hne
    exact disjoint_left.1 (hcell v α hne) hfy h
  · rintro rfl; exact hfy

/-- Membership of the image of a labelled vertex in a class. -/
theorem IsEmb.mem_cls_iff (hf : IsEmb part P S₀ f) {S : Finset ((KV k s × KV k s) × ℕ)}
    (hS : S ⊆ S₀) (j : Fin (s + 2)) :
    ∀ y ∈ supp (Th S), ∀ v, glab (k := k) (s := s) y = some v →
      (f y ∈ Vortex.cls part univ j ↔ v.2 = j) := by
  intro y hy v hv
  have hfy := hf.lab y (supp_mono (Th_mono hS) hy) v hv
  have hpy : part (f y) = v.2 := Vortex.part_of_mem_cls hfy
  simp only [Vortex.cls, mem_filter, mem_univ, true_and, hpy]

/-- **Proposition 10.4(ii)**: the edges of a copy between the cells `α` and `β` of different
classes. -/
theorem eAB_J (hS₀ : Ord S₀) (hf : IsEmb part P S₀ f)
    (hcell : ∀ v v' : KV k s, v ≠ v' → Disjoint (cellK part P v) (cellK part P v'))
    {S : Finset ((KV k s × KV k s) × ℕ)} (hS : S ⊆ S₀) {α β : KV k s} (hc : α.2 ≠ β.2) :
    eAB ((Th S).image (Sym2.map f)) (cellK part P α) (cellK part P β) =
      Epart (mult S) α.1 β.1 + (mult S).val α β := by
  classical
  have hO : Ord S := hS₀.mono hS
  rw [eAB_image (hf.mono hS), pairs_Th hO.ok (fun y => f y ∈ cellK part P α)
    (fun y => f y ∈ cellK part P β) (· = α) (· = β) (hf.mem_cell_iff hcell hS α)
    (hf.mem_cell_iff hcell hS β)]
  exact pairs_count hO hc

theorem sum_filter_snd (g : KV k s → ℕ) (j : Fin (s + 2)) :
    ∑ u ∈ univ.filter (fun u : KV k s => u.2 = j), g u = ∑ i : Fin k, g (i, j) := by
  rw [sum_filter, Fintype.sum_prod_type]
  simp

theorem card_ne_eq (x j : Fin (s + 2)) (hj : j ≠ x) :
    #(univ.filter fun c : Fin (s + 2) => c ≠ x ∧ c = j) = 1 := by
  rw [card_eq_one]
  refine ⟨j, ?_⟩
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · exact fun h => h.2
  · rintro rfl; exact ⟨hj, rfl⟩

/-- **Proposition 10.4(i)**, divisibility: a copy of `θ(I)` for a divisible `I` is divisible. -/
theorem dg_J_cls (hS₀ : Ord S₀) (hf : IsEmb part P S₀ f) {S : Finset ((KV k s × KV k s) × ℕ)}
    (hS : S ⊆ S₀) (hdiv : (mult S).Divisible) (z : W) (j j' : Fin (s + 2)) (hj : j ≠ part z)
    (hj' : j' ≠ part z) :
    dg ((Th S).image (Sym2.map f)) z (Vortex.cls part univ j) =
      dg ((Th S).image (Sym2.map f)) z (Vortex.cls part univ j') := by
  classical
  have hO : Ord S := hS₀.mono hS
  by_cases hz : ∃ x ∈ supp (Th S), f x = z
  · obtain ⟨x, hx, rfl⟩ := hz
    rw [dg_image (hf.mono hS) hx, dg_image (hf.mono hS) hx]
    have hlab := hf.lab x (supp_mono (Th_mono hS) hx)
    rcases supp_cases hx with ⟨w, rfl⟩ | ⟨p, hp, q, rfl⟩
    · have hpw : part (f (kv w)) = w.2 := Vortex.part_of_mem_cls (hlab w (glab_kv w))
      rw [ncnt_kv hO w _ (·.2 = j) (hf.mem_cls_iff hS j),
        ncnt_kv hO w _ (·.2 = j') (hf.mem_cls_iff hS j'), sum_filter_snd, sum_filter_snd]
      exact hdiv w j j' (hpw ▸ hj) (hpw ▸ hj')
    · have hpa : part (f (base p.1 p.2 + off q.1 q.2)) = q.2 :=
        Vortex.part_of_mem_cls (hlab _ (glab_base p.1 p.2 q))
      rw [ncnt_base hO.ok hp q _ (·.2 = j) (hf.mem_cls_iff hS j),
        ncnt_base hO.ok hp q _ (·.2 = j') (hf.mem_cls_iff hS j')]
      rw [hpa] at hj hj'
      exact (card_ne_eq q.2 j hj).trans (card_ne_eq q.2 j' hj').symm
  · push Not at hz
    rw [dg_image_out hz, dg_image_out hz]

/-- **Proposition 10.4(i)**, local balance: in a copy of `θ` for blocks with a constant number
`N` on every edge, every vertex has the same number of neighbours in all other cells of its part. -/
theorem dg_J_cell (hS₀ : Ord S₀) (hf : IsEmb part P S₀ f)
    (hcell : ∀ v v' : KV k s, v ≠ v' → Disjoint (cellK part P v) (cellK part P v'))
    {S : Finset ((KV k s × KV k s) × ℕ)} (hS : S ⊆ S₀) {N : ℕ}
    (hN : ∀ w u : KV k s, w.2 ≠ u.2 → (mult S).val w u = N) {i : Fin k} {jz : Fin (s + 2)}
    (z : W) (hz : z ∈ cellK part P (i, jz)) (j j' : Fin (s + 2)) (hj : j ≠ jz) (hj' : j' ≠ jz) :
    dg ((Th S).image (Sym2.map f)) z (cellK part P (i, j)) =
      dg ((Th S).image (Sym2.map f)) z (cellK part P (i, j')) := by
  classical
  have hO : Ord S := hS₀.mono hS
  by_cases hz' : ∃ x ∈ supp (Th S), f x = z
  · obtain ⟨x, hx, rfl⟩ := hz'
    rw [dg_image (hf.mono hS) hx, dg_image (hf.mono hS) hx]
    have hlab := hf.lab x (supp_mono (Th_mono hS) hx)
    rcases supp_cases hx with ⟨w, rfl⟩ | ⟨p, hp, q, rfl⟩
    · have hw : w = (i, jz) := by
        by_contra hne
        exact disjoint_left.1 (hcell w (i, jz) hne) (hlab w (glab_kv w)) hz
      subst hw
      rw [ncnt_kv hO _ _ (· = (i, j)) (hf.mem_cell_iff hcell hS _),
        ncnt_kv hO _ _ (· = (i, j')) (hf.mem_cell_iff hcell hS _)]
      simp only [filter_eq', mem_univ, if_true, sum_singleton]
      rw [hN _ _ (Ne.symm hj), hN _ _ (Ne.symm hj')]
    · have hb : blab p.1 (.inr q) = (i, jz) := by
        by_contra hne
        exact disjoint_left.1 (hcell _ _ hne) (hlab _ (glab_base p.1 p.2 q)) hz
      have hq2 : q.2 = jz := congrArg Prod.snd hb
      rw [ncnt_base hO.ok hp q _ (· = (i, j)) (hf.mem_cell_iff hcell hS _),
        ncnt_base hO.ok hp q _ (· = (i, j')) (hf.mem_cell_iff hcell hS _),
        card_filter_lab, card_filter_lab, hq2]
      simp [hj, hj']
  · push Not at hz'
    rw [dg_image_out hz', dg_image_out hz']

end ThK

end BKLOTGen.Bal
