/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.ExpansionKrImage

/-!
# The first transformer input `I₁ = ⟨Gin, φ₁, cls0, bnd⟩` (Lemma 6.4 for `K_r`)

The expansion `Gin` of a `K_r`-divisible `r`-partite edge set `G` is again `K_r`-divisible:

* every expansion vertex `u e j₀` has exactly one neighbour in each class `j ≠ j₀`
  (`nbrs_u`: the vertex `nbU e j₀ j`, which is `u e j` or one of the copies `κ x`, `κ y`);
* the copy `κ v` has in the class `j` as many neighbours as `v` has in `G` (`card_nbrs_κ`: the
  neighbour `w` of `v` corresponds to the expansion vertex `u (v w) (c w)`).

Together with Fact 6.3 (`Gin_image`, `Gin_φinj`) this shows that `I₁` is a valid input of the
concrete `K_r`-transformer (`I₁_valid`), whose second graph is `Gatt` (`I₁_H'`).

The expansion of one edge is the instance `xblk (κ x) (κ y) (u e) (c x) (c y)` of a generic block
`xblk`; its images under vertex maps are computed once (`image_xblk`) and reused for `M_h`.
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

variable {t : ℕ}

/-- Edges at `x` meeting the class `j ≠ c x` correspond to the neighbours of `x` in the class `j`. -/
lemma card_edges_cls {E : Finset (Sym2 ℕ)} {c : ℕ → Fin (t + 1)} {x : ℕ} {j : Fin (t + 1)}
    (hj : j ≠ c x) :
    #(E.filter fun f => x ∈ f ∧ j ∈ f.toFinset.image c) =
      #((supp E).filter fun y => s(x, y) ∈ E ∧ c y = j) := by
  symm
  refine card_bij (fun y _ => s(x, y)) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter] at hy ⊢
    refine ⟨hy.2.1, Sym2.mem_mk_left _ _, ?_⟩
    rw [Sym2.toFinset_mk_eq]
    exact mem_image.2 ⟨y, mem_insert_of_mem (mem_singleton_self y), hy.2.2⟩
  · intro y _ y' _ h
    exact Sym2.congr_right.1 h
  · intro f hf
    rw [mem_filter] at hf
    obtain ⟨hfE, hxf, hjf⟩ := hf
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxf
    rw [Sym2.toFinset_mk_eq] at hjf
    obtain ⟨w, hw, hwj⟩ := mem_image.1 hjf
    rcases mem_insert.1 hw with rfl | hw
    · exact absurd hwj.symm hj
    · rw [mem_singleton.1 hw] at hwj
      exact ⟨y, mem_filter.2 ⟨mem_supp.2 ⟨_, hfE, Sym2.mem_mk_right _ _⟩, hfE, hwj⟩, rfl⟩

lemma cls_ne_of_eq {g : ℕ → Fin (t + 1)} {x y a b : ℕ} (h : s(x, y) = s(a, b)) (hab : g a ≠ g b) :
    g x ≠ g y := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact hab.symm

/-- A map injective on the vertices of two edges identifies them only if they are equal. -/
lemma map_eq_imp_of_injOn {f : ℕ → ℕ} {P : ℕ → Prop} (hf : ∀ v w, P v → P w → f v = f w → v = w)
    {g g' : Sym2 ℕ} (hg : ∀ v ∈ g, P v) (hg' : ∀ v ∈ g', P v) (h : g.map f = g'.map f) :
    g = g' := by
  induction g using Sym2.ind with
  | _ x y =>
    induction g' using Sym2.ind with
    | _ x' y' =>
      simp only [Sym2.map_mk] at h
      have hx := hg x (Sym2.mem_mk_left x y)
      have hy := hg y (Sym2.mem_mk_right x y)
      have hx' := hg' x' (Sym2.mem_mk_left x' y')
      have hy' := hg' y' (Sym2.mem_mk_right x' y')
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf _ _ hx hx' h1, hf _ _ hy hy' h2]
      · rw [hf _ _ hx hy' h1, hf _ _ hy hx' h2, Sym2.eq_swap]

/-! ### The generic expansion block -/

/-- The `K_r`-expansion of an edge `x y` (classes `a ≠ b`) through the vertices `U j`: the clique
on the `U j` minus `U a U b`, plus `x – U b` and `y – U a`. -/
def xblk (x y : ℕ) (U : Fin (t + 1) → ℕ) (a b : Fin (t + 1)) : Finset (Sym2 ℕ) :=
  (kE (univ.image U)).erase s(U a, U b) ∪ {s(x, U b), s(y, U a)}

lemma mem_xblk {x y : ℕ} {U : Fin (t + 1) → ℕ} (hU : Function.Injective U) {a b : Fin (t + 1)}
    {g : Sym2 ℕ} : g ∈ xblk x y U a b ↔
    (∃ j j', j ≠ j' ∧ ¬ (j = a ∧ j' = b) ∧ ¬ (j = b ∧ j' = a) ∧ g = s(U j, U j')) ∨
      g = s(x, U b) ∨ g = s(y, U a) := by
  unfold xblk
  rw [mem_union, mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro (⟨hne, hk⟩ | h)
    · obtain ⟨v, hv, w, hw, hvw, rfl⟩ := mem_kE.1 hk
      obtain ⟨j, -, rfl⟩ := mem_image.1 hv
      obtain ⟨j', -, rfl⟩ := mem_image.1 hw
      refine Or.inl ⟨j, j', fun h => hvw (h ▸ rfl), fun h => hne ?_, fun h => hne ?_, rfl⟩
      · rw [h.1, h.2]
      · rw [h.1, h.2, Sym2.eq_swap]
    · exact Or.inr h
  · rintro (⟨j, j', hjj, h1, h2, rfl⟩ | h)
    · refine Or.inl ⟨fun h => ?_, mem_kE_of (mem_image_of_mem _ (mem_univ j))
        (mem_image_of_mem _ (mem_univ j')) (fun h => hjj (hU h))⟩
      rcases Sym2.eq_iff.1 h with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact h1 ⟨hU a1, hU a2⟩
      · exact h2 ⟨hU a1, hU a2⟩
    · exact Or.inr h

lemma image_xblk {x y : ℕ} {U : Fin (t + 1) → ℕ} {a b : Fin (t + 1)} {f : ℕ → ℕ}
    (hfU : Function.Injective (f ∘ U)) :
    (xblk x y U a b).image (Sym2.map f) = xblk (f x) (f y) (f ∘ U) a b := by
  have hU : Function.Injective U := hfU.of_comp
  ext g
  rw [mem_image, mem_xblk hfU]
  constructor
  · rintro ⟨g', hg', rfl⟩
    rcases (mem_xblk hU).1 hg' with ⟨j, j', hjj, h1, h2, rfl⟩ | rfl | rfl
    · exact Or.inl ⟨j, j', hjj, h1, h2, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨j, j', hjj, h1, h2, rfl⟩ | rfl | rfl)
    · exact ⟨_, (mem_xblk hU).2 (Or.inl ⟨j, j', hjj, h1, h2, rfl⟩), rfl⟩
    · exact ⟨_, (mem_xblk hU).2 (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨_, (mem_xblk hU).2 (Or.inr (Or.inr rfl)), rfl⟩

lemma xblk_swap (x y : ℕ) (U : Fin (t + 1) → ℕ) (a b : Fin (t + 1)) :
    xblk x y U a b = xblk y x U b a := by
  unfold xblk
  congr 1
  · rw [Sym2.eq_swap]
  · exact pair_comm _ _

namespace KEInput

variable (J : KEInput t)

/-- `G` is a `K_r`-divisible `r`-partite edge set below `β` (divisibility in the form of
`KInput.Valid.div`). -/
structure KValid : Prop extends J.EValid where
  div : ∀ x ∈ supp J.G, ∀ j j', j ≠ J.c x → j' ≠ J.c x →
    #(J.G.filter fun e => x ∈ e ∧ j ∈ e.toFinset.image J.c) =
      #(J.G.filter fun e => x ∈ e ∧ j' ∈ e.toFinset.image J.c)

/-- The first transformer input: `Gin` identified onto `Gatt` by `φ₁`. -/
def I₁ : KInput t := ⟨J.Gin, J.φ₁, J.cls0, J.bnd⟩

/-- The neighbour of the expansion vertex `u e j₀` in the class `j`. -/
def nbU (e : Sym2 ℕ) (j₀ j : Fin (t + 1)) : ℕ :=
  if j₀ = J.c (emin e) ∧ j = J.c (emax e) then J.κ (emax e)
  else if j₀ = J.c (emax e) ∧ j = J.c (emin e) then J.κ (emin e) else J.u e j

variable {J}

lemma expE_eq (e : Sym2 ℕ) : J.expE e =
    xblk (J.κ (emin e)) (J.κ (emax e)) (J.u e) (J.c (emin e)) (J.c (emax e)) := rfl

lemma u_injective (e : Sym2 ℕ) : Function.Injective (J.u e) := fun _ _ h => (J.u_inj h).2

lemma mem_expE {e f : Sym2 ℕ} : f ∈ J.expE e ↔
    (∃ j j', j ≠ j' ∧ ¬ (j = J.c (emin e) ∧ j' = J.c (emax e)) ∧
      ¬ (j = J.c (emax e) ∧ j' = J.c (emin e)) ∧ f = s(J.u e j, J.u e j')) ∨
    f = s(J.κ (emin e), J.u e (J.c (emax e))) ∨ f = s(J.κ (emax e), J.u e (J.c (emin e))) := by
  rw [expE_eq, mem_xblk (u_injective e)]

lemma mem_Gin {f : Sym2 ℕ} : f ∈ J.Gin ↔ ∃ e ∈ J.G, f ∈ J.expE e := by
  unfold Gin
  exact mem_biUnion

lemma mem_expE_vertex {e f : Sym2 ℕ} (hf : f ∈ J.expE e) {v : ℕ} (hv : v ∈ f) :
    (∃ j, v = J.u e j) ∨ v = J.κ (emin e) ∨ v = J.κ (emax e) := by
  rcases mem_expE.1 hf with ⟨j, j', -, -, -, rfl⟩ | rfl | rfl <;>
    rcases Sym2.mem_iff.1 hv with rfl | rfl
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inl ⟨j', rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl ⟨_, rfl⟩

lemma exists_u_mem {e f : Sym2 ℕ} (hf : f ∈ J.expE e) : ∃ j, J.u e j ∈ f := by
  rcases mem_expE.1 hf with ⟨j, -, -, -, -, rfl⟩ | rfl | rfl
  · exact ⟨j, Sym2.mem_mk_left _ _⟩
  · exact ⟨_, Sym2.mem_mk_right _ _⟩
  · exact ⟨_, Sym2.mem_mk_right _ _⟩

lemma Gin_vertex {f : Sym2 ℕ} (hf : f ∈ J.Gin) {v : ℕ} (hvf : v ∈ f) :
    (∃ e ∈ J.G, ∃ j, v = J.u e j) ∨ ∃ x ∈ supp J.G, v = J.κ x := by
  obtain ⟨e, he, hfe⟩ := mem_Gin.1 hf
  rcases mem_expE_vertex hfe hvf with h | rfl | rfl
  · exact Or.inl ⟨e, he, h⟩
  · exact Or.inr ⟨_, mem_supp.2 ⟨e, he, emin_mem e⟩, rfl⟩
  · exact Or.inr ⟨_, mem_supp.2 ⟨e, he, emax_mem e⟩, rfl⟩

lemma β_le_bnd : J.β ≤ J.bnd := by
  unfold bnd; omega

lemma κ_lt_bnd {x : ℕ} (hx : x < J.β) : J.κ x < J.bnd := J.cd_lt_bnd (by omega) _

section valid

variable (hv : J.EValid)
include hv

lemma c_ne {e : Sym2 ℕ} (he : e ∈ J.G) : J.c (emin e) ≠ J.c (emax e) :=
  hv.cross _ _ (by rw [mk_emin_emax]; exact he)

lemma emin_lt {e : Sym2 ℕ} (he : e ∈ J.G) : emin e < J.β := hv.lt_β e he _ (emin_mem e)

lemma emax_lt {e : Sym2 ℕ} (he : e ∈ J.G) : emax e < J.β := hv.lt_β e he _ (emax_mem e)

lemma lt_supp {x : ℕ} (hx : x ∈ supp J.G) : x < J.β := by
  obtain ⟨e, he, hxe⟩ := mem_supp.1 hx
  exact hv.lt_β e he x hxe

lemma u_lt_bnd {e : Sym2 ℕ} (he : e ∈ J.G) (j : Fin (t + 1)) : J.u e j < J.bnd :=
  J.cd_lt_bnd (by have := J.pairCode_lt_sq (hv.lt_β e he); omega) j

lemma a_lt_bnd {e : Sym2 ℕ} (he : e ∈ J.G) (j : Fin (t + 1)) : J.a e j < J.bnd :=
  J.cd_lt_bnd (by have := J.pairCode_lt_sq (hv.lt_β e he); omega) j

lemma Gin_lt_bnd {f : Sym2 ℕ} (hf : f ∈ J.Gin) {v : ℕ} (hvf : v ∈ f) : v < J.bnd ∧ J.β ≤ v := by
  rcases Gin_vertex hf hvf with ⟨e, he, j, rfl⟩ | ⟨x, hx, rfl⟩
  · exact ⟨u_lt_bnd hv he j, J.β_le_cd _ _⟩
  · exact ⟨κ_lt_bnd (lt_supp hv hx), J.β_le_cd _ _⟩

lemma φ₁_lt_bnd {f : Sym2 ℕ} (hf : f ∈ J.Gin) {v : ℕ} (hvf : v ∈ f) : J.φ₁ v < J.bnd := by
  rcases Gin_vertex hf hvf with ⟨e, he, j, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [J.φ₁_u (hv.lt_β e he)]
    split_ifs
    · exact (emin_lt hv he).trans_le β_le_bnd
    · exact a_lt_bnd hv he j
  · rw [J.φ₁_κ (lt_supp hv hx)]
    exact (lt_supp hv hx).trans_le β_le_bnd

lemma cls0_φ₁ {f : Sym2 ℕ} (hf : f ∈ J.Gin) {v : ℕ} (hvf : v ∈ f) :
    J.cls0 (J.φ₁ v) = J.cls0 v := by
  rcases Gin_vertex hf hvf with ⟨e, he, j, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [J.φ₁_u (hv.lt_β e he), J.cls0_u]
    split_ifs with h
    · rw [J.cls0_of_lt (emin_lt hv he), h]
    · exact J.cls0_a e j
  · rw [J.φ₁_κ (lt_supp hv hx), J.cls0_κ, J.cls0_of_lt (lt_supp hv hx)]

lemma notMem_map_φ₁ {f f' : Sym2 ℕ} (hf : f ∈ J.Gin) (hf' : f' ∈ J.Gin) {v : ℕ} (hvf : v ∈ f) :
    v ∉ f'.map J.φ₁ := by
  intro h
  obtain ⟨w, hw, hwv⟩ := Sym2.mem_map.1 h
  have hβv : J.β ≤ v := (Gin_lt_bnd hv hf hvf).2
  rcases Gin_vertex hf' hw with ⟨e', he', j', rfl⟩ | ⟨y, hy, rfl⟩
  · rw [J.φ₁_u (hv.lt_β e' he')] at hwv
    split_ifs at hwv
    · have h1 := emin_lt hv he'
      rw [hwv] at h1
      omega
    · rcases Gin_vertex hf hvf with ⟨e, he, j, rfl⟩ | ⟨x, hx, rfl⟩
      · exact J.u_ne_a (hv.lt_β e he) j j' hwv.symm
      · exact J.κ_ne_a (lt_supp hv hx) e' j' hwv.symm
  · rw [J.φ₁_κ (lt_supp hv hy)] at hwv
    have h1 := lt_supp hv hy
    rw [hwv] at h1
    omega

lemma Gin_cross {x y : ℕ} (h : s(x, y) ∈ J.Gin) : J.cls0 x ≠ J.cls0 y := by
  obtain ⟨e, he, hfe⟩ := mem_Gin.1 h
  rcases mem_expE.1 hfe with ⟨j, j', hjj, -, -, h'⟩ | h' | h'
  · refine cls_ne_of_eq (g := J.cls0) h' ?_
    rw [J.cls0_u, J.cls0_u]; exact hjj
  · refine cls_ne_of_eq (g := J.cls0) h' ?_
    rw [J.cls0_κ, J.cls0_u]; exact c_ne hv he
  · refine cls_ne_of_eq (g := J.cls0) h' ?_
    rw [J.cls0_κ, J.cls0_u]; exact (c_ne hv he).symm

/-! ### Neighbours in `Gin` -/

omit hv in
lemma cls0_nbU (e : Sym2 ℕ) (j₀ j : Fin (t + 1)) : J.cls0 (J.nbU e j₀ j) = j := by
  unfold nbU
  split_ifs with h1 h2
  · rw [J.cls0_κ, h1.2]
  · rw [J.cls0_κ, h2.2]
  · exact J.cls0_u e j

lemma mem_expE_u {e : Sym2 ℕ} (he : e ∈ J.G) {j₀ : Fin (t + 1)} {z : ℕ} :
    s(J.u e j₀, z) ∈ J.expE e ↔ ∃ j, j ≠ j₀ ∧ z = J.nbU e j₀ j := by
  have hc := c_ne hv he
  have hx := emin_lt hv he
  have hy := emax_lt hv he
  rw [mem_expE]
  constructor
  · rintro (⟨j, j', hjj, h1, h2, h⟩ | h | h)
    · rcases Sym2.eq_iff.1 h with ⟨a1, rfl⟩ | ⟨a1, rfl⟩
      · obtain rfl := (J.u_inj a1).2
        refine ⟨j', hjj.symm, ?_⟩
        unfold nbU
        rw [if_neg h1, if_neg h2]
      · obtain rfl := (J.u_inj a1).2
        refine ⟨j, hjj, ?_⟩
        unfold nbU
        rw [if_neg (fun h => h2 ⟨h.2, h.1⟩), if_neg (fun h => h1 ⟨h.2, h.1⟩)]
    · rcases Sym2.eq_iff.1 h with ⟨a1, -⟩ | ⟨a1, rfl⟩
      · exact absurd a1.symm (J.κ_ne_u hx e j₀)
      · obtain rfl := (J.u_inj a1).2
        refine ⟨J.c (emin e), hc, ?_⟩
        unfold nbU
        rw [if_neg (fun h => hc h.1.symm), if_pos ⟨rfl, rfl⟩]
    · rcases Sym2.eq_iff.1 h with ⟨a1, -⟩ | ⟨a1, rfl⟩
      · exact absurd a1.symm (J.κ_ne_u hy e j₀)
      · obtain rfl := (J.u_inj a1).2
        refine ⟨J.c (emax e), hc.symm, ?_⟩
        unfold nbU
        rw [if_pos ⟨rfl, rfl⟩]
  · rintro ⟨j, hjj, rfl⟩
    unfold nbU
    split_ifs with h1 h2
    · right; right
      rw [h1.1, Sym2.eq_swap]
    · right; left
      rw [h2.1, Sym2.eq_swap]
    · left
      exact ⟨j₀, j, hjj.symm, h1, h2, rfl⟩

lemma mem_Gin_u {e : Sym2 ℕ} (he : e ∈ J.G) {j₀ : Fin (t + 1)} {z : ℕ} :
    s(J.u e j₀, z) ∈ J.Gin ↔ s(J.u e j₀, z) ∈ J.expE e := by
  refine ⟨fun h => ?_, fun h => mem_Gin.2 ⟨e, he, h⟩⟩
  obtain ⟨e', he', hfe'⟩ := mem_Gin.1 h
  rcases mem_expE_vertex hfe' (Sym2.mem_mk_left _ _) with ⟨j, hj⟩ | h' | h'
  · obtain rfl := (J.u_inj hj).1
    exact hfe'
  · exact absurd h'.symm (J.κ_ne_u (emin_lt hv he') e j₀)
  · exact absurd h'.symm (J.κ_ne_u (emax_lt hv he') e j₀)

/-- An expansion vertex has exactly one neighbour in each other class. -/
lemma nbrs_u {e : Sym2 ℕ} (he : e ∈ J.G) {j₀ j : Fin (t + 1)} (hj : j ≠ j₀) :
    (supp J.Gin).filter (fun y => s(J.u e j₀, y) ∈ J.Gin ∧ J.cls0 y = j) = {J.nbU e j₀ j} := by
  ext y
  rw [mem_filter, mem_singleton, mem_Gin_u hv he, mem_expE_u hv he]
  constructor
  · rintro ⟨-, ⟨j', -, rfl⟩, hcl⟩
    rw [cls0_nbU] at hcl
    rw [hcl]
  · rintro rfl
    exact ⟨mem_supp.2 ⟨_, (mem_Gin_u hv he).2 ((mem_expE_u hv he).2 ⟨j, hj, rfl⟩),
      Sym2.mem_mk_right _ _⟩, ⟨j, hj, rfl⟩, cls0_nbU e j₀ j⟩

lemma card_nbrs_u {e : Sym2 ℕ} (he : e ∈ J.G) {j₀ j : Fin (t + 1)} (hj : j ≠ j₀) :
    #((supp J.Gin).filter (fun y => s(J.u e j₀, y) ∈ J.Gin ∧ J.cls0 y = j)) = 1 := by
  rw [nbrs_u hv he hj, card_singleton]

omit hv in
lemma mem_Gin_κ {v : ℕ} (hvβ : v < J.β) {z : ℕ} :
    s(J.κ v, z) ∈ J.Gin ↔ ∃ w, s(v, w) ∈ J.G ∧ z = J.u s(v, w) (J.c w) := by
  constructor
  · intro h
    obtain ⟨e, he, hfe⟩ := mem_Gin.1 h
    rcases mem_expE.1 hfe with ⟨j, j', -, -, -, h'⟩ | h' | h'
    · rcases Sym2.eq_iff.1 h' with ⟨a1, -⟩ | ⟨a1, -⟩
      · exact absurd a1 (J.κ_ne_u hvβ e j)
      · exact absurd a1 (J.κ_ne_u hvβ e j')
    · rcases Sym2.eq_iff.1 h' with ⟨a1, rfl⟩ | ⟨a1, -⟩
      · obtain rfl := J.κ_inj a1
        refine ⟨emax e, ?_, ?_⟩ <;> rw [mk_emin_emax]
        exact he
      · exact absurd a1 (J.κ_ne_u hvβ e _)
    · rcases Sym2.eq_iff.1 h' with ⟨a1, rfl⟩ | ⟨a1, -⟩
      · obtain rfl := J.κ_inj a1
        refine ⟨emin e, ?_, ?_⟩ <;> rw [Sym2.eq_swap, mk_emin_emax]
        exact he
      · exact absurd a1 (J.κ_ne_u hvβ e _)
  · rintro ⟨w, hw, rfl⟩
    refine mem_Gin.2 ⟨_, hw, mem_expE.2 (Or.inr ?_)⟩
    rcases Sym2.eq_iff.1 (mk_emin_emax s(v, w)).symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      rw [← h1, ← h2]
    · right
      rw [← h1, ← h2]

omit hv in
/-- The copy `κ v` has as many neighbours in each class as `v` has in `G`. -/
lemma card_nbrs_κ {v : ℕ} (hvβ : v < J.β) (j : Fin (t + 1)) :
    #((supp J.Gin).filter (fun y => s(J.κ v, y) ∈ J.Gin ∧ J.cls0 y = j)) =
      #((supp J.G).filter (fun w => s(v, w) ∈ J.G ∧ J.c w = j)) := by
  symm
  refine card_bij (fun w _ => J.u s(v, w) (J.c w)) ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter] at hw ⊢
    have h : s(J.κ v, J.u s(v, w) (J.c w)) ∈ J.Gin := (mem_Gin_κ hvβ).2 ⟨w, hw.2.1, rfl⟩
    exact ⟨mem_supp.2 ⟨_, h, Sym2.mem_mk_right _ _⟩, h, by rw [J.cls0_u, hw.2.2]⟩
  · intro w _ w' _ h
    exact Sym2.congr_right.1 (J.u_inj h).1
  · intro y hy
    rw [mem_filter] at hy
    obtain ⟨w, hw, rfl⟩ := (mem_Gin_κ hvβ).1 hy.2.1
    refine ⟨w, mem_filter.2 ⟨mem_supp.2 ⟨_, hw, Sym2.mem_mk_right _ _⟩, hw, ?_⟩, rfl⟩
    rw [← hy.2.2, J.cls0_u]

end valid

/-! ### Validity of `I₁` -/

lemma I₁_div (hv : J.KValid) : ∀ x ∈ supp J.I₁.H, ∀ j j', j ≠ J.I₁.c x → j' ≠ J.I₁.c x →
    #(J.I₁.H.filter fun e => x ∈ e ∧ j ∈ J.I₁.ecls e) =
      #(J.I₁.H.filter fun e => x ∈ e ∧ j' ∈ J.I₁.ecls e) := by
  intro x hx j j' hj hj'
  change #(J.Gin.filter fun f => x ∈ f ∧ j ∈ f.toFinset.image J.cls0) =
    #(J.Gin.filter fun f => x ∈ f ∧ j' ∈ f.toFinset.image J.cls0)
  change j ≠ J.cls0 x at hj
  change j' ≠ J.cls0 x at hj'
  rw [card_edges_cls hj, card_edges_cls hj']
  obtain ⟨f, hf, hxf⟩ := mem_supp.1 hx
  rcases Gin_vertex hf hxf with ⟨e, he, j₀, rfl⟩ | ⟨v, hv', rfl⟩
  · rw [J.cls0_u] at hj hj'
    rw [card_nbrs_u hv.toEValid he hj, card_nbrs_u hv.toEValid he hj']
  · rw [J.cls0_κ] at hj hj'
    have hvβ := lt_supp hv.toEValid hv'
    rw [card_nbrs_κ hvβ, card_nbrs_κ hvβ, ← card_edges_cls hj,
      ← card_edges_cls hj']
    exact hv.div v hv' j j' hj hj'

/-- **`I₁` is a valid transformer input.** -/
theorem I₁_valid (ht : 2 ≤ t) (hv : J.KValid) : J.I₁.Valid where
  two_le := ht
  lt_b := fun _ hf _ hvf => (Gin_lt_bnd hv.toEValid hf hvf).1
  φlt_b := fun _ hf _ hvf => φ₁_lt_bnd hv.toEValid hf hvf
  cross := fun _ _ h => Gin_cross hv.toEValid h
  φc := fun _ hf _ hvf => cls0_φ₁ hv.toEValid hf hvf
  HH' := fun _ hf _ hf' _ hvf => notMem_map_φ₁ hv.toEValid hf hf' hvf
  φinj := Gin_φinj hv.toEValid
  div := I₁_div hv

/-- The second graph of the first transformer is `Gatt`. -/
theorem I₁_H' (hv : J.EValid) : J.I₁.toKT.H' = J.Gatt := Gin_image hv

lemma I₁_b : J.I₁.b = J.bnd := rfl

lemma I₁_H : J.I₁.H = J.Gin := rfl

lemma bnd_le_top : J.bnd ≤ J.I₁.top := J.I₁.b_le_zbase.trans KInput.zbase_le_top

lemma I₁_cls {v : ℕ} (h : v < J.bnd) : J.I₁.cls v = J.cls0 v := J.I₁.cls_of_lt h

end KEInput

end BKLOTGen
