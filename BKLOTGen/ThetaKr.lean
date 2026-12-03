/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.MultigraphKr
public import BKLOT.Embedding
public import Mathlib.Data.Nat.Pairing

/-!
# The gadget `θ(K(N))` for `K_r` (Section 10.1 of BKLOT), with structural proofs

For an edge `e = w^{i₁}_{j₁} w^{i₂}_{j₂}` of `K_r(k)` (`r = s + 2`, `j₁ ≠ j₂`), the gadget `θ(e)`
consists of two sides of private copies `(σ, j)` (`σ : Bool`, `j < r`) of the classes, the side
`false` labelled by the part `i₁` and the side `true` by `i₂`, with all edges `(false, x)(true, y)`
for `x ≠ y` except `(false, j₁)(true, j₂)`, together with the two edges joining `w^{i₁}_{j₁}` to the
copy `(true, j₂)` and `w^{i₂}_{j₂}` to the copy `(false, j₁)`.

The article uses a single side (a copy of `K_r` minus an edge) when `i₁ = i₂`; we always use two
sides (a copy of `K_{r,r}` minus a perfect matching minus an edge). This changes nothing in
Propositions 10.4–10.6: every copy vertex still has exactly one neighbour in every other class
(all on the other side), so the gadget is `K_r`-divisible and locally balanced, and the number of
edges between two cells of different classes is still the number of blocks between their parts
plus the multiplicity of the edge (`ThetaKrCount`).

The local template is the relation `adjT j₁ j₂` on `LV s = Bool ⊕ (Bool × Fin r)` (`inl false`,
`inl true` are the endpoints); all its properties are proved by case analysis, for every `r`.
On `ℕ`, the vertex `w^i_j` is `kv (i, j) = r i + j < r k`, the copy `(σ, j)` of the block `(e, c)` is
`base e c + off σ j` with `base e c = r k + 2 r ⟨⟨kv e.1, kv e.2⟩, c⟩`.
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen.Bal

namespace ThK

variable {s : ℕ}

/-! ### The local template -/

/-- Local vertices of a block: the endpoints `inl false`, `inl true` and the copies `inr (σ, j)`. -/
abbrev LV (s : ℕ) := Bool ⊕ (Bool × Fin (s + 2))

/-- The side of a local vertex. -/
def side : LV s → Bool
  | .inl σ => σ
  | .inr q => q.1

/-- The class of a local vertex. -/
def tcl (j₁ j₂ : Fin (s + 2)) : LV s → Fin (s + 2)
  | .inl σ => if σ then j₂ else j₁
  | .inr q => q.2

/-- The adjacency of the template `θ(e)`, `e` of classes `j₁ j₂`. -/
def adjT (j₁ j₂ : Fin (s + 2)) : LV s → LV s → Prop
  | .inl _, .inl _ => False
  | .inl σ, .inr q => q.1 = !σ ∧ q.2 = (if σ then j₁ else j₂)
  | .inr q, .inl τ => q.1 = !τ ∧ q.2 = (if τ then j₁ else j₂)
  | .inr q, .inr q' => q'.1 = !q.1 ∧ q.2 ≠ q'.2 ∧ ¬ (q.1 = false ∧ q.2 = j₁ ∧ q'.2 = j₂) ∧
      ¬ (q.1 = true ∧ q.2 = j₂ ∧ q'.2 = j₁)

instance (j₁ j₂ : Fin (s + 2)) : DecidableRel (adjT j₁ j₂) := fun a b => by
  rcases a with σ | q <;> rcases b with τ | q' <;> simp only [adjT] <;> infer_instance

variable {j₁ j₂ : Fin (s + 2)}

theorem adjT_symm {a b : LV s} (h : adjT j₁ j₂ a b) : adjT j₁ j₂ b a := by
  rcases a with σ | ⟨σ, x⟩ <;> rcases b with τ | ⟨τ, y⟩
  · exact h
  · exact h
  · exact h
  · simp only [adjT] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    subst h1
    refine ⟨by cases σ <;> rfl, Ne.symm h2, fun ⟨h5, h6, h7⟩ => ?_, fun ⟨h5, h6, h7⟩ => ?_⟩
    · cases σ
      · exact absurd h5 (by decide)
      · exact h4 ⟨rfl, h7, h6⟩
    · cases σ
      · exact h3 ⟨rfl, h7, h6⟩
      · exact absurd h5 (by decide)

theorem adjT_comm {a b : LV s} : adjT j₁ j₂ a b ↔ adjT j₁ j₂ b a := ⟨adjT_symm, adjT_symm⟩

theorem adjT_irrefl (a : LV s) : ¬ adjT j₁ j₂ a a := by
  rcases a with σ | ⟨σ, x⟩
  · simp [adjT]
  · simp [adjT]

theorem adjT_inl {σ : Bool} {b : LV s} :
    adjT j₁ j₂ (.inl σ) b ↔ b = .inr (!σ, if σ then j₁ else j₂) := by
  rcases b with τ | ⟨τ, y⟩ <;> simp [adjT]

/-- The neighbour of class `c` of the copy `(σ, x)`. -/
def nb (j₁ j₂ : Fin (s + 2)) (σ : Bool) (x c : Fin (s + 2)) : LV s :=
  if σ = false ∧ x = j₁ ∧ c = j₂ then .inl true
  else if σ = true ∧ x = j₂ ∧ c = j₁ then .inl false
  else .inr (!σ, c)

theorem tcl_nb (σ : Bool) (x c : Fin (s + 2)) : tcl j₁ j₂ (nb j₁ j₂ σ x c) = c := by
  unfold nb
  split_ifs with h1 h2
  · simp [tcl, h1.2.2]
  · simp [tcl, h2.2.2]
  · rfl

theorem side_nb (σ : Bool) (x c : Fin (s + 2)) : side (nb j₁ j₂ σ x c) = !σ := by
  unfold nb
  split_ifs with h1 h2
  · simp [side, h1.1]
  · simp [side, h2.1]
  · rfl

theorem adjT_nb (h : j₁ ≠ j₂) (σ : Bool) {x c : Fin (s + 2)} (hc : c ≠ x) :
    adjT j₁ j₂ (.inr (σ, x)) (nb j₁ j₂ σ x c) := by
  unfold nb
  split_ifs with h1 h2
  · obtain ⟨rfl, rfl, rfl⟩ := h1
    simp [adjT]
  · obtain ⟨rfl, rfl, rfl⟩ := h2
    simp [adjT]
  · simp only [adjT, true_and]
    refine ⟨Ne.symm hc, ?_, ?_⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact h1 ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩; exact h2 ⟨rfl, rfl, rfl⟩

theorem eq_nb_of_adjT (h : j₁ ≠ j₂) {σ : Bool} {x : Fin (s + 2)} {b : LV s}
    (hb : adjT j₁ j₂ (.inr (σ, x)) b) :
    tcl j₁ j₂ b ≠ x ∧ b = nb j₁ j₂ σ x (tcl j₁ j₂ b) := by
  rcases b with τ | ⟨τ, y⟩
  · simp only [adjT] at hb
    obtain ⟨rfl, rfl⟩ := hb
    cases τ
    · exact ⟨by simpa [tcl] using h, by simp [tcl, nb]⟩
    · exact ⟨by simpa [tcl] using Ne.symm h, by simp [tcl, nb]⟩
  · simp only [adjT] at hb
    obtain ⟨h1, h2, h3, h4⟩ := hb
    subst h1
    refine ⟨Ne.symm h2, ?_⟩
    show _ = nb j₁ j₂ σ x y
    unfold nb
    rw [if_neg h3, if_neg h4]

/-- **The neighbours of a copy vertex**: one of each other class, all on the other side. -/
theorem card_nbr_inr (h : j₁ ≠ j₂) (σ : Bool) (x : Fin (s + 2)) (Q : Bool → Fin (s + 2) → Prop)
    [∀ a b, Decidable (Q a b)] :
    #(univ.filter fun b => adjT j₁ j₂ (.inr (σ, x)) b ∧ Q (side b) (tcl j₁ j₂ b)) =
      #(univ.filter fun c => c ≠ x ∧ Q (!σ) c) := by
  have hset : (univ.filter fun b => adjT j₁ j₂ (.inr (σ, x)) b ∧ Q (side b) (tcl j₁ j₂ b)) =
      (univ.filter fun c => c ≠ x ∧ Q (!σ) c).image (nb j₁ j₂ σ x) := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hb, hQ⟩
      obtain ⟨h1, h2⟩ := eq_nb_of_adjT h hb
      refine ⟨tcl j₁ j₂ b, ⟨h1, ?_⟩, h2.symm⟩
      have := side_nb (j₁ := j₁) (j₂ := j₂) σ x (tcl j₁ j₂ b)
      rw [← h2] at this
      rwa [this] at hQ
    · rintro ⟨c, ⟨hc, hQ⟩, rfl⟩
      exact ⟨adjT_nb h σ hc, by rwa [side_nb, tcl_nb]⟩
  rw [hset, card_image_of_injOn]
  intro c _ c' _ hcc
  have := congrArg (tcl j₁ j₂) hcc
  simpa [tcl_nb] using this

/-- The neighbours of an endpoint. -/
theorem card_nbr_inl (σ : Bool) (Q : Bool → Fin (s + 2) → Prop) [∀ a b, Decidable (Q a b)] :
    #(univ.filter fun b => adjT j₁ j₂ (.inl σ) b ∧ Q (side b) (tcl j₁ j₂ b)) =
      if Q (!σ) (if σ then j₁ else j₂) then 1 else 0 := by
  by_cases hQ : Q (!σ) (if σ then j₁ else j₂)
  · rw [if_pos hQ, card_eq_one]
    refine ⟨.inr (!σ, if σ then j₁ else j₂), ?_⟩
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_singleton, adjT_inl]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, hQ⟩
  · rw [if_neg hQ, card_eq_zero, filter_eq_empty_iff]
    rintro b - ⟨hb, hQb⟩
    rw [adjT_inl] at hb
    subst hb
    exact hQ hQb

/-- The local copy vertices have `r - 1` neighbours. -/
theorem card_nbr_inr_le (h : j₁ ≠ j₂) (σ : Bool) (x : Fin (s + 2)) :
    #(univ.filter fun b => adjT j₁ j₂ (.inr (σ, x)) b) ≤ s + 1 := by
  have := card_nbr_inr h σ x (fun _ _ => True)
  simp only [and_true] at this
  rw [this]
  have : #(univ.filter fun c : Fin (s + 2) => c ≠ x) = s + 1 := by
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; rfl
  omega

theorem tcl_ne_of_adjT (h : j₁ ≠ j₂) {a b : LV s} (hab : adjT j₁ j₂ a b) :
    tcl j₁ j₂ a ≠ tcl j₁ j₂ b := by
  rcases a with σ | ⟨σ, x⟩ <;> rcases b with τ | ⟨τ, y⟩
  · exact absurd hab id
  · simp only [adjT] at hab
    obtain ⟨-, rfl⟩ := hab
    cases σ <;> simp [tcl, h, Ne.symm h]
  · simp only [adjT] at hab
    obtain ⟨-, rfl⟩ := hab
    cases τ <;> simp [tcl, h, Ne.symm h]
  · simp only [adjT] at hab
    exact hab.2.1

/-- The template as an edge set. -/
def tmpl (j₁ j₂ : Fin (s + 2)) : Finset (Sym2 (LV s)) :=
  ((univ : Finset (LV s × LV s)).filter fun q => adjT j₁ j₂ q.1 q.2).image fun q => s(q.1, q.2)

theorem mem_tmpl {a b : LV s} : s(a, b) ∈ tmpl j₁ j₂ ↔ adjT j₁ j₂ a b := by
  simp only [tmpl, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨a', b'⟩, hab, he⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact adjT_symm hab
  · intro h
    exact ⟨(a, b), h, rfl⟩

/-! ### Numbering -/

theorem mul_add_inj {M a b c d : ℕ} (hb : b < M) (hd : d < M) (h : M * a + b = M * c + d) :
    a = c ∧ b = d := by
  have hM : 0 < M := by omega
  have h1 := congrArg (· / M) h
  have h2 := congrArg (· % M) h
  simp only [Nat.mul_add_div hM, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hd, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at h1 h2
  exact ⟨h1, h2⟩

variable {k : ℕ}

/-- The number of the vertex `w^i_j` of `K_r(k)`. -/
def kv (v : KV k s) : ℕ := (s + 2) * v.1.val + v.2.val

theorem kv_lt (v : KV k s) : kv v < (s + 2) * k := by
  unfold kv
  have h1 := v.2.isLt
  have h2 : (s + 2) * (v.1.val + 1) ≤ (s + 2) * k := Nat.mul_le_mul_left _ v.1.isLt
  rw [Nat.mul_succ] at h2
  omega

theorem kv_inj {v w : KV k s} (h : kv v = kv w) : v = w := by
  unfold kv at h
  obtain ⟨h1, h2⟩ := mul_add_inj v.2.isLt w.2.isLt h
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- The offset of the copy `(σ, j)` in its block. -/
def off (σ : Bool) (j : Fin (s + 2)) : ℕ := if σ then s + 2 + j.val else j.val

theorem off_lt (σ : Bool) (j : Fin (s + 2)) : off σ j < 2 * (s + 2) := by
  have := j.isLt
  unfold off; split_ifs <;> omega

theorem off_inj {σ τ : Bool} {j j' : Fin (s + 2)} (h : off σ j = off τ j') : σ = τ ∧ j = j' := by
  have := j.isLt; have := j'.isLt
  unfold off at h
  cases σ <;> cases τ <;> simp only [Bool.false_eq_true, if_false, if_true] at h <;>
    first | exact ⟨rfl, Fin.ext (by omega)⟩ | omega

/-- The first private vertex number of a block. -/
def base (e : KV k s × KV k s) (c : ℕ) : ℕ :=
  (s + 2) * k + 2 * (s + 2) * Nat.pair (Nat.pair (kv e.1) (kv e.2)) c

theorem base_ge (e : KV k s × KV k s) (c : ℕ) : (s + 2) * k ≤ base e c := by
  unfold base; omega

theorem base_inj {e e' : KV k s × KV k s} {c c' : ℕ} {q q' : Bool × Fin (s + 2)}
    (h : base e c + off q.1 q.2 = base e' c' + off q'.1 q'.2) : e = e' ∧ c = c' ∧ q = q' := by
  unfold base at h
  have h' : 2 * (s + 2) * Nat.pair (Nat.pair (kv e.1) (kv e.2)) c + off q.1 q.2 =
      2 * (s + 2) * Nat.pair (Nat.pair (kv e'.1) (kv e'.2)) c' + off q'.1 q'.2 := by omega
  obtain ⟨h1, h2⟩ := mul_add_inj (off_lt _ _) (off_lt _ _) h'
  rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at h1
  obtain ⟨hσ, hj⟩ := off_inj h2
  exact ⟨Prod.ext (kv_inj h1.1.1) (kv_inj h1.1.2), h1.2, Prod.ext hσ hj⟩

/-- The global number of a local vertex of the block `(e, c)`. -/
def loc (e : KV k s × KV k s) (c : ℕ) : LV s → ℕ
  | .inl σ => if σ then kv e.2 else kv e.1
  | .inr q => base e c + off q.1 q.2

theorem loc_inl_lt (e : KV k s × KV k s) (c : ℕ) (σ : Bool) : loc e c (.inl σ) < (s + 2) * k := by
  simp only [loc]; split_ifs
  · exact kv_lt _
  · exact kv_lt _

theorem loc_inr (e : KV k s × KV k s) (c : ℕ) (q : Bool × Fin (s + 2)) :
    loc e c (.inr q) = base e c + off q.1 q.2 := rfl

theorem loc_false (e : KV k s × KV k s) (c : ℕ) : loc e c (.inl false) = kv e.1 := rfl

theorem loc_true (e : KV k s × KV k s) (c : ℕ) : loc e c (.inl true) = kv e.2 := rfl

theorem loc_inj {e : KV k s × KV k s} {c : ℕ} (he : e.1.2 ≠ e.2.2) {a b : LV s}
    (h : loc e c a = loc e c b) : a = b := by
  rcases a with σ | q <;> rcases b with τ | q'
  · cases σ <;> cases τ <;> simp only [loc, if_true, Bool.false_eq_true, if_false] at h
    · rfl
    · exact absurd (congrArg Prod.snd (kv_inj h)) he
    · exact absurd (congrArg Prod.snd (kv_inj h)).symm he
    · rfl
  · have := loc_inl_lt e c σ; have := base_ge e c; rw [h, loc_inr] at *; omega
  · have := loc_inl_lt e c τ; have := base_ge e c; rw [← h, loc_inr] at *; omega
  · rw [(base_inj h).2.2]

/-! ### The gadget on `ℕ` -/

/-- The edges of the block `(e, c)`. -/
def blk (e : KV k s × KV k s) (c : ℕ) : Finset (Sym2 ℕ) :=
  (tmpl e.1.2 e.2.2).image (Sym2.map (loc e c))

/-- The union of the blocks of `S`. -/
def Th (S : Finset ((KV k s × KV k s) × ℕ)) : Finset (Sym2 ℕ) := S.biUnion fun p => blk p.1 p.2

/-- The blocks of `S` come from edges of `K_r(k)`. -/
def Ok (S : Finset ((KV k s × KV k s) × ℕ)) : Prop := ∀ p ∈ S, p.1.1.2 ≠ p.1.2.2

theorem mem_blk {e : KV k s × KV k s} {c : ℕ} {z : Sym2 ℕ} :
    z ∈ blk e c ↔ ∃ a b, adjT e.1.2 e.2.2 a b ∧ z = s(loc e c a, loc e c b) := by
  simp only [blk, mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    induction w using Sym2.ind with
    | _ a b => exact ⟨a, b, mem_tmpl.1 hw, Sym2.map_mk _ _ _⟩
  · rintro ⟨a, b, h, rfl⟩
    exact ⟨_, mem_tmpl.2 h, Sym2.map_mk _ _ _⟩

theorem mk_mem_Th {S : Finset ((KV k s × KV k s) × ℕ)} {p : (KV k s × KV k s) × ℕ}
    (hp : p ∈ S) {a b : LV s} (h : adjT p.1.1.2 p.1.2.2 a b) :
    s(loc p.1 p.2 a, loc p.1 p.2 b) ∈ Th S :=
  mem_biUnion.2 ⟨p, hp, mem_blk.2 ⟨a, b, h, rfl⟩⟩

/-- The block and local vertex of a private vertex. -/
theorem priv_eq {p : (KV k s × KV k s) × ℕ} {q : Bool × Fin (s + 2)} {e : KV k s × KV k s}
    {c : ℕ} {u : LV s} (h : base e c + off q.1 q.2 = loc p.1 p.2 u) :
    p = (e, c) ∧ u = .inr q := by
  rcases u with σ | q'
  · have := loc_inl_lt p.1 p.2 σ; have := base_ge e c; omega
  · rw [loc_inr] at h
    obtain ⟨h1, h2, h3⟩ := base_inj h
    exact ⟨Prod.ext h1.symm h2.symm, by rw [h3]⟩

/-- An edge at a private vertex lies in its block. -/
theorem edge_block {S : Finset ((KV k s × KV k s) × ℕ)} {x : ℕ} {e : KV k s × KV k s}
    {c : ℕ} {q : Bool × Fin (s + 2)} (h : s(x, base e c + off q.1 q.2) ∈ Th S) :
    (e, c) ∈ S ∧ ∃ u', adjT e.1.2 e.2.2 (.inr q) u' ∧ x = loc e c u' := by
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 h
  obtain ⟨a, b, hab, hz⟩ := mem_blk.1 hz
  rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨rfl, rfl⟩ := priv_eq h2
    exact ⟨hp, a, adjT_symm hab, h1⟩
  · obtain ⟨rfl, rfl⟩ := priv_eq h2
    exact ⟨hp, b, hab, h1⟩

/-- An edge at a vertex of `K_r(k)` joins it to the copy of the other endpoint in a block. -/
theorem edge_kv {S : Finset ((KV k s × KV k s) × ℕ)} {w : KV k s} {x : ℕ}
    (h : s(kv w, x) ∈ Th S) :
    ∃ p ∈ S, (p.1.1 = w ∧ x = loc p.1 p.2 (.inr (true, p.1.2.2))) ∨
      (p.1.2 = w ∧ x = loc p.1 p.2 (.inr (false, p.1.1.2))) := by
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 h
  obtain ⟨a, b, hab, hz⟩ := mem_blk.1 hz
  have key : ∀ a' b' : LV s, adjT p.1.1.2 p.1.2.2 a' b' → kv w = loc p.1 p.2 a' →
      x = loc p.1 p.2 b' →
      ∃ p ∈ S, (p.1.1 = w ∧ x = loc p.1 p.2 (.inr (true, p.1.2.2))) ∨
        (p.1.2 = w ∧ x = loc p.1 p.2 (.inr (false, p.1.1.2))) := by
    intro a' b' hab' h1 h2
    rcases a' with σ | q
    · rw [adjT_inl] at hab'
      subst hab'
      cases σ
      · exact ⟨p, hp, Or.inl ⟨(kv_inj h1).symm, h2⟩⟩
      · exact ⟨p, hp, Or.inr ⟨(kv_inj h1).symm, h2⟩⟩
    · rw [loc_inr] at h1
      have := kv_lt w; have := base_ge p.1 p.2; omega
  rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key a b hab h1 h2
  · exact key b a (adjT_symm hab) h1 h2

theorem loopless_Th {S : Finset ((KV k s × KV k s) × ℕ)} (hS : Ok S) :
    ∀ z ∈ Th S, ¬ z.IsDiag := by
  intro z hz
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 hz
  obtain ⟨a, b, hab, rfl⟩ := mem_blk.1 hz
  rw [Sym2.mk_isDiag_iff]
  intro h
  rw [loc_inj (hS p hp) h] at hab
  exact adjT_irrefl _ hab

theorem touches_Th (S : Finset ((KV k s × KV k s) × ℕ)) : Touches 0 (Th S) :=
  fun z _ => ⟨z.out.1, Sym2.out_fst_mem z, Nat.zero_le _⟩

/-- Every edge of `Th S` has a private vertex. -/
theorem exists_private {S : Finset ((KV k s × KV k s) × ℕ)} {z : Sym2 ℕ} (hz : z ∈ Th S) :
    ∃ p ∈ S, ∃ q : Bool × Fin (s + 2), ∃ x, z = s(x, base p.1 p.2 + off q.1 q.2) := by
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 hz
  obtain ⟨a, b, hab, rfl⟩ := mem_blk.1 hz
  rcases a with σ | q
  · rw [adjT_inl] at hab
    subst hab
    exact ⟨p, hp, _, loc p.1 p.2 (.inl σ), rfl⟩
  · exact ⟨p, hp, q, loc p.1 p.2 b, by rw [loc_inr, Sym2.eq_swap]⟩

/-- **(10.3)**: `θ` has back-degeneracy `r - 1`. -/
theorem natDegen_Th {S : Finset ((KV k s × KV k s) × ℕ)} (hS : Ok S) :
    NatDegen (s + 1) (Th S) := by
  intro v
  by_cases h : ∃ p ∈ S, ∃ q : Bool × Fin (s + 2), v = base p.1 p.2 + off q.1 q.2
  · obtain ⟨p, hp, q, rfl⟩ := h
    calc #(backNbrs (Th S) (base p.1 p.2 + off q.1 q.2))
        ≤ #((univ.filter fun b => adjT p.1.1.2 p.1.2.2 (.inr q) b).image (loc p.1 p.2)) := by
          refine card_le_card fun u hu => ?_
          obtain ⟨-, hu⟩ := mem_backNbrs.1 hu
          obtain ⟨-, u', hu', rfl⟩ := edge_block hu
          exact mem_image.2 ⟨u', mem_filter.2 ⟨mem_univ _, hu'⟩, rfl⟩
      _ ≤ _ := card_image_le
      _ ≤ s + 1 := card_nbr_inr_le (hS p hp) q.1 q.2
  · push Not at h
    have hemp : backNbrs (Th S) v = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      obtain ⟨huv, hu⟩ := mem_backNbrs.1 hu
      obtain ⟨p, hp, q, x, hz⟩ := exists_private hu
      rcases Sym2.eq_iff.1 hz with ⟨-, h2⟩ | ⟨h1, h2⟩
      · exact h p hp q h2
      · -- `u` is the private vertex, `v` the other endpoint
        subst h1
        have hv : s(v, base p.1 p.2 + off q.1 q.2) ∈ Th S := by
          rw [Sym2.eq_swap]; exact hu
        obtain ⟨-, u', -, hv'⟩ := edge_block hv
        rcases u' with σ | q'
        · have := loc_inl_lt p.1 p.2 σ; have := base_ge p.1 p.2; omega
        · exact h p hp q' hv'
    rw [hemp]
    simp

theorem supp_Th_subset (S : Finset ((KV k s × KV k s) × ℕ)) :
    supp (Th S) ⊆ (univ : Finset (KV k s)).image kv ∪
      S.biUnion fun p => (univ : Finset (Bool × Fin (s + 2))).image
        fun q => base p.1 p.2 + off q.1 q.2 := by
  intro v hv
  obtain ⟨z, hz, hvz⟩ := mem_supp.1 hv
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 hz
  obtain ⟨a, b, -, rfl⟩ := mem_blk.1 hz
  have hloc : ∀ u : LV s, loc p.1 p.2 u ∈ (univ : Finset (KV k s)).image kv ∪
      S.biUnion fun p => (univ : Finset (Bool × Fin (s + 2))).image
        fun q => base p.1 p.2 + off q.1 q.2 := by
    intro u
    rcases u with σ | q
    · refine mem_union_left _ (mem_image.2 ?_)
      cases σ
      · exact ⟨_, mem_univ _, rfl⟩
      · exact ⟨_, mem_univ _, rfl⟩
    · exact mem_union_right _ (mem_biUnion.2 ⟨p, hp, mem_image.2 ⟨q, mem_univ _, rfl⟩⟩)
  rcases Sym2.mem_iff.1 hvz with rfl | rfl
  · exact hloc a
  · exact hloc b

theorem card_supp_Th (S : Finset ((KV k s × KV k s) × ℕ)) :
    #(supp (Th S)) ≤ (s + 2) * k + 2 * (s + 2) * #S := by
  refine (card_le_card (supp_Th_subset S)).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add ?_ ?_
  · refine card_image_le.trans ?_
    simp [Fintype.card_prod, Nat.mul_comm]
  · refine card_biUnion_le.trans ?_
    calc ∑ p ∈ S, #((univ : Finset (Bool × Fin (s + 2))).image
          fun q => base p.1 p.2 + off q.1 q.2)
        ≤ ∑ _p ∈ S, 2 * (s + 2) := sum_le_sum fun p _ => card_image_le.trans (by simp)
      _ = 2 * (s + 2) * #S := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

theorem Th_disjoint {S S' : Finset ((KV k s × KV k s) × ℕ)} (h : Disjoint S S') :
    Disjoint (Th S) (Th S') := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨p, hp, q, x, rfl⟩ := exists_private hz
  exact disjoint_left.1 h hp (edge_block hz').1

theorem Th_union (S S' : Finset ((KV k s × KV k s) × ℕ)) : Th (S ∪ S') = Th S ∪ Th S' :=
  union_biUnion

theorem Th_mono {S S' : Finset ((KV k s × KV k s) × ℕ)} (h : S ⊆ S') : Th S ⊆ Th S' :=
  biUnion_subset_biUnion_of_subset_left _ h

/-! ### Labels -/

/-- The label (cell) of a local vertex of a block. -/
def blab (e : KV k s × KV k s) (u : LV s) : KV k s :=
  (if side u then e.2.1 else e.1.1, tcl e.1.2 e.2.2 u)

theorem blab_false (e : KV k s × KV k s) : blab e (.inl false) = e.1 := by
  simp [blab, side, tcl]

theorem blab_true (e : KV k s × KV k s) : blab e (.inl true) = e.2 := by
  simp [blab, side, tcl]

theorem blab_inr (e : KV k s × KV k s) (σ : Bool) (j : Fin (s + 2)) :
    blab e (.inr (σ, j)) = (if σ then e.2.1 else e.1.1, j) := rfl

theorem blab_cpy1 (e : KV k s × KV k s) : blab e (.inr (true, e.2.2)) = e.2 := by
  simp [blab, side, tcl]

theorem blab_cpy0 (e : KV k s × KV k s) : blab e (.inr (false, e.1.2)) = e.1 := by
  simp [blab, side, tcl]

open Classical in
/-- The label of a vertex of `θ`. -/
noncomputable def glab (x : ℕ) : Option (KV k s) :=
  if h : ∃ v : KV k s, kv v = x then some h.choose
  else if h : ∃ q : ((KV k s × KV k s) × ℕ) × (Bool × Fin (s + 2)),
      base q.1.1 q.1.2 + off q.2.1 q.2.2 = x
    then some (blab h.choose.1.1 (.inr h.choose.2)) else none

theorem glab_kv (v : KV k s) : glab (k := k) (s := s) (kv v) = some v := by
  have h : ∃ w : KV k s, kv w = kv v := ⟨v, rfl⟩
  rw [glab, dif_pos h, kv_inj h.choose_spec]

theorem glab_base (e : KV k s × KV k s) (c : ℕ) (q : Bool × Fin (s + 2)) :
    glab (k := k) (s := s) (base e c + off q.1 q.2) = some (blab e (.inr q)) := by
  have h1 : ¬ ∃ w : KV k s, kv w = base e c + off q.1 q.2 := by
    rintro ⟨w, hw⟩
    have := kv_lt w; have := base_ge e c; omega
  have h2 : ∃ q' : ((KV k s × KV k s) × ℕ) × (Bool × Fin (s + 2)),
      base q'.1.1 q'.1.2 + off q'.2.1 q'.2.2 = base e c + off q.1 q.2 := ⟨((e, c), q), rfl⟩
  rw [glab, dif_neg h1, dif_pos h2]
  obtain ⟨he, -, hq⟩ := base_inj h2.choose_spec
  rw [he, hq]

theorem glab_loc (e : KV k s × KV k s) (c : ℕ) (u : LV s) :
    glab (k := k) (s := s) (loc e c u) = some (blab e u) := by
  rcases u with σ | q
  · cases σ
    · rw [loc_false, glab_kv, blab_false]
    · rw [loc_true, glab_kv, blab_true]
  · rw [loc_inr, glab_base]

/-- Adjacent vertices of `θ` have labels in different classes. -/
theorem cross_Th {S : Finset ((KV k s × KV k s) × ℕ)} (hS : Ok S) {a b : ℕ}
    (h : s(a, b) ∈ Th S) :
    ∃ va vb : KV k s, glab (k := k) (s := s) a = some va ∧ glab (k := k) (s := s) b = some vb ∧
      va.2 ≠ vb.2 := by
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 h
  obtain ⟨u, v, huv, hz⟩ := mem_blk.1 hz
  have hc := tcl_ne_of_adjT (hS p hp) huv
  rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, _, glab_loc _ _ _, glab_loc _ _ _, hc⟩
  · exact ⟨_, _, glab_loc _ _ _, glab_loc _ _ _, Ne.symm hc⟩

end ThK

end BKLOTGen.Bal
