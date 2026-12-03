/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.CoinsKr

/-!
# A clique-robust random reserve (towards Lemma 8.1 of BKLOT for `K_r`)

Keep every edge of `E` independently with probability `ρ` (`rset E ω`, `ω : E → Bool`). For a
family `A` of pairwise disjoint `j`-sets and a set `B` disjoint from them, `pc F A B` counts the
pairs `(C, w) ∈ A × B` such that all spokes `w c` (`c ∈ C`) are edges of `F`. The spokes of
different pairs are different edges, so `pc (rset E ω) A B` is a sum of products of coins over
disjoint supports with mean `ρ ^ j · pc E A B`, and the Bernstein bound of EGJ gives exponential
concentration (`pProb_badTest_le`). There are at most `(N + 1) ^ (j N + 1)` families of disjoint
`j`-sets (`card_fam_le`, `N = |V|`), so a union bound gives a reserve `R ⊆ E` which is
**robust**: for every `1 ≤ j ≤ J` and every test `(A, B)` with `|A|, |B| ≥ d` and
`|A| |B| ≤ 2 pc E A B`, `ρ ^ j pc E A B ≤ 2 pc R A B` (`exists_robust_reserve`), as soon as
`J (N+1)^(JN+1) 2^N exp(-τ²/(2(|E|+τ))) < 1` with `τ = ρ^J d²/4` (an `exp(-Ω(n²))` against an
`exp(O(n log n))`).

This is the property that replaces the regularity-based Proposition 8.8 of BKLOT: iterated Hall
with deficiency then gives almost perfect `K_{r-1}`-matchings of `R[N_G(v)]` even after deleting a
sparse set of used edges (see `PLAN_THEOREM_1_1.md`, W6).
-/

@[expose] public section

open Finset Pseudorandom BKLOTGen.Coins

namespace BKLOTGen.ResKr

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The reserve: the edges of `E` whose coin shows heads. -/
def rset (E : Finset (Sym2 V)) (ω : E → Bool) : Finset (Sym2 V) :=
  (univ.filter fun i : E => ω i = true).map (Function.Embedding.subtype _)

theorem mem_rset {E : Finset (Sym2 V)} {ω : E → Bool} {e : Sym2 V} :
    e ∈ rset E ω ↔ ∃ h : e ∈ E, ω ⟨e, h⟩ = true := by
  simp [rset]

theorem rset_subset (E : Finset (Sym2 V)) (ω : E → Bool) : rset E ω ⊆ E := fun _ he =>
  (mem_rset.1 he).1

/-- All spokes `w c` (`c ∈ C`) of the pair `p = (C, w)` lie in `F`. -/
def Spk (F : Finset (Sym2 V)) (p : Finset V × V) : Prop := ∀ c ∈ p.1, s(p.2, c) ∈ F

instance (F : Finset (Sym2 V)) : DecidablePred (Spk F) := fun p => by
  unfold Spk; infer_instance

/-- The number of complete pairs `(C, w) ∈ A × B`. -/
def pc (F : Finset (Sym2 V)) (A : Finset (Finset V)) (B : Finset V) : ℕ :=
  #((A ×ˢ B).filter (Spk F))

/-- The coins of the spokes of a pair. -/
def supp (E : Finset (Sym2 V)) (p : Finset V × V) : Finset E :=
  (p.1.image fun c => s(p.2, c)).subtype (· ∈ E)

theorem mem_supp {E : Finset (Sym2 V)} {p : Finset V × V} {i : E} :
    i ∈ supp E p ↔ ∃ c ∈ p.1, s(p.2, c) = i.1 := by
  simp [supp, mem_subtype]

theorem card_supp {E : Finset (Sym2 V)} {p : Finset V × V} (hp : Spk E p) :
    #(supp E p) = #p.1 := by
  rw [supp, card_subtype, filter_true_of_mem, card_image_of_injective _
    (fun c c' h => Sym2.congr_right.1 h)]
  intro e he
  obtain ⟨c, hc, rfl⟩ := mem_image.1 he
  exact hp c hc

theorem spk_iff {E : Finset (Sym2 V)} {ω : E → Bool} {p : Finset V × V} (hp : Spk E p) :
    (∀ i ∈ supp E p, ω i = true) ↔ Spk (rset E ω) p := by
  constructor
  · intro h c hc
    exact mem_rset.2 ⟨hp c hc, h ⟨_, hp c hc⟩ (mem_supp.2 ⟨c, hc, rfl⟩)⟩
  · intro h i hi
    obtain ⟨c, hc, hci⟩ := mem_supp.1 hi
    obtain ⟨hE', hω⟩ := mem_rset.1 (h c hc)
    have : i = ⟨s(p.2, c), hE'⟩ := Subtype.ext hci.symm
    rw [this]
    exact hω

theorem pc_rset_eq (E : Finset (Sym2 V)) (A : Finset (Finset V)) (B : Finset V) (ω : E → Bool) :
    (pc (rset E ω) A B : ℝ) = sumInd ((A ×ˢ B).filter (Spk E)) (supp E) ω := by
  unfold pc sumInd
  have h : ∀ p ∈ (A ×ˢ B).filter (Spk E),
      ind (supp E p) ω = if Spk (rset E ω) p then 1 else 0 := by
    intro p hp
    rw [ind_eq]
    exact if_congr (spk_iff (mem_filter.1 hp).2) rfl rfl
  rw [sum_congr rfl h, sum_boole, filter_filter]
  congr 2
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun c hc => rset_subset E ω (h2 c hc), h2⟩
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, h2⟩

theorem pE_pc {ρ : ℝ} (E : Finset (Sym2 V)) {A : Finset (Finset V)} {B : Finset V} {j : ℕ}
    (hA : ∀ C ∈ A, #C = j) :
    pE (coin ρ) (sumInd ((A ×ˢ B).filter (Spk E)) (supp E)) = ρ ^ j * pc E A B := by
  rw [pE_sumInd]
  have : ∀ p ∈ (A ×ˢ B).filter (Spk E), ρ ^ #(supp E p) = ρ ^ j := by
    intro p hp
    obtain ⟨hpAB, hsp⟩ := mem_filter.1 hp
    rw [card_supp hsp, hA p.1 (mem_product.1 hpAB).1]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem supp_disjoint {E : Finset (Sym2 V)} {A : Finset (Finset V)} {B : Finset V}
    (hA : (A : Set (Finset V)).PairwiseDisjoint id) (hAB : ∀ C ∈ A, Disjoint C B) :
    ∀ p ∈ (A ×ˢ B).filter (Spk E), ∀ p' ∈ (A ×ˢ B).filter (Spk E), p ≠ p' →
      Disjoint (supp E p) (supp E p') := by
  intro p hp p' hp' hne
  obtain ⟨hpA, hpB⟩ := mem_product.1 (mem_filter.1 hp).1
  obtain ⟨hpA', hpB'⟩ := mem_product.1 (mem_filter.1 hp').1
  refine disjoint_left.2 fun i hi hi' => ?_
  obtain ⟨c, hc, hci⟩ := mem_supp.1 hi
  obtain ⟨c', hc', hci'⟩ := mem_supp.1 hi'
  rcases Sym2.eq_iff.1 (hci.trans hci'.symm) with ⟨hw, hcc⟩ | ⟨hw, -⟩
  · subst hcc
    have hCC : p.1 = p'.1 := by
      by_contra h
      exact disjoint_left.1 (hA hpA hpA' h) hc hc'
    exact hne (Prod.ext hCC hw)
  · exact disjoint_left.1 (hAB p'.1 hpA') (hw ▸ hc') hpB

/-! ### Tests and the union bound -/

/-- A test: pairwise disjoint `j`-sets `A`, a set `B` disjoint from them, both of size at least
`d`, with at least half of the pairs complete in `E`. -/
def Test (E : Finset (Sym2 V)) (j d : ℕ) (A : Finset (Finset V)) (B : Finset V) : Prop :=
  (∀ C ∈ A, #C = j) ∧ (A : Set (Finset V)).PairwiseDisjoint id ∧ (∀ C ∈ A, Disjoint C B) ∧
    d ≤ #A ∧ d ≤ #B ∧ ((#A : ℝ) * #B ≤ 2 * pc E A B)

/-- The robustness property of a reserve `R ⊆ E`. -/
def Robust (E R : Finset (Sym2 V)) (ρ : ℝ) (J d : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ J → ∀ A B, Test E j d A B → ρ ^ j * pc E A B ≤ 2 * pc R A B

/-- The exponent of the union bound. -/
noncomputable def theta (E : Finset (Sym2 V)) (ρ : ℝ) (J d : ℕ) : ℝ :=
  Real.exp (-((ρ ^ J * d ^ 2 / 4) ^ 2 / (2 * (#E + ρ ^ J * d ^ 2 / 4))))

theorem pProb_badTest_le (E : Finset (Sym2 V)) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {J d j : ℕ}
    (hd : 1 ≤ d) (hj : j ≤ J) {A : Finset (Finset V)} {B : Finset V} (hT : Test E j d A B) :
    pProb (coin ρ) (fun ω => ¬ (ρ ^ j * pc E A B ≤ 2 * pc (rset E ω) A B)) ≤
      theta E ρ J d := by
  obtain ⟨hA, hdisj, hAB, hdA, hdB, hdense⟩ := hT
  set τ : ℝ := ρ ^ J * d ^ 2 / 4 with hτ
  set t : ℝ := ρ ^ j * pc E A B / 2 with ht
  have hρJ : ρ ^ J ≤ ρ ^ j := pow_le_pow_of_le_one h0.le h1 hj
  have hdA' : (d : ℝ) ≤ #A := by exact_mod_cast hdA
  have hdB' : (d : ℝ) ≤ #B := by exact_mod_cast hdB
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdd : (d : ℝ) ^ 2 ≤ (#A : ℝ) * #B := by
    rw [sq]; exact mul_le_mul hdA' hdB' (by linarith) (by linarith)
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have htτ : τ ≤ t := by
    rw [hτ, ht]
    have h2 : (d : ℝ) ^ 2 / 2 ≤ pc E A B := by linarith
    have h3 : ρ ^ J * ((d : ℝ) ^ 2 / 2) ≤ ρ ^ j * pc E A B :=
      mul_le_mul hρJ h2 (by positivity) (by positivity)
    linarith
  have ht0 : 0 < t := lt_of_lt_of_le hτ0 htτ
  have hmean := pE_pc (ρ := ρ) E (B := B) hA
  calc pProb (coin ρ) (fun ω => ¬ (ρ ^ j * pc E A B ≤ 2 * pc (rset E ω) A B))
      ≤ pProb (coin ρ) (fun ω => t ≤ pE (coin ρ) (sumInd ((A ×ˢ B).filter (Spk E)) (supp E)) -
          sumInd ((A ×ˢ B).filter (Spk E)) (supp E) ω) := by
        refine pProb_mono (coin_pmf h0.le h1) fun ω h => ?_
        rw [hmean, ← pc_rset_eq, ht]
        push_neg at h
        linarith
    _ ≤ Real.exp (-(t ^ 2 / (2 * (#(((A ×ˢ B).filter (Spk E)).biUnion (supp E)) + t)))) :=
        lower_tail_sumInd h0.le h1 (supp_disjoint hdisj hAB) ht0
    _ ≤ Real.exp (-(t ^ 2 / (2 * (#E + t)))) := by
        refine exp_tail_mono_K (Nat.cast_nonneg _) ht0.le ?_
        have := (card_le_univ (((A ×ˢ B).filter (Spk E)).biUnion (supp E))).trans_eq
          (Fintype.card_coe E)
        exact_mod_cast this
    _ ≤ theta E ρ J d := exp_tail_mono (Nat.cast_nonneg _) hτ0.le htτ

/-- The candidate families of disjoint `j`-sets. -/
def fam (V : Type*) [Fintype V] [DecidableEq V] (j : ℕ) : Finset (Finset (Finset V)) :=
  (powersetCard j (univ : Finset V)).powerset.filter fun A => #A ≤ Fintype.card V

theorem mem_fam_of_test {E : Finset (Sym2 V)} {j d : ℕ} (hj : 1 ≤ j) {A : Finset (Finset V)}
    {B : Finset V} (hT : Test E j d A B) : A ∈ fam V j := by
  obtain ⟨hA, hdisj, -⟩ := hT
  refine mem_filter.2 ⟨mem_powerset.2 fun C hC => mem_powersetCard.2 ⟨subset_univ _, hA C hC⟩, ?_⟩
  have h1 : #(A.biUnion id) = ∑ C ∈ A, #C :=
    card_biUnion fun C hC C' hC' h => hdisj hC hC' h
  have h2 : ∑ C ∈ A, #C = #A * j := by
    rw [sum_congr rfl hA, sum_const, smul_eq_mul]
  have h3 : #(A.biUnion id) ≤ Fintype.card V := card_le_univ _
  calc #A ≤ #A * j := Nat.le_mul_of_pos_right _ hj
    _ ≤ Fintype.card V := by omega

theorem card_fam_le (j J : ℕ) (hj : j ≤ J) :
    #(fam V j) ≤ (Fintype.card V + 1) ^ (J * Fintype.card V + 1) := by
  set N := Fintype.card V
  have hsub : fam V j ⊆ (range (N + 1)).biUnion
      fun a => powersetCard a (powersetCard j (univ : Finset V)) := by
    intro A hA
    obtain ⟨hA1, hA2⟩ := mem_filter.1 hA
    exact mem_biUnion.2 ⟨#A, mem_range.2 (by omega), mem_powersetCard.2 ⟨mem_powerset.1 hA1, rfl⟩⟩
  have hb : (N.choose j) ≤ (N + 1) ^ j :=
    (Nat.choose_le_pow N j).trans (Nat.pow_le_pow_left (by omega) j)
  calc #(fam V j) ≤ _ := card_le_card hsub
    _ ≤ ∑ a ∈ range (N + 1), #(powersetCard a (powersetCard j (univ : Finset V))) :=
        card_biUnion_le
    _ ≤ ∑ _a ∈ range (N + 1), (N + 1) ^ (j * N) := by
        refine sum_le_sum fun a ha => ?_
        rw [card_powersetCard, card_powersetCard, card_univ]
        have ha' : a ≤ N := by have := mem_range.1 ha; omega
        calc (N.choose j).choose a ≤ (N.choose j) ^ a := Nat.choose_le_pow _ _
          _ ≤ ((N + 1) ^ j) ^ a := Nat.pow_le_pow_left hb a
          _ ≤ ((N + 1) ^ j) ^ N := Nat.pow_le_pow_right (by positivity) ha'
          _ = (N + 1) ^ (j * N) := by rw [← pow_mul]
    _ = (N + 1) * (N + 1) ^ (j * N) := by rw [sum_const, card_range, smul_eq_mul]
    _ = (N + 1) ^ (j * N + 1) := by ring
    _ ≤ (N + 1) ^ (J * N + 1) :=
        Nat.pow_le_pow_right (by omega) (by have := Nat.mul_le_mul_right N hj; omega)

/-- The bad event: some test fails. -/
def Bad (E : Finset (Sym2 V)) (ρ : ℝ) (J d : ℕ) (ω : E → Bool) : Prop :=
  ∃ j ∈ Icc 1 J, ∃ A ∈ fam V j, ∃ B ∈ (univ : Finset V).powerset,
    Test E j d A B ∧ ¬ (ρ ^ j * pc E A B ≤ 2 * pc (rset E ω) A B)

theorem robust_of_not_bad {E : Finset (Sym2 V)} {ρ : ℝ} {J d : ℕ} {ω : E → Bool}
    (h : ¬ Bad E ρ J d ω) : Robust E (rset E ω) ρ J d := by
  intro j hj1 hjJ A B hT
  by_contra hc
  exact h ⟨j, mem_Icc.2 ⟨hj1, hjJ⟩, A, mem_fam_of_test hj1 hT, B, mem_powerset.2 (subset_univ _),
    hT, hc⟩

theorem pProb_bad_le (E : Finset (Sym2 V)) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {J d : ℕ}
    (hd : 1 ≤ d) :
    pProb (coin ρ) (Bad E ρ J d) ≤
      (J * (Fintype.card V + 1) ^ (J * Fintype.card V + 1) * 2 ^ Fintype.card V : ℝ) *
        theta E ρ J d := by
  classical
  have hP := coin_pmf (ι := E) h0.le h1
  set θ := theta E ρ J d
  have hθ : 0 ≤ θ := (Real.exp_pos _).le
  -- one test
  have hone : ∀ j ∈ Icc 1 J, ∀ A ∈ fam V j, ∀ B ∈ (univ : Finset V).powerset,
      pProb (coin ρ) (fun ω : E → Bool => Test E j d A B ∧
        ¬ (ρ ^ j * pc E A B ≤ 2 * pc (rset E ω) A B)) ≤ θ := by
    intro j hj A _ B _
    by_cases hT : Test E j d A B
    · refine (pProb_mono hP fun ω h => h.2).trans ?_
      exact pProb_badTest_le E h0 h1 hd (mem_Icc.1 hj).2 hT
    · refine (pProb_mono hP (T := fun _ => False) fun ω h => hT h.1).trans ?_
      have : pProb (coin ρ) (fun _ : E → Bool => False) = 0 := by
        unfold pProb; simp [pE]
      rw [this]; exact hθ
  have hB : ∀ j ∈ Icc 1 J, ∀ A ∈ fam V j,
      pProb (coin ρ) (fun ω : E → Bool => ∃ B ∈ (univ : Finset V).powerset, Test E j d A B ∧
        ¬ (ρ ^ j * pc E A B ≤ 2 * pc (rset E ω) A B)) ≤ 2 ^ Fintype.card V * θ := by
    intro j hj A hA
    refine (pProb_exists_le hP _ _).trans ?_
    calc _ ≤ ∑ _B ∈ (univ : Finset V).powerset, θ := sum_le_sum fun B hB' => hone j hj A hA B hB'
      _ = 2 ^ Fintype.card V * θ := by
          rw [sum_const, card_powerset, card_univ, nsmul_eq_mul]; push_cast; ring
  have hA : ∀ j ∈ Icc 1 J,
      pProb (coin ρ) (fun ω : E → Bool => ∃ A ∈ fam V j, ∃ B ∈ (univ : Finset V).powerset,
        Test E j d A B ∧ ¬ (ρ ^ j * pc E A B ≤ 2 * pc (rset E ω) A B)) ≤
        (Fintype.card V + 1) ^ (J * Fintype.card V + 1) * (2 ^ Fintype.card V * θ) := by
    intro j hj
    refine (pProb_exists_le hP _ _).trans ?_
    calc _ ≤ ∑ _A ∈ fam V j, 2 ^ Fintype.card V * θ := sum_le_sum fun A hA' => hB j hj A hA'
      _ = #(fam V j) * (2 ^ Fintype.card V * θ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_fam_le j J (mem_Icc.1 hj).2
  refine (pProb_exists_le hP _ _).trans ?_
  calc _ ≤ ∑ _j ∈ Icc 1 J,
        (Fintype.card V + 1 : ℝ) ^ (J * Fintype.card V + 1) * (2 ^ Fintype.card V * θ) :=
        sum_le_sum fun j hj => hA j hj
    _ = _ := by
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        push_cast
        ring

/-- **A robust reserve exists.** -/
theorem exists_robust_reserve (E : Finset (Sym2 V)) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {J d : ℕ}
    (hd : 1 ≤ d)
    (hcount : (J * (Fintype.card V + 1) ^ (J * Fintype.card V + 1) * 2 ^ Fintype.card V : ℝ) *
      theta E ρ J d < 1) :
    ∃ R ⊆ E, Robust E R ρ J d := by
  obtain ⟨ω, -, hω⟩ := exists_of_pProb_lt_one (coin_pmf h0.le h1)
    (lt_of_le_of_lt (pProb_bad_le E h0 h1 hd) hcount)
  exact ⟨rset E ω, rset_subset E ω, robust_of_not_bad hω⟩

end BKLOTGen.ResKr
