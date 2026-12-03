# Plan: Theorem 1.1 of BKLOT for `K_r`, `r ≥ 4` (and Theorem 1.2 (ii) via Montgomery)

Status file for the continuation of `bklot_general` (2026-12-02). Package local only.

## 0. Target and the key simplification

The paper proves Theorem 1.1 at the optimal density `1 - 1/(r+1)`. That needs, at two places,
the multipartite Hajnal–Szemerédi theorem (Theorem 6.2, Keevash–Mycroft / Lo–Markström):
perfect `K_{r-1}`-matchings in `(r-1)`-partite graphs of density `1 - 1/(r-1) + γ`
(transformers, Lemma 6.1; cover-down, Lemma 9.1 (ii)). Neither that theorem nor the
`K_r`-version of Haxell–Rödl (Theorem 1.5) is formalized anywhere (registry checked
2026-12-02: Haxell–Rödl only for triangles, PALOMAR-2026-10-15-000011; Pippenger–Spencer
2026-10-28-000018 is the only nibble).

For the applications that remain conditional (Theorem 1.2 (ii), Theorem 1.4 for `r ≥ 4`) only
the density `δ = 1 - 1/(10⁶ r³)` of Montgomery is needed. **Plan: prove Theorem 1.1 for `K_r`
under the extra hypothesis `1 - c_r ≤ δ`** (explicit `c_r`, e.g. `c_r = 1/(100 r²)`), exactly as
the registered `r = 3` entry assumed `3/4 ≤ δ`. At density `1 - c_r`:

* every gadget of degeneracy `d` with `d c_r < 1` embeds greedily (Lemma 5.1/5.2);
* perfect `K_t`-matchings exist by iterated Hall (`BKLOTGen/CliqueMatching.lean`, done), so
  Theorem 6.2 is not needed;
* many edge-disjoint perfect `K_t`-matchings exist (remove one, repeat), which is what the
  deterministic potential sweep of the `r = 3` engine (`Sweep.lean`) needs as "spread"
  matchings in Lemma 9.1.

Then: `Thm11 (r) : ApproxThresholdLE r η δ → 1 - c_r ≤ δ → Cor16 r δ'` (form to be fixed), and
with Haxell–Rödl for `K_r` + Montgomery (require `jtraverso/montgomery-fractional-clique-
decompositions @ c638d93`, PALOMAR-2026-11-03-000019) Theorem 1.2 (ii) and unconditional
Theorem 1.4 via `BKLOT2017General.theorem_1_4_of_cor16`.

## 1. Map of the `r = 3` engine (`triangle-decompositions-tripartite @ fd5c713`, required)

Generic (no triangle content; reusable by `require`, import `BKLOT.<File>`):

| File(s) | Content | Use for `K_r` |
|---|---|---|
| `Embedding`, `EmbeddingMany` | Lemma 5.1/5.2: greedy labelled embeddings of gadgets on `ℕ` | as is |
| `Partition71`, `PartitionSeq*`, `PartSeq*` | Prop. 7.1, Lemma 7.2 (partition sequences) — written for `Fin 3` classes but the splitting is per class | check `Fin 3` uses (1–5 per file); likely re-state for `Fin r` |
| `Reserve`, `Lemma74`, `Cor75*` | random reserves, Lemma 7.4, Cor. 7.5 | `Reserve` generic; `Lemma74`/`Cor75` use `Fin 3` (6–11 hits): redo for `Fin r` |
| `BipSpread`, `Sweep`, `Lemma91` | potential sweep (deterministic Lemma 9.1) | `Sweep` is generic in the "provider"; the provider must give perfect `K_{r-1}`-matchings instead of perfect matchings |
| `Rook`, `Routing*` | deterministic replacement of the random graph of Lemma 10.9 | as is |
| `Theta*`, `Multigraph`, `Deg*`, `Edge*`, `Excess`, `Units`, `BalArith` | §10 balancing graph for triangles (gadgets `θ`, Dickson irreducibles) | §10 must be redone: gadgets for `K_r` (Prop. 10.3–10.11) |
| `Transformer*`, `Absorber*`, `Lemma64`, `Lemma66`, `AbsTri*` | §6 for triangles | redo for `K_r` (`K_{r-1}`-matchings `F¹ₓ, F²ₓ` replace the matchings `M₁ x, M₂ x`) |
| `Reserve81`, `Prop89`, `Prop810`, `Core81*`, `Bridge81`, `Lemma81` | §8 without regularity, via fractional threshold + vendored Haxell–Rödl for triangles | redo: hypothesis = approximate threshold (`ApproxThresholdLE`), divisible removal for `K_r` (Prop. 8.9/8.10 generalize), star covers need `K_{r-1}`-matchings |
| `Lemma111*`, `Lemma112*`, `FinalAbs`, `Thm11` | §11 assembly | redo for `Fin r` |

Vendored code inside the `r = 3` entry (`BKLOT/Vendor`) is used only through that entry.

## 2. Work packages for `K_r` (in order)

1. **W1 perfect `K_t`-matchings** (density `1 - 1/(2(t-1))`): iterated Hall. **Done**
   (`BKLOTGen/CliqueMatching.lean`, `exists_perfect_clique_matching`).
2. **W2 robust version**: `q` pairwise edge-disjoint perfect `K_t`-matchings when every vertex
   misses at most `s` vertices per class and `2(t-1)(s+q) ≤ m` (remove and repeat). Gives the
   spread providers of the sweep and the `F¹ₓ, F²ₓ` of Lemma 6.1.
3. **W3 transformers (Lemma 6.1, Claim 1 and 2 for `K_r`)**: abstract construction on `ℕ`
   (like `Transformer.lean`), the two decompositions; embedding via W1/W2 + `EmbeddingMany`.
4. **W4 absorbers (Lemma 6.3–6.6 for `K_r`)**: canonical graph `M_h`, `(H, M_h)`-transformer,
   many edge-disjoint absorbers.
5. **W5 vortex (Prop. 7.1, Lemma 7.2, 7.4, Cor. 7.5 for `Fin r`)**.
6. **W6 Lemma 8.1 for `K_r`** from `ApproxThresholdLE`.
7. **W7 cover-down (Lemma 9.1, Cor. 9.3, 9.4)** via `Sweep` + W2.
8. **W8 balancing graph (§10, Lemma 10.1)** — largest piece (the `r = 3` version is ~4 500 lines).
9. **W9 assembly (Lemmas 11.1, 11.2, Theorem 1.1, Cor. 1.6 under `1 - c_r ≤ δ`)**.
10. **W10 Haxell–Rödl for `K_r`** (fractional ⇒ approximate), e.g. via Pippenger–Spencer
    (2026-10-28-000018) on the hypergraph of copies of `K_r` after a regularity-free rounding,
    or Yuster's argument; then Theorem 1.2 (ii) with Montgomery and unconditional Theorem 1.4.

Estimated size by the `r = 3` reference (22 000 lines): W3–W4 3–4 k, W5 1–2 k (mostly
re-indexing), W6 3 k, W7 1 k, W8 5–6 k, W9 3 k, W10 3–5 k lines.

## 3. Status

* Done in this package: Proposition 3.1, Section 3.2, Corollary 1.6 for `r = 3` (commit
  `d8984d3`).
* **W1 done**: `BKLOTGen.exists_perfect_clique_matching` (`CliqueMatching.lean`): `W : Fin t →
  Finset α`, `|W i| = m`, every `v ∈ W i` has at most `s` non-neighbours in `W j` (`j ≠ i`),
  `2 (t-1) s ≤ m` ⇒ `f : Fin m → Fin t → α`, `f p i ∈ W i`, injective in `p`, cliques; plus
  `perfect_clique_matching_surj`.
* **W2 done**: `BKLOTGen.exists_clique_matching_family` (`CliqueMatchings.lean`): pairwise disjoint
  `W i`, `2 (t-1) (s+q) ≤ m` ⇒ `q` pairwise edge-disjoint perfect `K_t`-matchings
  (`IsCliqueMatchingFamily`).
* **W3a done** (`TransformerKr.lean`, `KTData.transformer`): Claim 1 of Lemma 6.1 for `K_r`. For
  data `H, X, φ, Z, S, F₁, F₂` satisfying `KTData.Valid` (freshness of `Z e`, `S x`; `F₁ x` lives on
  `S x ∪ Z x` and covers it, `F₂ x` lives on and covers `S x`), `T = (A - H) ∪ B` equals
  `(A' - H') ∪ B'` (`T_eq`), is edge-disjoint from `H` and `H'`, and if the two clique families
  `fam`, `fam'` consist of `r`-sets with pairwise edge-disjoint cliques, then
  `IsKDecomp r (T ∪ H) fam` and `IsKDecomp r (T ∪ H') fam'`.
* **W3b done** (`TransformerKrDisj.lean`, `KTData.transformer_of_SValid`, axioms standard):
  under the structural conditions `KTData.SValid r` (`|Z e| = r-2`, `Z`'s and `S`'s disjoint and
  fresh, `H`/`H'` vertex-disjoint, `φ` injective on edges, `F₁ x`, `F₂ x` families of disjoint
  `(r-1)`-sets, `|C ∩ C'| ≤ 1` for `C ∈ F₁ x`, `C' ∈ F₂ x`, `Z x` independent in `F₁ x`) and
  `2 ≤ r`, `T` is an `(H, H')`-transformer with explicit `K_r`-decompositions `fam`, `fam'`.
* **W3c done** (Claim 2, abstract form; `TransformerKrData.lean`, `TransformerKrValid.lean`,
  `TransformerKrDegen.lean`). The design note of the previous session (choose `S x` in the host
  by averaging) is **not needed**: as in the `r = 3` entry, the whole transformer is built
  abstractly on `ℕ` and embedded greedily afterwards, and its back-degeneracy is `2 (r - 1)`,
  independent of `|H|`. Concretely, `KInput t` (`r = t + 1`: `H`, `φ`, classes `c`, bound `b`)
  with `KInput.Valid` (`2 ≤ t`, vertices of `H`, `φ(H)` below `b`, `H` `r`-partite, `φ`
  class-preserving, `H`/`φ(H)` vertex-disjoint, `φ` edge-injective, `K_r`-divisibility in the form
  `#{e ∋ x : j ∈ c(e)}` independent of `j ≠ c x`); fresh codes `zc e j` (`Z e`), `sc x j i`
  (`S x`, rows `i < m = 2 t (|H|+1)`), classes `cls`; `F₂ x` = rows; `F₁ x` from W1 in the
  auxiliary graph `Gx x` (non-adjacent iff both in `Z x` or same row): `KInput.exists_good`.
  Results: `KInput.sValid : I.toKT.SValid (t+1)`, `KInput.concrete_transformer` (T is an
  `(H, φ(H))`-transformer with explicit decompositions), `KInput.concrete_transformer_embeddable`
  (every edge crosses `cls`, `Touches b`, `NatDegen (2 t)`, vertices `< top`).
* **W4a done** (`KDecompAlg.lean`): `HasKDecomp`, `IsKDecomp.union`, `IsKDecomp.image` (maps
  injective on the clique vertices), `IsKTransformer`, `IsKAbsorber`,
  `IsKTransformer.compose64` (Lemma 6.4 core: `T₁ ∪ T₂ ∪ Gin ∪ Att` is an `(H, M)`-transformer),
  `IsKTransformer.absorber65` (Lemma 6.5 core: `T' ∪ T'' ∪ M ∪ K` is an absorber for `H`).
  `KrHost.lean`: `augR`, `card_common_augR` (room for degeneracy `d`), `image_subset_edgeFinset`,
  `HasKDecomp.image_of_injOn`.
* **W4b–W4e done (2026-12-02, second session)** — Section 6 for `K_r` complete:
  1. `ExpansionKr.lean`, `ExpansionKrImage.lean` (Fact 6.3): `KEInput` (slots `cd s j`), `κ`, `u`,
     `a`, `expE`, `Gin`, `attS`, `Att`, `Gatt`, `φ₁`; `Gin_image`, `Gin_φinj`.
  2. `ExpansionKrValid.lean`: generic block `xblk x y U a b` (`mem_xblk`, `image_xblk`,
     `xblk_swap`), `expE e = xblk (κ x) (κ y) (u e) (c x) (c y)`; `KEInput.KValid` (= `EValid` +
     divisibility in the form of `KInput.Valid.div`); neighbour counts `nbrs_u` (one neighbour
     `nbU e j₀ j` per class), `card_nbrs_κ` (copies keep class degrees), `card_edges_cls`
     (edge counts = neighbour counts); **`I₁_valid : J.I₁.Valid`**, `I₁_H' : I₁.toKT.H' = Gatt`.
  3. `ExpansionKrM.lean`: `typs t` (pairs `i < i'`), `KMData` (`mv`, `wv p k j`, `h`), `Mblock`,
     `Mh`, `typ`, `φ₂` (decoding), `KMValid` (hubs/expansion vertices below `β`, classes,
     injectivity, `idx` bijective per type); `image_expE_φ₂`, `Gin_φ₂inj`, **`I₂_valid`**,
     `I₂_H' : I₂.toKT.H' = Mh` (`I₂ = ⟨Gin, φ₂, I₁.cls, I₁.top⟩`).
  4. `FrameKr.lean`: **`lemma64 : Disjoint G Mh → IsKTransformer (t+1) (TG M idx) G Mh`**
     (`TG = T₁ ∪ T₂ ∪ Gin ∪ Att`), plus `cross_TG` (classes `I₂.cls`), `touches_TG` (`β`),
     `below_TG` (`I₂.top`), `natDegen_TG : NatDegen (2t)` (ownership of ranges; `Gin`, `Att`
     have back-degeneracy `t`).
  5. `AbsorberKrCount.lean`: equal numbers of edges of each type (`card_typ_eq`, double
     counting + divisibility), `exists_idx`.
  6. `AbsorberKr.lean`: `cc` (classes extended mod `r`), `MA` (= `M_h`, `h = hA`), `JH`, `topA`,
     `KA` (= `h K_r`), `JK`, `idxK`, `absorber idx = JH.TG ∪ JK.TG ∪ Mh ∪ KA`; `JH_valid`,
     `JK_valid`, `exists_JH_idx`, `JK_mvalid`; **`lemma65 : IsKAbsorber (t+1) (absorber idx) G`**,
     `exists_absorber`.
  7. `AbsorberKrEmb.lean`: `KInput.T_vertex`, `clsA`, `cross_absorber`, `absorber_loopless`,
     `touches_absorber` (`β`), `natDegen_absorber : NatDegen (2t)`.
  8. `AbsorberKrSize.lean`: `bndF`, `topF`, `absBoundK` (monotone), `card_supp_absorber`.
  9. `Lemma66Kr.lean`: `relabelK` (via `BKLOT.enc/dec/vset`), `relabelK_valid`,
     `embedded_absorberK`, **`exists_absorbers_Kr`** (Lemma 6.6 for `K_r`: room condition
     `2t(θ+B+mB) + 2mB²/θ + B < n - 2ts - 2t - k`, `B = absBoundK t k k² k²`).
  Next (as of the second session): W5, then W6–W10 as in §2.
  W5 notes (survey 2026-12-02): `Fin 3` occurrences in the `r = 3` files — `Partition71` 5,
  `PartitionSeq` 2, `PartitionSeqDeg` 1, `PartitionSeqMain` 1, `PartSeqChild` 1, `PartSeqStruct` 0,
  `Reserve` 0 (reuse as is), `Lemma74` 6, `Cor75` 11, `Cor75Exists` 1. The degree-split
  (`exists_degree_split`, `eqSizes*`) is generic and can be imported; restate
  `exists_kpartition`, `exists_partSeq_main`, `exists_reserve_seq`, `Cor75Hyp`/`cor75_*`,
  `exists_cor75` for `part : W → Fin r` (proofs per class, unchanged arithmetic).
  Axioms of W4: `checks/AxW4.lean` (only propext, Classical.choice, Quot.sound; commit `e69ed0c`).
* **W5 done (2026-12-02, third session; commit `dae0ed6`)** — namespace `BKLOTGen.Vortex`,
  `part : W → Fin nc` (the class count is `nc`, since `r` is the child index in the `r = 3`
  proofs). Only the class-dependent declarations are restated; the class-free ones (`eqSizes`,
  `exists_degree_split`, `child_size_bounds`, `rd`, `ratio_step`, `thetaSched*`,
  `partSeq_levels`, `crossE`, `insideE`, `nextE`, `nbIn`, `dg`, `codeg`, `exists_reserve`, …)
  are used as `BKLOT.<name>` from the dependency (generator `scripts/gen_vortex.py`, then manual
  patches; do not rerun it over the patched files).
  1. `VortexPart.lean`: `cls`, `exists_kpartition` (Prop. 7.1 one level), `card_eq_mul_cls`
     (`#X = nc * N`), `exists_partSeq`, `partSeq_rd`.
  2. `VortexSeq.lean`: `room_thetaSched` (now with `1 ≤ nc` and
     `2^25 (nc k^6)/α^4 ≤ n/k^ℓ`), `exists_partSeq_main` (Lemma 7.2), `exists_partSeq_full`.
  3. `VortexReserve.lean`: `childCells`, `nbrCells`, `LevelOK`, `exists_reserve_seq` (Lemma 7.4;
     test-family bound `k nc + |parent| nc ≤ K |S|²`).
  4. `VortexCor75.lean`: `Cor75Hyp` (now `hγ : 4 nc k γ ≤ α`; degree hypothesis kept as
     `(3/4 + ε) n`, which holds under `1 - c_r ≤ δ`), `Cor75Hyp.bound`, `cor75_i`–`cor75_iv`.
  5. `VortexCor75Exists.lean`: `exists_cor75` (`1 ≤ nc`, `γ = α/(4 nc k)`, `hbig2` with `+ 3`).
  Axioms: `checks/AxW5.lean` (propext, Classical.choice, Quot.sound).
* **W6 started** (commit below, axioms `checks/AxW6a.lean` standard): `DivRemovalKr.lean`, `Vortex.exists_divisible_removal` (Prop. 8.9 for `nc`
  classes: per pair of classes the prescribed degrees `c + a_{v,j'} + p_v` have equal sums, so
  `BKLOT.exists_degree_subgraph` applies; minima via `Finset.exists_min_image`). Remaining W6: reserve for `nc` classes (`exists_reserve81`), star cover for `K_r` (wall below), approximate packing from `ApproxThresholdLE`, assembly.
* **W6 wall (analysis 2026-12-02).** The `r = 3` Lemma 8.1 covers the stars of the high-leftover
  vertices `b ∈ B` by triangles `b x y` with `xy` in a *sparse random reserve* `R` (density
  `ρ ≤ γ`, needed so that unused reserve edges keep `Δ(H) ≤ γ n`), via Hall in the bipartite
  graph `R[P_b]` with robust edge counts (`exists_star_cover`, `hrob`). For `K_r` this needs a
  perfect `K_{r-1}`-matching of `P_b` inside the `ρ`-dense `R`; W1/W2 do not apply (they need
  relative density `1 - 1/(2(r-2))`), and iterated Hall needs clique-level robustness of `R`
  ("every family of ≥ d disjoint `(s)`-cliques and every large `T` span an `R`-clique-extension"),
  which needs exponential tails + a union bound over clique families — not available in
  `BKLOT.Reserve` (moment bounds only). Possible routes: (a) swap the roles — take the star edges
  `b x` in a reserve star and the clique `K_{r-1}` among `N_R(b)` in the dense part of `G` *before*
  the approximate decomposition is applied (requires reserving, for every potential `b`, a dense
  set; `B` is not known in advance); (b) prove the exponential reserve lemma (Chernoff +
  union bound) and clique robustness; (c) use the `r = 3` statement shape with the reserve
  replaced by `q` edge-disjoint W2 families inside `N_R(b)` (Cor 7.5 (iv)-type density of `G` in
  `N_R(b)`, but then `R` must contain the edges `b x`, i.e. the stars are covered with reserve
  stars and `K_{r-1}`-matchings of `G'`-edges, which collides with the approximate packing using
  `G'`). Route (b) is the faithful one.
* **W7 design (feasible with W1/W2).** Paper Lemma 9.1 asks for edge-disjoint perfect
  `K_{r-1}`-matchings `T_i` of dense sets `W^i` (pairwise intersections `≤ 2r²γn`, each vertex in
  `≤ 2kγn` sets). Under `1 - c_r ≤ δ`, W2 gives inside each `G[W^i]` (minus used edges) `Q`
  edge-disjoint perfect `K_{r-1}`-matchings, so the minimum-weight one has weight `≤ total/Q`:
  this is the spread provider. The `r = 3` potential sweep (`BKLOT.Sweep`, partner involutions)
  must be rewritten for clique matchings: represent a matching by `cl : V → Finset V` (the clique
  of `a`); the used count of `y` rises by `m ≤ r - 2` (partners of `y` inside `N_x`), and
  `2^m ≤ 1 + 2^{r-2} m` replaces `2^{[f y ∈ N_x]} = 1 + [f y ∈ N_x]` in `pot_step_mem_term`, the
  spread bound becoming `∑_y ∑_{z ∈ cl y \ {y}} w y z ≤ β ∑∑ w`. Estimated 450 lines (sweep) +
  150 (provider from W2) + 150 (Lemma 9.1) + 300 (Cor. 9.3/9.4).
* **W7a done (2026-12-02, fourth session)** — Lemma 9.1 for `K_r` (deterministic):
  1. `CliqueSweep.lean` (namespace `BKLOTGen.CSweep`): generic potential sweep for matchings given
     as edge sets `M` inside `N x` with degree `≤ L` and an abstract property `Good x M`;
     `pot` (`2^{used} (1+q)^{cnt}`), `pot_step` (needs only the spread for the step weight `wt`
     and `2^L β |N x₀ ∩ N x| ≤ q`; key inequality `2^m ≤ 1 + 2^L m`), `used_le_of_pot`,
     `CProvider`, **`sweep`**.
  2. `CliqueProvider.lean`: `cliqueEdges`, `IsPerfectCM`, `dgIn_cliqueEdges_le` (`≤ t - 1`),
     `disjoint_cliqueEdges` (families of W2 are edge-disjoint), `minusE`,
     **`cprovider_of_W2`** (`2 (t-1)(s + s₁ + Q) ≤ m`, `β = 1/Q`), `pot_empty_le`,
     **`lemma91Kr`**. Axioms: `checks/AxW7.lean`.
  Remaining W7: Cor. 9.3/9.4 (choose `q`, `s₁`, check `pot ∅ U < 2^{s₁+1}` from the parameters:
  `|U| D (1+q)^T < 2^{s₁+1}` with `T` = max number of neighbourhoods through a vertex; note this
  needs `q T ≲ s₁`, i.e. `2^{r-2} T codeg / Q ≲ s₁`, so `Q` must be linear in the class size
  `m` and `codeg · T ≪ m s₁` — check against the paper's `|W^i ∩ W^j| ≤ 2r²γn`, `T ≤ 2kγn`,
  `s₁ ≈ γ^{3/2} n` before stating), and the assembly of the `K_r`'s `{x} ∪ clique`.
* **W6 route chosen: (b)** with EGJ (`jtraverso/pseudorandom-hypergraph-matchings @ 3957f3c`,
  PALOMAR-2026-10-17-000004): `PseudorandomLib/Bernstein.lean` has `pE_upper_tail` /
  `pE_lower_tail` (Bernstein for functions of independent coordinates with bounded coordinate
  gaps `CoordGap` and rare coordinates `CoordRare`). Plan: (1) reserve `R` = independent
  `ρ`-coins on the edges of `G` (product space `P e = Bernoulli ρ`); (2) for every vertex `y`,
  class `j`, and set `S ⊆ V_j` of size `≥ d` from a family of polynomially many *test sets*
  (neighbourhoods and common neighbourhoods in `G` of `≤ r - 1` vertices), `d_R(y, S) ≈ ρ |S|`
  with failure `exp(-c ρ d)`; union bound over `n^{r}` tests; (3) a `K_{r-1}`-matching of
  `P_b ⊆ N_G(b)` inside `R` then follows by iterated Hall *in `G`-cliques whose last edges are
  in `R`*: extend class by class, a `G`-clique `C` (built so far) is joined to `w` if all
  edges `wc` are in `R`; `R`-common neighbourhoods of `C` in `P_b` have size `≈ ρ^{|C|} |P_b|`
  by (2) applied iteratively (test sets = `R`-common neighbourhoods are random, so instead test
  the `G`-common neighbourhoods and use independence of the coins on the new edges at each
  extension step — a martingale/exposure order, `freedman_two_sided` in EGJ). The Hall condition
  for sets of cliques needs the union bound over *families* of cliques; with exponential tails
  `exp(-c ρ^{r} d m)` vs. `n^{O(d)}` families this works for `d ≥ C log n / ρ^r`, and small
  families are handled by degrees. Estimated 1.5–2.5 k lines; not started.
