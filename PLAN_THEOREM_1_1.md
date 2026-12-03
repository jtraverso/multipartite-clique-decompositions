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
* **W7b feasibility of Cor. 9.3/9.4 (fifth session, 2026-12-02): FEASIBLE.** The worry above came
  from the text extraction of the PDF, which drops Greek letters: Lemma 9.1 (iii) reads
  `|W^{i₁} ∩ W^{i₂}| ≤ 2 r ρ² n` and Cor. 9.3 (iii) `|N(x,W) ∩ N(x',W)| ≤ 2 ρ² |W|` — the
  codegree is **quadratic** in `ρ` (two independent `ρ`-random neighbourhoods), not `2r²ρn`.
  Computation, in units of the class size `m := |W₁|` of the part `W` (`≈ n/k`), `t = r - 1`:
  - neighbourhood classes `m_x = d(x, W_j) ≥ μ ρ m` (application: `m_x ≈ ρ d_{x,U_j}` with
    `d_{x,U_j} ≥ (1 - c_r - ε)|U_j|` by the partition sequence, so `μ = 1/2` works);
  - non-neighbours inside the classes `s ≤ σ m_x` (needs `σ ≤ 1/(8(r-2))`, see W9 note below);
  - `s₁ = Q = ⌊μ ρ m /(8 r)⌋`: then `2(r-2)(s + s₁ + Q) ≤ m_x/4 + m_x/2 ≤ m_x` (`hm`);
  - codegree `c₀ ≤ 2 r ρ² m`, so `q := 2^{r-2} c₀ / Q ≤ 2^{r+3} r² ρ / μ` (`hcodeg`, factor 2
    for the floor);
  - `T ≤ 2 k ρ m` (Cor. 9.3 (iv)), so `q T ≤ 2^{r+4} r² k ρ² m / μ`;
  - `pot ∅ U ≤ |U| D (1+q)^T ≤ |U| D e^{qT}` with `|U| ≤ r n`, `D ≤ r m`; `pot ∅ U < 2^{s₁+1}`
    follows from `log₂(r² n²) ≤ s₁/2` and `1.45 q T ≤ s₁/2`, i.e.
    **`ρ ≤ μ² / (2^{r+11} r³ k)`** and `m / log m ≥ C r/(μ ρ)`.
  Both are compatible with the paper's hierarchy `1/m ≪ α ≪ η ≪ ρ ≪ 1/k ≪ ε ≪ 1/r` (Lemma
  11.1/11.2; the condition on `ρ` is level-independent, the size condition holds at the last
  level since `1/m ≪ ρ`). The paper's own `s₁ = ρ^{3/2} n` would also work
  (`ρ^{1/2} ≪ 1/(2^r r² k)`), but `s₁ = Θ(ρm/r)` gives more room. No re-choice of `c_r` is needed
  for Cor. 9.3/9.4 themselves; `c_r` enters only through `σ` (W9 note).
  **W9 note (needed later):** the formalized `cor75_iv` (`VortexCor75.lean`) gives only
  `d(y, N_R(x,T)) ≥ ρ/2 · d(x,T) + ρ/64 · |T|` (relative density `1/2`, enough for matchings,
  `r = 3`). W2 needs relative density `1 - 1/(2(r-2))`: a `K_r` version
  `d(y, N_R(x,T)) ≥ |N_R(x,T)| - (c' ρ + O(α))|T|` with `c' ≈ c_r + ε` (from
  `|N_G(x,T) \ N_G(y,T)| ≤ (c_r + ε)|T|` and the reserve test sets), so `σ ≈ (c_r+ε)/(1-c_r)` and
  **`c_r = 1/(16 r)`** suffices for `σ ≤ 1/(8(r-2))`.
* **W7b done (fifth session)** — Cor. 9.3/9.4 for `K_r` (`r = t + 1`), axioms `checks/AxW7b.lean`:
  1. `Cor93Kr.lean`: `HasKDecomp.biUnion`; `apexCliques x f` (= `{x} ∪ f p`), **`isKDecomp_apex`**
     (the cliques `{x} ∪ f p` decompose `star x (⋃ Wc i) ∪ cliqueEdges f`); `nbCls H part W x i`
     (neighbours of class `(part x).succAbove i`); **`cor93Kr`**: `Disjoint U W`, neighbours of
     `x ∈ U` in other classes (`hpart`), balanced (`hbal`, sizes `mx x`), at most `s`
     non-neighbours inside (`hdense`), `2(t-1)(s+s₁+Q) ≤ mx x`, codegree
     `2^{t-1}/Q · codeg ≤ q`, `pot ∅ U < 2^{s₁+1}` ⇒ `∃ GW ⊆ H` inside `W` with
     `HasKDecomp (t+1) (⋃_{x∈U} star x (N(x,W)) ∪ GW)` and `dg GW y T ≤ (t-1) dg H y U`;
     `pot_lt_of_exp` (`|U| D e^{qT} < 2^{s₁+1}` suffices).
  2. `Cor94Kr.lean`: **`cor94Kr`** (parts `P i`, `i < k`, apices `BKLOT.before P i`, edges
     `BKLOT.toPart H P i`; uniform `s, s₁, Q, q`, sizes `mx i x`) ⇒ `M i ⊆ H` inside `P i`,
     `HasKDecomp (t+1) (⋃_{i<k} toPart H P i ∪ M i)`, `dg (M i) y T ≤ (t-1) dg H y (before P i)`.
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
* **W6b (fifth session): route (b) made precise and its probabilistic core formalized.**
  Re-reading the paper's proof of Lemma 8.1 (p. 22): the cliques covering the star of a
  high-leftover vertex `v ∈ B` live in `H₁[N_G(v)]` (the reserve on the *whole* neighbourhood,
  since all copies of `F` touching `B` are discarded), and only an **almost** perfect
  `K_{r-1}`-matching is needed (`≤ γn` uncovered vertices are allowed in `Δ(H) ≤ γn`). So the
  adversarial-set problem of the old analysis disappears, and no regularity is needed under
  `1 - c_r ≤ δ`:
  1. `CoinsKr.lean` (namespace `BKLOTGen.Coins`): `coin ρ` (independent `ρ`-coins, `IsPMF`),
     `ind`, `sumInd S T` (sums of products over supports `T p`), `pE_sumInd`,
     `coordGap_sumInd` (disjoint supports ⇒ `CoordGap` with `c i = [i ∈ ⋃ T p]`),
     **`lower_tail_sumInd` / `upper_tail_sumInd`** (`exp(-t²/(2(|⋃ T p| + t)))`, from EGJ's
     `pE_lower_tail` / `pE_upper_tail`), `exp_tail_mono`, `exp_tail_mono_K`. The refined variance
     proxy `|⋃ T p|` also gives the degree tails of the reserve (`exp(-α² n/4)`).
  2. `ReserveKr.lean` (namespace `BKLOTGen.ResKr`): `rset E ω`, `pc F A B` (pairs
     `(C, w) ∈ A × B` with all spokes in `F`), `Test E j d A B` (disjoint `j`-sets `A`, `B`
     disjoint from them, `|A|, |B| ≥ d`, `|A||B| ≤ 2 pc E A B`), `Robust E R ρ J d`
     (`ρ^j pc E ≤ 2 pc R` for all tests, `1 ≤ j ≤ J`), `pProb_badTest_le`, `card_fam_le`
     (`≤ (N+1)^{JN+1}` families), `pProb_bad_le`, **`exists_robust_reserve`**:
     `J (N+1)^{JN+1} 2^N θ < 1` ⇒ `∃ R ⊆ E` robust, `θ = exp(-τ²/(2(|E|+τ)))`, `τ = ρ^J d²/4`.
     With `d = γ' n`, `N = r n`, `|E| ≤ N²`: `log(1/θ) ≥ c ρ^{2J} γ'^4 n²/r²` versus
     `log(count) = O(J r n log n)`, so the hypothesis holds for `n ≥ n₀(r, ρ, γ')` (numeric lemma
     still to be written).
  3. `HallDefKr.lean`: **`hall_deficiency`** (Hall with `d` dummies), `card_meet_le`,
     **`hall_step`** (extend disjoint `j`-sets of `X` into `Y`, all but `d` matched with spokes
     in `R \ M`, given `E`-density `j s` per vertex/clique, `4 j s ≤ m`, `Δ(M) ≤ D`,
     `4 D ≤ ρ^J d`).
  4. `NearCliqueKr.lean`: `upTo`, `IsPFam` (disjoint transversal cliques of `F`), `pfam_one`,
     `pfam_step`, **`exists_near_clique_family`**: classes `W i` (`i < t`) of size `m`, `s`
     non-neighbours, `4 (t-1) s ≤ m`, `t ≤ J + 1` ⇒ a family of `≥ m - (t-1) d` disjoint
     transversal `t`-cliques of `R \ M`.
  5. `ReserveDegKr.lean`: `nbF`, `pProb_deg_dev_le` (`|d_R(v,S) - ρ d_E(v,S)| ≥ t` with
     probability `≤ 2 exp(-t²/(2(N+t)))`), **`exists_robust_reserve_deg`** (robust *and*
     concentrated degrees for a finite family `𝒮` of test pairs `(v, S)`, under
     `count·θ + 2|𝒮| exp(-t²/(2(N+t))) < 1`).
  Axioms of W6b: `checks/AxW6b.lean` (propext, Classical.choice, Quot.sound).
  Remaining W6 (assembly of Lemma 8.1 for `K_r`): (a) the numeric lemma showing `hcount` of
  `exists_robust_reserve_deg` for `n ≥ n₀` (`t = α n`, `𝒮 = {(v, V_j)}`, `|𝒮| = r² n`); (b) `G - R`: divisibility fix by `Vortex.exists_divisible_removal` (Prop. 8.9, done),
  then `ApproxThresholdLE` on `G - R - H₂`; (c) `B = {v : d_{G₂}(v) > η^{1/2} n}`, discard the
  copies touching `B`; for `v ∈ B` in turn, `W i` = `N_G(v) ∩ V_{class i}` minus `B` and minus
  vertices `w` with `vw` already used, trimmed to a common size `m_v`, `M` = edges used so far
  (`Δ(M) ≤ (r-2)|B| ≤ 2 r η^{1/2} n`, need `8 r η^{1/2} n ≤ ρ^{r-2} γ' n`), apply
  `exists_near_clique_family` with `t = r - 1`, `J = r - 2`, `s = c_r n + o(n)`; (d) degree
  bookkeeping `Δ(H) ≤ γ n` as in (8.8)–(8.9). Port the `r = 3` files `Reserve81`, `Core81*`,
  `Bridge81`, `Lemma81` for this skeleton.
* **W6 done (sixth session, 2026-12-03): Lemma 8.1 for `K_r`** (axioms `checks/AxW6c.lean`:
  propext, Classical.choice, Quot.sound). Files (namespace `BKLOTGen.ResKr`):
  1. `StarFamKr.lean`: `exists_star_families` (process `B` one vertex at a time with
     `exists_near_clique_family`, used edges `M` of degree `≤ (t-1)|B|`), `starFam D B F`
     (kept cliques + `{b} ∪ C`), `starFam_props` (`IsKDecomp (t+1)` of its union, union `⊆ G`),
     degree bookkeeping `nbr`, `edeg_le_card_nbr`, `card_nbr_eq_sum_dcl`, `nbr_nonB_subset`,
     `card_bad_le` (`≤ |B|` discarded cliques through a vertex outside `B`), `nbr_B_subset`,
     `card_sdiff_pfam_le`.
  2. `Lemma81KrNum.lean`: `count_small` (the union bound `J (N+1)^{JN+1} 2^N e^{-a n²} +
     2 K² n e^{-b n} < 1` for `N = K n`, `n ≥ n₀`), `theta_le_exp`, `card_eq_of_cl`,
     **`exists_reserve81Kr`** (robust reserve for `J = t-1`, `d = ⌈g n⌉`, and
     `|d_R(v,V_j) - ρ d_G(v,V_j)| < β n`).
  3. `Lemma81KrCore.lean`: `oc p i` (the `i`-th class `≠ p`), `dclK_sdiff_add`,
     **`exists_approx_packingKr`** (`ApproxThresholdLE (t+1) η δ` ⇒ edge-disjoint `(t+1)`-cliques
     in `G'` leaving `≤ η n²` edges, for Finset edge sets via `BKLOT.graphOf`), **`core81Kr`**
     (given `R`, `H₁`, `D`, `B`: `H ⊆ G` with `HasKDecomp (t+1) (G \ H)`,
     `edeg H v ≤ (t+1)(bR+bH) + θ + (t+1)|B|` off `B`, `≤ |B| + t(|B| + A + (t-1)d)` on `B`).
  4. `Lemma81Kr.lean`: **`lemma81Kr`**:
     `2 ≤ t → 1 - 1/(16 (t+1)) ≤ δ → 0 < ε → 0 < γ → ∃ η > 0, ApproxThresholdLE (t+1) η δ →
     ∃ α > 0, ∃ n₀, ∀ W part G n, n₀ ≤ n → (∀ j, #(cl part j) = n) → partite →
     (dcl G v j ≤ dcl G v j' + α n) → ((δ+ε) n ≤ dcl G v j) →
     ∃ H ⊆ G, HasKDecomp (t+1) (G \ H) ∧ ∀ v, edeg H v ≤ γ n`
     (`cl`, `dcl` = `Vortex.cl`, `Vortex.dcl`). Constants: `κ = min(ε,γ,1/4)`,
     `c₀ = κ/(16(t+1))`, `ρ = c₀`, `α = c₀/1024`, `g = c₀/(t+1)`,
     `η = c₀^{t+1}/(64 t (t+1))`; `θ = ⌊c₀ n/8⌋`, `B = {v : θ < edeg L v}`.
     Note: η depends on `(t, ε, γ)` only, as in the paper (`η ≪ γ, ε`).
* **`cor75_iv` for `K_r` done** (`VortexCor75Kr.lean`, `Vortex.cor75_iv_Kr`): density-free form —
  the non-neighbours of `y` inside `N_R(x, T)` (w.r.t. the edges left for the next level) number
  at most `ρ (|T| - d_G(y,T)) + ρ (|T|/k + 1) + ρ² |T| + 2 α |T|`. With `|N_R(x,T)| ≥ ρ d_G(x,T) - α|T|`
  (`cor75_i`-type lower bound, to be stated when W9 needs it) and `d_G(·,T) ≥ (1 - c + ε - α/2)|T|`,
  the relative non-density is `≈ (c + 1/k + ρ + O(α))/(1 - c)`; `≤ 1/(8(r-2))` needs
  `c = 1/(16 r)`, `k ≥ 64 r`, `ρ ≤ 1/(64 r)` (the paper's hierarchy has `ρ ≪ 1/k ≪ ε ≪ 1/r`).
  Caveat for W9: `Cor75Hyp` still fixes `hk : 16 ≤ k` and the degree hypothesis `(3/4 + ε) n`;
  the `K_r` assembly must add `1 - c_r ≤ δ` and `64 r ≤ k` itself.
* **Packaging note (do not fix now):** the EGJ dependency (`jtraverso/pseudorandom-hypergraph-
  matchings @ 3957f3c`) declares root modules named `Challenge` / `Solution`, which collide with
  the roots of other dependencies that use the same plain names; before publication either pin an
  EGJ commit with unique root names or isolate the needed `PseudorandomLib` modules (via a
  registered thin dependency), see memory note "Unique Challenge module names".
  **Resolved (packaging, 2026-12-03):** the plain `Challenge`/`Solution` roots of `egj_pseudorandom`,
  `dross` and `erdos81_paper1` are never imported (the registered `r = 3` entry already carries
  `dross` + `erdos81_paper1` together); a full `lake build` of `BKLOTGen`, `BKLOTGeneralChallenge`,
  `BKLOTGeneralSolution` is the test (see README "Dependencies").
* **W8 survey (sixth session).** The `r = 3` balancing graph is 6 300 lines (`Balance101`,
  `Lemma101`, `Deg*`, `Edge*`, `Theta*`, `Multigraph`, `Excess`, `Units`, `BalArith`, `Rook`,
  `Routing*`); for `K_r` the gadgets of Prop. 10.3–10.11 must be rebuilt (edge balancing via
  `K_r`-absorber-type gadgets moving one edge between two class pairs, degree balancing moving
  degree between two classes at a vertex). Not started.
* **W8a done (sixth session): Propositions 10.2 and 10.3 for `K_r`** (`MultigraphKr.lean`,
  namespace `BKLOTGen.Bal`, `r = s + 2`, axioms `checks/AxW8a.lean` standard): `KV k s`,
  `MGK k s` (multigraphs on `K_r(k)`), `MGK.Divisible`, `MGK.Irreducible`, `MGK.exists_bound`
  (Dickson), `MGK.exists_decomp`, `MGK.length_le_total`; `cellK`, `pminK`, `excessK`,
  `excessK_divisible`, `excessK_le` (`≤ 3 D c`, needs `1 ≤ s`), **`excessK_decomp`** (at most
  `r² k² · 3 D c` irreducible pieces). Generic counting (`BKLOT.eAB*`) used from the dependency.
* **W8 remaining design (for the next session).**
  1. *Gadget `θ_r(e)` on `ℕ`* (Prop. 10.4): for `e = w^{i₁}_{j₁} w^{i₂}_{j₂}` and copy `c`, private
     vertices `base e c + u`, `u < 2r` (copies of `W^{i₁} ∪ W^{i₂}`; only `r` used when `i₁ = i₂`);
     edges: `K[W^{i₁}, W^{i₂}] - e` on the copies (`K_r` if `i₁ = i₂`, `K_{r,r}` minus the
     perfect matching `w_j w'_j` otherwise), plus `w^{i₁}_{j₁}–copy(w^{i₂}_{j₂})` and
     `w^{i₂}_{j₂}–copy(w^{i₁}_{j₁})`. The `r = 3` file `ThetaTmpl` proves the template facts by
     `decide` on `Fin 8`; for `K_r` they must be proved by hand (template as a predicate on
     `Fin 2 × Fin r` copies, classes `tcl`). Back-degeneracy `r - 1` ((10.3)); label/edge count
     identity (10.4) per block: `e(θ(w w'))(U^{i₁}_{j₁}, U^{i₂}_{j₂})` is `2` if `{i,i'} = {i₁,i₂}`
     and the classes differ from `(j₁, j₂)`, `1` if equal, `0` otherwise (careful: for `i₁ = i₂`
     the `K_r` minus an edge gives 1 per other pair).
  2. *Edge balancing* (Props. 10.5–10.7): `Ths` of the irreducible pieces, absorbing set from
     `exists_absorbers_Kr` (W4, Lemma 6.6 for `K_r`) for the `K_r`-divisible gadgets `θ(I)`,
     embedding with `BKLOT` `EmbeddingMany` (degeneracy `r - 1`).
  3. *Degree balancing* (Props. 10.8–10.11): gadget `D₀ = K_r(3)` copies moving one unit of degree
     at a vertex between two classes; `r = 3` files `Deg*` (≈ 1 900 lines, all `Fin 3`-indexed).
  4. *Lemma 10.1* = union, as `Balance101`/`Lemma101`.
  Estimate: 3–4 k lines. `Rook`, `Routing*`, `LinkMatch`, `StarMatching` (`Fin 3`-free) are
  reusable as is for W9 (Lemma 11.2's deterministic routing).
* **Status after the sixth session.** Done: W1–W7, Lemma 8.1 (W6), `cor75_iv_Kr`, W8a.
  Remaining for Theorem 1.1 under `1 - 1/(16 r) ≤ δ`: W8 (items 1–4 above), W9 (Lemmas 11.1,
  11.2, Thm 1.1 / Cor 1.6; uses `lemma81Kr`, `exists_cor75` + `cor75_iv_Kr`, `cor94Kr`,
  `exists_absorbers_Kr`, Lemma 10.1), then W10 (Haxell–Rödl for `K_r`).
* **W8 done (seventh session, 2026-12-03): Props 10.4–10.11 and Lemma 10.1 for `K_r`, explicit
  room conditions** (namespace `BKLOTGen.Bal`, `r = s + 2`, `1 ≤ s`; axioms `checks/AxW8b.lean`).
  Design change: the gadget `θ(e)` is **always two-sided** (copies `(σ, j)`, `σ : Bool`, of all
  classes on both sides, `K_{r,r}` minus a perfect matching minus `e`, plus the two edges at the
  endpoints), also when `i₁ = i₂`. Every copy vertex then has exactly one neighbour of each other
  class, all on the other side, which makes all template facts structural (no `decide`).
  1. `ThetaKr.lean`: template `adjT j₁ j₂` on `LV s = Bool ⊕ (Bool × Fin r)`, `nb` (the unique
     neighbour of a class), `card_nbr_inr` / `card_nbr_inl`; numbering `kv`, `off`, `base`
     (`mul_add_inj`), `loc`, `blk`, `Th`, `edge_block`, `edge_kv`, `natDegen_Th : NatDegen (s+1)`,
     `card_supp_Th`, labels `blab`, `glab`, `cross_Th`.
  2. `ThetaKrCount.lean`: `mult`, `Ord`, `ncnt_base`, `ncnt_kv`, `pairs_Th`, `blockCount`,
     `Epart`, `pairs_count`, `bl`, `IsEmb`, **`eAB_J`** (10.4(ii), only `α.2 ≠ β.2` needed),
     **`dg_J_cls`**, **`dg_J_cell`** (10.4(i)).
  3. `AbsorbersKrRho.lean`: **`exists_absorbers_Kr_rho`** (Lemma 6.6 with root count `ρ`; the
     old `exists_absorbers_Kr` bounds the degree by `m B`, useless for `Θ(n²)` absorbers),
     `card_common_augR_cell`, `card_vset_filter_eq_dgK`.
  4. `EdgeBalKr.lean`: `exists_theta_copies` (Lemma 5.2), **`edge_balance_count`** (10.5/10.6
     counting), `hasKDecomp_unit`, `hasKDecomp_sdiff_units`.
  5. `EdgeExistsKr.lean`: `IrrK`, `optL`, `nOptK`, `B₁K`, `AbK`, `Δ₁K`, `ΔeK`, `card_nonadj_sep`,
     `card_copies_le`, `card_opts_le`, **`exists_edge_balancingK`** (Prop. 10.7).
  6. `UnitsKr.lean`: **`exists_unitsK`** (copies + absorbers for each option).
  7. `DegGadgetKr.lean`: `dE j₁ j₂` (`D^{j₂}_{x→y}` on `K_r(3)`), `dMGK`, `oneMGK`,
     **`dMGK_divisible`** (case analysis valid for all `r`), `dMGK_val_x/y/other`, `tauK`, `gD`,
     `S₁`, `S₂`, `DSpecK`, `BDK`, **`exists_D_copiesK`**.
  8. `DegFactsKr.lean`: **`dg_D₂K`** (10.8(iii)), **`dg_D₁_localK`** (10.8(ii)), `dg_D_zeroK`.
  9. `DegSpecsKr.lean`: reference class `j0 j₁`, gadget tuples `specsK` (`j₂ ∉ {j₁, j0 j₁}`),
     `rookDegK`, root counts, enumeration `tAt`/`tIdx`, `surK`/`dfcK`,
     **`exists_routingsK`** (Lemma 10.9 via `BKLOT.exists_routing`).
  10. `DegExistsKr.lean`: **`exists_degree_balancingK`** (Props. 10.10/10.11; every class is
      balanced against `j0 (part v)`), `Δ₃K`, `ADK`, `ΔdK`.
  11. `Lemma101Kr.lean`: **`exists_balancingK`** (Lemma 10.1 with room conditions
      `hroom₁…hroom₄`, `hroomr`, `hℓ`).
  **Remaining W8b (asymptotics):** `exists_balancing_asymp` for `K_r` (port of `BKLOT.Balance101`
  + `BKLOT.BalArith`, 1 000 lines in `r = 3`): `T ≥` all constants and `s + 2`; the `r = 3`
  arithmetic is the case `s = 1` (`2 ↦ s + 1`, `4 ↦ 2 (s + 1)`, `3 ↦ s + 2`, `9 ↦ (s+2)²`); the
  non-neighbour hypothesis becomes `σ ≤ (1/(2(s+1)) - ε)(n/k + 1)` (holds in W9 since
  `c_r = 1/(16 r)`), `k ≥ 8/ε`. Then W9 as planned.
  W8 commit: `9ffda0b`. Parameter scheme worked out for W8b (all checked on paper, `R = s+2`,
  `T = B₁K + AbK + nOptK + BDK + ADK + k + R + 1`, `γ' = min ε γ₂`, `y = n/k`):
  `q = ⌈2^20 T^8/γ'⌉`, `a = γ'/(2^20 T^8 q^4)` (`θ₁ = θ₂ = ⌈a n⌉`), `b = γ'/(2^10 T^3)`
  (`θ₃ = θ₄ = ⌈b n⌉`), `d = a γ'/(2^10 T^8)` (`D = ⌊d n⌋`, `γ₁ = d`), `c = 1/(16 T q^2)`
  (`θr = ⌈c n⌉`), `σ = ⌊(1/4 - ε)(y+1)/R⌋`, `ℓ = R² k² 3 D cm`, hypotheses `8R ≤ k ε`,
  `R · #nonnbrs ≤ (1/4 - ε)(y + 1)`, `y ≥ 2^40 T^12 (q+1)^4/γ'`. Key estimates:
  `2ℓK²/θ₁ ≤ 6R²k²T²(d/a)(y+1)`, `RD ≤ T²(2(y+1)/q + q + 1)`, `Δe ≤ 3T²(a n + 1 + T)`,
  `Δ₃ ≤ b n + 1 + T + 2T·RD`, `Δd ≤ 3TΔ₃ + b n + 1 + T`, `2R n RD BD²/θ₃ ≤ 2T⁵ RD'/b`.
* **W8b (seventh session): Lemma 10.1 for `K_r` with explicit asymptotics**
  (`Balance101Kr.lean`, `BalanceKrArith.lean`, axioms `checks/AxW8c.lean`):
  **`exists_balancingK_asymp`**: `1 ≤ s`, `1 ≤ k`, `0 < ε ≤ 1/4`, `8 r ≤ k ε`, `0 < γ₂` ⇒
  `∃ γ₁ > 0, ∃ n₀, ∀ W G part P n, n₀ ≤ n →` (r-partite, parts of size `n`, `P` a `k`-partition
  with cells of size `⌊n/k⌋` or `⌊n/k⌋+1`, `r · #(non-neighbours of x in a cell) ≤
  (1/4 - ε)(n/k + 1)`) `→ ∃ B ⊆ G` with a `K_r`-decomposition, `Δ(B) ≤ γ₂ n`, locally balanced,
  balancing every `K_r`-divisible `H` edge-disjoint from `B` whose cell degrees differ by at most
  `γ₁ n` (`γ₁ = d` of the parameter scheme above). The real inequalities are all closed by
  `linarith` from explicit monomial bounds (`BalK` structure).
  **Next: W9** (Lemma 11.1 for `K_r`: `lemma81Kr` + `exists_balancingK_asymp` + `cor94Kr`,
  port `BKLOT.Lemma111` / `Lemma111Set` / `Lemma111Aux`; the non-neighbour hypothesis of the
  balancing lemma holds with `c_r = 1/(16 r)` since `r (1/(16 r) + ε') ≤ 1/4 - ε`).
* **W9 done (eighth session, 2026-12-03): Lemmas 11.1, 11.2, Theorem 1.1 and Corollary 1.6 for
  every `r ≥ 3` under `1 - 1/(16 r) ≤ δ`** (namespace `BKLOTGen`, axioms `checks/AxW9.lean`).
  1. `Lemma111KrAux.lean`: `dg_kE_cls`, **`dg_cls_univ_of_hasKDecomp`** (decomposable `r`-partite
     edge sets are balanced), `cls_univ_eq_biUnionK`, `dg_cls_univ_sumK`, `card_cls_univ_sumK`,
     `dg_P_le_sumK`, `codeg_P_le_sumK`, `edeg_le_sum_dg`, `HasKDecomp.liftK`,
     **`isCliqueDecomp_of_hasKDecomp`**, `assemble111K` (the class-free graphs `g3`, `g5`, `g6`
     and their membership lemmas are used from the `r = 3` dependency).
  2. `Lemma111KrPot.lean`: `pot_estimateK` (`a b e^{qD} < 2^{s+1}`, `ρ ≤ 1/(2^{t+16} r⁴ k)`).
  3. `Lemma111Kr.lean`: **`lemma111Kr`** (`r = t+1`, `64 r/ε ≤ k`, `ρ ≤ ε/(2^{t+32} r⁴ k)`;
     `∃ η > 0, ApproxThresholdLE r η δ → ∃ α > 0, ∃ n₀, …`). Differences from `r = 3`: an extra
     lower bound (c') `ρ/2 |U_j| ≤ d_R(x, U_j)` for `x ∉ U`, and (f) is now the *link density*
     `|N_R(x,U_j)| ≤ d_{E-G₀}(y, N_R(x,U_j)) + ρ|U_j|/(8r)`, which feeds `hdense` of `cor94Kr`
     (`s = ⌊ρ(u+1)/(8r) + 3γ₂n⌋`, `s₁ = Q = ⌊ρu/(32 r)⌋`, `q = 2^{t+6} r² ρ`,
     `D = ⌊2 r ρ n⌋`); `Δ(H) ≤ 4 r³ ρ n`.
  4. `Lemma111KrOn.lean`: `lemma111Kr_on` (inside a part, via the subtype).
  5. `Lemma112KrAux.lean`: `Vortex.Cor75Hyp.k_pos/part_unique/child_*`, `R_spec`,
     `cor75_i_lower`, `size_bounds` (needs `0 < nc`).
  6. `Lemma112KrStep.lean`: `step112Kr` (`256 r/ε ≤ k`, `ρ ≤ ε/(2^{t+40} r⁴ k²)`); (c') from
     `cor75_i_lower` + `hchild`, (f) from `cor75_iv_Kr` + `1 - 1/(16 r) ≤ δ`.
  7. `Lemma112Kr.lean`: **`lemma112Kr`**. `FinalAbsKr.lean`: `balSetsK`,
     **`exists_final_absorbersK`** (via `exists_absorbers_Kr_rho`).
  8. `Thm11Kr.lean`: `Vortex.Cor75Hyp.nonnbr_cross`, **`theorem11Kr`**, **`cor16_of_approxKr`**:
     `3 ≤ r → 1 - 1/(16 r) ≤ δ → (∀ η > 0, ApproxThresholdLE r η δ) → Cor16 r δ`.
  9. `MainKr.lean`: `theorem_1_1'`, `corollary_3_2_of_approx'`, `theorem_1_4_of_approx'`.
  Challenge/Solution: new statements `theorem_1_1`, `corollary_1_6_of_approx`,
  `corollary_3_2_of_approx`, `theorem_1_4_of_approx` (old statements unchanged, pp.all diff OK).
  **Remaining:** W10 (Haxell–Rödl for `K_r`: fractional ⇒ approximate) to make Theorem 1.2 (ii) /
  Theorem 1.4 unconditional with Montgomery (`FracThresholdLE r (1 - 1/(10⁶ r³))`).

## W10: fractional ⇒ approximate for `K_r` (ninth session, 2026-12-03)

**Registry scan.** The `r = 3` entry obtained `ApproxThresholdLE 3` from the triangle case of
Haxell–Rödl (`asymptotic-triangle-packing` v2, vendored in `BKLOT/Vendor/ATPLib`): regularity +
a cluster LP rounded by triangle designs — triangle-specific, not reusable for `K_r`. Reusable:
the **weighted nibble** of the same library, `Nibble.fracNibble_leUniform` (any edge size `k`):
loads `≤ 1` and weighted codegrees `≤ γ(k, β)` give a matching of size
`≥ (1-β) ∑ w - β |X| - C(k, β)`. No degree regularity and no per-vertex lower bound are needed.
Also reused: `BKLO.card_deviant_le_pow` (vendored `Sampling.lean`, factorial-moment tail for
random `m`-subsets), `Vortex.exists_divisible_removal` (W6a), Montgomery
(`MontgomerySolution`, `Montgomery2016.theorem_1_1`, required at `c638d93`). Pippenger–Spencer,
`turan-stability` and `graph-removal-lemma` are not needed: the route is **regularity-free**.

**Route (random sub-samples, deterministic averaging).** Fix a large constant `m`. A sample is
`σ : Fin r → Finset W` with `σ i` an `m`-subset of class `i` (`smp`, all `C(n,m)^r` of them).
1. *Counting* (`FATSample`): `cnt X = #{σ : X ⊆ σ}` is a product over classes;
   `n · cnt (insert w X) ≤ m · cnt X`; `cnt {u,v} = N := C(n-1,m-1)² C(n,m)^{r-2}` for `u, v` in
   different classes; `#smp · m² = N n²`.
2. *Good samples* (`FATDev`): `σ` is good if every sampled `v` has, in every other class `j`,
   `|#(σ j ∩ N(v)) - m d(v)/n| ≤ ε₁ m` (`d(v)` = common class degree, divisibility). Both tails
   from `card_deviant_le_pow` with `ρ = 1/(1 + ε₁/4)`, `k ≤ ε₁ m / 4`: `#bad ≤ 2 r² m ρ^k #smp`.
3. *Local decomposition* (`FATLocal`): on a good sample, `G[σ]` has minimum class degree
   `≥ (δ + ε - ε₁) m` and imbalance `≤ 2 ε₁ m + 1`; `exists_divisible_removal` deletes `H`
   with `dcl H ≤ 6a + 5` making it divisible; `FracThresholdLE r δ` (at `ε/2`, `δ ≥ 3/4` from
   `fracThreshold_lower`) gives weights `w_σ` on `r`-cliques of `G` inside `σ`, each edge of
   `G` with load `≤ [e ⊆ σ]`, total load `≥ e(G[σ]) - r² m (6a+5)`.
4. *Averaging + nibble* (`FATGlobal`): `w = (1/N) ∑_{σ good} w_σ` on the hypergraph
   `{edgesIn G K : K ∈ cliqueFinset r}` with vertex type `Sym2 W`: loads `≤ 1`, weighted
   codegree of two distinct edges `≤ cnt(e ∪ f)/N ≤ m/n`, total weight
   `≥ (e(G) - (2 r⁴ m ρ^k + ξ) n²)/C(r,2)`. `fracNibble_leUniform` with `k = C(r,2)` gives
   edge-disjoint cliques leaving `≤ η n²` edges.
5. *Statements* (`MainFrac`): `approxThresholdLE_of_frac` (`3 ≤ r`, `FracThresholdLE r δ`,
   `0 < η` ⇒ `ApproxThresholdLE r η δ`), `corollary_1_6` (`1 - 1/(16r) ≤ δ`), Montgomery ⇒
   `FracThresholdLE r (1 - 1/(10⁶ r³))`, `theorem_1_2_ii` (`Cor16 r (1 - 1/(10⁶ r³))`, i.e. with
   the `+ ε` of `Cor16`), `theorem_1_4` (`MOLSCompletable k (9/(10⁷ (k+2)³))`, `k ≥ 1`).

* **W10 done (ninth session, 2026-12-03)** — route as above, axioms `checks/AxW10.lean`
  (propext, Classical.choice, Quot.sound). Files: `FATSample` (`smp`, `cnt`, `cnt_insert_le`,
  `cnt_pair`, `card_dev_le`), `FATDev` (`tail_le`, `Good`, `card_bad_le`, `good_bounds`,
  `exists_m_tail`), `FATLocal` (`local_frac`), `FATGlobal` (`card_edgesIn_clique`,
  `global_packing`), `FATMain` (**`FA.approxThresholdLE_of_frac`**: `3 ≤ r → FracThresholdLE r δ →
  0 < η → ApproxThresholdLE r η δ`; parameters `x = min(ε/64, η/(96 r²), 1/600)`,
  `β = min(η/(4r²(1+r²)), 1/2)`, `θ = η/(4r²)`, `D = ⌈(δ+ε-x)m⌉`, `a = ⌊2xm⌋`, `c = 4a+4`),
  `MainFrac` (`corollary_1_6'`, `fracThresholdLE_montgomery`, `theorem_1_2_ii'`, `theorem_1_4'`).
  Challenge: new `approxThresholdLE_of_fracThresholdLE`, `corollary_1_6`,
  `fracThresholdLE_montgomery`, `theorem_1_2_ii`, `theorem_1_4` (old statements unchanged, pp.all
  check OK, 860 lines). Note: `theorem_1_2_ii` is `Cor16 r (1 - 1/(10⁶ r³))`, i.e. with `+ ε`.
