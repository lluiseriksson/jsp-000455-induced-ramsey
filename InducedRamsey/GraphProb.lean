import InducedRamsey.Defs
import InducedRamsey.ContainersNonJanson

/-!
# Finite Random Graph Probability `G(V, 1/2)` via Edge-Partition Counting

This file implements uniform probability over `SimpleGraph V` (i.e. `G ~ G(V, 1/2)`) purely via
finite counting over `offDiagSym2 V → Bool`, avoiding `MeasureTheory` completely.

Key results:
1. `graphProb`: `ℙ(P(G)) = |{G : SimpleGraph V | P G}| / 2^{|V|.choose 2}`.
2. `graphProb_induce`: marginal of `G ~ G(V, 1/2)` on `W ⊆ V` is `G(W, 1/2)`.
3. `graphProb_cond_nbhd_prod`: for disjoint `U, A ⊆ V`, fixing `G[U] = G̃` and independent
   neighborhood events `Q_v(N_G(v) ∩ U)` for `v ∈ A` has probability
   `≤ ∏ v ∈ A, (|{B : Finset U | Q_v B}| / 2^{|U|})`.
4. `graphProb_nbhd_prod`: same without fixing `G[U]` (for Chernoff on `S' = {v ∈ S \ U : d(v, U) > |U|/4}`).
5. `card_small_nbhds_le`: elementary Chernoff bound `|{B : Finset U | |B| ≤ |U|/4}| / 2^{|U|} ≤ exp(-|U|/16)`.
-/

open scoped BigOperators
open Finset

namespace InducedRamsey

variable {V : Type*}

/-! ### 1. Off-Diagonal `Sym2 V` and Bijection with `SimpleGraph V` -/

/-- The finite set of unordered pairs of distinct vertices of `V`. -/
def offDiagSym2 (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter fun e : Sym2 V => ¬ e.IsDiag

lemma card_offDiagSym2 (V : Type*) [Fintype V] [DecidableEq V] :
    (offDiagSym2 V).card = (Fintype.card V).choose 2 := by
  have h1 : (offDiagSym2 V).card = Fintype.card {e : Sym2 V // ¬ e.IsDiag} := by
    rw [Fintype.card_subtype]; rfl
  rw [h1]
  -- Sym2 V = diag ⊔ offDiag, card (Sym2 V) = n.choose 2 + n, card diag = n
  have hsym2 : Fintype.card (Sym2 V) = (Fintype.card V).choose 2 + Fintype.card V := by
    rw [Sym2.card, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hdiag : (Finset.univ.filter fun e : Sym2 V => e.IsDiag).card = Fintype.card V := by
    have hbij : Finset.univ.filter (fun e : Sym2 V => e.IsDiag) =
        Finset.univ.image (fun v : V => s(v, v)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mk_isDiag_iff]
        constructor
        · rintro rfl; exact ⟨a, rfl⟩
        · rintro ⟨v, hv⟩
          rw [Sym2.eq_iff] at hv
          rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_univ]
  have hpart : (offDiagSym2 V).card + (Finset.univ.filter fun e : Sym2 V => e.IsDiag).card =
      Fintype.card (Sym2 V) := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_univ]
    · congr 1
      ext e; simp [offDiagSym2, em']
    · rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← h1]
  omega

/-- Bijection between `SimpleGraph V` and edge-indicator functions `offDiagSym2 V → Bool`. -/
noncomputable def simpleGraphEquiv [Fintype V] [DecidableEq V] :
    SimpleGraph V ≃ (offDiagSym2 V → Bool) where
  toFun G e := by
    classical
    exact decide (e.1 ∈ G.edgeSet)
  invFun f :=
    { Adj := fun u v => ∃ h : u ≠ v,
        f ⟨s(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩⟩ = true
      symm := ⟨fun u v h => by
        rcases h with ⟨hne, hf⟩
        refine ⟨hne.symm, ?_⟩
        have hEq : (⟨s(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hne.symm⟩⟩ :
            offDiagSym2 V) =
            ⟨s(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hne⟩⟩ :=
          Subtype.ext Sym2.eq_swap
        rwa [hEq]⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  left_inv G := by
    classical
    ext u v
    constructor
    · rintro ⟨_, hf⟩
      exact of_decide_eq_true hf
    · intro hadj
      exact ⟨G.ne_of_adj hadj, decide_eq_true hadj⟩
  right_inv f := by
    classical
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hne : u ≠ v := by simpa [offDiagSym2] using he
      dsimp only [SimpleGraph.mem_edgeSet]
      cases hval : f ⟨s(u, v), he⟩ <;> simp [hne, hval]

lemma card_simpleGraph [Fintype V] [DecidableEq V] :
    letI : Fintype (SimpleGraph V) := Fintype.ofEquiv _ (simpleGraphEquiv (V := V)).symm
    Fintype.card (SimpleGraph V) = 2 ^ (Fintype.card V).choose 2 := by
  letI : Fintype (SimpleGraph V) := Fintype.ofEquiv _ (simpleGraphEquiv (V := V)).symm
  rw [Fintype.card_congr (simpleGraphEquiv (V := V)),
    Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_offDiagSym2]

/-! ### 2. Uniform Graph Probability `graphProb` -/

open Classical in
/-- Uniform probability `ℙ(P(G))` over `G ~ G(V, 1/2)`. -/
noncomputable def graphProb [Fintype V] [DecidableEq V] (P : SimpleGraph V → Prop) : ℝ :=
  ((Finset.univ.filter fun f : offDiagSym2 V → Bool =>
    P (simpleGraphEquiv.symm f)).card : ℝ) / (2 : ℝ) ^ (Fintype.card V).choose 2

lemma graphProb_eq_div [Fintype V] [DecidableEq V] (P : SimpleGraph V → Prop)
    [DecidablePred fun f : offDiagSym2 V → Bool => P (simpleGraphEquiv.symm f)] :
    graphProb P =
      ((Finset.univ.filter fun f : offDiagSym2 V → Bool =>
        P (simpleGraphEquiv.symm f)).card : ℝ) / (2 : ℝ) ^ (Fintype.card V).choose 2 := by
  unfold graphProb
  congr 3
  ext f; simp

lemma graphProb_nonneg [Fintype V] [DecidableEq V] (P : SimpleGraph V → Prop) :
    0 ≤ graphProb P := by
  classical
  rw [graphProb_eq_div]
  exact div_nonneg (Nat.cast_nonneg _) (by positivity)

lemma graphProb_mono [Fintype V] [DecidableEq V] {P Q : SimpleGraph V → Prop}
    (h : ∀ G, P G → Q G) : graphProb P ≤ graphProb Q := by
  classical
  rw [graphProb_eq_div, graphProb_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun f hf =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ f, h _ (Finset.mem_filter.mp hf).2⟩

lemma graphProb_union_le [Fintype V] [DecidableEq V] (P Q : SimpleGraph V → Prop) :
    graphProb (fun G => P G ∨ Q G) ≤ graphProb P + graphProb Q := by
  classical
  rw [graphProb_eq_div, graphProb_eq_div, graphProb_eq_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : Finset.univ.filter (fun f : offDiagSym2 V → Bool =>
      P (simpleGraphEquiv.symm f) ∨ Q (simpleGraphEquiv.symm f)) ⊆
      Finset.univ.filter (fun f => P (simpleGraphEquiv.symm f)) ∪
      Finset.univ.filter (fun f => Q (simpleGraphEquiv.symm f)) := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with hp | hq
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hq⟩)
  have hnat := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  exact_mod_cast hnat

lemma graphProb_exists_le [Fintype V] [DecidableEq V] {ι : Type*} (s : Finset ι)
    (P : ι → SimpleGraph V → Prop) :
    graphProb (fun G => ∃ i ∈ s, P i G) ≤ ∑ i ∈ s, graphProb (P i) := by
  classical
  simp only [graphProb_eq_div]
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : Finset.univ.filter (fun f : offDiagSym2 V → Bool =>
      ∃ i ∈ s, P i (simpleGraphEquiv.symm f)) ⊆
      s.biUnion fun i => Finset.univ.filter fun f => P i (simpleGraphEquiv.symm f) := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨i, hi, hp⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hp⟩⟩
  have hnat := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  exact_mod_cast hnat

lemma exists_graph_of_graphProb_lt_one [Fintype V] [DecidableEq V] {P : SimpleGraph V → Prop}
    (hlt : graphProb P < 1) : ∃ G : SimpleGraph V, ¬ P G := by
  classical
  rw [graphProb_eq_div] at hlt
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card V).choose 2 := by positivity
  rw [div_lt_one hpos] at hlt
  have htot : (Finset.univ : Finset (offDiagSym2 V → Bool)).card = 2 ^ (Fintype.card V).choose 2 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_offDiagSym2]
  have hcard_lt : (Finset.univ.filter fun f : offDiagSym2 V → Bool =>
      P (simpleGraphEquiv.symm f)).card < (Finset.univ : Finset (offDiagSym2 V → Bool)).card := by
    rw [htot]; exact_mod_cast hlt
  have hne : (Finset.univ \ Finset.univ.filter fun f : offDiagSym2 V → Bool =>
      P (simpleGraphEquiv.symm f)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (offDiagSym2 V → Bool)) ⊆
        Finset.univ.filter fun f => P (simpleGraphEquiv.symm f) :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  rcases hne with ⟨f, hf⟩
  refine ⟨simpleGraphEquiv.symm f, ?_⟩
  intro hP
  exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hP⟩)

/-! ### 3. Marginal on Induced Subgraph `G[W]` -/

/-- Induced subgraph of `G : SimpleGraph V` on a Finset `W : Finset V` as `SimpleGraph W`. -/
def induceFinset (G : SimpleGraph V) (W : Finset V) : SimpleGraph W :=
  G.induce (W : Set V)

/-- Marginal distribution of `G[W]` under `G ~ G(V, 1/2)` is `G(W, 1/2)`. -/
theorem graphProb_induce [Fintype V] [DecidableEq V] (W : Finset V) (P : SimpleGraph W → Prop) :
    graphProb (fun G : SimpleGraph V => P (induceFinset G W)) = graphProb P := by
  classical
  -- Map offDiagSym2 W ↪ offDiagSym2 V via Sym2.map Subtype.val
  let emb : offDiagSym2 W ↪ offDiagSym2 V :=
    ⟨fun e => ⟨e.1.map Subtype.val, by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hne : a ≠ b := by simpa [offDiagSym2] using he
        simpa [Sym2.map_mk] using Subtype.val_injective.ne hne⟩,
    fun e₁ e₂ hEq => by
      rcases e₁ with ⟨e₁, _⟩; rcases e₂ with ⟨e₂, _⟩
      apply Subtype.ext
      have h1 : e₁.map Subtype.val = e₂.map Subtype.val := congrArg Subtype.val hEq
      exact Sym2.map.injective Subtype.val_injective h1⟩
  let E_W : Finset (offDiagSym2 V) := Finset.univ.map emb
  let E_rest : Finset (offDiagSym2 V) := Finset.univ \ E_W
  -- Bijection (offDiagSym2 V → Bool) ≃ (offDiagSym2 W → Bool) × (E_rest → Bool)
  let splitF : (offDiagSym2 V → Bool) ≃ (offDiagSym2 W → Bool) × (E_rest → Bool) :=
    { toFun := fun f => (fun e => f (emb e), fun e => f e.1)
      invFun := fun ⟨fW, fR⟩ e =>
        if h : e ∈ E_W then fW (Classical.choose (Finset.mem_map.mp h))
        else fR ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩
      left_inv := fun f => by
        funext e
        dsimp only
        by_cases h : e ∈ E_W
        · rw [dif_pos h]
          have hspec := Classical.choose_spec (Finset.mem_map.mp h)
          rw [hspec.2]
        · rw [dif_neg h]
      right_inv := fun ⟨fW, fR⟩ => by
        ext e
        · have hmem : emb e ∈ E_W := Finset.mem_map.mpr ⟨e, Finset.mem_univ e, rfl⟩
          simp only [dif_pos hmem]
          have hspec := Classical.choose_spec (Finset.mem_map.mp hmem)
          rw [emb.injective hspec.2]
        · have hnot : e.1 ∉ E_W := (Finset.mem_sdiff.mp e.2).2
          simp only [dif_neg hnot] }
  -- Check induceFinset (simpleGraphEquiv.symm f) W = simpleGraphEquiv.symm (splitF f).1
  have hind_eq : ∀ f : offDiagSym2 V → Bool,
      induceFinset (simpleGraphEquiv.symm f) W = simpleGraphEquiv.symm (splitF f).1 := by
    intro f
    ext a b
    simp only [induceFinset, SimpleGraph.induce_adj, simpleGraphEquiv,
      splitF, Equiv.coe_fn_mk, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hne, hf⟩
      refine ⟨fun h => hne (congrArg Subtype.val h), ?_⟩
      simpa [Sym2.map_mk] using hf
    · rintro ⟨hne, hf⟩
      refine ⟨Subtype.val_injective.ne hne, ?_⟩
      simpa [Sym2.map_mk] using hf
  -- Count via splitF
  have hcard : (Finset.univ.filter fun f : offDiagSym2 V → Bool =>
      P (induceFinset (simpleGraphEquiv.symm f) W)).card =
      (Finset.univ.filter fun fW : offDiagSym2 W → Bool => P (simpleGraphEquiv.symm fW)).card *
      2 ^ E_rest.card := by
    have hbij : (Finset.univ.filter fun f : offDiagSym2 V → Bool =>
        P (induceFinset (simpleGraphEquiv.symm f) W)) =
        ((Finset.univ.filter fun fW : offDiagSym2 W → Bool => P (simpleGraphEquiv.symm fW)) ×ˢ
          (Finset.univ : Finset (E_rest → Bool))).map splitF.symm.toEmbedding := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_product,
        Equiv.toEmbedding_apply]
      constructor
      · intro hP
        refine ⟨splitF f, ⟨?_, trivial⟩, splitF.left_inv f⟩
        rwa [← hind_eq f]
      · rintro ⟨p, hp, rfl⟩
        rw [hind_eq, Equiv.apply_symm_apply]
        exact hp.1
    rw [hbij, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe]
  have hcardsum : (Fintype.card W).choose 2 + E_rest.card = (Fintype.card V).choose 2 := by
    have h1 : E_W.card + E_rest.card = (offDiagSym2 V).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe]
    have h2 : E_W.card = (Fintype.card W).choose 2 := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_coe, card_offDiagSym2]
    rw [← card_offDiagSym2 V, ← h1, h2]
  rw [graphProb_eq_div, graphProb_eq_div]
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← hcardsum, pow_add]
  have h2r : (2 : ℝ) ^ E_rest.card ≠ 0 := by positivity
  field_simp [h2r]

/-! ### 4. Product Factorization for Disjoint Neighborhoods `N_G(v) ∩ U` (`v ∈ A`) -/

open Classical in
/-- Neighborhood of `v : V` inside `U : Finset V` in graph `G`, as a `Finset U`. -/
noncomputable def nbhdIn [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (v : V) : Finset U :=
  Finset.univ.filter fun u : U => G.Adj v u.1

open Classical in
/-- General edge-partition factorization:
for disjoint `U, A : Finset V`, a predicate `Q_U` on `G[U]`, and predicates `Q_v` on `N_G(v) ∩ U`
for `v ∈ A`, the probability that `Q_U(G[U]) ∧ ∀ v ∈ A, Q_v(N_G(v) ∩ U)` equals the exact product
`graphProb Q_U * ∏ v ∈ A, (|{B : Finset U | Q_v B}| / 2^{|U|})`. -/
theorem graphProb_split_U_nbhds [Fintype V] [DecidableEq V]
    (U A : Finset V) (hdisj : Disjoint A U)
    (Q_U : SimpleGraph U → Prop) (Q_v : V → Finset U → Prop) :
    graphProb (fun G : SimpleGraph V =>
      Q_U (induceFinset G U) ∧ ∀ v ∈ A, Q_v v (nbhdIn G U v)) =
    graphProb Q_U *
      ∏ v ∈ A, (((Finset.univ.filter fun B : Finset U => Q_v v B).card : ℝ) / (2 : ℝ) ^ U.card) := by
  -- Map offDiagSym2 U ↪ offDiagSym2 V
  let embU : offDiagSym2 U ↪ offDiagSym2 V :=
    ⟨fun e => ⟨e.1.map Subtype.val, by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hne : a ≠ b := by simpa [offDiagSym2] using he
        simpa [Sym2.map_mk] using Subtype.val_injective.ne hne⟩,
    fun e₁ e₂ hEq => by
      rcases e₁ with ⟨e₁, _⟩; rcases e₂ with ⟨e₂, _⟩
      apply Subtype.ext
      exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hEq)⟩
  -- Map (A × U) ↪ offDiagSym2 V via (v, u) ↦ s(v.1, u.1)
  let embAU : (A × U) ↪ offDiagSym2 V :=
    ⟨fun p => ⟨s(p.1.1, p.2.1), by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hne : p.1.1 ≠ p.2.1 := fun h => Finset.disjoint_left.mp hdisj p.1.2 (h ▸ p.2.2)
      simpa using hne⟩,
    fun p₁ p₂ hEq => by
      have hpair : s(p₁.1.1, p₁.2.1) = s(p₂.1.1, p₂.2.1) := congrArg Subtype.val hEq
      rw [Sym2.eq_iff] at hpair
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      · exfalso
        exact Finset.disjoint_left.mp hdisj p₁.1.2 (h1 ▸ p₂.2.2)⟩
  let E_U : Finset (offDiagSym2 V) := Finset.univ.map embU
  let E_AU : Finset (offDiagSym2 V) := Finset.univ.map embAU
  have hdisj_EU_EAU : Disjoint E_U E_AU := by
    rw [Finset.disjoint_left]
    intro e heU heAU
    rcases Finset.mem_map.mp heU with ⟨⟨e1, _⟩, _, h1⟩
    rcases Finset.mem_map.mp heAU with ⟨⟨v, u⟩, _, h2⟩
    have hEq : e1.map Subtype.val = s(v.1, u.1) := by
      have := h1.trans h2.symm
      exact congrArg Subtype.val this
    have hvmem : v.1 ∈ e1.map Subtype.val := hEq ▸ Sym2.mem_mk_left v.1 u.1
    rcases Sym2.mem_map.mp hvmem with ⟨w, _, hwv⟩
    exact Finset.disjoint_left.mp hdisj v.2 (hwv ▸ w.2)
  let E_rest : Finset (offDiagSym2 V) := Finset.univ \ (E_U ∪ E_AU)
  let chooseU : ∀ e ∈ E_U, offDiagSym2 U := fun e h => Classical.choose (Finset.mem_map.mp h)
  have hchooseU_spec : ∀ (e : offDiagSym2 V) (h : e ∈ E_U), embU (chooseU e h) = e :=
    fun e h => (Classical.choose_spec (Finset.mem_map.mp h)).2
  let chooseAU : ∀ e ∈ E_AU, A × U := fun e h => Classical.choose (Finset.mem_map.mp h)
  have hchooseAU_spec : ∀ (e : offDiagSym2 V) (h : e ∈ E_AU), embAU (chooseAU e h) = e :=
    fun e h => (Classical.choose_spec (Finset.mem_map.mp h)).2
  -- Equivalence: (offDiagSym2 V → Bool) ≃ (offDiagSym2 U → Bool) × (A → Finset U) × (E_rest → Bool)
  let splitAll : (offDiagSym2 V → Bool) ≃
      (offDiagSym2 U → Bool) × (A → Finset U) × (E_rest → Bool) :=
    { toFun := fun f =>
        (fun e => f (embU e),
         fun v => Finset.univ.filter fun u : U => f (embAU (v, u)) = true,
         fun e => f e.1)
      invFun := fun ⟨fU, fB, fR⟩ e =>
        if hU : e ∈ E_U then fU (chooseU e hU)
        else if hAU : e ∈ E_AU then
          decide ((chooseAU e hAU).2 ∈ fB (chooseAU e hAU).1)
        else fR ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, by
          intro h; rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction⟩⟩
      left_inv := fun f => by
        funext e
        dsimp only
        by_cases hU : e ∈ E_U
        · rw [dif_pos hU]
          exact congrArg f (hchooseU_spec e hU)
        · rw [dif_neg hU]
          by_cases hAU : e ∈ E_AU
          · rw [dif_pos hAU]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [Prod.mk.eta, hchooseAU_spec e hAU]
            cases f e <;> rfl
          · rw [dif_neg hAU]
      right_inv := fun ⟨fU, fB, fR⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext e
          have hmem : embU e ∈ E_U := Finset.mem_map.mpr ⟨e, Finset.mem_univ e, rfl⟩
          simp only [dif_pos hmem]
          rw [embU.injective (hchooseU_spec (embU e) hmem)]
        · funext v
          ext u
          have hmem : embAU (v, u) ∈ E_AU := Finset.mem_map.mpr ⟨(v, u), Finset.mem_univ _, rfl⟩
          have hnotU : embAU (v, u) ∉ E_U := Finset.disjoint_right.mp hdisj_EU_EAU hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_neg hnotU, dif_pos hmem]
          have hEq : chooseAU (embAU (v, u)) hmem = (v, u) :=
            embAU.injective (hchooseAU_spec (embAU (v, u)) hmem)
          rw [hEq]; simp
        · funext e
          have hnot : e.1 ∉ E_U ∪ E_AU := (Finset.mem_sdiff.mp e.2).2
          have hnotU : e.1 ∉ E_U := fun h => hnot (Finset.mem_union_left _ h)
          have hnotAU : e.1 ∉ E_AU := fun h => hnot (Finset.mem_union_right _ h)
          simp only [dif_neg hnotU, dif_neg hnotAU] }
  have hind_eq : ∀ f : offDiagSym2 V → Bool,
      induceFinset (simpleGraphEquiv.symm f) U = simpleGraphEquiv.symm (splitAll f).1 := by
    intro f; ext a b
    simp only [induceFinset, SimpleGraph.induce_adj, simpleGraphEquiv,
      splitAll, Equiv.coe_fn_mk, embU, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hne, hf⟩
      exact ⟨fun h => hne (congrArg Subtype.val h), by simpa [Sym2.map_mk] using hf⟩
    · rintro ⟨hne, hf⟩
      exact ⟨Subtype.val_injective.ne hne, by simpa [Sym2.map_mk] using hf⟩
  have hnbhd_eq : ∀ (f : offDiagSym2 V → Bool) (v : A),
      nbhdIn (simpleGraphEquiv.symm f) U v.1 = (splitAll f).2.1 v := by
    intro f v; ext u
    have hne : v.1 ≠ u.1 := fun h => Finset.disjoint_left.mp hdisj v.2 (h ▸ u.2)
    simp only [nbhdIn, simpleGraphEquiv, splitAll, Equiv.coe_fn_mk,
      embAU, Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hf⟩ => hf, fun hf => ⟨hne, hf⟩⟩
  -- Count valid tuples via splitAll
  let setU := Finset.univ.filter fun fU : offDiagSym2 U → Bool => Q_U (simpleGraphEquiv.symm fU)
  let setB : Finset (A → Finset U) :=
    Fintype.piFinset fun v : A => Finset.univ.filter fun B : Finset U => Q_v v.1 B
  have hbij : (Finset.univ.filter fun f : offDiagSym2 V → Bool =>
      Q_U (induceFinset (simpleGraphEquiv.symm f) U) ∧
      ∀ v ∈ A, Q_v v (nbhdIn (simpleGraphEquiv.symm f) U v)) =
      (setU ×ˢ (setB ×ˢ (Finset.univ : Finset (E_rest → Bool)))).map splitAll.symm.toEmbedding := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_product,
      Equiv.toEmbedding_apply, setU, setB, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hQU, hQv⟩
      refine ⟨splitAll f, ⟨?_, ?_, trivial⟩, splitAll.left_inv f⟩
      · rwa [← hind_eq f]
      · intro v; rw [← hnbhd_eq f v]; exact hQv v.1 v.2
    · rintro ⟨p, ⟨hpU, hpB, _⟩, rfl⟩
      rw [hind_eq, Equiv.apply_symm_apply]
      refine ⟨hpU, fun v hv => ?_⟩
      have := hnbhd_eq (splitAll.symm p) ⟨v, hv⟩
      rw [Equiv.apply_symm_apply] at this
      rw [this]
      exact hpB ⟨v, hv⟩
  have hcard : (Finset.univ.filter fun f : offDiagSym2 V → Bool =>
      Q_U (induceFinset (simpleGraphEquiv.symm f) U) ∧
      ∀ v ∈ A, Q_v v (nbhdIn (simpleGraphEquiv.symm f) U v)).card =
      setU.card * (∏ v ∈ A, (Finset.univ.filter fun B : Finset U => Q_v v B).card) *
      2 ^ E_rest.card := by
    rw [hbij, Finset.card_map, Finset.card_product, Finset.card_product,
      Fintype.card_piFinset, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
    have hprod_coe : ∏ i : A, (Finset.univ.filter fun B : Finset U => Q_v i.1 B).card =
        ∏ v ∈ A, (Finset.univ.filter fun B : Finset U => Q_v v B).card :=
      Finset.prod_coe_sort A (fun v => (Finset.univ.filter fun B : Finset U => Q_v v B).card)
    rw [hprod_coe, mul_assoc]
  have hcardsum : (Fintype.card U).choose 2 + A.card * U.card + E_rest.card =
      (Fintype.card V).choose 2 := by
    have h1 : (E_U ∪ E_AU).card + E_rest.card = (offDiagSym2 V).card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe]
    have h2 : (E_U ∪ E_AU).card = E_U.card + E_AU.card := Finset.card_union_of_disjoint hdisj_EU_EAU
    have h3 : E_U.card = (Fintype.card U).choose 2 := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_coe, card_offDiagSym2]
    have h4 : E_AU.card = A.card * U.card := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
    rw [← card_offDiagSym2 V, ← h1, h2, h3, h4]
  have hprod_den : ∏ _v ∈ A, (2 : ℝ) ^ U.card = (2 : ℝ) ^ (A.card * U.card) := by
    rw [Finset.prod_const, ← pow_mul, mul_comm]
  rw [graphProb_eq_div, graphProb_eq_div]
  rw [hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat,
    Finset.prod_div_distrib, hprod_den, ← hcardsum, pow_add, pow_add]
  have hU_ne : (2 : ℝ) ^ (Fintype.card U).choose 2 ≠ 0 := by positivity
  have hAU_ne : (2 : ℝ) ^ (A.card * U.card) ≠ 0 := by positivity
  have hR_ne : (2 : ℝ) ^ E_rest.card ≠ 0 := by positivity
  field_simp [hU_ne, hAU_ne, hR_ne]
  dsimp [setU]
  ring

open Classical in
/-- Corollary: `graphProb (G[U] = G̃ ∧ ∀ v ∈ A, Q_v (N_G(v) ∩ U)) ≤ ∏ v ∈ A, frac(Q_v)`. -/
lemma graphProb_fixed_U_nbhds_le [Fintype V] [DecidableEq V]
    (U A : Finset V) (hdisj : Disjoint A U)
    (Gtilde : SimpleGraph U) (Q_v : V → Finset U → Prop) :
    graphProb (fun G : SimpleGraph V =>
      induceFinset G U = Gtilde ∧ ∀ v ∈ A, Q_v v (nbhdIn G U v)) ≤
    ∏ v ∈ A, (((Finset.univ.filter fun B : Finset U => Q_v v B).card : ℝ) / (2 : ℝ) ^ U.card) := by
  rw [graphProb_split_U_nbhds U A hdisj (fun G0 => G0 = Gtilde) Q_v]
  have hle1 : graphProb (fun G0 : SimpleGraph U => G0 = Gtilde) ≤ 1 := by
    unfold graphProb
    rw [div_le_one (by positivity)]
    have htot : (Finset.univ : Finset (offDiagSym2 U → Bool)).card =
        2 ^ (Fintype.card U).choose 2 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_offDiagSym2]
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (le_of_eq htot)
  have hprod_nn : 0 ≤ ∏ v ∈ A,
      (((Finset.univ.filter fun B : Finset U => Q_v v B).card : ℝ) / (2 : ℝ) ^ U.card) :=
    Finset.prod_nonneg fun v _ => div_nonneg (Nat.cast_nonneg _) (by positivity)
  nlinarith

open Classical in
/-- Corollary: `graphProb (∀ v ∈ A, Q_v (N_G(v) ∩ U)) = ∏ v ∈ A, frac(Q_v)`. -/
lemma graphProb_nbhds_eq [Fintype V] [DecidableEq V]
    (U A : Finset V) (hdisj : Disjoint A U) (Q_v : V → Finset U → Prop) :
    graphProb (fun G : SimpleGraph V => ∀ v ∈ A, Q_v v (nbhdIn G U v)) =
    ∏ v ∈ A, (((Finset.univ.filter fun B : Finset U => Q_v v B).card : ℝ) / (2 : ℝ) ^ U.card) := by
  have h1 : graphProb (fun G : SimpleGraph V => ∀ v ∈ A, Q_v v (nbhdIn G U v)) =
      graphProb (fun G : SimpleGraph V => True ∧ ∀ v ∈ A, Q_v v (nbhdIn G U v)) := by
    congr 1; ext G; simp
  rw [h1, graphProb_split_U_nbhds U A hdisj (fun _ => True) Q_v]
  have htrue : graphProb (V := U) (fun _ => True) = 1 := by
    rw [graphProb_eq_div]
    have hfilt : (Finset.univ.filter fun _ : offDiagSym2 U → Bool => True) = Finset.univ := by
      ext; simp
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      card_offDiagSym2, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
  rw [htrue, one_mul]

/-! ### 5. Elementary Chernoff Bound & Observation 6.4 (`stmt:lowDegreeVerticesInRandomGraph`) -/

/-- Elementary Chernoff bound: `|{B ⊆ U : |B| ≤ |U| / 4}| / 2^{|U|} ≤ exp(-|U| / 16)`. -/
lemma card_small_nbhds_le [Fintype V] [DecidableEq V] :
    ((Finset.univ.filter fun B : Finset V => (B.card : ℝ) ≤ (Fintype.card V : ℝ) / 4).card : ℝ) /
      (2 : ℝ) ^ Fintype.card V ≤
    Real.exp (-(Fintype.card V : ℝ) / 16) := by
  let m := Fintype.card V
  let k := Nat.floor ((m : ℝ) / 4)
  have hk_le : (k : ℝ) ≤ (m : ℝ) / 4 := Nat.floor_le (by positivity)
  have hsub : Finset.univ.filter (fun B : Finset V => (B.card : ℝ) ≤ (m : ℝ) / 4) ⊆
      Finset.univ.filter (fun B : Finset V => B.card ≤ k) := by
    intro B hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ B, Nat.le_floor (Finset.mem_filter.mp hB).2⟩
  have hcard1 : ((Finset.univ.filter fun B : Finset V => (B.card : ℝ) ≤ (m : ℝ) / 4).card : ℝ) ≤
      ((Finset.univ.filter fun B : Finset V => B.card ≤ k).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hmul : ((Finset.univ.filter fun B : Finset V => B.card ≤ k).card : ℝ) * (1 / 3 : ℝ) ^ k ≤
      (4 / 3 : ℝ) ^ m := by
    calc
      ((Finset.univ.filter fun B : Finset V => B.card ≤ k).card : ℝ) * (1 / 3 : ℝ) ^ k
          = ∑ _B ∈ Finset.univ.filter (fun B : Finset V => B.card ≤ k), (1 / 3 : ℝ) ^ k := by
            simp [nsmul_eq_mul]
      _ ≤ ∑ B ∈ Finset.univ.filter (fun B : Finset V => B.card ≤ k), (1 / 3 : ℝ) ^ B.card :=
            Finset.sum_le_sum fun B hB =>
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.mp hB).2
      _ ≤ ∑ B ∈ (Finset.univ : Finset V).powerset, (1 / 3 : ℝ) ^ B.card :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun B _ => Finset.mem_powerset.mpr (Finset.subset_univ B))
              (fun B _ _ => by positivity)
      _ = (1 + 1 / 3 : ℝ) ^ m := by rw [sum_pow_card_powerset, Finset.card_univ]
      _ = (4 / 3 : ℝ) ^ m := by norm_num
  have hcard2 : ((Finset.univ.filter fun B : Finset V => B.card ≤ k).card : ℝ) / (2 : ℝ) ^ m ≤
      (2 / 3 : ℝ) ^ m * (3 : ℝ) ^ k := by
    have h3k : (0 : ℝ) < (1 / 3 : ℝ) ^ k := by positivity
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hdiv : ((Finset.univ.filter fun B : Finset V => B.card ≤ k).card : ℝ) ≤
        (4 / 3 : ℝ) ^ m * (3 : ℝ) ^ k := by
      have := (le_div_iff₀ h3k).mpr hmul
      have hinv : (4 / 3 : ℝ) ^ m / (1 / 3 : ℝ) ^ k = (4 / 3 : ℝ) ^ m * (3 : ℝ) ^ k := by
        rw [one_div, inv_pow, div_inv_eq_mul]
      linarith
    rw [div_le_iff₀ h2m]
    calc
      ((Finset.univ.filter fun B : Finset V => B.card ≤ k).card : ℝ)
          ≤ (4 / 3 : ℝ) ^ m * (3 : ℝ) ^ k := hdiv
      _ = (2 / 3 : ℝ) ^ m * (3 : ℝ) ^ k * (2 : ℝ) ^ m := by
            rw [mul_right_comm, ← mul_pow]; norm_num
  -- Now (2/3)^m * 3^k = exp(m * log(2/3) + k * log 3) ≤ exp(m * (log(2/3) + (1/4) log 3)) ≤ exp(-m/16)
  have hlog_ineq : Real.log (2 / 3) + (1 / 4 : ℝ) * Real.log 3 ≤ -(1 / 16 : ℝ) := by
    -- Equivalently log(16 / 27) ≤ -1/4, i.e., 16/27 ≤ exp(-1/4), i.e., exp(1/4) ≤ 27/16
    have hexp : Real.exp (1 / 4 : ℝ) ≤ 27 / 16 := by
      have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (27 / 16 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
        have := Real.exp_one_lt_d9
        linarith
      by_contra hgt
      push Not at hgt
      have h4gt : (27 / 16 : ℝ) ^ 4 < (Real.exp (1 / 4 : ℝ)) ^ 4 :=
        pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      linarith
    have hlog1 : (1 / 4 : ℝ) ≤ Real.log (27 / 16) := by
      rw [← Real.log_exp (1 / 4 : ℝ)]
      exact Real.log_le_log (Real.exp_pos _) hexp
    have hlog2 : Real.log (27 / 16) = 3 * Real.log 3 - 4 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (27 : ℝ) = 3 ^ 3 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
        Real.log_pow, Real.log_pow]
      push_cast; ring
    have hlog23 : Real.log (2 / 3) = Real.log 2 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    linarith
  have hexp_bound : (2 / 3 : ℝ) ^ m * (3 : ℝ) ^ k ≤ Real.exp (-(m : ℝ) / 16) := by
    have h1 : (2 / 3 : ℝ) ^ m * (3 : ℝ) ^ k =
        Real.exp ((m : ℝ) * Real.log (2 / 3) + (k : ℝ) * Real.log 3) := by
      rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    rw [h1]
    refine Real.exp_le_exp.mpr ?_
    have hlog3_pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hk_term : (k : ℝ) * Real.log 3 ≤ ((m : ℝ) / 4) * Real.log 3 :=
      mul_le_mul_of_nonneg_right hk_le hlog3_pos
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hstep1 : ((Finset.univ.filter fun B : Finset V => (B.card : ℝ) ≤ (m : ℝ) / 4).card : ℝ) /
      (2 : ℝ) ^ m ≤ ((Finset.univ.filter fun B : Finset V => B.card ≤ k).card : ℝ) / (2 : ℝ) ^ m :=
    div_le_div_of_nonneg_right hcard1 (by positivity)
  exact le_trans hstep1 (le_trans hcard2 hexp_bound)

/-- Observation 6.4 (`stmt:lowDegreeVerticesInRandomGraph`):
If `U ⊆ S ⊆ V` with `1024 ≤ |U|` and `4 |U| ≤ |S|`, then for
`S'(G) = {v ∈ S \ U : |N_G(v) ∩ U| > |U| / 4}`,
`ℙ(|S'(G)| ≤ |S| / 4) ≤ exp(- |U| |S| / 64)`. -/
theorem graphProb_low_degree_le [Fintype V] [DecidableEq V]
    {U S : Finset V} (hUS : U ⊆ S) (hU1024 : 1024 ≤ U.card) (h4U : 4 * U.card ≤ S.card) :
    graphProb (fun G : SimpleGraph V =>
      (((S \ U).filter fun v => (U.card : ℝ) / 4 < ((nbhdIn G U v).card : ℝ)).card : ℝ) ≤
        (S.card : ℝ) / 4) ≤
    Real.exp (-((U.card : ℝ) * (S.card : ℝ)) / 64) := by
  classical
  -- If |S'| ≤ |S|/4, then the bad set B_v = {v ∈ S \ U : d(v, U) ≤ |U|/4} has size ≥ |S|/2
  -- because |S \ U| = |S| - |U| ≥ 3|S|/4!
  let badSets : Finset (Finset V) :=
    (S \ U).powerset.filter fun A => (S.card : ℝ) / 2 ≤ (A.card : ℝ)
  have himp : ∀ G : SimpleGraph V,
      (((S \ U).filter fun v => (U.card : ℝ) / 4 < ((nbhdIn G U v).card : ℝ)).card : ℝ) ≤
        (S.card : ℝ) / 4 →
      ∃ A ∈ badSets, ∀ v ∈ A, ((nbhdIn G U v).card : ℝ) ≤ (U.card : ℝ) / 4 := by
    intro G hle
    let A := (S \ U).filter fun v => ((nbhdIn G U v).card : ℝ) ≤ (U.card : ℝ) / 4
    let S' := (S \ U).filter fun v => (U.card : ℝ) / 4 < ((nbhdIn G U v).card : ℝ)
    have hpart : A.card + S'.card = (S \ U).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v
        simp only [A, S', Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases le_or_gt (((nbhdIn G U v).card : ℝ)) ((U.card : ℝ) / 4) with h1 | h2
          · exact Or.inl ⟨h, h1⟩
          · exact Or.inr ⟨h, h2⟩
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact not_lt_of_ge (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
    have hSU : (S \ U).card = S.card - U.card := Finset.card_sdiff_of_subset hUS
    have hUleS : U.card ≤ S.card := Finset.card_le_card hUS
    have hA_ge : (S.card : ℝ) / 2 ≤ (A.card : ℝ) := by
      have h1 : (A.card : ℝ) + (S'.card : ℝ) = (S.card : ℝ) - (U.card : ℝ) := by
        have : A.card + S'.card + U.card = S.card := by omega
        have hR : (A.card : ℝ) + (S'.card : ℝ) + (U.card : ℝ) = (S.card : ℝ) := by exact_mod_cast this
        linarith
      have h4UR : 4 * (U.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h4U
      linarith
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hA_ge⟩,
      fun v hv => (Finset.mem_filter.mp hv).2⟩
  have h1 : graphProb (fun G : SimpleGraph V =>
      (((S \ U).filter fun v => (U.card : ℝ) / 4 < ((nbhdIn G U v).card : ℝ)).card : ℝ) ≤
        (S.card : ℝ) / 4) ≤
      ∑ A ∈ badSets, graphProb (fun G : SimpleGraph V =>
        ∀ v ∈ A, ((nbhdIn G U v).card : ℝ) ≤ (U.card : ℝ) / 4) :=
    le_trans (graphProb_mono himp) (graphProb_exists_le badSets _)
  have hterm : ∀ A ∈ badSets,
      graphProb (fun G : SimpleGraph V =>
        ∀ v ∈ A, ((nbhdIn G U v).card : ℝ) ≤ (U.card : ℝ) / 4) ≤
      Real.exp (-((U.card : ℝ) * (S.card : ℝ)) / 32) := by
    intro A hA
    have hAsub : A ⊆ S \ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hAcard : (S.card : ℝ) / 2 ≤ (A.card : ℝ) := (Finset.mem_filter.mp hA).2
    have hdisjA : Disjoint A U := Finset.disjoint_of_subset_left hAsub Finset.sdiff_disjoint
    rw [graphProb_nbhds_eq U A hdisjA (fun _ B => (B.card : ℝ) ≤ (U.card : ℝ) / 4)]
    have hsingle : ((Finset.univ.filter fun B : Finset U =>
        (B.card : ℝ) ≤ (U.card : ℝ) / 4).card : ℝ) / (2 : ℝ) ^ U.card ≤
        Real.exp (-(U.card : ℝ) / 16) := by
      have h := card_small_nbhds_le (V := U)
      rwa [Fintype.card_coe] at h
    calc
      ∏ _v ∈ A, (((Finset.univ.filter fun B : Finset U =>
          (B.card : ℝ) ≤ (U.card : ℝ) / 4).card : ℝ) / (2 : ℝ) ^ U.card)
          ≤ ∏ _v ∈ A, Real.exp (-(U.card : ℝ) / 16) :=
            Finset.prod_le_prod (fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
              (fun _ _ => hsingle)
      _ = (Real.exp (-(U.card : ℝ) / 16)) ^ A.card := Finset.prod_const _
      _ = Real.exp ((A.card : ℝ) * (-(U.card : ℝ) / 16)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-((U.card : ℝ) * (S.card : ℝ)) / 32) := by
            refine Real.exp_le_exp.mpr ?_
            have hU_nn : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
            nlinarith
  have hbad_card : (badSets.card : ℝ) ≤ Real.exp ((S.card : ℝ) * Real.log 2) := by
    have hnat : badSets.card ≤ 2 ^ S.card := by
      calc
        badSets.card ≤ (S \ U).powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ (S \ U).card := Finset.card_powerset _
        _ ≤ 2 ^ S.card := Nat.pow_le_pow_right (by norm_num) (Finset.card_le_card Finset.sdiff_subset)
    have hR : (badSets.card : ℝ) ≤ (2 : ℝ) ^ S.card := by exact_mod_cast hnat
    have h2S : (2 : ℝ) ^ S.card = Real.exp ((S.card : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    linarith
  calc
    graphProb (fun G : SimpleGraph V =>
        (((S \ U).filter fun v => (U.card : ℝ) / 4 < ((nbhdIn G U v).card : ℝ)).card : ℝ) ≤
          (S.card : ℝ) / 4)
        ≤ ∑ A ∈ badSets, Real.exp (-((U.card : ℝ) * (S.card : ℝ)) / 32) :=
          le_trans h1 (Finset.sum_le_sum hterm)
    _ = (badSets.card : ℝ) * Real.exp (-((U.card : ℝ) * (S.card : ℝ)) / 32) := by
          simp [nsmul_eq_mul]
    _ ≤ Real.exp ((S.card : ℝ) * Real.log 2) * Real.exp (-((U.card : ℝ) * (S.card : ℝ)) / 32) :=
          mul_le_mul_of_nonneg_right hbad_card (Real.exp_pos _).le
    _ = Real.exp ((S.card : ℝ) * Real.log 2 + -((U.card : ℝ) * (S.card : ℝ)) / 32) :=
          (Real.exp_add _ _).symm
    _ ≤ Real.exp (-((U.card : ℝ) * (S.card : ℝ)) / 64) := by
          refine Real.exp_le_exp.mpr ?_
          have hU : (1024 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU1024
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
          nlinarith

end InducedRamsey
