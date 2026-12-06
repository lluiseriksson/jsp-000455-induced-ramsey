import InducedRamsey.Defs
import InducedRamsey.ExtensionLemma
import InducedRamsey.GraphProb

/-!
# Key Probabilistic Lemma (Section 6, `stmt:key`)

This file formalizes Section 6 of Aragão–Campos–Dahia–Filipe–Marciano (`arXiv:2509.22629`):
- `InBadEvent`, `InMainEvent`, `InBadEventPrime` with `δ = r^{-51}` (so `δ^{1/3} = r^{-17}`,
  `δ^{2/3} = r^{-34}`, `δ^{5/3} = r^{-85}` are exact integer powers with zero `rpow`).
- Lemma 6.1 (`inBadEvent_imp_inBadEventPrime`): double-counting reduction `ℬ(H) ⊆ ℬ'(H)`.
- Lemma 6.2 (`exists_janson_minus_on_sub`): inductive Janson property for `H_i⁻` on large `W ⊆ S`.
- Lemma 6.3 (`exists_maximal_tuple`): maximal `(U, R_1, …, R_r)` with `U ⊆ S`.
- Main Lemma (`key_lemma`, `stmt:key`):
  `graphProb (InBadEvent k r H ∧ InMainEvent k r s) ≤ exp(- δ^2 N^2 log 2)`.
-/

open scoped BigOperators
open Finset

namespace InducedRamsey

variable {V : Type*}

/-! ### 1. Parameters and Graph Events -/

/-- Constant `C = 300` from Eq. (2.2) of `acdfm25`. -/
def Cparam : ℕ := 300

/-- Internal density parameter `δ(r) = r^{-51}` (a cube, so `δ^{1/3} = r^{-17}` and
`δ^{2/3} = r^{-34}` avoid fractional exponents). -/
noncomputable def deltaVal (r : ℕ) : ℝ := 1 / (r : ℝ) ^ 51

/-- `δ^{1/3} = r^{-17}`. -/
noncomputable def deltaCbrt (r : ℕ) : ℝ := 1 / (r : ℝ) ^ 17

/-- `δ^{2/3} = r^{-34}`. -/
noncomputable def deltaTwoThirds (r : ℕ) : ℝ := 1 / (r : ℝ) ^ 34

/-- `δ^{5/3} = r^{-85}`. -/
noncomputable def deltaFiveThirds (r : ℕ) : ℝ := 1 / (r : ℝ) ^ 85

/-- Janson density parameter `p(k, r) = 1 / (2^25 k^2 r^4)`. -/
noncomputable def pVal (k r : ℕ) : ℝ := 1 / (2 ^ 25 * (k : ℝ) ^ 2 * (r : ℝ) ^ 4)

/-- A packaged finite target graph on `Fin n`. -/
abbrev FinGraph := Σ n : ℕ, SimpleGraph (Fin n)

/-- The subgraph of `G` formed by edges assigned color `i : Fin r` by `c : Sym2 V → Fin r`. -/
def colorSubgraph (G : SimpleGraph V) {r : ℕ} (c : Sym2 V → Fin r) (i : Fin r) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c s(u, v) = i
  symm := ⟨fun u v h => ⟨(G.adj_comm u v).mp h.1, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.ne_of_adj h.1 rfl⟩

/-- Bad event `ℬ(H)` (Definition 2.7): there is an `r`-coloring of `G` in which none of the
monochromatic induced copy hypergraphs `I_{H_i, G_i, G}` is `(p, p |V|)`-Janson. -/
def InBadEvent [Fintype V] [DecidableEq V] (k r : ℕ) (H : Fin r → FinGraph)
    (G : SimpleGraph V) : Prop :=
  ∃ c : Sym2 V → Fin r, ∀ i : Fin r,
    ¬ IsJanson (inducedCopies (H i).2 (colorSubgraph G c i) G)
        (pVal k r) (pVal k r * (Fintype.card V : ℝ))

/-- Main inductive event `ℰ(s)` (Definition 2.6): for every tuple `F_1, …, F_r` with
`v(F_i) ≤ s_i` and `∑ v(F_i) = ∑ s_i - 1`, every `W ⊆ V` with `|W| ≥ δ/(8r) |V|`, and every
`r`-coloring `c`, some color `i` has `I_{F_i, G_i, G}[W]` being `(p, p |W|)`-Janson. -/
def InMainEvent [Fintype V] [DecidableEq V] (k r : ℕ) (s : Fin r → ℕ)
    (G : SimpleGraph V) : Prop :=
  ∀ (F : Fin r → FinGraph),
    (∀ i : Fin r, (F i).1 ≤ s i) →
    (∑ i : Fin r, (F i).1) + 1 = ∑ i : Fin r, s i →
    ∀ W : Finset V,
      deltaVal r / (8 * (r : ℝ)) * (Fintype.card V : ℝ) ≤ (W.card : ℝ) →
      ∀ c : Sym2 V → Fin r,
        ∃ i : Fin r,
          IsJanson (inducedHypergraph (inducedCopies (F i).2 (colorSubgraph G c i) G) W)
            (pVal k r) (pVal k r * (W.card : ℝ))

/-- Modified bad event `ℬ'(H)` (Definition 6.1): there exist `S ⊆ V` with `|S| ≥ δ^{2/3} |V|`
and an `r`-coloring `c` such that `I_{H_i, G_i, G}[S]` is not `(p, δ p |V| / (512 r))`-Janson
for every `i : Fin r`. -/
def InBadEventPrime [Fintype V] [DecidableEq V] (k r : ℕ) (H : Fin r → FinGraph)
    (G : SimpleGraph V) : Prop :=
  ∃ S : Finset V,
    deltaTwoThirds r * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
    ∃ c : Sym2 V → Fin r, ∀ i : Fin r,
      ¬ IsJanson (inducedHypergraph (inducedCopies (H i).2 (colorSubgraph G c i) G) S)
          (pVal k r) (deltaVal r * pVal k r * (Fintype.card V : ℝ) / (512 * (r : ℝ)))

/-! ### 2. Hypergraph Janson Invariance Under Vertex Embeddings / Subsets -/

/-- If `e : A ↪ B` is an injection on finite vertex types, then transporting a hypergraph `ℋ` on `A`
to `B` via `e` preserves `IsJanson`. -/
lemma isJanson_map_embedding {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : A ↪ B) (ℋ : Finset (Finset A)) (p R : ℝ) (hp : 0 < p) :
    IsJanson (ℋ.image (Finset.image e)) p R ↔ IsJanson ℋ p R := by
  classical
  have hinj_set : Function.Injective (Finset.image e) := by
    intro X Y hEq
    ext a
    have := Finset.ext_iff.mp hEq (e a)
    simpa [e.injective.eq_iff] using this
  constructor
  · intro hJ
    rcases hJ with hle | ⟨ν, hν, hlam⟩
    · exact Or.inl hle
    · right
      let ν' : Finset A → ℝ := fun E => ν (E.image e)
      refine ⟨ν', fun E hE => hν _ (Finset.mem_image_of_mem _ hE), ?_⟩
      have hmass : edgeMass ℋ ν' = edgeMass (ℋ.image (Finset.image e)) ν := by
        unfold edgeMass
        rw [Finset.sum_image (fun _ _ _ _ h => hinj_set h)]
      have hdeg : ∀ L : Finset A, degNu ℋ ν' L = degNu (ℋ.image (Finset.image e)) ν (L.image e) := by
        intro L
        unfold degNu
        have hfilt : (ℋ.image (Finset.image e)).filter (L.image e ⊆ ·) =
            (ℋ.filter (L ⊆ ·)).image (Finset.image e) := by
          ext F
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨E, hE, rfl⟩, hLE⟩
            refine ⟨E, ⟨hE, ?_⟩, rfl⟩
            intro a ha
            have := hLE (Finset.mem_image_of_mem e ha)
            simpa [e.injective.eq_iff] using this
          · rintro ⟨E, ⟨hE, hLE⟩, rfl⟩
            exact ⟨⟨E, hE, rfl⟩, Finset.image_subset_image hLE⟩
        rw [hfilt, Finset.sum_image (fun _ _ _ _ h => hinj_set h)]
      have hlam_le : lambdaP ℋ ν' p ≤ lambdaP (ℋ.image (Finset.image e)) ν p := by
        unfold lambdaP
        have hsum_eq : ∑ L ∈ Finset.univ.filter (fun L : Finset A => 2 ≤ L.card),
            (degNu ℋ ν' L) ^ 2 * (p ^ L.card)⁻¹ =
            ∑ L' ∈ (Finset.univ.filter (fun L : Finset A => 2 ≤ L.card)).image (Finset.image e),
              (degNu (ℋ.image (Finset.image e)) ν L') ^ 2 * (p ^ L'.card)⁻¹ := by
          rw [Finset.sum_image (fun _ _ _ _ h => hinj_set h)]
          refine Finset.sum_congr rfl fun L _ => by
            rw [hdeg L, Finset.card_image_of_injective _ e.injective]
        rw [hsum_eq]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro L' hL'
          rcases Finset.mem_image.mp hL' with ⟨L, hL, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Finset.card_image_of_injective _ e.injective]; exact (Finset.mem_filter.mp hL).2⟩
        · intro L' _ _
          exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (pow_nonneg hp.le _))
      rw [hmass]
      exact lt_of_le_of_lt hlam_le hlam
  · intro hJ
    rcases hJ with hle | ⟨ν, hν, hlam⟩
    · exact Or.inl hle
    · right
      let ν' : Finset B → ℝ := fun F =>
        if h : ∃ E ∈ ℋ, E.image e = F then ν (Classical.choose h) else 0
      have hν'_eq : ∀ E ∈ ℋ, ν' (E.image e) = ν E := by
        intro E hE
        have hex : ∃ E' ∈ ℋ, E'.image e = E.image e := ⟨E, hE, rfl⟩
        dsimp [ν']; rw [dif_pos hex]
        rw [hinj_set (Classical.choose_spec hex).2]
      refine ⟨ν', fun F hF => ?_, ?_⟩
      · rcases Finset.mem_image.mp hF with ⟨E, hE, rfl⟩
        rw [hν'_eq E hE]; exact hν E hE
      · have hmass : edgeMass (ℋ.image (Finset.image e)) ν' = edgeMass ℋ ν := by
          unfold edgeMass
          rw [Finset.sum_image (fun _ _ _ _ h => hinj_set h)]
          exact Finset.sum_congr rfl fun E hE => hν'_eq E hE
        have hdeg_in : ∀ L : Finset A,
            degNu (ℋ.image (Finset.image e)) ν' (L.image e) = degNu ℋ ν L := by
          intro L
          unfold degNu
          have hfilt : (ℋ.image (Finset.image e)).filter (L.image e ⊆ ·) =
              (ℋ.filter (L ⊆ ·)).image (Finset.image e) := by
            ext F
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨E, hE, rfl⟩, hLE⟩
              refine ⟨E, ⟨hE, ?_⟩, rfl⟩
              intro a ha
              have := hLE (Finset.mem_image_of_mem e ha)
              simpa [e.injective.eq_iff] using this
            · rintro ⟨E, ⟨hE, hLE⟩, rfl⟩
              exact ⟨⟨E, hE, rfl⟩, Finset.image_subset_image hLE⟩
          rw [hfilt, Finset.sum_image (fun _ _ _ _ h => hinj_set h)]
          exact Finset.sum_congr rfl fun E hE => hν'_eq E (Finset.mem_filter.mp hE).1
        have hlam_eq : lambdaP (ℋ.image (Finset.image e)) ν' p = lambdaP ℋ ν p := by
          unfold lambdaP
          let S_im := (Finset.univ.filter (fun L : Finset A => 2 ≤ L.card)).image (Finset.image e)
          have hsub : ∑ L' ∈ Finset.univ.filter (fun L' : Finset B => 2 ≤ L'.card),
              (degNu (ℋ.image (Finset.image e)) ν' L') ^ 2 * (p ^ L'.card)⁻¹ =
              ∑ L' ∈ S_im, (degNu (ℋ.image (Finset.image e)) ν' L') ^ 2 * (p ^ L'.card)⁻¹ := by
            symm
            refine Finset.sum_subset ?_ ?_
            · intro L' hL'
              rcases Finset.mem_image.mp hL' with ⟨L, hL, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [Finset.card_image_of_injective _ e.injective]; exact (Finset.mem_filter.mp hL).2⟩
            · intro L' hL' hnot
              have hdeg0 : degNu (ℋ.image (Finset.image e)) ν' L' = 0 := by
                unfold degNu
                refine Finset.sum_eq_zero fun F hF => ?_
                exfalso
                rcases Finset.mem_filter.mp hF with ⟨hFim, hL'F⟩
                rcases Finset.mem_image.mp hFim with ⟨E, _, rfl⟩
                let L : Finset A := E.filter fun a => e a ∈ L'
                have hLeq : L.image e = L' := by
                  ext b
                  simp only [Finset.mem_image, L, Finset.mem_filter]
                  constructor
                  · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
                  · intro hb
                    rcases Finset.mem_image.mp (hL'F hb) with ⟨a, haE, rfl⟩
                    exact ⟨a, ⟨haE, hb⟩, rfl⟩
                have hLcard : L.card = L'.card := by
                  rw [← hLeq, Finset.card_image_of_injective _ e.injective]
                apply hnot
                exact Finset.mem_image.mpr ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by rw [hLcard]; exact (Finset.mem_filter.mp hL').2⟩, hLeq⟩
              simp [hdeg0]
          rw [hsub]
          dsimp [S_im]
          rw [Finset.sum_image (fun _ _ _ _ h => hinj_set h)]
          refine Finset.sum_congr rfl fun L _ => by
            rw [hdeg_in L, Finset.card_image_of_injective _ e.injective]
        rw [hmass, hlam_eq]
        exact hlam

/-- Transport of `inducedCopies` from `U` to `V` via `Subtype.val`. -/
lemma inducedCopies_induceFinset [Fintype V] [DecidableEq V]
    {m : ℕ} (F : SimpleGraph (Fin m)) (G' G : SimpleGraph V) (U : Finset V) :
    (inducedCopies F (induceFinset G' U) (induceFinset G U)).image
      (Finset.image (Subtype.val : U → V)) =
    inducedHypergraph (inducedCopies F G' G) U := by
  classical
  ext L
  simp only [inducedHypergraph, inducedCopies, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨L₀, ⟨hcard, φ, hφimg, hφG', hφG⟩, rfl⟩
    refine ⟨⟨?_, φ.trans ⟨Subtype.val, Subtype.val_injective⟩, ?_, hφG', hφG⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective, hcard]
    · ext x; simp [← hφimg]
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      exact u.2
  · rintro ⟨⟨hcard, φ, hφimg, hφG', hφG⟩, hLU⟩
    have hφU : ∀ j : Fin m, φ j ∈ U := fun j =>
      hLU (hφimg ▸ Finset.mem_image_of_mem φ (Finset.mem_univ j))
    let φ₀ : Fin m ↪ U :=
      ⟨fun j => ⟨φ j, hφU j⟩, fun a b h => φ.injective (congrArg Subtype.val h)⟩
    let L₀ : Finset U := Finset.univ.image φ₀
    refine ⟨L₀, ⟨?_, φ₀, rfl, hφG', hφG⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ φ₀.injective, Finset.card_fin]
    · dsimp [L₀]
      rw [Finset.image_image]
      exact hφimg

/-- Transport of `inducedCopies` on `Option U` (`extendGraph`) to `insert v U ⊆ V` (when `v ∉ U`). -/
lemma inducedCopies_extendGraph_iff [Fintype V] [DecidableEq V]
    {m : ℕ} (F : SimpleGraph (Fin m)) (G' G : SimpleGraph V) (U : Finset V)
    {v : V} (hv : v ∉ U) {p R : ℝ} (hp : 0 < p) :
    IsJanson (inducedHypergraph (inducedCopies F G' G) (insert v U)) p R ↔
    IsJanson (inducedCopies F (extendGraph (induceFinset G' U) (nbhdIn G' U v))
      (extendGraph (induceFinset G U) (nbhdIn G U v))) p R := by
  classical
  let e : Option U ↪ V :=
    ⟨fun x => match x with | none => v | some u => u.1,
     fun a b h => by
       cases a with
       | none => cases b with
         | none => rfl
         | some u => dsimp only at h; exact absurd (h ▸ u.2) hv
       | some u₁ => cases b with
         | none => dsimp only at h; exact absurd (h.symm ▸ u₁.2) hv
         | some u₂ => exact congrArg some (Subtype.ext h)⟩
  have hAdj_G : ∀ x y : Option U,
      (extendGraph (induceFinset G U) (nbhdIn G U v)).Adj x y ↔ G.Adj (e x) (e y) := by
    intro x y
    cases x <;> cases y <;> simp [extendGraph, induceFinset, nbhdIn, e, G.adj_comm]
  have hAdj_G' : ∀ x y : Option U,
      (extendGraph (induceFinset G' U) (nbhdIn G' U v)).Adj x y ↔ G'.Adj (e x) (e y) := by
    intro x y
    cases x <;> cases y <;> simp [extendGraph, induceFinset, nbhdIn, e, G'.adj_comm]
  have hEq : (inducedCopies F (extendGraph (induceFinset G' U) (nbhdIn G' U v))
      (extendGraph (induceFinset G U) (nbhdIn G U v))).image (Finset.image e) =
      inducedHypergraph (inducedCopies F G' G) (insert v U) := by
    ext L
    simp only [inducedHypergraph, inducedCopies, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨L₀, ⟨hcard, φ, hφimg, hφG', hφG⟩, rfl⟩
      refine ⟨⟨?_, φ.trans e, ?_, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ e.injective, hcard]
      · ext x; simp [← hφimg]
      · intro a b; rw [hφG' a b, hAdj_G']; rfl
      · intro a b; rw [hφG a b, hAdj_G]; rfl
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        cases y with
        | none => exact Finset.mem_insert_self v U
        | some u => exact Finset.mem_insert_of_mem u.2
    · rintro ⟨⟨hcard, φ, hφimg, hφG', hφG⟩, hLvU⟩
      have hφ_in : ∀ j : Fin m, φ j ∈ insert v U := fun j =>
        hLvU (hφimg ▸ Finset.mem_image_of_mem φ (Finset.mem_univ j))
      let toOpt : Fin m → Option U := fun j =>
        if h : φ j = v then none
        else some ⟨φ j, by
          rcases Finset.mem_insert.mp (hφ_in j) with h1 | h2
          · exact absurd h1 h
          · exact h2⟩
      have he_toOpt : ∀ j : Fin m, e (toOpt j) = φ j := fun j => by
        dsimp [toOpt]; split_ifs with h
        · simp [e, h]
        · simp [e]
      let φ₀ : Fin m ↪ Option U :=
        ⟨toOpt, fun a b h => φ.injective (by rw [← he_toOpt a, ← he_toOpt b, h])⟩
      refine ⟨Finset.univ.image φ₀, ⟨?_, φ₀, rfl, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ φ₀.injective, Finset.card_fin]
      · intro a b; rw [hAdj_G']; simp only [φ₀, Function.Embedding.coeFn_mk, he_toOpt]; exact hφG' a b
      · intro a b; rw [hAdj_G]; simp only [φ₀, Function.Embedding.coeFn_mk, he_toOpt]; exact hφG a b
      · rw [Finset.image_image]
        simpa [Function.comp_def, φ₀, he_toOpt] using hφimg
  rw [← hEq]
  exact isJanson_map_embedding e _ p R hp

/-! ### 3. Lemma 6.1: `ℬ(H) ⊆ ℬ'(H)` (`inBadEvent_imp_inBadEventPrime`) -/

/-- Lemma 6.1 (`stmt:badEventContainedInBadEventPrime`):
If `N ≥ r^{300 k}` (`r ≥ 2`, `k ≥ 1`), then `InBadEvent k r H G → InBadEventPrime k r H G`. -/
lemma inBadEvent_imp_inBadEventPrime [Fintype V] [DecidableEq V]
    {k r : ℕ} {H : Fin r → FinGraph} {G : SimpleGraph V}
    (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hN : (r : ℝ) ^ (Cparam * k) ≤ (Fintype.card V : ℝ))
    (hB : InBadEvent k r H G) :
    InBadEventPrime k r H G := by
  classical
  let N := Fintype.card V
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < pVal k r := by unfold pVal; positivity
  have hδ_pos : 0 < deltaVal r := by unfold deltaVal; positivity
  have hδ23_pos : 0 < deltaTwoThirds r := by unfold deltaTwoThirds; positivity
  have hN_ge_r300 : (r : ℝ) ^ 300 ≤ (N : ℝ) :=
    le_trans (pow_le_pow_right₀ (by linarith) (by unfold Cparam; omega)) hN
  have hδ23N_ge : (2 : ℝ) ≤ deltaTwoThirds r * (N : ℝ) := by
    unfold deltaTwoThirds
    rw [one_div_mul_eq_div, le_div_iff₀ (pow_pos hr_pos 34)]
    have h1 : (2 : ℝ) * (r : ℝ) ^ 34 ≤ (r : ℝ) ^ 35 := by
      rw [show (r : ℝ) ^ 35 = (r : ℝ) * (r : ℝ) ^ 34 by rw [pow_succ']]
      exact mul_le_mul_of_nonneg_right hr2 (pow_nonneg hr_pos.le 34)
    have h2 : (r : ℝ) ^ 35 ≤ (r : ℝ) ^ 300 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  -- Contrapositive: assume ¬ InBadEventPrime, show ¬ InBadEvent
  by_contra hnotB'
  rcases hB with ⟨c, hc⟩
  let mS : ℕ := Nat.ceil (deltaTwoThirds r * (N : ℝ))
  have hmS_ge : deltaTwoThirds r * (N : ℝ) ≤ (mS : ℝ) := Nat.le_ceil _
  have hmS_ge2 : 2 ≤ mS := by
    have : (2 : ℝ) ≤ (mS : ℝ) := le_trans hδ23N_ge hmS_ge
    exact_mod_cast this
  have hmS_le_2 : (mS : ℝ) ≤ 2 * deltaTwoThirds r * (N : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ deltaTwoThirds r * (N : ℝ))
    linarith
  have hmS_le_N : mS ≤ N := by
    have h1 : 2 * deltaTwoThirds r ≤ 1 := by
      unfold deltaTwoThirds
      rw [show 2 * (1 / (r : ℝ) ^ 34) = 2 / (r : ℝ) ^ 34 by ring, div_le_one (pow_pos hr_pos 34)]
      have : (2 : ℝ) ≤ (r : ℝ) ^ 1 := by rw [pow_one]; exact hr2
      exact le_trans this (pow_le_pow_right₀ (by linarith) (by norm_num))
    have : (mS : ℝ) ≤ (N : ℝ) := by nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
    exact_mod_cast this
  have hN_pos : 0 < N := by omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  -- For every S of card mS, ¬ InBadEventPrime gives some j : Fin r with ℐ_j[S] Janson
  let R_sub : ℝ := deltaVal r * pVal k r * (N : ℝ) / (512 * (r : ℝ))
  have hRsub_pos : 0 < R_sub := by dsimp [R_sub]; positivity
  let allS : Finset (Finset V) := (Finset.univ : Finset V).powersetCard mS
  let Vj : Fin r → Finset (Finset V) := fun j =>
    allS.filter fun S =>
      IsJanson (inducedHypergraph (inducedCopies (H j).2 (colorSubgraph G c j) G) S)
        (pVal k r) R_sub
  have hcover : allS ⊆ Finset.univ.biUnion Vj := by
    intro S hS
    have hScard : S.card = mS := (Finset.mem_powersetCard.mp hS).2
    have hSge : deltaTwoThirds r * (N : ℝ) ≤ (S.card : ℝ) := by rw [hScard]; exact hmS_ge
    have hex : ∃ j : Fin r,
        IsJanson (inducedHypergraph (inducedCopies (H j).2 (colorSubgraph G c j) G) S)
          (pVal k r) R_sub := by
      by_contra hall
      push Not at hall
      exact hnotB' ⟨S, hSge, c, hall⟩
    rcases hex with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hS, hj⟩⟩
  -- Pigeonhole over j : Fin r
  have hex_i : ∃ i : Fin r, ((N.choose mS : ℕ) : ℝ) ≤ (r : ℝ) * ((Vj i).card : ℝ) := by
    by_contra hnone
    push Not at hnone
    have h1 : (allS.card : ℝ) ≤ ∑ j : Fin r, ((Vj j).card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    have h2 : ∑ j : Fin r, (r : ℝ) * ((Vj j).card : ℝ) < ∑ _j : Fin r, ((N.choose mS : ℕ) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun j _ => hnone j
    rw [← Finset.mul_sum] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hall_card : (allS.card : ℝ) = ((N.choose mS : ℕ) : ℝ) := by
      dsimp [allS]; rw [Finset.card_powersetCard, Finset.card_univ]
    rw [hall_card] at h1
    nlinarith
  rcases hex_i with ⟨i, hi_card⟩
  -- Pick normalised witness ν_S on ℐ_i[S] with e(ν_S) = 1 for each S ∈ Vj i
  let ℐi := inducedCopies (H i).2 (colorSubgraph G c i) G
  have hex_ν : ∀ S ∈ Vj i, ∃ νS : Finset V → ℝ,
      (∀ E ∈ inducedHypergraph ℐi S, 0 ≤ νS E) ∧
      edgeMass (inducedHypergraph ℐi S) νS = 1 ∧
      lambdaP (inducedHypergraph ℐi S) νS (pVal k r) < 1 / R_sub := by
    intro S hS
    have hJ := (Finset.mem_filter.mp hS).2
    obtain ⟨νS, hnn, hmass, hlam⟩ := isJanson_normalised hp_pos hRsub_pos one_pos hJ
    rw [one_pow] at hlam
    exact ⟨νS, hnn, hmass, hlam⟩
  -- Extend each νS by 0 outside ℐi[S] and sum over S ∈ Vj i
  let νExt (S : Finset V) (E : Finset V) : ℝ :=
    if h : S ∈ Vj i then
      if E ∈ inducedHypergraph ℐi S then (Classical.choose (hex_ν S h)) E else 0
    else 0
  let ν : Finset V → ℝ := fun E => ∑ S ∈ Vj i, νExt S E
  have hνExt_nn : ∀ S ∈ Vj i, ∀ E, 0 ≤ νExt S E := by
    intro S hS E; dsimp [νExt]; rw [dif_pos hS]
    split_ifs with hE
    · exact (Classical.choose_spec (hex_ν S hS)).1 E hE
    · exact le_rfl
  have hν_nn : ∀ E ∈ ℐi, 0 ≤ ν E := fun E _ =>
    Finset.sum_nonneg fun S hS => hνExt_nn S hS E
  have hνExt_mass : ∀ S ∈ Vj i, edgeMass ℐi (νExt S) = 1 := by
    intro S hS
    have h1 : edgeMass ℐi (νExt S) =
        edgeMass (inducedHypergraph ℐi S) (Classical.choose (hex_ν S hS)) := by
      unfold edgeMass
      trans ∑ E ∈ ℐi, if E ∈ inducedHypergraph ℐi S then Classical.choose (hex_ν S hS) E else 0
      · refine Finset.sum_congr rfl fun E _ => by dsimp [νExt]; rw [dif_pos hS]
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext E; simp [inducedHypergraph]
    rw [h1, (Classical.choose_spec (hex_ν S hS)).2.1]
  have hν_mass : edgeMass ℐi ν = ((Vj i).card : ℝ) := by
    unfold edgeMass
    trans ∑ S ∈ Vj i, edgeMass ℐi (νExt S)
    · rw [Finset.sum_comm]; rfl
    · trans ∑ _S ∈ Vj i, (1 : ℝ)
      · exact Finset.sum_congr rfl fun S hS => hνExt_mass S hS
      · simp
  have hνExt_deg_eq : ∀ (S : Finset V) (hS : S ∈ Vj i) (L : Finset V),
      degNu ℐi (νExt S) L = degNu (inducedHypergraph ℐi S) (Classical.choose (hex_ν S hS)) L := by
    intro S hS L
    unfold degNu
    trans ∑ E ∈ ℐi.filter (L ⊆ ·),
        if E ∈ inducedHypergraph ℐi S then Classical.choose (hex_ν S hS) E else 0
    · refine Finset.sum_congr rfl fun E _ => by dsimp [νExt]; rw [dif_pos hS]
    · rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext E; simp only [Finset.mem_filter, inducedHypergraph]; tauto
  have hνExt_deg_zero : ∀ S ∈ Vj i, ∀ L : Finset V, ¬ L ⊆ S → degNu ℐi (νExt S) L = 0 := by
    intro S hS L hnot
    rw [hνExt_deg_eq S hS L]
    unfold degNu
    refine Finset.sum_eq_zero fun E hE => ?_
    exfalso
    rcases Finset.mem_filter.mp hE with ⟨hES, hLE⟩
    exact hnot (hLE.trans (Finset.mem_filter.mp hES).2)
  have hν_deg : ∀ L : Finset V,
      degNu ℐi ν L = ∑ S ∈ (Vj i).filter (L ⊆ ·), degNu ℐi (νExt S) L := by
    intro L
    have h1 : degNu ℐi ν L = ∑ S ∈ Vj i, degNu ℐi (νExt S) L := by
      unfold degNu; rw [Finset.sum_comm]
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun S hS hnot => ?_
    exact hνExt_deg_zero S hS L (fun hLS => hnot (Finset.mem_filter.mpr ⟨hS, hLS⟩))
  -- Count |{S ∈ Vj i : L ⊆ S}| ≤ (N - 2).choose (mS - 2) for every L with 2 ≤ |L|
  have hTL_bound : ∀ L : Finset V, 2 ≤ L.card →
      (((Vj i).filter (L ⊆ ·)).card : ℝ) ≤ 4 * (r : ℝ) * (deltaTwoThirds r) ^ 2 * ((Vj i).card : ℝ) := by
    intro L h2L
    -- Pick a 2-element subset {a, b} ⊆ L
    obtain ⟨a, haL⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
    obtain ⟨b, hbL'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haL]; omega : 0 < (L.erase a).card)
    have hba : b ≠ a := Finset.ne_of_mem_erase hbL'
    have hbL : b ∈ L := Finset.mem_of_mem_erase hbL'
    let P2 : Finset V := {a, b}
    have hP2_sub : P2 ⊆ L := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact haL
      · rw [Finset.mem_singleton.mp hx']; exact hbL
    have hP2_card : P2.card = 2 := Finset.card_pair hba.symm
    have hsub_TL : (Vj i).filter (L ⊆ ·) ⊆ (allS.filter (P2 ⊆ ·)) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSV, hLS⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hSV).1, hP2_sub.trans hLS⟩
    have hbij_P2 : allS.filter (P2 ⊆ ·) =
        ((Finset.univ \ P2).powersetCard (mS - 2)).image (· ∪ P2) := by
      ext S
      simp only [allS, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hScard, hP2S⟩
        refine ⟨S \ P2, ⟨?_, ?_⟩, Finset.sdiff_union_of_subset hP2S⟩
        · intro x hx; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
        · rw [Finset.card_sdiff_of_subset hP2S, hScard, hP2_card]
      · rintro ⟨T, ⟨hTsub, hTcard⟩, rfl⟩
        have hdisj : Disjoint T P2 := Finset.disjoint_of_subset_left hTsub Finset.sdiff_disjoint
        refine ⟨?_, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hTcard, hP2_card]; omega
    have hcard_P2 : (allS.filter (P2 ⊆ ·)).card = (N - 2).choose (mS - 2) := by
      rw [hbij_P2, Finset.card_image_of_injOn, Finset.card_powersetCard]
      · have hcs : (Finset.univ \ P2).card = N - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ P2), Finset.card_univ, hP2_card]
        rw [hcs]
      · intro T₁ hT₁ T₂ hT₂ hEq
        have hd1 : Disjoint T₁ P2 :=
          Finset.disjoint_of_subset_left (Finset.mem_powersetCard.mp hT₁).1 Finset.sdiff_disjoint
        have hd2 : Disjoint T₂ P2 :=
          Finset.disjoint_of_subset_left (Finset.mem_powersetCard.mp hT₂).1 Finset.sdiff_disjoint
        have := congrArg (· \ P2) hEq
        simpa [Finset.union_sdiff_cancel_right hd1, Finset.union_sdiff_cancel_right hd2] using this
    -- Exact identity: (N - 2).choose (mS - 2) * (N * (N - 1)) = N.choose mS * (mS * (mS - 1))
    have hbinom_id : (N - 2).choose (mS - 2) * (N * (N - 1)) = N.choose mS * (mS * (mS - 1)) := by
      have h1 : N.choose mS * mS = N * (N - 1).choose (mS - 1) := by
        cases hN' : N with
        | zero => omega
        | succ n =>
          cases hm' : mS with
          | zero => omega
          | succ m =>
            simp only [Nat.succ_sub_one]
            linarith [Nat.add_one_mul_choose_eq n m]
      have h2 : (N - 1).choose (mS - 1) * (mS - 1) = (N - 1) * (N - 2).choose (mS - 2) := by
        have hN1 : 1 ≤ N - 1 := by omega
        have hm1 : 1 ≤ mS - 1 := by omega
        cases hN' : N - 1 with
        | zero => omega
        | succ n =>
          cases hm' : mS - 1 with
          | zero => omega
          | succ m =>
            have hsubN : N - 2 = n := by omega
            have hsubm : mS - 2 = m := by omega
            rw [hsubN, hsubm]
            linarith [Nat.add_one_mul_choose_eq n m]
      calc
        (N - 2).choose (mS - 2) * (N * (N - 1))
            = N * ((N - 1) * (N - 2).choose (mS - 2)) := by ring
        _ = N * ((N - 1).choose (mS - 1) * (mS - 1)) := by rw [← h2]
        _ = (N * (N - 1).choose (mS - 1)) * (mS - 1) := by ring
        _ = (N.choose mS * mS) * (mS - 1) := by rw [← h1]
        _ = N.choose mS * (mS * (mS - 1)) := by ring
    have hratio : (((N - 2).choose (mS - 2) : ℕ) : ℝ) ≤
        4 * (deltaTwoThirds r) ^ 2 * ((N.choose mS : ℕ) : ℝ) := by
      have hN1_pos : (0 : ℝ) < (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
        have : 1 ≤ N - 1 := by omega
        have : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have hbidR : (((N - 2).choose (mS - 2) : ℕ) : ℝ) * ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) =
          ((N.choose mS : ℕ) : ℝ) * ((mS : ℝ) * ((mS - 1 : ℕ) : ℝ)) := by
        exact_mod_cast hbinom_id
      have hmS_sub : ((mS - 1 : ℕ) : ℝ) = (mS : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hN_sub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      -- Show mS * (mS - 1) ≤ (2 * δ^{2/3})^2 * N * (N - 1)
      -- Since mS ≤ N, (mS - 1)/(N - 1) ≤ mS / N, so mS(mS - 1)/(N(N - 1)) ≤ (mS/N)^2 ≤ 4 δ^{4/3}!
      have hfrac : (mS : ℝ) * ((mS - 1 : ℕ) : ℝ) ≤
          4 * (deltaTwoThirds r) ^ 2 * ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
        rw [hmS_sub, hN_sub]
        have hmS_le_NR : (mS : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmS_le_N
        have hstep1 : (mS : ℝ) * ((mS : ℝ) - 1) * (N : ℝ) ≤ (mS : ℝ) ^ 2 * ((N : ℝ) - 1) := by
          nlinarith
        have hstep2 : (mS : ℝ) ^ 2 ≤ 4 * (deltaTwoThirds r) ^ 2 * (N : ℝ) ^ 2 := by
          have : (mS : ℝ) ^ 2 ≤ (2 * deltaTwoThirds r * (N : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hmS_le_2 2
          linarith [show (2 * deltaTwoThirds r * (N : ℝ)) ^ 2 =
            4 * (deltaTwoThirds r) ^ 2 * (N : ℝ) ^ 2 by ring]
        have hstep3 : (mS : ℝ) ^ 2 * ((N : ℝ) - 1) ≤
            4 * (deltaTwoThirds r) ^ 2 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hstep2 (by
            have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
            linarith)
        have hcomb : (mS : ℝ) * ((mS : ℝ) - 1) * (N : ℝ) ≤
            (4 * (deltaTwoThirds r) ^ 2 * ((N : ℝ) * ((N : ℝ) - 1))) * (N : ℝ) := by
          linarith [show 4 * (deltaTwoThirds r) ^ 2 * (N : ℝ) ^ 2 * ((N : ℝ) - 1) =
            (4 * (deltaTwoThirds r) ^ 2 * ((N : ℝ) * ((N : ℝ) - 1))) * (N : ℝ) by ring]
        exact le_of_mul_le_mul_right hcomb hNR_pos
      have hmul : (((N - 2).choose (mS - 2) : ℕ) : ℝ) * ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) ≤
          (4 * (deltaTwoThirds r) ^ 2 * ((N.choose mS : ℕ) : ℝ)) * ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
        rw [hbidR]
        have := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg (α := ℝ) (N.choose mS))
        linarith
      exact le_of_mul_le_mul_right hmul hN1_pos
    have hc1 : (((Vj i).filter (L ⊆ ·)).card : ℝ) ≤ (((N - 2).choose (mS - 2) : ℕ) : ℝ) := by
      rw [← hcard_P2]; exact_mod_cast Finset.card_le_card hsub_TL
    have h2 : 4 * (deltaTwoThirds r) ^ 2 * ((N.choose mS : ℕ) : ℝ) ≤
        4 * (deltaTwoThirds r) ^ 2 * ((r : ℝ) * ((Vj i).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hi_card (by positivity)
    linarith
  -- Bound Λ_p(ν) < |Vj i|^2 / (p N)
  have hVi_ne : (Vj i).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hi_card
    have hch_pos : (0 : ℝ) < ((N.choose mS : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hmS_le_N)
    linarith
  have hlam_bound : lambdaP ℐi ν (pVal k r) < ((Vj i).card : ℝ) ^ 2 / (pVal k r * (N : ℝ)) := by
    let M : ℝ := 4 * (r : ℝ) * (deltaTwoThirds r) ^ 2 * ((Vj i).card : ℝ)
    have hcs_sum : lambdaP ℐi ν (pVal k r) ≤ M * ∑ S ∈ Vj i, lambdaP ℐi (νExt S) (pVal k r) := by
      unfold lambdaP
      rw [Finset.mul_sum]
      trans ∑ L ∈ Finset.univ.filter (fun L : Finset V => 2 ≤ L.card),
          M * ∑ S ∈ Vj i, (degNu ℐi (νExt S) L) ^ 2 * (pVal k r ^ L.card)⁻¹
      · refine Finset.sum_le_sum fun L hL => ?_
        rw [hν_deg L]
        have h2L : 2 ≤ L.card := (Finset.mem_filter.mp hL).2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((Vj i).filter (L ⊆ ·))
          (fun _ => (1 : ℝ)) (fun S => degNu ℐi (νExt S) L)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        have h1 : (∑ S ∈ (Vj i).filter (L ⊆ ·), degNu ℐi (νExt S) L) ^ 2 ≤
            M * ∑ S ∈ Vj i, (degNu ℐi (νExt S) L) ^ 2 := by
          have hsub_sq : ∑ S ∈ (Vj i).filter (L ⊆ ·), (degNu ℐi (νExt S) L) ^ 2 ≤
              ∑ S ∈ Vj i, (degNu ℐi (νExt S) L) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
          have hM_ge := hTL_bound L h2L
          have hsum_nn : 0 ≤ ∑ S ∈ (Vj i).filter (L ⊆ ·), (degNu ℐi (νExt S) L) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hM_nn : 0 ≤ M := by dsimp [M]; positivity
          calc
            (∑ S ∈ (Vj i).filter (L ⊆ ·), degNu ℐi (νExt S) L) ^ 2
                ≤ (((Vj i).filter (L ⊆ ·)).card : ℝ) *
                    ∑ S ∈ (Vj i).filter (L ⊆ ·), (degNu ℐi (νExt S) L) ^ 2 := hcs
            _ ≤ M * ∑ S ∈ (Vj i).filter (L ⊆ ·), (degNu ℐi (νExt S) L) ^ 2 :=
                  mul_le_mul_of_nonneg_right hM_ge hsum_nn
            _ ≤ M * ∑ S ∈ Vj i, (degNu ℐi (νExt S) L) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsub_sq hM_nn
        have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (pow_nonneg hp_pos.le L.card))
        rw [mul_assoc, Finset.sum_mul] at h2
        exact h2
      · rw [← Finset.mul_sum, Finset.sum_comm]
        exact le_of_eq (Finset.mul_sum _ _ _)
    have hsum_lam_lt : ∑ S ∈ Vj i, lambdaP ℐi (νExt S) (pVal k r) < ((Vj i).card : ℝ) * (1 / R_sub) := by
      have hterm : ∀ S ∈ Vj i, lambdaP ℐi (νExt S) (pVal k r) < 1 / R_sub := by
        intro S hS
        have heq : lambdaP ℐi (νExt S) (pVal k r) =
            lambdaP (inducedHypergraph ℐi S) (Classical.choose (hex_ν S hS)) (pVal k r) := by
          unfold lambdaP
          exact Finset.sum_congr rfl fun L _ =>
            congrArg (fun x => x ^ 2 * (pVal k r ^ L.card)⁻¹) (hνExt_deg_eq S hS L)
        rw [heq]
        exact (Classical.choose_spec (hex_ν S hS)).2.2
      calc
        ∑ S ∈ Vj i, lambdaP ℐi (νExt S) (pVal k r) < ∑ _S ∈ Vj i, (1 / R_sub) :=
          Finset.sum_lt_sum_of_nonempty hVi_ne hterm
        _ = ((Vj i).card : ℝ) * (1 / R_sub) := by simp [nsmul_eq_mul]
    have hM_pos : 0 < M := by
      dsimp [M]; have : (0 : ℝ) < ((Vj i).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hVi_ne)
      positivity
    have hstep : lambdaP ℐi ν (pVal k r) < M * (((Vj i).card : ℝ) * (1 / R_sub)) :=
      lt_of_le_of_lt hcs_sum (mul_lt_mul_of_pos_left hsum_lam_lt hM_pos)
    have hcoeff : M * (((Vj i).card : ℝ) * (1 / R_sub)) =
        (2048 * (r : ℝ) ^ 2 / (r : ℝ) ^ 17) * (((Vj i).card : ℝ) ^ 2 / (pVal k r * (N : ℝ))) := by
      dsimp [M, R_sub, deltaTwoThirds, deltaVal]
      field_simp
      ring
    have hcoef_le1 : 2048 * (r : ℝ) ^ 2 / (r : ℝ) ^ 17 ≤ 1 := by
      rw [div_le_one (pow_pos hr_pos 17)]
      have h1 : (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
      rw [h1]
      calc
        (2 : ℝ) ^ 11 * (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 11 * (r : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hr2 11) (by positivity)
        _ = (r : ℝ) ^ 13 := by rw [← pow_add]
        _ ≤ (r : ℝ) ^ 17 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hbase_nn : 0 ≤ ((Vj i).card : ℝ) ^ 2 / (pVal k r * (N : ℝ)) := by positivity
    rw [hcoeff] at hstep
    nlinarith
  -- Contradict hc i
  rw [← hν_mass] at hlam_bound
  exact hc i (Or.inr ⟨ν, hν_nn, hlam_bound⟩)

/-! ### 4. Lemmas 6.2 & 6.3 (`exists_janson_minus_on_sub`, `exists_maximal_tuple`) -/

/-- Cast a graph on `Fin m` (`2 ≤ m`) to `Fin ((m - 1) + 1)` and delete its last vertex. -/
def deleteLastFinGraph (F : FinGraph) (hF : 2 ≤ F.1) : FinGraph :=
  let e : Fin ((F.1 - 1) + 1) ≃ Fin F.1 := finCongr (by omega)
  ⟨F.1 - 1, deleteLast (F.2.comap e)⟩

/-- Helper: `inducedCopies` is invariant under graph isomorphism `Fin n ≃ Fin m`. -/
lemma inducedCopies_comap_equiv [Fintype V] [DecidableEq V]
    {n m : ℕ} (e : Fin n ≃ Fin m) (F : SimpleGraph (Fin m)) (G' G : SimpleGraph V) :
    inducedCopies (F.comap e) G' G = inducedCopies F G' G := by
  classical
  have hnm : n = m := Fintype.card_fin n ▸ Fintype.card_fin m ▸ Fintype.card_congr e
  ext L
  simp only [inducedCopies, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hcard, φ, hφimg, hφG', hφG⟩
    refine ⟨hnm ▸ hcard, e.symm.toEmbedding.trans φ, ?_, ?_, ?_⟩
    · rw [← hφimg]; ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply]
      exact ⟨fun ⟨a, ha⟩ => ⟨e.symm a, ha⟩, fun ⟨b, hb⟩ => ⟨e b, by simpa using hb⟩⟩
    · intro u v; have := hφG' (e.symm u) (e.symm v); simpa using this
    · intro u v; have := hφG (e.symm u) (e.symm v); simpa using this
  · rintro ⟨hcard, φ, hφimg, hφG', hφG⟩
    refine ⟨hnm.symm ▸ hcard, e.toEmbedding.trans φ, ?_, ?_, ?_⟩
    · rw [← hφimg]; ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply]
      exact ⟨fun ⟨a, ha⟩ => ⟨e a, ha⟩, fun ⟨b, hb⟩ => ⟨e.symm b, by simpa using hb⟩⟩
    · intro u v; exact hφG' (e u) (e v)
    · intro u v; exact hφG (e u) (e v)

/-- Lemma 6.2 (`stmt:existenceOfTupleForEachG`):
If `G ∈ InMainEvent k r (fun i => (H i).1)` and `(S, c)` witnesses `InBadEventPrime`, then for
every `i : Fin r` and every `W ⊆ S` with `|W| ≥ δ N / (8 r)`, `I_{H_i⁻, G_i, G}[W]` is
`(p, p |W|)`-Janson. -/
lemma exists_janson_minus_on_sub [Fintype V] [DecidableEq V]
    {k r : ℕ} {H : Fin r → FinGraph} {G : SimpleGraph V}
    {S : Finset V} {c : Sym2 V → Fin r}
    (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hH2 : ∀ i : Fin r, 2 ≤ (H i).1)
    (hE : InMainEvent k r (fun i => (H i).1) G)
    (hSc : ∀ i : Fin r,
      ¬ IsJanson (inducedHypergraph (inducedCopies (H i).2 (colorSubgraph G c i) G) S)
          (pVal k r) (deltaVal r * pVal k r * (Fintype.card V : ℝ) / (512 * (r : ℝ)))) :
    ∀ (i : Fin r) (W : Finset V), W ⊆ S →
      deltaVal r / (8 * (r : ℝ)) * (Fintype.card V : ℝ) ≤ (W.card : ℝ) →
      IsJanson (inducedHypergraph (inducedCopies (deleteLastFinGraph (H i) (hH2 i)).2
          (colorSubgraph G c i) G) W) (pVal k r) (pVal k r * (W.card : ℝ)) := by
  classical
  intro i W hWS hWcard
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < pVal k r := by unfold pVal; positivity
  let F : Fin r → FinGraph := Function.update H i (deleteLastFinGraph (H i) (hH2 i))
  have hFle : ∀ j : Fin r, (F j).1 ≤ (H j).1 := by
    intro j; dsimp [F]; by_cases hj : j = i
    · subst hj; rw [Function.update_self]; dsimp [deleteLastFinGraph]; omega
    · rw [Function.update_of_ne hj]
  have hFsum : (∑ j : Fin r, (F j).1) + 1 = ∑ j : Fin r, (H j).1 := by
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun j : Fin r => (F j).1) (Finset.mem_univ i)
    have hsplit2 := Finset.add_sum_erase Finset.univ (fun j : Fin r => (H j).1) (Finset.mem_univ i)
    have hrest : ∑ j ∈ Finset.univ.erase i, (F j).1 = ∑ j ∈ Finset.univ.erase i, (H j).1 :=
      Finset.sum_congr rfl fun j hj => by
        dsimp [F]; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hFi : (F i).1 = (H i).1 - 1 := by
      dsimp [F]; rw [Function.update_self]; rfl
    have h2i := hH2 i
    omega
  obtain ⟨ℓ, hℓJ⟩ := hE F hFle hFsum W hWcard c
  by_cases hℓi : ℓ = i
  · subst hℓi
    have hrew : ∀ (G₁ G₂ : FinGraph), G₁ = G₂ →
        IsJanson (inducedHypergraph (inducedCopies G₁.2 (colorSubgraph G c ℓ) G) W)
          (pVal k r) (pVal k r * (W.card : ℝ)) →
        IsJanson (inducedHypergraph (inducedCopies G₂.2 (colorSubgraph G c ℓ) G) W)
          (pVal k r) (pVal k r * (W.card : ℝ)) := by
      rintro _ _ rfl h; exact h
    exact hrew (F ℓ) (deleteLastFinGraph (H ℓ) (hH2 ℓ)) (Function.update_self ℓ _ H) hℓJ
  · exfalso
    have hFℓ : F ℓ = H ℓ := Function.update_of_ne hℓi _ _
    rw [hFℓ] at hℓJ
    have hmono : IsJanson (inducedHypergraph (inducedCopies (H ℓ).2 (colorSubgraph G c ℓ) G) W)
        (pVal k r) (deltaVal r * pVal k r * (Fintype.card V : ℝ) / (512 * (r : ℝ))) := by
      refine isJanson_mono hp_pos le_rfl ?_ hℓJ
      have h1 : deltaVal r * pVal k r * (Fintype.card V : ℝ) / (512 * (r : ℝ)) ≤
          pVal k r * (deltaVal r / (8 * (r : ℝ)) * (Fintype.card V : ℝ)) := by
        have : pVal k r * (deltaVal r / (8 * (r : ℝ)) * (Fintype.card V : ℝ)) =
            64 * (deltaVal r * pVal k r * (Fintype.card V : ℝ) / (512 * (r : ℝ))) := by ring
        rw [this]
        have hnn : 0 ≤ deltaVal r * pVal k r * (Fintype.card V : ℝ) / (512 * (r : ℝ)) := by
          unfold deltaVal; positivity
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left hWcard hp_pos.le)
    have hsub : inducedHypergraph (inducedCopies (H ℓ).2 (colorSubgraph G c ℓ) G) W ⊆
        inducedHypergraph (inducedCopies (H ℓ).2 (colorSubgraph G c ℓ) G) S := by
      intro E hE
      rcases Finset.mem_filter.mp hE with ⟨hE1, hEW⟩
      exact Finset.mem_filter.mpr ⟨hE1, hEW.trans hWS⟩
    exact hSc ℓ (isJanson_of_subset hsub hmono)

/-- Lemma 6.3 (`stmt:maximalTupleForG`):
Given `(S, c)` with `|S| ≥ δ^{2/3} N` and `I_{H_i, G_i, G}[S]` not `(p, δ p N / (512 r))`-Janson,
there exist `U ⊆ S` and `Rvec : Fin r → ℕ` such that:
- `|U| = ⌈δ N⌉ + ∑ i, Rvec i`,
- `Rvec i ≤ p |U| / (512 r)` for all `i`,
- `I_{H_i, G_i, G}[U]` is `(p, Rvec i)`-Janson for all `i`,
- `I_{H_i, G_i, G}[insert v U]` is NOT `(p, Rvec i + 1)`-Janson for all `i` and `v ∈ S \ U`. -/
lemma exists_maximal_tuple [Fintype V] [DecidableEq V]
    {k r : ℕ} {H : Fin r → FinGraph} {G : SimpleGraph V}
    {S : Finset V} {c : Sym2 V → Fin r}
    (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hN : (r : ℝ) ^ (Cparam * k) ≤ (Fintype.card V : ℝ))
    (hS_card : deltaTwoThirds r * (Fintype.card V : ℝ) ≤ (S.card : ℝ))
    (hSc : ∀ i : Fin r,
      ¬ IsJanson (inducedHypergraph (inducedCopies (H i).2 (colorSubgraph G c i) G) S)
          (pVal k r) (deltaVal r * pVal k r * (Fintype.card V : ℝ) / (512 * (r : ℝ)))) :
    let u0 := Nat.ceil (deltaVal r * (Fintype.card V : ℝ))
    ∃ (U : Finset V) (Rvec : Fin r → ℕ),
      U ⊆ S ∧
      U.card = u0 + ∑ i : Fin r, Rvec i ∧
      (∀ i : Fin r, (Rvec i : ℝ) ≤ pVal k r * (U.card : ℝ) / (512 * (r : ℝ))) ∧
      (∀ i : Fin r, IsJanson (inducedHypergraph (inducedCopies (H i).2 (colorSubgraph G c i) G) U)
        (pVal k r) (Rvec i : ℝ)) ∧
      (∀ i : Fin r, ∀ v ∈ S \ U,
        ¬ IsJanson (inducedHypergraph (inducedCopies (H i).2 (colorSubgraph G c i) G) (insert v U))
          (pVal k r) ((Rvec i : ℝ) + 1)) := by
  classical
  intro u0
  let N := Fintype.card V
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < pVal k r := by unfold pVal; positivity
  have hu0_le_S : u0 ≤ S.card := by
    have hN300 : (r : ℝ) ^ 300 ≤ (N : ℝ) :=
      le_trans (pow_le_pow_right₀ (by linarith) (by unfold Cparam; omega)) hN
    have h1 : deltaVal r * (N : ℝ) + 1 ≤ deltaTwoThirds r * (N : ℝ) := by
      unfold deltaVal deltaTwoThirds
      have h2 : (1 : ℝ) ≤ (1 / (r : ℝ) ^ 34 - 1 / (r : ℝ) ^ 51) * (N : ℝ) := by
        have hdiff : 1 / (r : ℝ) ^ 34 - 1 / (r : ℝ) ^ 51 ≥ 1 / (2 * (r : ℝ) ^ 34) := by
          have hr17 : (2 : ℝ) ≤ (r : ℝ) ^ 17 :=
            le_trans hr2 (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (r : ℝ)) (by norm_num : 1 ≤ 17))
          have h34 : (0 : ℝ) < (r : ℝ) ^ 34 := pow_pos hr_pos 34
          have h51 : (r : ℝ) ^ 51 = (r : ℝ) ^ 34 * (r : ℝ) ^ 17 := by rw [← pow_add]
          rw [h51]
          have hinv : 1 / ((r : ℝ) ^ 34 * (r : ℝ) ^ 17) ≤ 1 / (2 * (r : ℝ) ^ 34) := by
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            nlinarith
          have : 1 / (r : ℝ) ^ 34 - 1 / (2 * (r : ℝ) ^ 34) = 1 / (2 * (r : ℝ) ^ 34) := by ring
          linarith
        have hN_big : 2 * (r : ℝ) ^ 34 ≤ (N : ℝ) := by
          have : 2 * (r : ℝ) ^ 34 ≤ (r : ℝ) ^ 35 := by
            rw [show (r : ℝ) ^ 35 = (r : ℝ) * (r : ℝ) ^ 34 by rw [pow_succ']]
            exact mul_le_mul_of_nonneg_right hr2 (pow_nonneg hr_pos.le 34)
          have : (r : ℝ) ^ 35 ≤ (r : ℝ) ^ 300 := pow_le_pow_right₀ (by linarith) (by norm_num)
          linarith
        have hmul : (1 / (2 * (r : ℝ) ^ 34)) * (N : ℝ) ≥ 1 := by
          rw [ge_iff_le, one_div_mul_eq_div, one_le_div (by positivity)]; exact hN_big
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
      linarith
    have hlt := Nat.ceil_lt_add_one (by unfold deltaVal; positivity : 0 ≤ deltaVal r * (N : ℝ))
    have : (u0 : ℝ) ≤ (S.card : ℝ) := by linarith
    exact_mod_cast this
  -- Predicate on sum m = ∑ R_i
  let ValidSum (m : ℕ) : Prop :=
    ∃ (U : Finset V) (Rvec : Fin r → ℕ),
      U ⊆ S ∧ U.card = u0 + m ∧ (∑ i : Fin r, Rvec i) = m ∧
      ∀ i : Fin r, IsJanson (inducedHypergraph (inducedCopies (H i).2 (colorSubgraph G c i) G) U)
        (pVal k r) (Rvec i : ℝ)
  let validM : Finset ℕ := (Finset.range (S.card + 1)).filter ValidSum
  have h0_mem : 0 ∈ validM := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    obtain ⟨U₀, hU₀S, hU₀card⟩ := Finset.exists_subset_card_eq hu0_le_S
    refine ⟨U₀, fun _ => 0, hU₀S, by simp [hU₀card], by simp, fun i => ?_⟩
    exact Or.inl (by simp)
  have hne : validM.Nonempty := ⟨0, h0_mem⟩
  let mMax := validM.max' hne
  have hmMax_mem : mMax ∈ validM := Finset.max'_mem validM hne
  obtain ⟨U, Rvec, hUS, hUcard, hRsum, hUJ⟩ := (Finset.mem_filter.mp hmMax_mem).2
  refine ⟨U, Rvec, hUS, hRsum.symm ▸ hUcard, ?_, hUJ, ?_⟩
  · -- Rvec i ≤ p |U| / (512 r)
    intro i
    by_contra hgt
    push Not at hgt
    have hu0_ge : deltaVal r * (N : ℝ) ≤ (u0 : ℝ) := Nat.le_ceil _
    have hU_ge : deltaVal r * (N : ℝ) ≤ (U.card : ℝ) := by
      have : (u0 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast (by omega : u0 ≤ U.card)
      linarith
    have hRi_ge : deltaVal r * pVal k r * (N : ℝ) / (512 * (r : ℝ)) ≤ (Rvec i : ℝ) := by
      have h1 : deltaVal r * pVal k r * (N : ℝ) / (512 * (r : ℝ)) =
          pVal k r * (deltaVal r * (N : ℝ)) / (512 * (r : ℝ)) := by ring
      rw [h1]
      have h2 : pVal k r * (deltaVal r * (N : ℝ)) / (512 * (r : ℝ)) ≤
          pVal k r * (U.card : ℝ) / (512 * (r : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU_ge hp_pos.le) (by positivity)
      linarith
    have hJ_U := isJanson_mono hp_pos le_rfl hRi_ge (hUJ i)
    have hsub : inducedHypergraph (inducedCopies (H i).2 (colorSubgraph G c i) G) U ⊆
        inducedHypergraph (inducedCopies (H i).2 (colorSubgraph G c i) G) S := by
      intro E hE
      rcases Finset.mem_filter.mp hE with ⟨hE1, hEU⟩
      exact Finset.mem_filter.mpr ⟨hE1, hEU.trans hUS⟩
    exact hSc i (isJanson_of_subset hsub hJ_U)
  · -- Maximality: for v ∈ S \ U, I_i[insert v U] is NOT (p, Rvec i + 1)-Janson
    intro i v hv hJv
    rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvnotU⟩
    let U' := insert v U
    let Rvec' := Function.update Rvec i (Rvec i + 1)
    have hU'S : U' ⊆ S := Finset.insert_subset hvS hUS
    have hU'card : U'.card = u0 + (mMax + 1) := by
      rw [Finset.card_insert_of_notMem hvnotU, hUcard]; omega
    have hR'sum : ∑ j : Fin r, Rvec' j = mMax + 1 := by
      have hsplit1 := Finset.add_sum_erase Finset.univ Rvec' (Finset.mem_univ i)
      have hsplit2 := Finset.add_sum_erase Finset.univ Rvec (Finset.mem_univ i)
      have hrest : ∑ j ∈ Finset.univ.erase i, Rvec' j = ∑ j ∈ Finset.univ.erase i, Rvec j :=
        Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      have hR'i : Rvec' i = Rvec i + 1 := Function.update_self i _ Rvec
      omega
    have hm1_le : mMax + 1 ≤ S.card := by
      have := Finset.card_le_card hU'S; omega
    have hm1_mem : mMax + 1 ∈ validM := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), U', Rvec', hU'S, hU'card, hR'sum, ?_⟩
      intro j
      dsimp [Rvec']
      by_cases hji : j = i
      · subst hji; rw [Function.update_self]; push_cast; exact hJv
      · rw [Function.update_of_ne hji]
        refine isJanson_of_subset ?_ (hUJ j)
        intro E hE
        rcases Finset.mem_filter.mp hE with ⟨hE1, hEU⟩
        exact Finset.mem_filter.mpr ⟨hE1, hEU.trans (Finset.subset_insert v U)⟩
    have hle := Finset.le_max' validM (mMax + 1) hm1_mem
    omega

/-! ### 5. Main Key Lemma (`stmt:key`) -/

/-- Case `v(H_i) = 1`: a 1-uniform hypergraph on a nonempty vertex set is ALWAYS `(p, R)`-Janson
(since `Λ_p = 0 < e(ν)^2 / R`), so `InBadEvent` is empty! -/
lemma not_inBadEvent_of_exists_card_one [Fintype V] [DecidableEq V]
    {k r : ℕ} {H : Fin r → FinGraph} {G : SimpleGraph V}
    (hV : 0 < Fintype.card V) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (h1 : ∃ i : Fin r, (H i).1 = 1) :
    ¬ InBadEvent k r H G := by
  classical
  rintro ⟨c, hc⟩
  rcases h1 with ⟨i, hi1⟩
  apply hc i
  right
  let ℐi := inducedCopies (H i).2 (colorSubgraph G c i) G
  refine ⟨fun _ => 1, fun _ _ => zero_le_one, ?_⟩
  have hlam0 : lambdaP ℐi (fun _ => 1) (pVal k r) = 0 := by
    unfold lambdaP
    refine Finset.sum_eq_zero fun L hL => ?_
    have h2L : 2 ≤ L.card := (Finset.mem_filter.mp hL).2
    have hdeg0 : degNu ℐi (fun _ => 1) L = 0 := by
      unfold degNu
      refine Finset.sum_eq_zero fun E hE => ?_
      exfalso
      rcases Finset.mem_filter.mp hE with ⟨hEℐ, hLE⟩
      have hE1 : E.card = 1 := by rw [(Finset.mem_filter.mp hEℐ).2.1, hi1]
      have := Finset.card_le_card hLE
      omega
    simp [hdeg0]
  have hℐ_ne : ℐi.Nonempty := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hV
    let e : Fin (H i).1 ↪ V :=
      ⟨fun _ => v, fun a b _ => by have := a.isLt; have := b.isLt; omega⟩
    refine ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ {v}, by rw [hi1]; simp, e, ?_, ?_, ?_⟩⟩
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, e,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, by omega⟩, h.symm⟩⟩
    · intro a b
      have ha : a = b := by have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
      subst ha; simp
    · intro a b
      have ha : a = b := by have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
      subst ha; simp
  have hmass_pos : 0 < edgeMass ℐi (fun _ => 1) := by
    unfold edgeMass
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hℐ_ne)
  have hden_pos : 0 < pVal k r * (Fintype.card V : ℝ) := by
    unfold pVal
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
    positivity
  rw [hlam0]
  exact div_pos (sq_pos_of_pos hmass_pos) hden_pos

/-- Pure arithmetic helper 1 for `key_lemma`. -/
lemma key_gap1_le {N r : ℕ} (hr : 2 ≤ r) (hN_ge_600 : (r : ℝ) ^ 600 ≤ (N : ℝ)) :
    (r : ℝ) * (2 : ℝ) ^ N *
      Real.exp (-deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2)) ≤
    (1 / 2 : ℝ) * Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2)) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hNR_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (pow_pos hr_pos 600) hN_ge_600
  have hN_pos : 0 < N := by exact_mod_cast hNR_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr2N : 2 * ((r : ℝ) * (2 : ℝ) ^ N) ≤ Real.exp (2 * (N : ℝ) * Real.log 2) := by
    have h1 : (r : ℝ) ≤ (2 : ℝ) ^ (N - 1) := by
      have hrN : (r : ℝ) ^ 2 ≤ (N : ℝ) :=
        le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hN_ge_600
      have h2 : (r : ℝ) ≤ (N - 1 : ℕ) := by
        have : (r : ℝ) + 1 ≤ (N : ℝ) := by nlinarith
        have hnat : r + 1 ≤ N := by exact_mod_cast this
        exact_mod_cast (by omega : r ≤ N - 1)
      exact le_trans h2 (by exact_mod_cast nat_le_two_pow (N - 1))
    have h2 : 2 * ((r : ℝ) * (2 : ℝ) ^ N) ≤ (2 : ℝ) ^ (2 * N) := by
      have hpow : (2 : ℝ) * ((2 : ℝ) ^ (N - 1) * (2 : ℝ) ^ N) = (2 : ℝ) ^ (2 * N) := by
        rw [← mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega
      have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N)
      linarith
    have h3 : (2 : ℝ) ^ (2 * N) = Real.exp (2 * (N : ℝ) * Real.log 2) := by
      rw [show 2 * (N : ℝ) * Real.log 2 = ((2 * N : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    linarith
  rw [show (1 / 2 : ℝ) * Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2)) =
    Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2)) / 2 by ring,
    le_div_iff₀ (by norm_num)]
  calc
    (r : ℝ) * (2 : ℝ) ^ N *
        Real.exp (-deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2)) * 2
        = (2 * ((r : ℝ) * (2 : ℝ) ^ N)) *
          Real.exp (-deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2)) := by ring
    _ ≤ Real.exp (2 * (N : ℝ) * Real.log 2) *
          Real.exp (-deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hr2N (Real.exp_pos _).le
    _ = Real.exp (2 * (N : ℝ) * Real.log 2 +
          -deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hcmp1 : 16 * (r : ℝ) * (deltaVal r) ^ 2 ≤ deltaFiveThirds r / (128 * (r : ℝ) ^ 2) := by
          unfold deltaVal deltaFiveThirds
          rw [one_div, inv_pow, ← pow_mul, div_div, show 16 * (r : ℝ) * ((r : ℝ) ^ (51 * 2))⁻¹ =
            16 * (r : ℝ) / (r : ℝ) ^ 102 by ring,
            div_le_div_iff₀ (pow_pos hr_pos 102) (by positivity)]
          have h2048 : (2048 : ℝ) ≤ (r : ℝ) ^ 11 :=
            le_trans (by norm_num : (2048 : ℝ) ≤ (2 : ℝ) ^ 11) (pow_le_pow_left₀ (by norm_num) hr2 11)
          have h102 : (r : ℝ) ^ 102 = ((r : ℝ) ^ 85 * (r : ℝ) ^ 3) * ((r : ℝ) ^ 11 * (r : ℝ) ^ 3) := by
            rw [← pow_add, ← pow_add, ← pow_add]
          have hr3 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
          have hprod : (2048 : ℝ) ≤ (r : ℝ) ^ 11 * (r : ℝ) ^ 3 := by
            calc (2048 : ℝ) = 2048 * 1 := (mul_one _).symm
              _ ≤ (r : ℝ) ^ 11 * (r : ℝ) ^ 3 := mul_le_mul h2048 hr3 zero_le_one (by positivity)
          have hEq : 16 * (r : ℝ) * ((r : ℝ) ^ 85 * (128 * (r : ℝ) ^ 2)) =
              ((r : ℝ) ^ 85 * (r : ℝ) ^ 3) * 2048 := by ring
          rw [hEq, one_mul, h102]
          exact mul_le_mul_of_nonneg_left hprod (by positivity)
        have hcmp2 : 2 * (N : ℝ) ≤ 8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 := by
          have hN102 : (r : ℝ) ^ 102 ≤ (N : ℝ) :=
            le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hN_ge_600
          have h1 : 1 ≤ 4 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) := by
            unfold deltaVal
            rw [one_div, inv_pow, ← pow_mul, show 4 * (r : ℝ) * ((r : ℝ) ^ (51 * 2))⁻¹ * (N : ℝ) =
              4 * (r : ℝ) * (N : ℝ) / (r : ℝ) ^ 102 by ring, one_le_div (pow_pos hr_pos 102)]
            nlinarith
          have hmul := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 2 * (N : ℝ))
          linarith [show 4 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) * (2 * (N : ℝ)) =
            8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 by ring]
        have hstep1 := mul_le_mul_of_nonneg_right hcmp1 (sq_nonneg (N : ℝ))
        have hstep2 : 2 * (N : ℝ) + 8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 ≤
            deltaFiveThirds r / (128 * (r : ℝ) ^ 2) * (N : ℝ) ^ 2 := by linarith
        have hstep3 := mul_le_mul_of_nonneg_right hstep2 hlog2_pos.le
        have hrew1 : deltaFiveThirds r / (128 * (r : ℝ) ^ 2) * (N : ℝ) ^ 2 * Real.log 2 =
            deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2) := by ring
        have hrew2 : -deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2) =
            -(deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2)) := by ring
        linarith

/-- Pure arithmetic helper 2 for `key_lemma`. -/
lemma key_gap2_le {N r u s : ℕ} (hr : 2 ≤ r) (hN_ge_600 : (r : ℝ) ^ 600 ≤ (N : ℝ))
    (hu : deltaVal r * (N : ℝ) ≤ (u : ℝ)) (hs : deltaTwoThirds r * (N : ℝ) ≤ (s : ℝ)) :
    Real.exp (-((u : ℝ) * (s : ℝ)) / 64) ≤
    (1 / 2 : ℝ) * Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2)) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hlog2_ub : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hUS_lb : deltaFiveThirds r * (N : ℝ) ^ 2 ≤ (u : ℝ) * (s : ℝ) := by
    have h1 : deltaVal r * (N : ℝ) * (deltaTwoThirds r * (N : ℝ)) =
        deltaFiveThirds r * (N : ℝ) ^ 2 := by
      unfold deltaVal deltaTwoThirds deltaFiveThirds; field_simp
    have := mul_le_mul hu hs (by unfold deltaTwoThirds; positivity) (Nat.cast_nonneg _)
    linarith
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [hhalf, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : Real.log 2 + 8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2 ≤
      deltaFiveThirds r * (N : ℝ) ^ 2 / 64 := by
    have hcmp : 16 * (r : ℝ) * (deltaVal r) ^ 2 ≤ deltaFiveThirds r / 64 := by
      unfold deltaVal deltaFiveThirds
      rw [one_div, inv_pow, ← pow_mul, show 16 * (r : ℝ) * ((r : ℝ) ^ (51 * 2))⁻¹ =
        16 * (r : ℝ) / (r : ℝ) ^ 102 by ring, div_div,
        div_le_div_iff₀ (pow_pos hr_pos 102) (by positivity)]
      have h1024 : (1024 : ℝ) ≤ (r : ℝ) ^ 10 :=
        le_trans (by norm_num : (1024 : ℝ) ≤ (2 : ℝ) ^ 10) (pow_le_pow_left₀ (by norm_num) hr2 10)
      have h102 : (r : ℝ) ^ 102 = (r : ℝ) ^ 85 * ((r : ℝ) ^ 10 * (r : ℝ) ^ 7) := by
        rw [← pow_add, ← pow_add]
      have hr7 : (r : ℝ) ≤ (r : ℝ) ^ 7 := by
        simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (r : ℝ)) (by norm_num : 1 ≤ 7)
      have hprod : 1024 * (r : ℝ) ≤ (r : ℝ) ^ 10 * (r : ℝ) ^ 7 :=
        mul_le_mul h1024 hr7 hr_pos.le (by positivity)
      rw [h102, one_mul]
      have hEq : 16 * (r : ℝ) * ((r : ℝ) ^ 85 * 64) = (r : ℝ) ^ 85 * (1024 * (r : ℝ)) := by ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    have hN_big : 1 ≤ 8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 := by
      unfold deltaVal
      have hN102 : (r : ℝ) ^ 102 ≤ (N : ℝ) :=
        le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hN_ge_600
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := le_trans (one_le_pow₀ (by linarith)) hN102
      have hNsq : (r : ℝ) ^ 102 ≤ (N : ℝ) ^ 2 := by nlinarith
      rw [one_div, inv_pow, ← pow_mul, show 8 * (r : ℝ) * ((r : ℝ) ^ (51 * 2))⁻¹ * (N : ℝ) ^ 2 =
        8 * (r : ℝ) * (N : ℝ) ^ 2 / (r : ℝ) ^ 102 by ring, one_le_div (pow_pos hr_pos 102)]
      nlinarith
    have hstep1 := mul_le_mul_of_nonneg_right hcmp (sq_nonneg (N : ℝ))
    have hmul1 : (1 + 8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2) * Real.log 2 ≤
        (1 + 8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_ub (by linarith)
    linarith
  linarith

open scoped Classical in
/-- Single-tuple probability bound for `key_lemma`: factored out to keep local context lean and fast. -/
lemma key_lemma_single_bound [Fintype V] [DecidableEq V]
    {k r : ℕ} {H : Fin r → FinGraph}
    (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hH2 : ∀ i : Fin r, 2 ≤ (H i).1)
    (hH_le : ∀ i : Fin r, (H i).1 ≤ k)
    (hN : (r : ℝ) ^ (Cparam * (k + ∑ i : Fin r, (H i).1)) ≤ (Fintype.card V : ℝ))
    {S U : Finset V} (hUS : U ⊆ S)
    (hScard : deltaTwoThirds r * (Fintype.card V : ℝ) ≤ (S.card : ℝ))
    (hU_ge_δN : deltaVal r * (Fintype.card V : ℝ) ≤ (U.card : ℝ))
    (hU_le_3 : (U.card : ℝ) ≤ 3 * deltaVal r * (Fintype.card V : ℝ))
    (Gt : Fin r → SimpleGraph U) (Rvec : Fin r → ℕ)
    (hRle : ∀ i : Fin r, (Rvec i : ℝ) ≤ pVal k r * (U.card : ℝ) / (512 * (r : ℝ)))
    (hGJ : ∀ i : Fin r, IsJanson (inducedCopies (H i).2 (Gt i) (⨆ j : Fin r, Gt j)) (pVal k r) (Rvec i : ℝ))
    (hGminusJ : ∀ i : Fin r, ∀ W : Finset U, (U.card : ℝ) / (8 * (r : ℝ)) ≤ (W.card : ℝ) →
      IsJanson (inducedHypergraph
        (inducedCopies (deleteLastFinGraph (H i) (hH2 i)).2 (Gt i) (⨆ j : Fin r, Gt j)) W)
        (pVal k r) (pVal k r * (W.card : ℝ))) :
    graphProb (fun G : SimpleGraph V =>
      ∃ c : Sym2 V → Fin r,
        (∀ i : Fin r, induceFinset (colorSubgraph G c i) U = Gt i) ∧
        (∀ i : Fin r, ∀ v ∈ S \ U,
          ¬ IsJanson (inducedHypergraph (inducedCopies (H i).2 (colorSubgraph G c i) G) (insert v U))
              (pVal k r) ((Rvec i : ℝ) + 1))) ≤
    Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (Fintype.card V : ℝ) ^ 2 * Real.log 2)) := by
  let N := Fintype.card V
  let t : ℕ := ∑ i : Fin r, (H i).1
  let unionG : SimpleGraph U := ⨆ j : Fin r, Gt j
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < pVal k r := by unfold pVal; positivity
  have hδ_pos : 0 < deltaVal r := by unfold deltaVal; positivity
  have ht_pos : 1 ≤ t := by
    have h0 : 2 ≤ (H ⟨0, by omega⟩).1 := hH2 ⟨0, by omega⟩
    have hle := Finset.single_le_sum (f := fun i : Fin r => (H i).1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
    omega
  have hN_ge_600 : (r : ℝ) ^ 600 ≤ (N : ℝ) :=
    le_trans (pow_le_pow_right₀ (by linarith) (by unfold Cparam; omega)) hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (pow_pos hr_pos 600) hN_ge_600
  have hU1024 : 1024 ≤ U.card := by
    have h1 : (1024 : ℝ) ≤ deltaVal r * (N : ℝ) := by
      unfold deltaVal
      rw [one_div_mul_eq_div, le_div_iff₀ (pow_pos hr_pos 51)]
      have : (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
      rw [this]
      calc
        (2 : ℝ) ^ 10 * (r : ℝ) ^ 51 ≤ (r : ℝ) ^ 10 * (r : ℝ) ^ 51 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hr2 10) (by positivity)
        _ = (r : ℝ) ^ 61 := by rw [← pow_add]
        _ ≤ (r : ℝ) ^ 600 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ (N : ℝ) := hN_ge_600
    have : (1024 : ℝ) ≤ (U.card : ℝ) := le_trans h1 hU_ge_δN
    exact_mod_cast this
  have h4US : 4 * U.card ≤ S.card := by
    have h1 : 12 * deltaVal r ≤ deltaTwoThirds r := by
      unfold deltaVal deltaTwoThirds
      rw [show 12 * (1 / (r : ℝ) ^ 51) = 12 / (r : ℝ) ^ 51 by ring,
        div_le_div_iff₀ (pow_pos hr_pos 51) (pow_pos hr_pos 34)]
      have h17 : (12 : ℝ) ≤ (r : ℝ) ^ 17 := by
        have : (12 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
        exact le_trans this (le_trans (pow_le_pow_left₀ (by norm_num) hr2 4)
          (pow_le_pow_right₀ (by linarith) (by norm_num)))
      have h51 : (r : ℝ) ^ 51 = (r : ℝ) ^ 34 * (r : ℝ) ^ 17 := by rw [← pow_add]
      rw [h51]
      have hmul := mul_le_mul_of_nonneg_left h17 (pow_nonneg hr_pos.le 34)
      linarith
    have : 4 * (U.card : ℝ) ≤ (S.card : ℝ) := by nlinarith only [h1, hU_le_3, hScard, hNR_pos]
    exact_mod_cast this
  let EventA (G : SimpleGraph V) : Prop :=
    ∃ c : Sym2 V → Fin r,
      (∀ i : Fin r, induceFinset (colorSubgraph G c i) U = Gt i) ∧
      (∀ i : Fin r, ∀ v ∈ S \ U,
        ¬ IsJanson (inducedHypergraph (inducedCopies (H i).2 (colorSubgraph G c i) G) (insert v U))
            (pVal k r) ((Rvec i : ℝ) + 1))
  let S' (G : SimpleGraph V) : Finset V :=
    (S \ U).filter fun v => (U.card : ℝ) / 4 < ((nbhdIn G U v).card : ℝ)
  let EventA' (G : SimpleGraph V) : Prop :=
    EventA G ∧ (S.card : ℝ) / 4 < ((S' G).card : ℝ)
  have hsplit : graphProb EventA ≤
      graphProb EventA' + Real.exp (-((U.card : ℝ) * (S.card : ℝ)) / 64) := by
    have h1 : graphProb EventA ≤
        graphProb (fun G => EventA' G ∨ ((S' G).card : ℝ) ≤ (S.card : ℝ) / 4) :=
      graphProb_mono fun G hA => by
        by_cases h : (S.card : ℝ) / 4 < ((S' G).card : ℝ)
        · exact Or.inl ⟨hA, h⟩
        · exact Or.inr (le_of_not_gt h)
    have hlow : graphProb (fun G => ((S' G).card : ℝ) ≤ (S.card : ℝ) / 4) ≤
        Real.exp (-((U.card : ℝ) * (S.card : ℝ)) / 64) := by
      refine le_trans (graphProb_mono fun G hG => ?_) (graphProb_low_degree_le hUS hU1024 h4US)
      have hEqS' : ((S \ U).filter fun v => (U.card : ℝ) / 4 < ((nbhdIn G U v).card : ℝ)) = S' G := by
        ext v; simp [S']
      rwa [hEqS']
    exact le_trans h1 (le_trans (graphProb_union_le _ _) (add_le_add le_rfl hlow))
  let goodA : Finset (Finset V) :=
    (S \ U).powerset.filter fun A => (S.card : ℝ) / (4 * (r : ℝ)) ≤ (A.card : ℝ)
  let Q_bad (ℓ : Fin r) (B : Finset U) : Prop :=
    ∃ B' : Finset U, B' ⊆ B ∧ (U.card : ℝ) / (4 * (r : ℝ)) ≤ (B'.card : ℝ) ∧
      ¬ IsJanson (inducedCopies (H ℓ).2 (extendGraph (Gt ℓ) B') (extendGraph unionG B))
          (pVal k r) ((Rvec ℓ : ℝ) + 1)
  have hA'_imp : ∀ G : SimpleGraph V, EventA' G →
      ∃ pair ∈ (Finset.univ : Finset (Fin r)) ×ˢ goodA,
        induceFinset G U = unionG ∧
        ∀ v ∈ pair.2, Q_bad pair.1 (nbhdIn G U v) := by
    intro G ⟨⟨c, hcU, hcMax⟩, hS'gt⟩
    have hGU : induceFinset G U = unionG := by
      ext a b
      simp only [unionG, SimpleGraph.iSup_adj, ← hcU, induceFinset, SimpleGraph.induce_adj,
        colorSubgraph]
      constructor
      · intro hG; exact ⟨c s(a.1, b.1), hG, rfl⟩
      · rintro ⟨i, hG, _⟩; exact hG
    have hjv : ∀ v ∈ S' G, ∃ j : Fin r,
        (U.card : ℝ) / (4 * (r : ℝ)) ≤ ((nbhdIn (colorSubgraph G c j) U v).card : ℝ) := by
      intro v hv
      have hv_deg : (U.card : ℝ) / 4 < ((nbhdIn G U v).card : ℝ) := (Finset.mem_filter.mp hv).2
      have hcov : nbhdIn G U v ⊆ Finset.univ.biUnion fun j : Fin r =>
          nbhdIn (colorSubgraph G c j) U v := by
        intro u hu
        have hadj : G.Adj v u.1 := (Finset.mem_filter.mp hu).2
        exact Finset.mem_biUnion.mpr ⟨c s(v, u.1), Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj, rfl⟩⟩
      by_contra hnone
      push Not at hnone
      have h1 : ((nbhdIn G U v).card : ℝ) ≤
          ∑ j : Fin r, ((nbhdIn (colorSubgraph G c j) U v).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
      have h2 : ∑ j : Fin r, ((nbhdIn (colorSubgraph G c j) U v).card : ℝ) <
          ∑ _j : Fin r, ((U.card : ℝ) / (4 * (r : ℝ))) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun j _ => hnone j
      have h3 : ∑ _j : Fin r, ((U.card : ℝ) / (4 * (r : ℝ))) = (U.card : ℝ) / 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      linarith
    let A_of (ℓ : Fin r) : Finset V :=
      (S' G).filter fun v =>
        (U.card : ℝ) / (4 * (r : ℝ)) ≤ ((nbhdIn (colorSubgraph G c ℓ) U v).card : ℝ)
    have hcov_S' : S' G ⊆ Finset.univ.biUnion A_of := by
      intro v hv
      obtain ⟨j, hj⟩ := hjv v hv
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hv, hj⟩⟩
    have hex_ℓ : ∃ ℓ : Fin r, (S.card : ℝ) / (4 * (r : ℝ)) ≤ ((A_of ℓ).card : ℝ) := by
      by_contra hnone
      push Not at hnone
      have h1 : ((S' G).card : ℝ) ≤ ∑ ℓ : Fin r, ((A_of ℓ).card : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card hcov_S') Finset.card_biUnion_le
      have h2 : ∑ ℓ : Fin r, ((A_of ℓ).card : ℝ) <
          ∑ _ℓ : Fin r, ((S.card : ℝ) / (4 * (r : ℝ))) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun ℓ _ => hnone ℓ
      have h3 : ∑ _ℓ : Fin r, ((S.card : ℝ) / (4 * (r : ℝ))) = (S.card : ℝ) / 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      linarith
    rcases hex_ℓ with ⟨ℓ, hℓcard⟩
    have hA_sub : A_of ℓ ⊆ S \ U := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    refine ⟨(ℓ, A_of ℓ), Finset.mem_product.mpr ⟨Finset.mem_univ ℓ,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub, hℓcard⟩⟩, hGU, ?_⟩
    intro v hv
    have hvSU : v ∈ S \ U := hA_sub hv
    have hvnotU : v ∉ U := (Finset.mem_sdiff.mp hvSU).2
    refine ⟨nbhdIn (colorSubgraph G c ℓ) U v, ?_, (Finset.mem_filter.mp hv).2, ?_⟩
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩
    · intro hJext
      rw [← hcU ℓ, ← hGU] at hJext
      have hJins := (inducedCopies_extendGraph_iff (H ℓ).2 (colorSubgraph G c ℓ) G U hvnotU hp_pos).mpr hJext
      exact hcMax ℓ v hvSU hJins
  have hQbad_bound : ∀ ℓ : Fin r,
      ((Finset.univ.filter fun B : Finset U => Q_bad ℓ B).card : ℝ) / (2 : ℝ) ^ U.card ≤
      Real.exp (-(U.card : ℝ) * Real.log 2 / (32 * (r : ℝ))) := by
    intro ℓ
    let sℓ := (H ℓ).1 - 1
    have hsℓ1 : 1 ≤ sℓ := by have := hH2 ℓ; omega
    have hsℓk : sℓ < k := by have := hH_le ℓ; have := hH2 ℓ; omega
    let eℓ : Fin (sℓ + 1) ≃ Fin (H ℓ).1 := finCongr (by have := hH2 ℓ; omega)
    let Fℓ : SimpleGraph (Fin (sℓ + 1)) := (H ℓ).2.comap eℓ
    have hm_U : (r : ℝ) ^ (300 * k) ≤ (Fintype.card U : ℝ) := by
      rw [Fintype.card_coe]
      have h1 : (r : ℝ) ^ (300 * k) * (r : ℝ) ^ 51 ≤ (r : ℝ) ^ (Cparam * (k + t)) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by linarith) (by unfold Cparam; omega)
      have h2 : (r : ℝ) ^ (300 * k) ≤ deltaVal r * (N : ℝ) := by
        unfold deltaVal
        rw [one_div_mul_eq_div, le_div_iff₀ (pow_pos hr_pos 51)]
        exact le_trans h1 hN
      exact le_trans h2 hU_ge_δN
    let R_ext : ℝ := (Fintype.card U : ℝ) * pVal k r / (32 * (r : ℝ))
    have hR'ub : (Rvec ℓ : ℝ) ≤ R_ext / 16 := by
      dsimp [R_ext]; rw [Fintype.card_coe]
      linarith [hRle ℓ, show (U.card : ℝ) * pVal k r / (32 * (r : ℝ)) / 16 =
        pVal k r * (U.card : ℝ) / (512 * (r : ℝ)) by ring]
    have hFJ : IsJanson (inducedCopies Fℓ (Gt ℓ) unionG) (pVal k r) (Rvec ℓ : ℝ) := by
      dsimp [Fℓ]; rw [inducedCopies_comap_equiv]; exact hGJ ℓ
    have hFminusJ : ∀ W : Finset U, (Fintype.card U : ℝ) / (8 * (r : ℝ)) ≤ (W.card : ℝ) →
        IsJanson (inducedHypergraph (inducedCopies (deleteLast Fℓ) (Gt ℓ) unionG) W)
          (pVal k r) R_ext := by
      intro W hW
      rw [Fintype.card_coe] at hW
      have hJ := hGminusJ ℓ W hW
      refine isJanson_mono hp_pos le_rfl ?_ hJ
      dsimp [R_ext]; rw [Fintype.card_coe]
      have h1 : (U.card : ℝ) * pVal k r / (32 * (r : ℝ)) ≤
          pVal k r * ((U.card : ℝ) / (8 * (r : ℝ))) := by
        have : pVal k r * ((U.card : ℝ) / (8 * (r : ℝ))) =
            4 * ((U.card : ℝ) * pVal k r / (32 * (r : ℝ))) := by ring
        rw [this]; have : 0 ≤ (U.card : ℝ) * pVal k r / (32 * (r : ℝ)) := by positivity
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left hW hp_pos.le)
    have hext := extension_lemma (U := U) (k := k) (r := r) (s := sℓ)
      (p := pVal k r) (R := R_ext) (R' := (Rvec ℓ : ℝ))
      (F := Fℓ) (Gtilde' := Gt ℓ) (Gtilde := unionG)
      hr hsℓ1 hsℓk hm_U rfl rfl (Nat.cast_nonneg _) hR'ub hFJ hFminusJ
    rw [Fintype.card_coe] at hext
    have hsub : (Finset.univ.filter fun B : Finset U => Q_bad ℓ B) ⊆
        (Finset.univ.filter fun B : Finset U =>
          ∃ B' : Finset U, B' ⊆ B ∧ (U.card : ℝ) / (4 * (r : ℝ)) ≤ (B'.card : ℝ) ∧
            ¬ IsJanson (inducedCopies Fℓ (extendGraph (Gt ℓ) B') (extendGraph unionG B))
              (pVal k r) ((Rvec ℓ : ℝ) + 1)) := by
      intro B hB
      rw [Finset.mem_filter] at hB ⊢
      refine ⟨Finset.mem_univ B, ?_⟩
      rcases hB.2 with ⟨B', hB'B, hB'card, hnotJ⟩
      refine ⟨B', hB'B, hB'card, ?_⟩
      dsimp [Fℓ]; rw [inducedCopies_comap_equiv]; exact hnotJ
    exact le_trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity))
      hext
  have hA'_bound : graphProb EventA' ≤
      (r : ℝ) * (2 : ℝ) ^ N *
        Real.exp (-deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2)) := by
    have h1 : graphProb EventA' ≤
        ∑ pair ∈ (Finset.univ : Finset (Fin r)) ×ˢ goodA,
          graphProb (fun G : SimpleGraph V =>
            induceFinset G U = unionG ∧ ∀ v ∈ pair.2, Q_bad pair.1 (nbhdIn G U v)) :=
      le_trans (graphProb_mono hA'_imp) (graphProb_exists_le _ _)
    have hterm : ∀ pair ∈ (Finset.univ : Finset (Fin r)) ×ˢ goodA,
        graphProb (fun G : SimpleGraph V =>
          induceFinset G U = unionG ∧ ∀ v ∈ pair.2, Q_bad pair.1 (nbhdIn G U v)) ≤
        Real.exp (-deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2)) := by
      rintro ⟨ℓ, A⟩ hpair
      have hA_mem : A ∈ goodA := (Finset.mem_product.mp hpair).2
      have hAsub : A ⊆ S \ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hA_mem).1
      have hAcard : (S.card : ℝ) / (4 * (r : ℝ)) ≤ (A.card : ℝ) := (Finset.mem_filter.mp hA_mem).2
      have hdisjA : Disjoint A U := Finset.disjoint_of_subset_left hAsub Finset.sdiff_disjoint
      have hprod_le := graphProb_fixed_U_nbhds_le U A hdisjA unionG (fun _ B => Q_bad ℓ B)
      have hcard_irrel : ∀ (d₁ d₂ : DecidablePred (Q_bad ℓ)),
          (@Finset.filter _ (Q_bad ℓ) d₁ Finset.univ).card ≤
          (@Finset.filter _ (Q_bad ℓ) d₂ Finset.univ).card := fun d₁ d₂ => by
        cases Subsingleton.elim d₁ d₂; exact le_rfl
      have hprod_exp : (∏ _v ∈ A, Real.exp (-(U.card : ℝ) * Real.log 2 / (32 * (r : ℝ)))) =
          (Real.exp (-(U.card : ℝ) * Real.log 2 / (32 * (r : ℝ)))) ^ A.card := Finset.prod_const _
      refine le_trans hprod_le (le_trans (Finset.prod_le_prod
        (fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
        (fun _ _ => le_trans
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcard_irrel _ _)) (by positivity))
          (hQbad_bound ℓ))) ?_)
      rw [hprod_exp, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hUA : deltaFiveThirds r * (N : ℝ) ^ 2 / (4 * (r : ℝ)) ≤ (A.card : ℝ) * (U.card : ℝ) := by
        have hAge : deltaTwoThirds r * (N : ℝ) / (4 * (r : ℝ)) ≤ (A.card : ℝ) :=
          le_trans (div_le_div_of_nonneg_right hScard (by positivity)) hAcard
        have h53 : deltaTwoThirds r * (N : ℝ) / (4 * (r : ℝ)) * (deltaVal r * (N : ℝ)) =
            deltaFiveThirds r * (N : ℝ) ^ 2 / (4 * (r : ℝ)) := by
          unfold deltaTwoThirds deltaVal deltaFiveThirds; field_simp
        have hmul := mul_le_mul hAge hU_ge_δN (by positivity) (Nat.cast_nonneg _)
        linarith
      have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hstep := mul_le_mul_of_nonneg_right hUA
        (show 0 ≤ Real.log 2 / (32 * (r : ℝ)) by positivity)
      have hEq1 : (A.card : ℝ) * (-(U.card : ℝ) * Real.log 2 / (32 * (r : ℝ))) =
          -((A.card : ℝ) * (U.card : ℝ) * (Real.log 2 / (32 * (r : ℝ)))) := by ring
      have hEq2 : deltaFiveThirds r * (N : ℝ) ^ 2 / (4 * (r : ℝ)) * (Real.log 2 / (32 * (r : ℝ))) =
          deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2) := by ring
      have hEq3 : -deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2) =
          -(deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2)) := by ring
      linarith
    have hcard_prod : (((Finset.univ : Finset (Fin r)) ×ˢ goodA).card : ℝ) ≤ (r : ℝ) * (2 : ℝ) ^ N := by
      have h1 : goodA.card ≤ 2 ^ N := by
        calc
          goodA.card ≤ (S \ U).powerset.card := Finset.card_filter_le _ _
          _ = 2 ^ (S \ U).card := Finset.card_powerset _
          _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (Finset.card_le_univ _)
      have h2 : ((Finset.univ : Finset (Fin r)) ×ˢ goodA).card = r * goodA.card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      rw [h2]; exact_mod_cast Nat.mul_le_mul_left r h1
    calc
      graphProb EventA' ≤ ∑ _pair ∈ (Finset.univ : Finset (Fin r)) ×ˢ goodA,
          Real.exp (-deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2)) :=
        le_trans h1 (Finset.sum_le_sum hterm)
      _ = (((Finset.univ : Finset (Fin r)) ×ˢ goodA).card : ℝ) *
          Real.exp (-deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2)) := by
        simp [nsmul_eq_mul]
      _ ≤ (r : ℝ) * (2 : ℝ) ^ N *
          Real.exp (-deltaFiveThirds r * (N : ℝ) ^ 2 * Real.log 2 / (128 * (r : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hcard_prod (Real.exp_pos _).le
  have hgap1 := key_gap1_le hr hN_ge_600
  have hgap2 := key_gap2_le hr hN_ge_600 hU_ge_δN hScard
  linarith

open scoped Classical in
/-- **Key Lemma (`stmt:key`, Section 6 of `acdfm25`)**:
For `r ≥ 2`, `k ≥ 1`, graphs `H_1, …, H_r` with `1 ≤ v(H_i) ≤ k`, and
`N = |V| ≥ r^{300 (k + ∑ v(H_i))}`,
`graphProb (InBadEvent k r H ∧ InMainEvent k r (fun i => (H i).1)) ≤ exp(- δ(r)^2 N^2 log 2)`. -/
theorem key_lemma [Fintype V] [DecidableEq V]
    {k r : ℕ} {H : Fin r → FinGraph}
    (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hH_pos : ∀ i : Fin r, 1 ≤ (H i).1)
    (hH_le : ∀ i : Fin r, (H i).1 ≤ k)
    (hN : (r : ℝ) ^ (Cparam * (k + ∑ i : Fin r, (H i).1)) ≤ (Fintype.card V : ℝ)) :
    graphProb (fun G : SimpleGraph V =>
      InBadEvent k r H G ∧ InMainEvent k r (fun i => (H i).1) G) ≤
    Real.exp (-((deltaVal r) ^ 2 * (Fintype.card V : ℝ) ^ 2 * Real.log 2)) := by
  let N := Fintype.card V
  let t : ℕ := ∑ i : Fin r, (H i).1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < pVal k r := by unfold pVal; positivity
  have hδ_pos : 0 < deltaVal r := by unfold deltaVal; positivity
  have ht_pos : 1 ≤ t := by
    have h0 : 1 ≤ (H ⟨0, by omega⟩).1 := hH_pos ⟨0, by omega⟩
    have hle := Finset.single_le_sum (f := fun i : Fin r => (H i).1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by omega⟩)
    omega
  have hN_ge_300k : (r : ℝ) ^ (Cparam * k) ≤ (N : ℝ) :=
    le_trans (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left Cparam (by omega))) hN
  have hN_ge_600 : (r : ℝ) ^ 600 ≤ (N : ℝ) :=
    le_trans (pow_le_pow_right₀ (by linarith) (by unfold Cparam; omega)) hN
  have hN_pos : 0 < N := by
    have : (1 : ℝ) ≤ (N : ℝ) := le_trans (one_le_pow₀ (by linarith)) hN_ge_600
    exact_mod_cast (by linarith : (0 : ℝ) < (N : ℝ))
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  -- Case 1: some H_i has 1 vertex → InBadEvent is empty!
  by_cases hex1 : ∃ i : Fin r, (H i).1 = 1
  · have hprob0 : graphProb (fun G : SimpleGraph V =>
        InBadEvent k r H G ∧ InMainEvent k r (fun i => (H i).1) G) = 0 := by
      rw [graphProb_eq_div]
      have hemp : (Finset.univ.filter fun f : offDiagSym2 V → Bool =>
          InBadEvent k r H (simpleGraphEquiv.symm f) ∧
          InMainEvent k r (fun i => (H i).1) (simpleGraphEquiv.symm f)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf
        exact not_inBadEvent_of_exists_card_one hN_pos hk (by omega) hex1 (Finset.mem_filter.mp hf).2.1
      rw [hemp]; simp
    rw [hprob0]
    exact (Real.exp_pos _).le
  -- Case 2: every H_i has ≥ 2 vertices
  push Not at hex1
  have hH2 : ∀ i : Fin r, 2 ≤ (H i).1 := fun i => by have := hH_pos i; have := hex1 i; omega
  -- Step 1: Replace InBadEvent by InBadEventPrime
  have hstep1 : graphProb (fun G : SimpleGraph V =>
      InBadEvent k r H G ∧ InMainEvent k r (fun i => (H i).1) G) ≤
      graphProb (fun G : SimpleGraph V =>
        InBadEventPrime k r H G ∧ InMainEvent k r (fun i => (H i).1) G) :=
    graphProb_mono fun G ⟨hB, hE⟩ => ⟨inBadEvent_imp_inBadEventPrime hr hk hN_ge_300k hB, hE⟩
  -- Step 2: Define the finite family of tuples σ = (S, U, Rvec, Gtilde_i)
  let u0 : ℕ := Nat.ceil (deltaVal r * (N : ℝ))
  have hu0_ge : deltaVal r * (N : ℝ) ≤ (u0 : ℝ) := Nat.le_ceil _
  have hu0_le : (u0 : ℝ) ≤ 2 * deltaVal r * (N : ℝ) := by
    have hδN_ge1 : (1 : ℝ) ≤ deltaVal r * (N : ℝ) := by
      unfold deltaVal
      rw [one_div_mul_eq_div, one_le_div (pow_pos hr_pos 51)]
      exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hN_ge_600
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ deltaVal r * (N : ℝ))]
  -- Package U-valid tuples using Sigma over S, U, Rvec, Gtilde_i
  -- Wait: to keep Fintype clean, sum over (S, U) first, then over colorings on U (G_i on U)!
  let validSU : Finset (Finset V × Finset V) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p =>
      p.2 ⊆ p.1 ∧
      deltaTwoThirds r * (N : ℝ) ≤ (p.1.card : ℝ) ∧
      (u0 : ℝ) ≤ (p.2.card : ℝ) ∧
      (p.2.card : ℝ) ≤ 3 * deltaVal r * (N : ℝ)
  -- Given (S, U) ∈ validSU and (Gtilde_i : Fin r → SimpleGraph U), define the union graph Gtilde
  let unionGraph {U : Finset V} (Gt : Fin r → SimpleGraph U) : SimpleGraph U :=
    ⨆ i : Fin r, Gt i
  -- For a fixed (S, U) ∈ validSU, Rvec, and Gt : Fin r → SimpleGraph U, define GoodTuple and EventA
  let GoodTuple (S U : Finset V) (Rvec : Fin r → ℕ) (Gt : Fin r → SimpleGraph U) : Prop :=
    U.card = u0 + ∑ i : Fin r, Rvec i ∧
    (∀ i : Fin r, (Rvec i : ℝ) ≤ pVal k r * (U.card : ℝ) / (512 * (r : ℝ))) ∧
    (∀ i : Fin r, IsJanson (inducedCopies (H i).2 (Gt i) (unionGraph Gt)) (pVal k r) (Rvec i : ℝ)) ∧
    (∀ i : Fin r, ∀ W : Finset U, (U.card : ℝ) / (8 * (r : ℝ)) ≤ (W.card : ℝ) →
      IsJanson (inducedHypergraph
        (inducedCopies (deleteLastFinGraph (H i) (hH2 i)).2 (Gt i) (unionGraph Gt)) W)
        (pVal k r) (pVal k r * (W.card : ℝ)))
  let EventA (S U : Finset V) (Rvec : Fin r → ℕ) (Gt : Fin r → SimpleGraph U)
      (G : SimpleGraph V) : Prop :=
    ∃ c : Sym2 V → Fin r,
      (∀ i : Fin r, induceFinset (colorSubgraph G c i) U = Gt i) ∧
      (∀ i : Fin r, ∀ v ∈ S \ U,
        ¬ IsJanson (inducedHypergraph (inducedCopies (H i).2 (colorSubgraph G c i) G) (insert v U))
            (pVal k r) ((Rvec i : ℝ) + 1))
  -- Step 3: Every G ∈ ℬ'(H) ∩ ℰ(s) satisfies EventA for some (S, U) ∈ validSU, Rvec, Gt with GoodTuple
  have hcover_G : ∀ G : SimpleGraph V,
      InBadEventPrime k r H G ∧ InMainEvent k r (fun i => (H i).1) G →
      ∃ p ∈ validSU, ∃ (Gt : Fin r → offDiagSym2 p.2 → Bool),
        let GtG : Fin r → SimpleGraph p.2 := fun i => simpleGraphEquiv.symm (Gt i)
        ∃ (Rvec : Fin r → ℕ), GoodTuple p.1 p.2 Rvec GtG ∧ EventA p.1 p.2 Rvec GtG G := by
    intro G ⟨⟨S, hScard, c, hSc⟩, hE⟩
    obtain ⟨U, Rvec, hUS, hUcard, hRle, hUJ, hUmax⟩ :=
      exists_maximal_tuple hr hk hN_ge_300k hScard hSc
    change U.card = u0 + ∑ i : Fin r, Rvec i at hUcard
    have hU_ub : (U.card : ℝ) ≤ 3 * deltaVal r * (N : ℝ) := by
      have hsumR : ((∑ i : Fin r, Rvec i : ℕ) : ℝ) ≤ pVal k r * (U.card : ℝ) / 512 := by
        rw [Nat.cast_sum]
        calc
          ∑ i : Fin r, (Rvec i : ℝ)
              ≤ ∑ _i : Fin r, (pVal k r * (U.card : ℝ) / (512 * (r : ℝ))) :=
                Finset.sum_le_sum fun i _ => hRle i
          _ = (r : ℝ) * (pVal k r * (U.card : ℝ) / (512 * (r : ℝ))) := by simp [nsmul_eq_mul]
          _ = pVal k r * (U.card : ℝ) / 512 := by field_simp
      have hp_le1 : pVal k r ≤ 1 := by
        unfold pVal
        rw [div_le_one (by positivity)]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
        have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ (by linarith)
        have hkr : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (r : ℝ) ^ 4 := by nlinarith
        nlinarith
      have hU_eqR : (U.card : ℝ) = (u0 : ℝ) + ((∑ i : Fin r, Rvec i : ℕ) : ℝ) := by
        exact_mod_cast hUcard
      nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
    have hp_mem : (S, U) ∈ validSU := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ S, Finset.mem_univ U⟩,
        hUS, hScard, ?_, hU_ub⟩
      exact_mod_cast (by omega : u0 ≤ U.card)
    let GtG : Fin r → SimpleGraph U := fun i => induceFinset (colorSubgraph G c i) U
    let Gt : Fin r → offDiagSym2 U → Bool := fun i => simpleGraphEquiv (GtG i)
    have hGt_eq : ∀ i, simpleGraphEquiv.symm (Gt i) = GtG i := fun i => simpleGraphEquiv.left_inv _
    -- Check unionGraph GtG = induceFinset G U
    have hunion_eq : unionGraph GtG = induceFinset G U := by
      ext a b
      simp only [unionGraph, SimpleGraph.iSup_adj, GtG, induceFinset, SimpleGraph.induce_adj,
        colorSubgraph]
      constructor
      · rintro ⟨i, hG, _⟩; exact hG
      · intro hG; exact ⟨c s(a.1, b.1), hG, rfl⟩
    refine ⟨(S, U), hp_mem, Gt, Rvec, ⟨?_, ?_, ?_, ?_⟩, c, ?_, hUmax⟩
    · exact hUcard
    · exact hRle
    · intro i
      simp only [hGt_eq, hunion_eq]
      rw [← isJanson_map_embedding ⟨Subtype.val, Subtype.val_injective⟩ _ _ _ hp_pos]
      dsimp only [GtG, Function.Embedding.coeFn_mk]
      rw [inducedCopies_induceFinset]
      exact hUJ i
    · intro i W hW
      simp only [hGt_eq, hunion_eq]
      let W_V : Finset V := W.image Subtype.val
      have hW_sub_S : W_V ⊆ S := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩; exact hUS u.2
      have hW_card_eq : W_V.card = W.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hW_ge_N : deltaVal r / (8 * (r : ℝ)) * (N : ℝ) ≤ (W_V.card : ℝ) := by
        rw [hW_card_eq]
        have hU_ge_N : deltaVal r * (N : ℝ) ≤ (U.card : ℝ) := by
          have : (u0 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast (by omega : u0 ≤ U.card)
          linarith
        have h1 : deltaVal r / (8 * (r : ℝ)) * (N : ℝ) ≤ (U.card : ℝ) / (8 * (r : ℝ)) := by
          have hEq : deltaVal r / (8 * (r : ℝ)) * (N : ℝ) = deltaVal r * (N : ℝ) / (8 * (r : ℝ)) := by ring
          rw [hEq]
          exact div_le_div_of_nonneg_right hU_ge_N (by positivity)
        linarith
      have hJ_WV := exists_janson_minus_on_sub hr hk hH2 hE hSc i W_V hW_sub_S hW_ge_N
      rw [hW_card_eq] at hJ_WV
      rw [← isJanson_map_embedding ⟨Subtype.val, Subtype.val_injective⟩ _ _ _ hp_pos]
      dsimp only [GtG, Function.Embedding.coeFn_mk]
      -- Identify image of inducedHypergraph on U with inducedHypergraph on V (restricted to W_V)
      have hEqH : (inducedHypergraph (inducedCopies (deleteLastFinGraph (H i) (hH2 i)).2
            (induceFinset (colorSubgraph G c i) U) (induceFinset G U)) W).image
            (Finset.image (Subtype.val : U → V)) =
          inducedHypergraph (inducedCopies (deleteLastFinGraph (H i) (hH2 i)).2
            (colorSubgraph G c i) G) W_V := by
        ext L
        have hbase := Finset.ext_iff.mp
          (inducedCopies_induceFinset (deleteLastFinGraph (H i) (hH2 i)).2 (colorSubgraph G c i) G U) L
        simp only [inducedHypergraph, Finset.mem_image, Finset.mem_filter] at hbase ⊢
        constructor
        · rintro ⟨L₀, ⟨hL₀c, hL₀W⟩, rfl⟩
          have h1 := hbase.mp ⟨L₀, hL₀c, rfl⟩
          exact ⟨h1.1, Finset.image_subset_image hL₀W⟩
        · rintro ⟨hLc, hLWV⟩
          have hLU : L ⊆ U := by
            intro x hx
            rcases Finset.mem_image.mp (hLWV hx) with ⟨u, _, rfl⟩
            exact u.2
          rcases hbase.mpr ⟨hLc, hLU⟩ with ⟨L₀, hL₀c, rfl⟩
          refine ⟨L₀, ⟨hL₀c, ?_⟩, rfl⟩
          intro u hu
          have := hLWV (Finset.mem_image_of_mem Subtype.val hu)
          rcases Finset.mem_image.mp this with ⟨w, hwW, hwu⟩
          exact (Subtype.ext hwu.symm) ▸ hwW
      rw [hEqH]
      exact hJ_WV
    · intro i; simp only [hGt_eq]; rfl
  -- Step 4: Bound graphProb (∃ Rvec, GoodTuple S U Rvec Gt ∧ EventA S U Rvec Gt G) for EACH fixed (S, U, Gt)
  -- Notice: if GoodTuple holds for some Rvec, we fix ONE Rvec per (S, U, Gt) — wait: EventA depends on Rvec!
  -- Actually how many Rvec are there? Each Rvec i ≤ U.card ≤ N, so at most (N + 1)^r choices!
  -- Even cleaner: sum over Rvec ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (N + 1))!
  -- Wait: (N + 1)^r ≤ 2^{r N} << 2^{r δ^2 N^2}!!
  have hsingle_bound : ∀ p ∈ validSU, ∀ (Gt : Fin r → SimpleGraph p.2),
      ∀ (Rvec : Fin r → ℕ), GoodTuple p.1 p.2 Rvec Gt →
      graphProb (EventA p.1 p.2 Rvec Gt) ≤
        Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2)) := by
    intro ⟨S, U⟩ hpSU Gt Rvec ⟨_, hRle, hGJ, hGminusJ⟩
    rcases (Finset.mem_filter.mp hpSU).2 with ⟨hUS, hScard, hU_ge_u0, hU_le_3⟩
    have hU_ge_δN : deltaVal r * (N : ℝ) ≤ (U.card : ℝ) := le_trans hu0_ge hU_ge_u0
    exact key_lemma_single_bound hr hk hH2 hH_le hN hUS hScard hU_ge_δN hU_le_3 Gt Rvec
      hRle hGJ hGminusJ
  -- Step 5: Union bound over all (S, U) ∈ validSU, Rvec ∈ [0..N]^r, and Gt : Fin r → (offDiagSym2 U → Bool)
  let Rbox : Finset (Fin r → ℕ) := Fintype.piFinset fun _ : Fin r => Finset.range (N + 1)
  have hRvec_in_box : ∀ (S U : Finset V) (Rvec : Fin r → ℕ) (Gt : Fin r → SimpleGraph U),
      GoodTuple S U Rvec Gt → Rvec ∈ Rbox := by
    intro S U Rvec Gt ⟨hUcard, _, _, _⟩
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
    have h1 : Rvec i ≤ ∑ j : Fin r, Rvec j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : U.card ≤ N := Finset.card_le_univ U
    omega
  -- Union bound over p ∈ validSU
  have hstep2 : graphProb (fun G : SimpleGraph V =>
      InBadEventPrime k r H G ∧ InMainEvent k r (fun i => (H i).1) G) ≤
      ∑ p ∈ validSU,
        graphProb (fun G : SimpleGraph V =>
          ∃ Gt : Fin r → offDiagSym2 p.2 → Bool,
            ∃ Rvec ∈ Rbox,
              GoodTuple p.1 p.2 Rvec (fun i => simpleGraphEquiv.symm (Gt i)) ∧
              EventA p.1 p.2 Rvec (fun i => simpleGraphEquiv.symm (Gt i)) G) := by
    refine le_trans (graphProb_mono fun G hGE => ?_) (graphProb_exists_le validSU _)
    obtain ⟨p, hp, Gt, Rvec, hGT, hEA⟩ := hcover_G G hGE
    exact ⟨p, hp, Gt, Rvec, hRvec_in_box p.1 p.2 Rvec _ hGT, hGT, hEA⟩
  -- For each p = (S, U) ∈ validSU, bound inner probability by |Gt| * |Rbox| * exp(- 8 r δ^2 N^2 log 2)
  have hinner : ∀ p ∈ validSU,
      graphProb (fun G : SimpleGraph V =>
        ∃ Gt : Fin r → offDiagSym2 p.2 → Bool,
          ∃ Rvec ∈ Rbox,
            GoodTuple p.1 p.2 Rvec (fun i => simpleGraphEquiv.symm (Gt i)) ∧
            EventA p.1 p.2 Rvec (fun i => simpleGraphEquiv.symm (Gt i)) G) ≤
      (2 : ℝ) ^ (r * (p.2.card.choose 2)) * ((N + 1 : ℕ) : ℝ) ^ r *
        Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2)) := by
    intro p hp
    let idx := (Finset.univ : Finset (Fin r → offDiagSym2 p.2 → Bool)) ×ˢ Rbox
    have h1 : graphProb (fun G : SimpleGraph V =>
        ∃ Gt : Fin r → offDiagSym2 p.2 → Bool,
          ∃ Rvec ∈ Rbox,
            GoodTuple p.1 p.2 Rvec (fun i => simpleGraphEquiv.symm (Gt i)) ∧
            EventA p.1 p.2 Rvec (fun i => simpleGraphEquiv.symm (Gt i)) G) ≤
        ∑ q ∈ idx, graphProb (fun G : SimpleGraph V =>
          GoodTuple p.1 p.2 q.2 (fun i => simpleGraphEquiv.symm (q.1 i)) ∧
          EventA p.1 p.2 q.2 (fun i => simpleGraphEquiv.symm (q.1 i)) G) := by
      refine le_trans (graphProb_mono fun G ⟨Gt, Rvec, hR, hGT, hEA⟩ =>
        ⟨(Gt, Rvec), Finset.mem_product.mpr ⟨Finset.mem_univ Gt, hR⟩, hGT, hEA⟩)
        (graphProb_exists_le idx _)
    have hterm : ∀ q ∈ idx,
        graphProb (fun G : SimpleGraph V =>
          GoodTuple p.1 p.2 q.2 (fun i => simpleGraphEquiv.symm (q.1 i)) ∧
          EventA p.1 p.2 q.2 (fun i => simpleGraphEquiv.symm (q.1 i)) G) ≤
        Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2)) := by
      intro q _
      by_cases hGT : GoodTuple p.1 p.2 q.2 (fun i => simpleGraphEquiv.symm (q.1 i))
      · refine le_trans (graphProb_mono fun G h => h.2) (hsingle_bound p hp _ q.2 hGT)
      · have h0 : graphProb (fun G : SimpleGraph V =>
            GoodTuple p.1 p.2 q.2 (fun i => simpleGraphEquiv.symm (q.1 i)) ∧
            EventA p.1 p.2 q.2 (fun i => simpleGraphEquiv.symm (q.1 i)) G) = 0 := by
          rw [graphProb_eq_div]
          have hemp : (Finset.univ.filter fun f : offDiagSym2 V → Bool =>
              GoodTuple p.1 p.2 q.2 (fun i => simpleGraphEquiv.symm (q.1 i)) ∧
              EventA p.1 p.2 q.2 (fun i => simpleGraphEquiv.symm (q.1 i)) (simpleGraphEquiv.symm f)) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro f hf; exact hGT (Finset.mem_filter.mp hf).2.1
          rw [hemp]; simp
        rw [h0]; exact (Real.exp_pos _).le
    have hcard_idx : (idx.card : ℝ) = (2 : ℝ) ^ (r * (p.2.card.choose 2)) * ((N + 1 : ℕ) : ℝ) ^ r := by
      have hcardGt : Fintype.card (Fin r → offDiagSym2 p.2 → Bool) = 2 ^ (r * p.2.card.choose 2) := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
          card_offDiagSym2, Fintype.card_coe, Fintype.card_fin, ← pow_mul, mul_comm]
      have hcardR : Rbox.card = (N + 1) ^ r := by
        dsimp [Rbox]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range,
          Finset.card_univ, Fintype.card_fin]
      dsimp [idx]
      rw [Finset.card_product, Finset.card_univ, hcardGt, hcardR]
      push_cast; rfl
    calc
      graphProb _ ≤ ∑ _q ∈ idx, Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2)) :=
        le_trans h1 (Finset.sum_le_sum hterm)
      _ = (idx.card : ℝ) * Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2)) := by
        simp [nsmul_eq_mul]
      _ = (2 : ℝ) ^ (r * (p.2.card.choose 2)) * ((N + 1 : ℕ) : ℝ) ^ r *
          Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2)) := by
        rw [hcard_idx]
  -- Bound 2^(r * |U|.choose 2) ≤ exp(4.5 * r * δ^2 * N^2 * log 2) for all p ∈ validSU
  -- Wait: |U| ≤ 3 δ N ⇒ |U|.choose 2 ≤ |U|^2 / 2 ≤ 4.5 δ^2 N^2!
  -- And 4.5 + 1 < 8, leaving 2.5 r δ^2 N^2 ≥ 5 δ^2 N^2 >> 2 N + r log_2(N+1) + δ^2 N^2!!
  have hfinal_sum : ∑ p ∈ validSU,
      ((2 : ℝ) ^ (r * (p.2.card.choose 2)) * ((N + 1 : ℕ) : ℝ) ^ r *
        Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2))) ≤
      Real.exp (-((deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2)) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hchoose_ub : ∀ p ∈ validSU,
        (2 : ℝ) ^ (r * (p.2.card.choose 2)) ≤
        Real.exp (5 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2) := by
      intro p hp
      have hU3 : (p.2.card : ℝ) ≤ 3 * deltaVal r * (N : ℝ) := (Finset.mem_filter.mp hp).2.2.2.2
      have hch : (p.2.card.choose 2 : ℝ) ≤ (p.2.card : ℝ) ^ 2 / 2 := by
        rw [Nat.choose_two_right]
        have hnat : p.2.card * (p.2.card - 1) / 2 * 2 ≤ p.2.card * p.2.card := by
          calc
            p.2.card * (p.2.card - 1) / 2 * 2 ≤ p.2.card * (p.2.card - 1) := Nat.div_mul_le_self _ 2
            _ ≤ p.2.card * p.2.card := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
        have hR : ((p.2.card * (p.2.card - 1) / 2 : ℕ) : ℝ) * 2 ≤ (p.2.card : ℝ) ^ 2 := by
          have : ((p.2.card * (p.2.card - 1) / 2 * 2 : ℕ) : ℝ) ≤ ((p.2.card * p.2.card : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast at this; linarith
        linarith
      have h2eq : (2 : ℝ) ^ (r * p.2.card.choose 2) =
          Real.exp ((r : ℝ) * (p.2.card.choose 2 : ℝ) * Real.log 2) := by
        rw [show (r : ℝ) * (p.2.card.choose 2 : ℝ) * Real.log 2 =
          ((r * p.2.card.choose 2 : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h2eq]
      refine Real.exp_le_exp.mpr ?_
      have hsq : (p.2.card : ℝ) ^ 2 / 2 ≤ 5 * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 := by
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hU3 2
        have hrew : (3 * deltaVal r * (N : ℝ)) ^ 2 = 9 * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 := by ring
        have hnn := mul_nonneg (sq_nonneg (deltaVal r)) (sq_nonneg (N : ℝ))
        linarith only [hpow, hrew, hnn]
      have hmul1 : (r : ℝ) * (p.2.card.choose 2 : ℝ) ≤ (r : ℝ) * (5 * (deltaVal r) ^ 2 * (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (le_trans hch hsq) hr_pos.le
      have hmul2 := mul_le_mul_of_nonneg_right hmul1 hlog2_pos.le
      linarith only [hmul2]
    have hcard_validSU : (validSU.card : ℝ) ≤ (2 : ℝ) ^ (2 * N) := by
      have hnat : validSU.card ≤ 2 ^ (2 * N) := by
        calc
          validSU.card ≤ ((Finset.univ : Finset (Finset V)) ×ˢ (Finset.univ : Finset (Finset V))).card :=
            Finset.card_filter_le _ _
          _ = 2 ^ N * 2 ^ N := by simp [Fintype.card_finset, N]
          _ = 2 ^ (2 * N) := by rw [← pow_add, two_mul]
      exact_mod_cast hnat
    have hNr_ub : ((N + 1 : ℕ) : ℝ) ^ r ≤ (2 : ℝ) ^ (r * N) := by
      have h1 : ((N + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ N := by
        have hN4 : 4 ≤ N := by
          have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ 600 := by
            calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
              _ ≤ (2 : ℝ) ^ 600 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          have : (4 : ℝ) ≤ (N : ℝ) := le_trans h4_le
            (le_trans (pow_le_pow_left₀ (by norm_num) hr2 600) hN_ge_600)
          exact_mod_cast this
        have h2 : N + 1 ≤ 2 ^ N := by
          have := nat_le_two_pow (N - 1)
          have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
            rw [← pow_succ']; congr 1; omega
          omega
        exact_mod_cast h2
      calc
        ((N + 1 : ℕ) : ℝ) ^ r ≤ ((2 : ℝ) ^ N) ^ r := pow_le_pow_left₀ (by positivity) h1 r
        _ = (2 : ℝ) ^ (r * N) := by rw [← pow_mul, mul_comm]
    calc
      ∑ p ∈ validSU, ((2 : ℝ) ^ (r * p.2.card.choose 2) * ((N + 1 : ℕ) : ℝ) ^ r *
          Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2)))
          ≤ ∑ _p ∈ validSU, (Real.exp (5 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2) *
              (2 : ℝ) ^ (r * N) *
              Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2))) :=
            Finset.sum_le_sum fun p hp =>
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hchoose_ub p hp) hNr_ub (by positivity) (Real.exp_pos _).le)
                (Real.exp_pos _).le
      _ = (validSU.card : ℝ) *
            (Real.exp (5 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2) *
              (2 : ℝ) ^ (r * N) *
              Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2))) := by
            simp [nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (2 * N) *
            (Real.exp (5 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2) *
              (2 : ℝ) ^ (r * N) *
              Real.exp (-(8 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2))) :=
            mul_le_mul_of_nonneg_right hcard_validSU (by positivity)
      _ = Real.exp (((2 * (N : ℝ) + (r : ℝ) * (N : ℝ)) -
            3 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2) * Real.log 2) := by
            have h2a : (2 : ℝ) ^ (2 * N) = Real.exp (2 * (N : ℝ) * Real.log 2) := by
              rw [show 2 * (N : ℝ) * Real.log 2 = ((2 * N : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
                Real.exp_nat_mul, Real.exp_log (by norm_num)]
            have h2b : (2 : ℝ) ^ (r * N) = Real.exp ((r : ℝ) * (N : ℝ) * Real.log 2) := by
              rw [show (r : ℝ) * (N : ℝ) * Real.log 2 = ((r * N : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
                Real.exp_nat_mul, Real.exp_log (by norm_num)]
            rw [h2a, h2b]
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
      _ ≤ Real.exp (-((deltaVal r) ^ 2 * (N : ℝ) ^ 2 * Real.log 2)) := by
            refine Real.exp_le_exp.mpr ?_
            -- Need 2 N + r N + δ^2 N^2 ≤ 3 r δ^2 N^2
            -- Since r ≥ 2, 3 r δ^2 N^2 - δ^2 N^2 ≥ 2 r δ^2 N^2, and 2 N + r N ≤ 2 r N ≤ 2 r δ^2 N^2
            -- because N ≥ r^600 ≥ r^102 = 1 / δ^2!
            have hδ2N : 1 ≤ (deltaVal r) ^ 2 * (N : ℝ) := by
              unfold deltaVal
              rw [one_div, inv_pow, ← pow_mul, inv_mul_eq_div, one_le_div (pow_pos hr_pos (51 * 2))]
              exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hN_ge_600
            have h1 : 2 * (N : ℝ) + (r : ℝ) * (N : ℝ) ≤ 2 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 := by
              have h1a : 2 * (N : ℝ) + (r : ℝ) * (N : ℝ) ≤ 2 * (r : ℝ) * (N : ℝ) := by
                nlinarith only [hr2, hNR_pos]
              have h1b : 2 * (r : ℝ) * (N : ℝ) * 1 ≤ 2 * (r : ℝ) * (N : ℝ) * ((deltaVal r) ^ 2 * (N : ℝ)) :=
                mul_le_mul_of_nonneg_left hδ2N (by positivity)
              linarith only [h1a, h1b, show 2 * (r : ℝ) * (N : ℝ) * ((deltaVal r) ^ 2 * (N : ℝ)) =
                2 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 by ring]
            have h2 : (deltaVal r) ^ 2 * (N : ℝ) ^ 2 ≤ (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 := by
              have := mul_le_mul_of_nonneg_right (by linarith only [hr2] : (1 : ℝ) ≤ (r : ℝ))
                (mul_nonneg (sq_nonneg (deltaVal r)) (sq_nonneg (N : ℝ)))
              linarith only [this]
            have hsum : (2 * (N : ℝ) + (r : ℝ) * (N : ℝ)) - 3 * (r : ℝ) * (deltaVal r) ^ 2 * (N : ℝ) ^ 2 ≤
                -((deltaVal r) ^ 2 * (N : ℝ) ^ 2) := by linarith only [h1, h2]
            have hmul := mul_le_mul_of_nonneg_right hsum hlog2_pos.le
            linarith only [hmul]
  exact le_trans hstep1 (le_trans hstep2 (le_trans (Finset.sum_le_sum hinner) hfinal_sum))

end InducedRamsey
