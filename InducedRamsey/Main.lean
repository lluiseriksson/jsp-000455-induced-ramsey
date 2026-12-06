import InducedRamsey.Defs
import InducedRamsey.GraphProb
import InducedRamsey.KeyLemma

/-!
# Exponential Upper Bound for Induced Ramsey Numbers (`JSP-000455` / Erdős 1975)

This file completes the proof of the main theorem of
Aragão–Campos–Dahia–Filipe–Marciano (2025), *An exponential upper bound for induced Ramsey numbers*
(`arXiv:2509.22629`), resolving Erdős's 1975 conjecture (`JSP-000455`):

- **Claim 2.7 (`exists_minimal_subevent`)**: Every `G ∈ ℬ(H; r)` contains an induced subgraph
  `G[W]` and a target tuple `H' = (H'_1, …, H'_r)` with `1 ≤ v(H'_i) ≤ k`,
  `|W| ≥ (δ / (8 r))^{r k - ∑ v(H'_i)} N`, and `G[W] ∈ ℬ(H') ∩ ℰ(s(H'))`.
- **Multicolor exponential bound (`induced_ramsey_multicolor`)**:
  For all `r ≥ 2`, `k ≥ 1`, and every graph `H` on `Fin k`, there exists a graph `G` on
  `N = r ^ (1500 * r * k)` vertices such that `IsInducedRamsey G H r` (equivalently
  `inducedRamseyNumber H r ≤ r ^ (1500 * r * k)`).
- **Two-color Erdős 1975 Conjecture (`induced_ramsey_two_color`, `erdos_induced_ramsey_conjecture`)**:
  For every `k ≥ 1` and every graph `H` on `Fin k`, `inducedRamseyNumber H 2 ≤ 2 ^ (3000 * k)`
  (and `∃ C : ℕ, ∀ k ≥ 1, ∀ H : SimpleGraph (Fin k), inducedRamseyNumber H 2 ≤ 2 ^ (C * k)`).
-/

open scoped BigOperators
open Finset

namespace InducedRamsey

/-! ### 1. Finite Enumeration of Bounded-Order Graphs -/

/-- Finite encoding of a simple graph on at most `k` vertices. -/
abbrev BoundedGraphCode (k : ℕ) := Σ n : Fin (k + 1), offDiagSym2 (Fin n.1) → Bool

/-- Decode a `BoundedGraphCode k` into a `FinGraph`. -/
noncomputable def decodeBoundedGraph {k : ℕ} (c : BoundedGraphCode k) : FinGraph :=
  ⟨c.1.1, simpleGraphEquiv.symm c.2⟩

/-- Encode any `FinGraph` with at most `k` vertices into a `BoundedGraphCode k`. -/
noncomputable def encodeBoundedGraph {k : ℕ} (F : FinGraph) (hF : F.1 ≤ k) : BoundedGraphCode k :=
  ⟨⟨F.1, Nat.lt_succ_of_le hF⟩, simpleGraphEquiv F.2⟩

lemma decode_encodeBoundedGraph {k : ℕ} (F : FinGraph) (hF : F.1 ≤ k) :
    decodeBoundedGraph (encodeBoundedGraph F hF) = F := by
  rcases F with ⟨n, G⟩
  unfold decodeBoundedGraph encodeBoundedGraph
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
  exact simpleGraphEquiv.left_inv G

lemma card_boundedGraphCode_le (k : ℕ) :
    Fintype.card (BoundedGraphCode k) ≤ (k + 1) * 2 ^ (k.choose 2) := by
  classical
  rw [Fintype.card_sigma]
  calc
    ∑ n : Fin (k + 1), Fintype.card (offDiagSym2 (Fin n.1) → Bool)
        = ∑ n : Fin (k + 1), 2 ^ (n.1.choose 2) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_offDiagSym2,
            Fintype.card_fin]
    _ ≤ ∑ _n : Fin (k + 1), 2 ^ (k.choose 2) := by
          refine Finset.sum_le_sum fun n _ => ?_
          exact Nat.pow_le_pow_right (by norm_num) (Nat.choose_le_choose 2 (Nat.lt_succ_iff.mp n.2))
    _ = (k + 1) * 2 ^ (k.choose 2) := by simp

/-! ### 2. Claim 2.7: Minimal Subevent Extraction -/

/-- Helper: transporting a bad event on a subset `W' ⊆ W` (inside `induceFinset G W`) to
`induceFinset G (W'.image Subtype.val)`. -/
lemma inBadEvent_induce_image {V : Type*} [Fintype V] [DecidableEq V]
    {k r : ℕ} {F : Fin r → FinGraph} (G : SimpleGraph V) (W : Finset V) (W' : Finset W)
    (hp : 0 < pVal k r)
    (hc : ∃ c : Sym2 W → Fin r, ∀ i : Fin r,
      ¬ IsJanson (inducedHypergraph
          (inducedCopies (F i).2 (colorSubgraph (induceFinset G W) c i) (induceFinset G W)) W')
          (pVal k r) (pVal k r * (W'.card : ℝ))) :
    InBadEvent k r F (induceFinset G (W'.image Subtype.val)) := by
  classical
  rcases hc with ⟨c, hnotJ⟩
  let W_V : Finset V := W'.image Subtype.val
  have hW_sub : W_V ⊆ W := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact u.2
  have hcard_eq : Fintype.card W_V = W'.card := by
    rw [Fintype.card_coe]
    exact Finset.card_image_of_injective _ Subtype.val_injective
  let emb : W_V ↪ W :=
    ⟨fun x => ⟨x.1, hW_sub x.2⟩, fun a b h => Subtype.ext (congrArg (Subtype.val : W → V) h)⟩
  let cV : Sym2 W_V → Fin r := fun e => c (e.map emb)
  refine ⟨cV, fun i hJ => hnotJ i ?_⟩
  rw [← hcard_eq]
  have hEq : (inducedCopies (F i).2 (colorSubgraph (induceFinset G W_V) cV i) (induceFinset G W_V)).image
      (Finset.image emb) =
      inducedHypergraph
        (inducedCopies (F i).2 (colorSubgraph (induceFinset G W) c i) (induceFinset G W)) W' := by
    ext L
    simp only [inducedHypergraph, inducedCopies, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨L₀, ⟨hcard, φ, hφimg, hφc, hφG⟩, rfl⟩
      refine ⟨⟨?_, φ.trans emb, ?_, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ emb.injective, hcard]
      · ext x; simp [← hφimg]
      · intro a b
        simpa [colorSubgraph, induceFinset, cV, emb, Sym2.map_mk] using hφc a b
      · intro a b
        simpa [induceFinset, emb] using hφG a b
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp x.2 with ⟨w, hwW', hwEq⟩
        have hEqw : (emb x) = w := Subtype.ext hwEq.symm
        rwa [hEqw]
    · rintro ⟨⟨hcard, φ, hφimg, hφc, hφG⟩, hLW'⟩
      have hφW' : ∀ j : Fin (F i).1, φ j ∈ W' := fun j =>
        hLW' (hφimg ▸ Finset.mem_image_of_mem φ (Finset.mem_univ j))
      let φ₀ : Fin (F i).1 ↪ W_V :=
        ⟨fun j => ⟨(φ j).1, Finset.mem_image_of_mem Subtype.val (hφW' j)⟩,
         fun a b h => φ.injective (Subtype.ext (congrArg (Subtype.val : W_V → V) h))⟩
      have hemb_φ₀ : ∀ j : Fin (F i).1, emb (φ₀ j) = φ j := fun j => Subtype.ext rfl
      refine ⟨Finset.univ.image φ₀, ⟨?_, φ₀, rfl, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_image_of_injective _ φ₀.injective, Finset.card_fin]
      · intro a b
        have := hφc a b
        simpa [colorSubgraph, induceFinset, cV, emb, φ₀, Sym2.map_mk] using this
      · intro a b
        have := hφG a b
        simpa [induceFinset, φ₀] using this
      · rw [Finset.image_image]
        simpa [Function.comp_def, hemb_φ₀] using hφimg
  rw [← hEq]
  exact (isJanson_map_embedding emb _ _ _ hp).mpr hJ

/-- **Claim 2.7 (`stmt:unionBoundOverKeyEvent`)** of Aragão–Campos–Dahia–Filipe–Marciano:
Every `G ∈ ℬ(H; r)` contains a large induced subgraph `G[W]` and a tuple `H' = (H'_1, …, H'_r)`
with `1 ≤ v(H'_i) ≤ k`, `|W| ≥ (δ / (8 r))^{r k - ∑ v(H'_i)} N`, and
`G[W] ∈ ℬ(H') ∩ ℰ(s(H'))`. -/
lemma exists_minimal_subevent {N k r : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hN_pos : 0 < N)
    (H : SimpleGraph (Fin k)) (G : SimpleGraph (Fin N))
    (hB : InBadEvent k r (fun _ => ⟨k, H⟩) G) :
    ∃ (H' : Fin r → FinGraph) (W : Finset (Fin N)),
      (∀ i : Fin r, 1 ≤ (H' i).1 ∧ (H' i).1 ≤ k) ∧
      (deltaVal r / (8 * (r : ℝ))) ^ (r * k - ∑ i : Fin r, (H' i).1) * (N : ℝ) ≤ (W.card : ℝ) ∧
      InBadEvent k r H' (induceFinset G W) ∧
      InMainEvent k r (fun i => (H' i).1) (induceFinset G W) := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < pVal k r := by unfold pVal; positivity
  have hδ8r_pos : 0 < deltaVal r / (8 * (r : ℝ)) := by unfold deltaVal; positivity
  let Valid (t : ℕ) : Prop :=
    ∃ (H' : Fin r → FinGraph) (W : Finset (Fin N)),
      (∀ i : Fin r, 1 ≤ (H' i).1 ∧ (H' i).1 ≤ k) ∧
      (∑ i : Fin r, (H' i).1) = t ∧
      (deltaVal r / (8 * (r : ℝ))) ^ (r * k - t) * (N : ℝ) ≤ (W.card : ℝ) ∧
      InBadEvent k r H' (induceFinset G W)
  have hex_init : ∃ t : ℕ, Valid t := by
    refine ⟨r * k, fun _ => ⟨k, H⟩, Finset.univ, fun _ => ⟨hk, le_rfl⟩, ?_, ?_, ?_⟩
    · simp
    · simp
    · -- G and induceFinset G Finset.univ are isomorphic via Equiv.Set.univ
      rcases hB with ⟨c, hc⟩
      let e : Fin N ↪ (Finset.univ : Finset (Fin N)) :=
        ⟨fun x => ⟨x, Finset.mem_univ x⟩, fun a b h => congrArg Subtype.val h⟩
      let cU : Sym2 (Finset.univ : Finset (Fin N)) → Fin r := fun s => c (s.map Subtype.val)
      refine ⟨cU, fun i hJ => hc i ?_⟩
      have hcard_u : Fintype.card (Finset.univ : Finset (Fin N)) = Fintype.card (Fin N) := by
        simp
      rw [hcard_u] at hJ
      have hEq : (inducedCopies H (colorSubgraph G c i) G).image (Finset.image e) =
          inducedCopies H (colorSubgraph (induceFinset G Finset.univ) cU i)
            (induceFinset G Finset.univ) := by
        ext L
        simp only [inducedCopies, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨L₀, ⟨hcard, φ, hφimg, hφc, hφG⟩, rfl⟩
          refine ⟨?_, φ.trans e, ?_, ?_, ?_⟩
          · rw [Finset.card_image_of_injective _ e.injective, hcard]
          · ext x; simp [← hφimg]
          · intro a b; simpa [colorSubgraph, induceFinset, cU, e, Sym2.map_mk] using hφc a b
          · intro a b; simpa [induceFinset, e] using hφG a b
        · rintro ⟨hcard, φ, hφimg, hφc, hφG⟩
          let φ₀ : Fin k ↪ Fin N := φ.trans ⟨Subtype.val, Subtype.val_injective⟩
          refine ⟨Finset.univ.image φ₀, ⟨?_, φ₀, rfl, ?_, ?_⟩, ?_⟩
          · rw [Finset.card_image_of_injective _ φ₀.injective, Finset.card_fin]
          · intro a b; simpa [colorSubgraph, induceFinset, cU, φ₀, Sym2.map_mk] using hφc a b
          · intro a b; simpa [induceFinset, φ₀] using hφG a b
          · rw [Finset.image_image]
            have hcomp : (fun x : Fin k => e (φ₀ x)) = φ := by
              funext x; exact Subtype.ext rfl
            simpa [Function.comp_def, hcomp] using hφimg
      exact (isJanson_map_embedding e _ _ _ hp_pos).mp (hEq.symm ▸ hJ)
  let t0 := Nat.find hex_init
  have ht0_valid : Valid t0 := Nat.find_spec hex_init
  have ht0_min : ∀ t' < t0, ¬ Valid t' := fun t' hlt => Nat.find_min hex_init hlt
  rcases ht0_valid with ⟨H', W, hH'b, ht0_eq, hWcard, hBW⟩
  refine ⟨H', W, hH'b, ht0_eq ▸ hWcard, hBW, ?_⟩
  -- Prove InMainEvent k r (fun i => (H' i).1) (induceFinset G W) by contradiction against minimality of t0
  by_contra hnotE
  unfold InMainEvent at hnotE
  push Not at hnotE
  rcases hnotE with ⟨F, hFle, hFsum, W', hW'card, c, hc_notJ⟩
  have hW_pos : 0 < Fintype.card W := by
    rw [Fintype.card_coe]
    have hposR : (0 : ℝ) < (W.card : ℝ) :=
      lt_of_lt_of_le (mul_pos (pow_pos hδ8r_pos _) (Nat.cast_pos.mpr hN_pos)) hWcard
    exact_mod_cast hposR
  -- Every H'_i has ≥ 2 vertices (otherwise not_inBadEvent_of_exists_card_one contradicts hBW)
  have hH'ge2 : ∀ i : Fin r, 2 ≤ (H' i).1 := by
    intro i
    by_contra hlt2
    have heq1 : (H' i).1 = 1 := by have := (hH'b i).1; omega
    exact not_inBadEvent_of_exists_card_one hW_pos hk (by omega) ⟨i, heq1⟩ hBW
  -- Hence every F_i has 1 ≤ (F i).1 ≤ k!
  have hFb : ∀ i : Fin r, 1 ≤ (F i).1 ∧ (F i).1 ≤ k := by
    intro i
    refine ⟨?_, le_trans (hFle i) (hH'b i).2⟩
    by_contra hlt1
    have hF0 : (F i).1 = 0 := by omega
    have hsum_erase : ∑ j ∈ Finset.univ.erase i, (F j).1 ≤
        ∑ j ∈ Finset.univ.erase i, (H' j).1 :=
      Finset.sum_le_sum fun j _ => hFle j
    have hsF : ∑ j : Fin r, (F j).1 = (F i).1 + ∑ j ∈ Finset.univ.erase i, (F j).1 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hsH : ∑ j : Fin r, (H' j).1 = (H' i).1 + ∑ j ∈ Finset.univ.erase i, (H' j).1 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hi2 := hH'ge2 i
    omega
  -- Check t' = ∑ (F i).1 < t0
  let t' := ∑ i : Fin r, (F i).1
  have ht'_lt : t' < t0 := by dsimp [t']; omega
  have ht0_le_rk : t0 ≤ r * k := by
    rw [← ht0_eq]
    calc
      ∑ i : Fin r, (H' i).1 ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => (hH'b i).2
      _ = r * k := by simp
  let W_V : Finset (Fin N) := W'.image Subtype.val
  have hWV_card : W_V.card = W'.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hWV_ge : (deltaVal r / (8 * (r : ℝ))) ^ (r * k - t') * (N : ℝ) ≤ (W_V.card : ℝ) := by
    rw [hWV_card]
    have hsub_eq : r * k - t' = (r * k - t0) + 1 := by omega
    rw [hsub_eq, pow_succ']
    have hW'card' : deltaVal r / (8 * (r : ℝ)) * (W.card : ℝ) ≤ (W'.card : ℝ) := by
      simpa [Fintype.card_coe] using hW'card
    calc
      (deltaVal r / (8 * (r : ℝ))) * (deltaVal r / (8 * (r : ℝ))) ^ (r * k - t0) * (N : ℝ)
          = (deltaVal r / (8 * (r : ℝ))) *
            ((deltaVal r / (8 * (r : ℝ))) ^ (r * k - t0) * (N : ℝ)) := by ring
      _ ≤ (deltaVal r / (8 * (r : ℝ))) * (W.card : ℝ) :=
            mul_le_mul_of_nonneg_left hWcard hδ8r_pos.le
      _ ≤ (W'.card : ℝ) := hW'card'
  have hBF : InBadEvent k r F (induceFinset G W_V) :=
    inBadEvent_induce_image G W W' hp_pos ⟨c, hc_notJ⟩
  exact ht0_min t' ht'_lt ⟨F, W_V, hFb, rfl, hWV_ge, hBF⟩

/-! ### 3. Main Theorems: Multicolor and Two-Color Exponential Bounds -/

/-- Auxiliary elementary bound: for `r ≥ 2`, `k ≥ 1`, `N = r ^ (1500 * r * k)`, we have
`r * k + r * k ^ 2 + N < δ^{6 r k} * N ^ 2`. -/
lemma main_exponent_bound {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    let N : ℕ := r ^ (1500 * r * k)
    ((r * k + r * k ^ 2 + N : ℕ) : ℝ) < (deltaVal r) ^ (6 * r * k) * (N : ℝ) ^ 2 := by
  intro N
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hN_cast : (N : ℝ) = (r : ℝ) ^ (1500 * r * k) := by dsimp [N]; push_cast; rfl
  -- Step 1: Show δ^{6 r k} * N ≥ 4
  have hδN_ge4 : (4 : ℝ) ≤ (deltaVal r) ^ (6 * r * k) * (N : ℝ) := by
    unfold deltaVal
    rw [one_div, inv_pow, ← pow_mul, hN_cast, inv_mul_eq_div, le_div_iff₀ (pow_pos hr_pos _)]
    have h4 : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have hexp : 2 + 51 * (6 * r * k) ≤ 1500 * r * k := by
      have hrk : 2 ≤ r * k := by nlinarith
      nlinarith
    calc
      4 * (r : ℝ) ^ (51 * (6 * r * k)) ≤ (r : ℝ) ^ 2 * (r : ℝ) ^ (51 * (6 * r * k)) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (r : ℝ) ^ (2 + 51 * (6 * r * k)) := (pow_add _ _ _).symm
      _ ≤ (r : ℝ) ^ (1500 * r * k) := pow_le_pow_right₀ (by linarith) hexp
  -- Step 2: Show r * k + r * k^2 ≤ 2 * N (in fact ≤ N)
  have hrk_le_N : r * k + r * k ^ 2 ≤ N := by
    have h2rk : r * k ≤ 2 ^ (r * k) := nat_le_two_pow (r * k)
    have h2k : k ≤ 2 ^ k := nat_le_two_pow k
    have hprod : r * k ^ 2 ≤ 2 ^ (r * k + k) := by
      rw [pow_add]
      calc
        r * k ^ 2 = (r * k) * k := by ring
        _ ≤ 2 ^ (r * k) * 2 ^ k := Nat.mul_le_mul h2rk h2k
    have hsum : r * k + r * k ^ 2 ≤ 2 ^ (r * k + k + 1) := by
      have hpow : 2 ^ (r * k + k + 1) = 2 * 2 ^ (r * k + k) := pow_succ' 2 (r * k + k)
      have hle : 2 ^ (r * k) ≤ 2 ^ (r * k + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      linarith
    calc
      r * k + r * k ^ 2 ≤ 2 ^ (r * k + k + 1) := hsum
      _ ≤ r ^ (r * k + k + 1) := Nat.pow_le_pow_left hr _
      _ ≤ r ^ (1500 * r * k) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hrk_le_NR : ((r * k + r * k ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hrk_le_N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_cast]; positivity
  push_cast at hrk_le_NR ⊢
  nlinarith

/-- **Main Multicolor Theorem (`stmt:multicolour` of `arXiv:2509.22629`)**:
For every `r ≥ 2`, `k ≥ 1`, and graph `H` on `Fin k`, there exists a host graph `G` on
`N = r ^ (1500 * r * k)` vertices such that `IsInducedRamsey G H r`. -/
theorem induced_ramsey_multicolor (r k : ℕ) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (H : SimpleGraph (Fin k)) :
    ∃ G : SimpleGraph (Fin (r ^ (1500 * r * k))), IsInducedRamsey G H r := by
  classical
  let N : ℕ := r ^ (1500 * r * k)
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : 0 < N := pow_pos (by omega) _
  have hN_cast : (N : ℝ) = (r : ℝ) ^ (1500 * r * k) := by dsimp [N]; push_cast; rfl
  have hp_pos : 0 < pVal k r := by unfold pVal; positivity
  have hδ_pos : 0 < deltaVal r := by unfold deltaVal; positivity
  have hδ_le1 : deltaVal r ≤ 1 := by
    unfold deltaVal
    rw [div_le_one (pow_pos hr_pos 51)]
    exact one_le_pow₀ (by linarith)
  have hδ_sq_le : (deltaVal r) ^ 2 ≤ deltaVal r / (8 * (r : ℝ)) := by
    unfold deltaVal
    rw [div_pow, one_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h8r : 8 * (r : ℝ) ≤ (r : ℝ) ^ 4 := by
      have : (8 : ℝ) ≤ (r : ℝ) ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr2 3)
      have h4 : (r : ℝ) ^ 4 = (r : ℝ) ^ 3 * (r : ℝ) := by ring
      nlinarith
    have hr4 : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 51 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith [pow_pos hr_pos 51]
  -- Index set for the union bound: all Hcode : Fin r → BoundedGraphCode k with 1 ≤ v(H_i)
  -- and all W : Finset (Fin N) with |W| ≥ δ^{2 r k} N
  let validH : Finset (Fin r → BoundedGraphCode k) :=
    Finset.univ.filter fun hc => ∀ i : Fin r, 1 ≤ (hc i).1.1
  let validW : Finset (Finset (Fin N)) :=
    Finset.univ.filter fun W => (deltaVal r) ^ (2 * r * k) * (N : ℝ) ≤ (W.card : ℝ)
  let idx := validH ×ˢ validW
  -- Step 1: Cover InBadEvent by idx using Claim 2.7 (exists_minimal_subevent)
  have hcover : ∀ G : SimpleGraph (Fin N),
      InBadEvent k r (fun _ => ⟨k, H⟩) G →
      ∃ p ∈ idx,
        InBadEvent k r (fun i => decodeBoundedGraph (p.1 i)) (induceFinset G p.2) ∧
        InMainEvent k r (fun i => (decodeBoundedGraph (p.1 i)).1) (induceFinset G p.2) := by
    intro G hBG
    obtain ⟨H', W, hH'b, hWcard, hBW, hEW⟩ := exists_minimal_subevent hr hk hN_pos H G hBG
    let hc : Fin r → BoundedGraphCode k := fun i => encodeBoundedGraph (H' i) (hH'b i).2
    have hdec : (fun i => decodeBoundedGraph (hc i)) = H' := by
      funext i; exact decode_encodeBoundedGraph (H' i) (hH'b i).2
    have hhc_mem : hc ∈ validH :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ hc, fun i => (hH'b i).1⟩
    have hW_mem : W ∈ validW := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ W, ?_⟩
      have hsum_le : ∑ i : Fin r, (H' i).1 ≤ r * k := by
        calc
          ∑ i : Fin r, (H' i).1 ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => (hH'b i).2
          _ = r * k := by simp
      have hpow_ge : (deltaVal r) ^ (2 * r * k) ≤
          (deltaVal r / (8 * (r : ℝ))) ^ (r * k - ∑ i : Fin r, (H' i).1) := by
        calc
          (deltaVal r) ^ (2 * r * k)
              = ((deltaVal r) ^ 2) ^ (r * k) := by rw [← pow_mul]; ring_nf
          _ ≤ ((deltaVal r) ^ 2) ^ (r * k - ∑ i : Fin r, (H' i).1) :=
                pow_le_pow_of_le_one (sq_nonneg _)
                  (by nlinarith [hδ_pos, hδ_le1]) (Nat.sub_le _ _)
          _ ≤ (deltaVal r / (8 * (r : ℝ))) ^ (r * k - ∑ i : Fin r, (H' i).1) :=
                pow_le_pow_left₀ (sq_nonneg _) hδ_sq_le _
      exact le_trans (mul_le_mul_of_nonneg_right hpow_ge (Nat.cast_nonneg N)) hWcard
    refine ⟨(hc, W), Finset.mem_product.mpr ⟨hhc_mem, hW_mem⟩, ?_, ?_⟩
    · rwa [hdec]
    · have hdec1 : (fun i => (decodeBoundedGraph (hc i)).1) = fun i => (H' i).1 := by
        funext i; exact congrArg Sigma.fst (congrFun hdec i)
      rwa [hdec1]
  -- Step 2: Apply graphProb_exists_le + graphProb_induce + key_lemma
  have hprob_ub : graphProb (InBadEvent (V := Fin N) k r (fun _ => ⟨k, H⟩)) ≤
      ∑ p ∈ idx, Real.exp (-((deltaVal r) ^ (6 * r * k) * (N : ℝ) ^ 2 * Real.log 2)) := by
    have h1 := graphProb_mono (V := Fin N) hcover
    have h2 := graphProb_exists_le (V := Fin N) idx fun p G =>
      InBadEvent k r (fun i => decodeBoundedGraph (p.1 i)) (induceFinset G p.2) ∧
      InMainEvent k r (fun i => (decodeBoundedGraph (p.1 i)).1) (induceFinset G p.2)
    refine le_trans (le_trans h1 h2) (Finset.sum_le_sum fun p hp => ?_)
    rcases Finset.mem_product.mp hp with ⟨hpH, hpW⟩
    have hHpos : ∀ i : Fin r, 1 ≤ (decodeBoundedGraph (p.1 i)).1 :=
      (Finset.mem_filter.mp hpH).2
    have hHle : ∀ i : Fin r, (decodeBoundedGraph (p.1 i)).1 ≤ k := fun i =>
      Nat.lt_succ_iff.mp (p.1 i).1.2
    have hWge : (deltaVal r) ^ (2 * r * k) * (N : ℝ) ≤ (p.2.card : ℝ) :=
      (Finset.mem_filter.mp hpW).2
    -- Check key_lemma size condition: r^{C(k + t)} ≤ |W|
    have hW_key : (r : ℝ) ^ (Cparam * (k + ∑ i : Fin r, (decodeBoundedGraph (p.1 i)).1)) ≤
        (Fintype.card p.2 : ℝ) := by
      rw [Fintype.card_coe]
      refine le_trans ?_ hWge
      have ht_le : ∑ i : Fin r, (decodeBoundedGraph (p.1 i)).1 ≤ r * k := by
        calc
          ∑ i : Fin r, (decodeBoundedGraph (p.1 i)).1 ≤ ∑ _i : Fin r, k :=
            Finset.sum_le_sum fun i _ => hHle i
          _ = r * k := by simp
      have hexp : Cparam * (k + ∑ i : Fin r, (decodeBoundedGraph (p.1 i)).1) + 51 * (2 * r * k) ≤
          1500 * r * k := by
        unfold Cparam
        have hrk : k ≤ r * k := Nat.le_mul_of_pos_left k (by omega)
        nlinarith
      unfold deltaVal
      rw [one_div, inv_pow, ← pow_mul, hN_cast, inv_mul_eq_div, le_div_iff₀ (pow_pos hr_pos _),
        ← pow_add]
      exact pow_le_pow_right₀ (by linarith) hexp
    rw [graphProb_induce p.2 (fun GW =>
      InBadEvent k r (fun i => decodeBoundedGraph (p.1 i)) GW ∧
      InMainEvent k r (fun i => (decodeBoundedGraph (p.1 i)).1) GW)]
    have hkey := key_lemma (V := p.2) hr hk hHpos hHle hW_key
    refine le_trans hkey (Real.exp_le_exp.mpr ?_)
    rw [Fintype.card_coe]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hW2 : (deltaVal r) ^ (4 * r * k) * (N : ℝ) ^ 2 ≤ (p.2.card : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hWge 2
      have hpow : ((deltaVal r) ^ (2 * r * k) * (N : ℝ)) ^ 2 =
          (deltaVal r) ^ (4 * r * k) * (N : ℝ) ^ 2 := by
        rw [mul_pow, ← pow_mul]; congr 2; ring
      linarith
    have hδ6_le : (deltaVal r) ^ (6 * r * k) ≤ (deltaVal r) ^ (4 * r * k + 2) := by
      refine pow_le_pow_of_le_one hδ_pos.le hδ_le1 ?_
      have : 2 ≤ r * k := by nlinarith
      nlinarith
    have hprod : (deltaVal r) ^ (6 * r * k) * (N : ℝ) ^ 2 ≤ (deltaVal r) ^ 2 * (p.2.card : ℝ) ^ 2 := by
      calc
        (deltaVal r) ^ (6 * r * k) * (N : ℝ) ^ 2
            ≤ (deltaVal r) ^ (4 * r * k + 2) * (N : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hδ6_le (sq_nonneg _)
        _ = (deltaVal r) ^ 2 * ((deltaVal r) ^ (4 * r * k) * (N : ℝ) ^ 2) := by
              rw [pow_add]; ring
        _ ≤ (deltaVal r) ^ 2 * (p.2.card : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hW2 (sq_nonneg _)
    nlinarith
  -- Step 3: Show the sum is < 1
  have hprob_lt1 : graphProb (InBadEvent (V := Fin N) k r (fun _ => ⟨k, H⟩)) < 1 := by
    have hcard_idx : idx.card ≤ 2 ^ (r * k + r * k ^ 2 + N) := by
      have hHcard : validH.card ≤ 2 ^ (r * k + r * k ^ 2) := by
        have hk1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
        have hch : k.choose 2 ≤ k ^ 2 := by
          rw [Nat.choose_two_right]
          exact le_trans (Nat.div_le_self _ 2) (by rw [sq]; exact Nat.mul_le_mul_left k (Nat.sub_le k 1))
        calc
          validH.card ≤ Fintype.card (Fin r → BoundedGraphCode k) := by
            simpa [Finset.card_univ] using Finset.card_filter_le (Finset.univ : Finset (Fin r → BoundedGraphCode k)) _
          _ = (Fintype.card (BoundedGraphCode k)) ^ r := by rw [Fintype.card_fun, Fintype.card_fin]
          _ ≤ ((k + 1) * 2 ^ (k.choose 2)) ^ r := Nat.pow_le_pow_left (card_boundedGraphCode_le k) r
          _ ≤ (2 ^ k * 2 ^ (k ^ 2)) ^ r :=
                Nat.pow_le_pow_left (Nat.mul_le_mul hk1 (Nat.pow_le_pow_right (by norm_num) hch)) r
          _ = (2 ^ (k + k ^ 2)) ^ r := by rw [← pow_add]
          _ = 2 ^ (r * k + r * k ^ 2) := by rw [← pow_mul]; congr 1; ring
      have hWcard : validW.card ≤ 2 ^ N := by
        calc
          validW.card ≤ (Finset.univ : Finset (Finset (Fin N))).card := Finset.card_filter_le _ _
          _ = 2 ^ N := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      calc
        idx.card = validH.card * validW.card := Finset.card_product _ _
        _ ≤ 2 ^ (r * k + r * k ^ 2) * 2 ^ N := Nat.mul_le_mul hHcard hWcard
        _ = 2 ^ (r * k + r * k ^ 2 + N) := (pow_add 2 _ _).symm
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2eq : (2 : ℝ) ^ (r * k + r * k ^ 2 + N) =
        Real.exp (((r * k + r * k ^ 2 + N : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hexp_lt : ((r * k + r * k ^ 2 + N : ℕ) : ℝ) <
        (deltaVal r) ^ (6 * r * k) * (N : ℝ) ^ 2 := main_exponent_bound hr hk
    calc
      graphProb (InBadEvent (V := Fin N) k r (fun _ => ⟨k, H⟩))
          ≤ ∑ _p ∈ idx, Real.exp (-((deltaVal r) ^ (6 * r * k) * (N : ℝ) ^ 2 * Real.log 2)) := hprob_ub
      _ = (idx.card : ℝ) * Real.exp (-((deltaVal r) ^ (6 * r * k) * (N : ℝ) ^ 2 * Real.log 2)) := by
            simp [nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (r * k + r * k ^ 2 + N) *
            Real.exp (-((deltaVal r) ^ (6 * r * k) * (N : ℝ) ^ 2 * Real.log 2)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_idx) (Real.exp_pos _).le
      _ = Real.exp ((((r * k + r * k ^ 2 + N : ℕ) : ℝ) -
            (deltaVal r) ^ (6 * r * k) * (N : ℝ) ^ 2) * Real.log 2) := by
            rw [h2eq, ← Real.exp_add]; congr 1; ring
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hexp_lt) hlog2_pos)
      _ = 1 := Real.exp_zero
  -- Step 4: Extract G with ¬ InBadEvent and deduce IsInducedRamsey G H r!
  obtain ⟨G, hnotBad⟩ := exists_graph_of_graphProb_lt_one hprob_lt1
  refine ⟨G, fun c => ?_⟩
  have hex_i : ∃ i : Fin r,
      IsJanson (inducedCopies H (colorSubgraph G c i) G)
        (pVal k r) (pVal k r * (Fintype.card (Fin N) : ℝ)) := by
    by_contra hall
    push Not at hall
    exact hnotBad ⟨c, hall⟩
  rcases hex_i with ⟨i, hiJ⟩
  have hR_pos : 0 < pVal k r * (Fintype.card (Fin N) : ℝ) := by
    rw [Fintype.card_fin]; positivity
  obtain ⟨ν, _, hmass, _⟩ := isJanson_normalised hp_pos hR_pos one_pos hiJ
  have hne : (inducedCopies H (colorSubgraph G c i) G).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hmass
    simp [edgeMass] at hmass
  rcases hne with ⟨L, hL⟩
  rcases (Finset.mem_filter.mp hL).2 with ⟨_, f, _, hf_col, hf_G⟩
  exact ⟨i, f, hf_G, fun u v huv => ((hf_col u v).mp huv).2⟩

/-- Explicit upper bound on `inducedRamseyNumber H r` for all `r ≥ 2`, `k ≥ 1`. -/
theorem inducedRamseyNumber_le_multicolor (r k : ℕ) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (H : SimpleGraph (Fin k)) :
    inducedRamseyNumber H r ≤ r ^ (1500 * r * k) :=
  Nat.sInf_le (induced_ramsey_multicolor r k hr hk H)

/-- **Two-Color Exponential Bound (`JSP-000455`, Erdős 1975 Conjecture)**:
For every `k ≥ 1` and every graph `H` on `Fin k`, there is a host graph `G` on `2 ^ (3000 * k)`
vertices satisfying `IsInducedRamsey G H 2`. -/
theorem induced_ramsey_two_color (k : ℕ) (hk : 1 ≤ k) (H : SimpleGraph (Fin k)) :
    ∃ G : SimpleGraph (Fin (2 ^ (3000 * k))), IsInducedRamsey G H 2 := by
  simpa [show 1500 * 2 * k = 3000 * k by ring] using induced_ramsey_multicolor 2 k le_rfl hk H

/-- Two-color `inducedRamseyNumber` bound: `R_ind(H) ≤ 2 ^ (3000 * k)`. -/
theorem inducedRamseyNumber_two_color_le (k : ℕ) (hk : 1 ≤ k) (H : SimpleGraph (Fin k)) :
    inducedRamseyNumber H 2 ≤ 2 ^ (3000 * k) :=
  Nat.sInf_le (induced_ramsey_two_color k hk H)

/-- Edge-coloring formulation (`G.edgeSet → Fin 2`) of Erdős's 1975 Induced Ramsey Conjecture. -/
theorem erdos_induced_ramsey_conjecture :
    ∃ C : ℕ, ∀ (k : ℕ), 1 ≤ k → ∀ (H : SimpleGraph (Fin k)),
      ∃ (N : ℕ), N ≤ 2 ^ (C * k) ∧
        ∃ G : SimpleGraph (Fin N), IsInducedRamseyEdge G H 2 := by
  refine ⟨3000, fun k hk H => ?_⟩
  obtain ⟨G, hG⟩ := induced_ramsey_two_color k hk H
  exact ⟨2 ^ (3000 * k), le_rfl, G, (isInducedRamsey_iff_edge G H (by norm_num)).mp hG⟩

end InducedRamsey
