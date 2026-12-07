module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Mathijs Fraaije,
   "Tropical sampling from Feynman measures", arXiv:2504.09613 (v2),
   https://arxiv.org/abs/2504.09613, DOI: https://doi.org/10.1016/j.cpc.2025.109846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09613.WeightBounds
public import Papers.arxiv_2504_09613.KruskalTropical
public import Papers.arxiv_2504_09613.TropicalFlattening
public import Papers.arxiv_2504_09613.ProjectiveSimplex
public import Papers.arxiv_2504_09613.SchwingerKernel
public import TauCeti.Probability.Distributions.Uniform.Basic

import Papers.arxiv_2504_09613.SchwingerParametrization
import Papers.arxiv_2504_09613.PropagatorPositivity
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tropical Probability Measure, Step-1 Sampler Equivalence, and Schwinger Bridge

Defines the normalized tropical probability measure `tropMeasure` (`μ^tr`) on the open simplex
(`Sec 2.3, 2.6`, `App A`, `feynsamp.tex:148-168, 363-376, 1071-1256`), proves `I^tr = J(G)`
via sector decomposition, Kruskal tropicalization, and flattening, establishes exact equality with
the pushed-forward Step-1 permutahedron sampler `step1SamplerMeasure`, and bridges to the
Schwinger-simplex representation under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2504.09613».openSimplex_eq_unitOpenSimplex`,
  `Papers.«arxiv-2504.09613».simplexLift_eq_unitSimplexLift`,
  `Papers.«arxiv-2504.09613».edgeExtend`,
  `Papers.«arxiv-2504.09613».firstSymanzikTrop_eq_tropFirstSymanzikPoly`,
  `Papers.«arxiv-2504.09613».secondSymanzikTrop_eq_tropSecondSymanzikPoly`,
  `Papers.«arxiv-2504.09613».symanzikTropQuot_eq_tropV`.
- `Papers.«arxiv-2504.09613».permSimplex`, `Papers.«arxiv-2504.09613».lintegral_openSimplex_perm`,
  `Papers.«arxiv-2504.09613».tropSimplexSector`,
  `Papers.«arxiv-2504.09613».lintegral_openSimplex_eq_sum_tropSimplexSector`.
- `Papers.«arxiv-2504.09613».tropEdgeDensity`, `Papers.«arxiv-2504.09613».tropSimplexDensity`,
  `Papers.«arxiv-2504.09613».lintegral_tropSimplexSector_tropSimplexDensity`,
  `Papers.«arxiv-2504.09613».lintegral_openSimplex_tropSimplexDensity_eq_heppBound`.
- `Papers.«arxiv-2504.09613».tropMeasure`,
  `Papers.«arxiv-2504.09613».isProbabilityMeasure_tropMeasure`,
  `Papers.«arxiv-2504.09613».sectorOmegaVec`, `Papers.«arxiv-2504.09613».step1SamplerMap`,
  `Papers.«arxiv-2504.09613».step1SamplerMeasure`,
  `Papers.«arxiv-2504.09613».step1SamplerMeasure_eq_tropMeasure`,
  `Papers.«arxiv-2504.09613».feynmanIntegralENNReal_eq_tropMeasure_integral`.

## Source correspondence

- Section 2.3 (`feynsamp.tex:148-168`), Section 2.6 (`feynsamp.tex:342-376`), and Appendix A
  (`feynsamp.tex:1071-1256`): tropical measure `μ^tr`, normalization `I^tr = J(G)`, Step-1
  sampler equivalence, and weighted Schwinger factorization `Z_G * W * μ^tr`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_09613

open Set MeasureTheory ProbabilityTheory Matrix TauCeti.Probability
open scoped Graph ENNReal

/-! ### 1. Simplex Unification, Edge Extension, and Tropical Symanzik Bridges -/

section UnificationAndSymanzik

/-- Unification of `SchwingerSimplex.openSimplex` and `ProjectiveSimplex.unitOpenSimplex`. -/
theorem openSimplex_eq_unitOpenSimplex (n : ℕ) : openSimplex n = unitOpenSimplex n := by
  rw [openSimplex_def, unitOpenSimplex_def]

/-- Unification of `SchwingerSimplex.simplexLift` and `ProjectiveSimplex.unitSimplexLift`. -/
theorem simplexLift_eq_unitSimplexLift {n : ℕ} (z : Fin n → ℝ) :
    simplexLift z = unitSimplexLift z := by
  rw [simplexLift_def, unitSimplexLift_def]

/-- Extends an edge vector `x : E(G) → ℝ` by `0` outside `E(G)`. -/
noncomputable def edgeExtend {α β : Type*} (G : Graph α β) (x : E(G) → ℝ) : β → ℝ :=
  fun b ↦ @dite ℝ (b ∈ E(G)) (Classical.propDecidable _) (fun h ↦ x ⟨b, h⟩) (fun _ ↦ 0)

/-- Unfolding characterization of `edgeExtend`. -/
theorem edgeExtend_def {α β : Type*} (G : Graph α β) (x : E(G) → ℝ) :
    edgeExtend G x = fun b ↦
      @dite ℝ (b ∈ E(G)) (Classical.propDecidable _) (fun h ↦ x ⟨b, h⟩) (fun _ ↦ 0) :=
  funext fun _ ↦ by rw [edgeExtend]

/-- Evaluation of `edgeExtend` on an edge `e : E(G)`. -/
@[simp] theorem edgeExtend_coe {α β : Type*} (G : Graph α β) (x : E(G) → ℝ) (e : E(G)) :
    edgeExtend G x e.1 = x e := by
  rw [edgeExtend_def]; dsimp only; split_ifs with h <;> [rfl; exact absurd e.2 h]

/-- Evaluation of `edgeExtend` outside `E(G)`. -/
@[simp] theorem edgeExtend_of_notMem {α β : Type*} (G : Graph α β) (x : E(G) → ℝ) {b : β}
    (hb : b ∉ E(G)) : edgeExtend G x b = 0 := by
  rw [edgeExtend_def]; dsimp only; split_ifs; rfl

/-- Equivalence between `WeightBounds.firstSymanzikTrop` and
`KruskalTropical.tropFirstSymanzikPoly` on connected finite-edge graphs. -/
theorem firstSymanzikTrop_eq_tropFirstSymanzikPoly {α β : Type*} {G : Graph α β} [Finite E(G)]
    (hG : G.Connected) (x : β → ℝ) : firstSymanzikTrop G x = tropFirstSymanzikPoly G x := by
  have hT : G.spanningTreeSets.Nonempty := (Set.ncard_pos G.finite_spanningTreeSets).mp
    (G.spanningTreeCount_def ▸ hG.spanningTreeCount_pos)
  rw [firstSymanzikTrop_eq_sup_spanningTrees G hT x, tropFirstSymanzikPoly_def,
    Finset.sup'_eq_csSup_image, Set.Finite.coe_toFinset]

/-- Equivalence between `WeightBounds.secondSymanzikTrop` and
`KruskalTropical.tropSecondSymanzikPoly` whenever the second Symanzik polynomial is nonzero. -/
theorem secondSymanzikTrop_eq_tropSecondSymanzikPoly {α β : Type*} {G : Graph α β} [Finite E(G)]
    (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D)) (m x : β → ℝ)
    (hp : (G.secondSymanzikMvPoly D P (fun e ↦ m e ^ 2)).support.Nonempty) :
    secondSymanzikTrop G D P m x = tropSecondSymanzikPoly G D P m x := by
  let S : Set ℝ :=
    ((fun F : Set β ↦ ∏ᶠ e ∈ E(G) \ F, x e) ''
      {F ∈ G.twoForestSets | ‖G.twoForestCutFlow F P‖ ≠ 0}) ∪
    {r : ℝ | ∃ T ∈ G.spanningTreeSets, ∃ e ∈ E(G), m e ≠ 0 ∧ r = (∏ᶠ f ∈ E(G) \ T, x f) * x e}
  have hub : ∀ r ∈ S, r ≤ secondSymanzikTrop G D P m x := by
    rintro r (⟨F, ⟨hF, hflow⟩, rfl⟩ | ⟨T, hT, e, he, hm, rfl⟩)
    · exact le_secondSymanzikTrop_of_mem_twoForestSets x hF hflow
    · exact le_secondSymanzikTrop_of_massive x hT he hm
  have hne : S.Nonempty := by
    obtain ⟨q, hq⟩ := hp
    rcases (support_secondSymanzikMvPoly G D P m).mp hq with
      ⟨F, hF, hflow, _⟩ | ⟨T, hT, e, he, hm, _⟩
    · exact ⟨_, Or.inl ⟨F, ⟨hF, hflow⟩, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨T, hT, e, he, hm, rfl⟩⟩
  rw [tropSecondSymanzikPoly_def]
  exact le_antisymm
    (secondSymanzikTrop_le hp
      (fun F hF hflow ↦ le_csSup ⟨_, hub⟩ (Or.inl ⟨F, ⟨hF, hflow⟩, rfl⟩))
      (fun T hT e he hm ↦ le_csSup ⟨_, hub⟩ (Or.inr ⟨T, hT, e, he, hm, rfl⟩)))
    (csSup_le hne hub)

/-- Equivalence between `WeightBounds.symanzikTropQuot` and `KruskalTropical.tropV`. -/
theorem symanzikTropQuot_eq_tropV {α β : Type*} {G : Graph α β} [Finite E(G)]
    (hG : G.Connected) (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D)) (m x : β → ℝ)
    (hp : (G.secondSymanzikMvPoly D P (fun e ↦ m e ^ 2)).support.Nonempty) :
    symanzikTropQuot G D P m x = tropV G D P m x := by
  rw [symanzikTropQuot_def, tropV_def, firstSymanzikTrop_eq_tropFirstSymanzikPoly hG x,
    secondSymanzikTrop_eq_tropSecondSymanzikPoly D P m x hp]

end UnificationAndSymanzik

/-! ### 2. Permutation Invariance on the Open Unit Simplex -/

section PermutationInvariance

/-- Coordinate permutation induced by `τ : Equiv.Perm (Fin (n + 1))` on `unitOpenSimplex n`. -/
def permSimplex {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ unitSimplexLift z (τ.symm i.succ)

/-- Unfolding characterization of `permSimplex`. -/
theorem permSimplex_def {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (z : Fin n → ℝ) :
    permSimplex τ z = fun i ↦ unitSimplexLift z (τ.symm i.succ) :=
  funext fun _ ↦ by rw [permSimplex]

/-- Pointwise evaluation of `permSimplex`. -/
@[simp] theorem permSimplex_apply {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (z : Fin n → ℝ)
    (i : Fin n) : permSimplex τ z i = unitSimplexLift z (τ.symm i.succ) := by rw [permSimplex_def]

/-- Lifting `permSimplex τ z` permutes the lifted coordinates by `τ.symm`. -/
@[simp] theorem unitSimplexLift_permSimplex {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (z : Fin n → ℝ) (j : Fin (n + 1)) :
    unitSimplexLift (permSimplex τ z) j = unitSimplexLift z (τ.symm j) := by
  induction j using Fin.cases with
  | zero =>
    have hsum : unitSimplexLift z (τ.symm 0) + ∑ i : Fin n, unitSimplexLift z (τ.symm i.succ) =
        1 := by
      rw [← Fin.sum_univ_succ (fun k ↦ unitSimplexLift z (τ.symm k)),
        Equiv.sum_comp τ.symm (unitSimplexLift z), sum_unitSimplexLift_eq_one]
    rw [unitSimplexLift_zero]; simp_rw [permSimplex_apply]; linarith
  | succ i => rw [unitSimplexLift_succ, permSimplex_apply]

/-- Identity permutation acts trivially on `Fin n → ℝ`. -/
@[simp] theorem permSimplex_one {n : ℕ} (z : Fin n → ℝ) :
    permSimplex (1 : Equiv.Perm (Fin (n + 1))) z = z := by
  ext i; simp [permSimplex_apply, Equiv.Perm.one_def]

/-- Group-action composition law for `permSimplex`. -/
theorem permSimplex_mul {n : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin (n + 1))) (z : Fin n → ℝ) :
    permSimplex (τ₁ * τ₂) z = permSimplex τ₁ (permSimplex τ₂ z) := by
  ext i; rw [permSimplex_apply, permSimplex_apply, unitSimplexLift_permSimplex]; rfl

/-- `permSimplex τ` preserves `unitOpenSimplex n`. -/
theorem permSimplex_mem {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) {z : Fin n → ℝ}
    (hz : z ∈ unitOpenSimplex n) : permSimplex τ z ∈ unitOpenSimplex n := by
  refine (mem_unitOpenSimplex_iff n _).mpr ⟨fun i ↦ ?_, ?_⟩
  · rw [permSimplex_apply]; exact unitSimplexLift_pos hz _
  · have hsum : unitSimplexLift (permSimplex τ z) 0 + ∑ i, permSimplex τ z i = 1 := by
      rw [unitSimplexLift_zero]; ring
    have hpos : 0 < unitSimplexLift (permSimplex τ z) 0 := by
      rw [unitSimplexLift_permSimplex]; exact unitSimplexLift_pos hz _
    linarith

/-- Linear part `v ↦ Fin.tail ((Fin.cons (-∑ i, v i) v) ∘ τ.symm)` of `permSimplex τ`. -/
noncomputable def permSimplexLin {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    Fin.cases (-(∑ j : Fin n, ContinuousLinearMap.proj j)) ContinuousLinearMap.proj
      (τ.symm i.succ)

/-- Unfolding characterization of `permSimplexLin`. -/
theorem permSimplexLin_def {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) :
    permSimplexLin τ = ContinuousLinearMap.pi fun i ↦
      Fin.cases (-(∑ j : Fin n, ContinuousLinearMap.proj j)) ContinuousLinearMap.proj
        (τ.symm i.succ) := by
  rw [permSimplexLin]

/-- Pointwise evaluation of `permSimplexLin`. -/
@[simp] theorem permSimplexLin_apply {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (v : Fin n → ℝ) :
    permSimplexLin τ v = Fin.tail ((Fin.cons (α := fun _ ↦ ℝ) (-∑ i, v i) v) ∘ τ.symm) := by
  ext i; rw [permSimplexLin_def, ContinuousLinearMap.pi_apply]; dsimp [Fin.tail]
  cases h : τ.symm i.succ using Fin.cases <;> simp [sum_apply]

private lemma cons_permSimplexLin {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (v : Fin n → ℝ)
    (j : Fin (n + 1)) :
    Fin.cons (α := fun _ ↦ ℝ) (-∑ i, permSimplexLin τ v i) (permSimplexLin τ v) j =
      Fin.cons (α := fun _ ↦ ℝ) (-∑ i, v i) v (τ.symm j) := by
  have happ (i : Fin n) :
      permSimplexLin τ v i = Fin.cons (α := fun _ ↦ ℝ) (-∑ i, v i) v (τ.symm i.succ) := by
    rw [permSimplexLin_apply]; rfl
  induction j using Fin.cases with
  | zero =>
    have hsum : Fin.cons (α := fun _ ↦ ℝ) (-∑ i, v i) v (τ.symm 0) +
        ∑ i : Fin n, Fin.cons (α := fun _ ↦ ℝ) (-∑ i, v i) v (τ.symm i.succ) = 0 := by
      rw [← Fin.sum_univ_succ (fun k ↦ Fin.cons (α := fun _ ↦ ℝ) (-∑ i, v i) v (τ.symm k)),
        Equiv.sum_comp τ.symm, Fin.sum_univ_succ]
      simp
    rw [Fin.cons_zero]; simp_rw [happ]; linarith
  | succ i => rw [Fin.cons_succ, happ i]

/-- Fréchet differentiability of `permSimplex τ` with constant derivative `permSimplexLin τ`. -/
theorem hasFDerivAt_permSimplex {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (z : Fin n → ℝ) :
    HasFDerivAt (permSimplex τ) (permSimplexLin τ) z := by
  let c : Fin n → ℝ := fun i ↦ Fin.cons (α := fun _ ↦ ℝ) 1 (0 : Fin n → ℝ) (τ.symm i.succ)
  have hfun : permSimplex τ = fun w ↦ c + permSimplexLin τ w := funext fun w ↦ funext fun i ↦ by
    rw [permSimplex_apply, Pi.add_apply, permSimplexLin_apply]; dsimp [Fin.tail]
    rw [unitSimplexLift_def]
    cases h : τ.symm i.succ using Fin.cases with
    | zero => simp [c, h, sub_eq_add_neg]
    | succ j => simp [c, h]
  rw [hfun]; simpa using (hasFDerivAt_const c z).add (permSimplexLin τ).hasFDerivAt

/-- `|(permSimplexLin τ).det| = 1` via finite group order in `Equiv.Perm (Fin (n + 1))`. -/
theorem abs_det_permSimplexLin {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) :
    |(permSimplexLin τ).det| = 1 := by
  let toEnd (σ : Equiv.Perm (Fin (n + 1))) : Module.End ℝ (Fin n → ℝ) :=
    (permSimplexLin σ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have h1 : toEnd 1 = 1 := LinearMap.ext fun v ↦ by
    ext i; change permSimplexLin 1 v i = v i; rw [permSimplexLin_apply]; dsimp [Fin.tail]
    simp [Equiv.Perm.one_def]
  have hmul (σ₁ σ₂ : Equiv.Perm (Fin (n + 1))) : toEnd (σ₁ * σ₂) = toEnd σ₁ * toEnd σ₂ :=
    LinearMap.ext fun v ↦ funext fun i ↦ by
      change permSimplexLin (σ₁ * σ₂) v i = permSimplexLin σ₁ (permSimplexLin σ₂ v) i
      rw [permSimplexLin_apply, permSimplexLin_apply]; dsimp [Fin.tail]
      rw [cons_permSimplexLin]; rfl
  have hpow : ∀ k : ℕ, toEnd τ ^ k = toEnd (τ ^ k) := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero, h1]
    | succ k ih => rw [pow_succ, ih, pow_succ, ← hmul]
  have hdet_pow : ∀ (f : Module.End ℝ (Fin n → ℝ)) (k : ℕ),
      LinearMap.det (f ^ k) = (LinearMap.det f) ^ k := fun f k ↦ by
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact LinearMap.det_id
    | succ k ih =>
      rw [pow_succ, pow_succ]; change LinearMap.det ((f ^ k).comp f) = _
      rw [LinearMap.det_comp, ih]
  have hdet_ord : |(permSimplexLin τ).det| ^ orderOf τ = (1 : ℝ) ^ orderOf τ := by
    change |LinearMap.det (toEnd τ)| ^ orderOf τ = _
    rw [← abs_pow, ← hdet_pow, hpow, pow_orderOf_eq_one, h1]; simp
  exact (pow_left_inj₀ (abs_nonneg _) zero_le_one (orderOf_pos τ).ne').mp hdet_ord

/-- Permutation invariance of Lebesgue integration over `unitOpenSimplex n`. -/
theorem lintegral_unitOpenSimplex_permSimplex {n : ℕ} (τ : Equiv.Perm (Fin (n + 1)))
    (g : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ z in unitOpenSimplex n, g z = ∫⁻ z in unitOpenSimplex n, g (permSimplex τ z) := by
  have himg : permSimplex τ '' unitOpenSimplex n = unitOpenSimplex n := by
    ext z; refine ⟨fun ⟨w, hw, h⟩ ↦ h ▸ permSimplex_mem τ hw, fun hz ↦ ?_⟩
    exact ⟨permSimplex τ⁻¹ z, permSimplex_mem τ⁻¹ hz,
      by rw [← permSimplex_mul, mul_inv_cancel, permSimplex_one]⟩
  have hinj : Set.InjOn (permSimplex τ) (unitOpenSimplex n) := fun z₁ _ z₂ _ h ↦ by
    simpa [← permSimplex_mul, permSimplex_one] using congrArg (permSimplex τ⁻¹) h
  conv_lhs => rw [← himg]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_unitOpenSimplex n)
    (fun z _ ↦ (hasFDerivAt_permSimplex τ z).hasFDerivWithinAt) hinj]
  refine setLIntegral_congr_fun (measurableSet_unitOpenSimplex n) fun z _ ↦ ?_
  rw [abs_det_permSimplexLin τ, ENNReal.ofReal_one, one_mul]

/-- Permutation invariance on `openSimplex` for any bijection `π : Fin (n + 1) ≃ E`. -/
theorem lintegral_openSimplex_perm {E : Type*} [Fintype E] (hE : 1 ≤ Fintype.card E)
    (π : Fin (Fintype.card E - 1 + 1) ≃ E) (f : (E → ℝ) → ℝ≥0∞) :
    ∫⁻ z in openSimplex (Fintype.card E - 1), f (simplexParam hE z) =
      ∫⁻ z in openSimplex (Fintype.card E - 1), f (fun e ↦ unitSimplexLift z (π.symm e)) := by
  let e0 : E ≃ Fin (Fintype.card E - 1 + 1) :=
    Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos hE).symm
  rw [openSimplex_eq_unitOpenSimplex, lintegral_unitOpenSimplex_permSimplex (π.trans e0)]
  refine setLIntegral_congr_fun (measurableSet_unitOpenSimplex _) fun z _ ↦ ?_
  congr 1; ext e
  rw [simplexParam_apply, simplexLift_eq_unitSimplexLift, unitSimplexLift_permSimplex]
  simp [e0]

end PermutationInvariance

/-! ### 3. Sector Decomposition of `openSimplex` -/

section SectorDecomposition

/-- Ordered open sector `{z ∈ openSimplex | x_{π(j)} < x_{π(i)} for i < j}` of `openSimplex`. -/
def tropSimplexSector {E : Type*} [Fintype E] (hE : 1 ≤ Fintype.card E)
    (π : Fin (Fintype.card E) ≃ E) : Set (Fin (Fintype.card E - 1) → ℝ) :=
  {z ∈ openSimplex (Fintype.card E - 1) |
    ∀ i j, i < j → simplexParam hE z (π j) < simplexParam hE z (π i)}

/-- Unfolding characterization of `tropSimplexSector`. -/
theorem tropSimplexSector_def {E : Type*} [Fintype E] (hE : 1 ≤ Fintype.card E)
    (π : Fin (Fintype.card E) ≃ E) :
    tropSimplexSector hE π = {z ∈ openSimplex (Fintype.card E - 1) |
      ∀ i j, i < j → simplexParam hE z (π j) < simplexParam hE z (π i)} := by
  rw [tropSimplexSector]

/-- Membership characterization for `tropSimplexSector`. -/
@[simp] theorem mem_tropSimplexSector_iff {E : Type*} [Fintype E] (hE : 1 ≤ Fintype.card E)
    (π : Fin (Fintype.card E) ≃ E) (z : Fin (Fintype.card E - 1) → ℝ) :
    z ∈ tropSimplexSector hE π ↔ z ∈ openSimplex (Fintype.card E - 1) ∧
      ∀ i j, i < j → simplexParam hE z (π j) < simplexParam hE z (π i) := by
  rw [tropSimplexSector_def]; rfl

/-- `tropSimplexSector hE π` is measurable. -/
theorem measurableSet_tropSimplexSector {E : Type*} [Fintype E] (hE : 1 ≤ Fintype.card E)
    (π : Fin (Fintype.card E) ≃ E) : MeasurableSet (tropSimplexSector hE π) := by
  have hcont : Continuous (simplexParam hE) := continuous_pi_iff.mpr fun e ↦ by
    simp_rw [simplexParam_apply]; exact (continuous_apply _).comp (continuous_simplexLift _)
  rw [show tropSimplexSector hE π = openSimplex (Fintype.card E - 1) ∩
      ⋂ i : Fin (Fintype.card E), ⋂ j : Fin (Fintype.card E), ⋂ (_ : i < j),
        {z | simplexParam hE z (π j) < simplexParam hE z (π i)} from by ext z; simp]
  refine (measurableSet_openSimplex _).inter (MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_)
  exact (isOpen_lt ((continuous_apply (π j)).comp hcont)
    ((continuous_apply (π i)).comp hcont)).measurableSet

/-- Distinct permutations `π₁ ≠ π₂` determine disjoint sectors `tropSimplexSector`. -/
theorem pairwiseDisjoint_tropSimplexSector {E : Type*} [Fintype E] (hE : 1 ≤ Fintype.card E) :
    Pairwise (Function.onFun Disjoint (tropSimplexSector hE)) := by
  classical
  intro π₁ π₂ hne
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  have hne_i : (Finset.univ.filter fun k : Fin (Fintype.card E) ↦ π₁ k ≠ π₂ k).Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hem
    exact hne (Equiv.ext fun k ↦ not_not.mp fun h ↦ hem (Finset.mem_univ k) h)
  let k₀ := (Finset.univ.filter fun k : Fin (Fintype.card E) ↦ π₁ k ≠ π₂ k).min' hne_i
  have hk₀ : π₁ k₀ ≠ π₂ k₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hne_i)).2
  have hlt (k : Fin (Fintype.card E)) (hk : k < k₀) : π₁ k = π₂ k := by
    by_contra hc
    exact absurd (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hc⟩))
      (not_le.mpr hk)
  let i₁ := π₁.symm (π₂ k₀); let i₂ := π₂.symm (π₁ k₀)
  have hi₁ : k₀ < i₁ := lt_of_le_of_ne (not_lt.mp fun h ↦
    absurd (π₂.injective (by simpa [i₁] using (hlt i₁ h).symm)) h.ne)
    fun h ↦ hk₀ (by simpa [i₁] using congrArg π₁ h)
  have hi₂ : k₀ < i₂ := lt_of_le_of_ne (not_lt.mp fun h ↦
    absurd (π₁.injective (by simpa [i₂] using hlt i₂ h)) h.ne)
    fun h ↦ hk₀.symm (by simpa [i₂] using congrArg π₂ h)
  have h1 := ((mem_tropSimplexSector_iff hE π₁ z).mp hz₁).2 k₀ i₁ hi₁
  have h2 := ((mem_tropSimplexSector_iff hE π₂ z).mp hz₂).2 k₀ i₂ hi₂
  simp only [i₁, i₂, Equiv.apply_symm_apply] at h1 h2
  exact lt_asymm h1 h2

private lemma volume_eq_simplexParam_eq_zero {E : Type*} [Fintype E] (hE : 1 ≤ Fintype.card E)
    {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    volume {z : Fin (Fintype.card E - 1) → ℝ |
      simplexParam hE z e₁ = simplexParam hE z e₂} = 0 := by
  let n := Fintype.card E - 1
  let e0 : E ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos hE).symm
  let coord (k : Fin (n + 1)) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    Fin.cases (-(∑ i : Fin n, LinearMap.proj i)) LinearMap.proj k
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := coord (e0 e₁) - coord (e0 e₂)
  let c₀ : ℝ := Fin.cons (α := fun _ ↦ ℝ) 1 (0 : Fin n → ℝ) (e0 e₁) -
    Fin.cons (α := fun _ ↦ ℝ) 1 (0 : Fin n → ℝ) (e0 e₂)
  have hL_diff (z : Fin n → ℝ) : L z + c₀ = simplexParam hE z e₁ - simplexParam hE z e₂ := by
    have hsplit (k : Fin (n + 1)) :
        coord k z + Fin.cons (α := fun _ ↦ ℝ) 1 (0 : Fin n → ℝ) k = simplexLift z k := by
      cases k using Fin.cases <;>
        simp [coord, simplexLift_zero, simplexLift_succ, sub_eq_add_neg, add_comm]
    simp only [L, c₀, LinearMap.sub_apply, simplexParam_apply]
    linarith [hsplit (e0 e₁), hsplit (e0 e₂)]
  let A : AffineSubspace ℝ (Fin n → ℝ) :=
    { carrier := {z | simplexParam hE z e₁ = simplexParam hE z e₂}
      smul_vsub_vadd_mem' := fun r p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        change simplexParam hE (r • (p₁ - p₂) + p₃) e₁ = simplexParam hE (r • (p₁ - p₂) + p₃) e₂
        rw [← sub_eq_zero, ← hL_diff, map_add, map_smul, map_sub]
        have heq (q : Fin n → ℝ) (hq : simplexParam hE q e₁ = simplexParam hE q e₂) :
            L q = -c₀ := by linarith [hL_diff q, sub_eq_zero.mpr hq]
        rw [heq p₁ hp₁, heq p₂ hp₂, heq p₃ hp₃]; ring }
  have hne_top : A ≠ ⊤ := fun htop ↦ by
    have hmem (z : Fin n → ℝ) : simplexParam hE z e₁ = simplexParam hE z e₂ :=
      show z ∈ (A : Set (Fin n → ℝ)) from htop ▸ trivial
    have he0_ne : e0 e₁ ≠ e0 e₂ := fun h ↦ hne (e0.injective h)
    cases h1 : e0 e₁ using Fin.cases <;> cases h2 : e0 e₂ using Fin.cases
    · exact he0_ne (h1.trans h2.symm)
    · have hz := hmem 0
      simp only [simplexParam_apply, e0, h1, h2, simplexLift_zero, simplexLift_succ] at hz
      norm_num at hz
    · have hz := hmem 0
      simp only [simplexParam_apply, e0, h1, h2, simplexLift_zero, simplexLift_succ] at hz
      norm_num at hz
    · rename_i i j
      have hij : i ≠ j := fun h ↦ he0_ne (by rw [h1, h2, h])
      have hz := hmem (Pi.single i 1)
      simp only [simplexParam_apply, e0, h1, h2, simplexLift_succ, Pi.single_apply, hij.symm,
        ↓reduceIte] at hz
      norm_num at hz
  exact Measure.addHaar_affineSubspace volume A hne_top

/-- Sector decomposition of `∫⁻` over `openSimplex` into `tropSimplexSector` integrals. -/
theorem lintegral_openSimplex_eq_sum_tropSimplexSector {E : Type*} [Fintype E] [DecidableEq E]
    (hE : 1 ≤ Fintype.card E) (g : (Fin (Fintype.card E - 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ z in openSimplex (Fintype.card E - 1), g z =
      ∑ π : Fin (Fintype.card E) ≃ E, ∫⁻ z in tropSimplexSector hE π, g z := by
  let U : Set (Fin (Fintype.card E - 1) → ℝ) :=
    ⋃ π : Fin (Fintype.card E) ≃ E, tropSimplexSector hE π
  have hsub : U ⊆ openSimplex (Fintype.card E - 1) :=
    Set.iUnion_subset fun π _ hz ↦ ((mem_tropSimplexSector_iff hE π _).mp hz).1
  have hdiff_sub : openSimplex (Fintype.card E - 1) \ U ⊆
      ⋃ p : {p : E × E // p.1 ≠ p.2},
        {z | simplexParam hE z p.1.1 = simplexParam hE z p.1.2} := by
    intro z ⟨hz, hzU⟩; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
    have hinj : Function.Injective (simplexParam hE z) := fun e₁ e₂ heq ↦ by
      by_contra hne; exact hnot ⟨(e₁, e₂), hne⟩ heq
    let _ : LinearOrder E := LinearOrder.lift' (fun e ↦ OrderDual.toDual (simplexParam hE z e))
      (fun _ _ h ↦ hinj (OrderDual.ofDual_inj.mp h))
    let π : Fin (Fintype.card E) ≃ E :=
      ((Finset.univ : Finset E).orderIsoOfFin Finset.card_univ).toEquiv.trans
        (Equiv.subtypeUnivEquiv Finset.mem_univ)
    refine hzU (Set.mem_iUnion.mpr ⟨π, (mem_tropSimplexSector_iff hE π z).mpr ⟨hz, fun i j hij ↦
      ?_⟩⟩)
    exact OrderDual.toDual_lt_toDual.mp
      (Subtype.coe_lt_coe.mpr
        (((Finset.univ : Finset E).orderIsoOfFin Finset.card_univ).strictMono hij))
  have hnull : volume (openSimplex (Fintype.card E - 1) \ U) = 0 :=
    measure_mono_null hdiff_sub
      (measure_iUnion_null fun p ↦ volume_eq_simplexParam_eq_zero hE p.2)
  have hae : U =ᵐ[volume] openSimplex (Fintype.card E - 1) :=
    ae_eq_set.mpr ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hsub).subset measure_empty, hnull⟩
  rw [← Measure.restrict_congr_set hae,
    Measure.restrict_iUnion (pairwiseDisjoint_tropSimplexSector hE)
      (measurableSet_tropSimplexSector hE), lintegral_sum_measure, tsum_fintype]

end SectorDecomposition

/-! ### 4. Tropical Edge Density, Homogeneity, and Normalization `I^tr = J(G)` -/

section HomogeneityAndHepp

variable {α β : Type*}

/-- Tropical edge-parameter density
`(∏ x_e^{ν_e - 1}) / (U^tr(x)^{D/2} * V^tr(x)^{ω₀})` on `E(G) → ℝ`. -/
noncomputable def tropEdgeDensity (G : Graph α β) [Fintype E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (x : E(G) → ℝ) : ℝ :=
  (∏ e : E(G), x e ^ (ν e.1 - 1)) /
    (firstSymanzikTrop G (edgeExtend G x) ^ ((D : ℝ) / 2) *
      tropV G D P m (edgeExtend G x) ^ superficialDeg G D ν)

/-- Unfolding characterization of `tropEdgeDensity`. -/
theorem tropEdgeDensity_def (G : Graph α β) [Fintype E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (x : E(G) → ℝ) :
    tropEdgeDensity G D ν P m x = (∏ e : E(G), x e ^ (ν e.1 - 1)) /
      (firstSymanzikTrop G (edgeExtend G x) ^ ((D : ℝ) / 2) *
        tropV G D P m (edgeExtend G x) ^ superficialDeg G D ν) := by
  rw [tropEdgeDensity]

/-- Simplex pullback of `tropEdgeDensity` via `simplexParam hE`. -/
noncomputable def tropSimplexDensity (G : Graph α β) [Fintype E(G)] (hE : 1 ≤ Fintype.card E(G))
    (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (y : Fin (Fintype.card E(G) - 1) → ℝ) : ℝ :=
  tropEdgeDensity G D ν P m (simplexParam hE y)

/-- Unfolding characterization of `tropSimplexDensity`. -/
theorem tropSimplexDensity_def (G : Graph α β) [Fintype E(G)] (hE : 1 ≤ Fintype.card E(G))
    (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (y : Fin (Fintype.card E(G) - 1) → ℝ) :
    tropSimplexDensity G hE D ν P m y = tropEdgeDensity G D ν P m (simplexParam hE y) := by
  rw [tropSimplexDensity]

private lemma finprod_sdiff_smul {G : Graph α β} [Finite E(G)] {S : Set β} {d : ℕ}
    (hcard : (E(G) \ S).ncard = d) (t : ℝ) (x : β → ℝ) :
    ∏ᶠ e ∈ E(G) \ S, (t * x e) = t ^ d * ∏ᶠ e ∈ E(G) \ S, x e := by
  have hsfin := (Set.toFinite E(G)).sdiff (t := S)
  rw [finprod_mem_eq_finite_toFinset_prod _ hsfin, finprod_mem_eq_finite_toFinset_prod _ hsfin,
    Finset.prod_mul_distrib, Finset.prod_const, ← Set.ncard_eq_toFinset_card _ hsfin, hcard]

private lemma ncard_sdiff_spanningTree {G : Graph α β} [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) {T : Set β} (hT : T ∈ G.spanningTreeSets) :
    (E(G) \ T).ncard = G.cyclomaticNumber := by
  have hV_T := (G.mem_spanningTreeSets_iff_connected_and_ncard.mp hT).2.2
  have hcnt := Graph.componentCount_eq_one_iff.mpr hG
  have hE := G.ncard_vertexSet_add_cyclomaticNumber
  have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hT.1 (Set.toFinite E(G))
  omega

/-- Homogeneity of `firstSymanzikTrop` of degree `G.cyclomaticNumber`. -/
theorem firstSymanzikTrop_smul {G : Graph α β} [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {t : ℝ} (ht : 0 ≤ t) (x : β → ℝ) :
    firstSymanzikTrop G (fun e ↦ t * x e) = t ^ G.cyclomaticNumber * firstSymanzikTrop G x := by
  have hT : G.spanningTreeSets.Nonempty := (Set.ncard_pos G.finite_spanningTreeSets).mp
    (G.spanningTreeCount_def ▸ hG.spanningTreeCount_pos)
  let s := G.finite_spanningTreeSets.toFinset
  have hs : s.Nonempty := G.finite_spanningTreeSets.toFinset_nonempty.mpr hT
  have hterm (T) (hTG : T ∈ s) := finprod_sdiff_smul
    (ncard_sdiff_spanningTree hG (G.finite_spanningTreeSets.mem_toFinset.mp hTG)) t x
  rw [firstSymanzikTrop_eq_sup_spanningTrees G hT, firstSymanzikTrop_eq_sup_spanningTrees G hT]
  refine le_antisymm (Finset.sup'_le hs _ fun T hTG ↦ ?_) ?_
  · rw [hterm T hTG]; exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun T ↦ ∏ᶠ e ∈ E(G) \ T, x e) hTG) (pow_nonneg ht _)
  · obtain ⟨T, hTG, hmax⟩ := Finset.exists_mem_eq_sup' hs (fun T ↦ ∏ᶠ e ∈ E(G) \ T, x e)
    rw [hmax, ← hterm T hTG]
    exact Finset.le_sup' (fun T ↦ ∏ᶠ e ∈ E(G) \ T, (t * x e)) hTG

/-- Homogeneity of `secondSymanzikTrop` of degree `G.cyclomaticNumber + 1`. -/
theorem secondSymanzikTrop_smul {G : Graph α β} [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (hp : (G.secondSymanzikMvPoly D P (fun e ↦ m e ^ 2)).support.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (x : β → ℝ) :
    secondSymanzikTrop G D P m (fun e ↦ t * x e) =
      t ^ (G.cyclomaticNumber + 1) * secondSymanzikTrop G D P m x := by
  have hcardF {F : Set β} (hF : F ∈ G.twoForestSets) :
      (E(G) \ F).ncard = G.cyclomaticNumber + 1 := by
    obtain ⟨hFE, hfor, hcnt⟩ := Graph.mem_twoForestSets_iff.mp hF
    have _ : Finite V(G.restrict F) := ‹Finite V(G)›
    have hVF := hfor.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    rw [Graph.vertexSet_restrict, Graph.edgeSet_restrict, Set.inter_eq_right.mpr hFE, hcnt] at hVF
    have hcntG := Graph.componentCount_eq_one_iff.mpr hG
    have hE := G.ncard_vertexSet_add_cyclomaticNumber
    have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hFE (Set.toFinite E(G))
    omega
  have htermM {T : Set β} (hT : T ∈ G.spanningTreeSets) (e : β) :
      (∏ᶠ f ∈ E(G) \ T, (t * x f)) * (t * x e) =
        t ^ (G.cyclomaticNumber + 1) * ((∏ᶠ f ∈ E(G) \ T, x f) * x e) := by
    rw [finprod_sdiff_smul (ncard_sdiff_spanningTree hG hT) t x, pow_succ]; ring
  have hnn : 0 ≤ t ^ (G.cyclomaticNumber + 1) := pow_nonneg ht _
  refine le_antisymm (secondSymanzikTrop_le hp (fun F hF hfl ↦ ?_) (fun T hT _ he hm ↦ ?_)) ?_
  · rw [finprod_sdiff_smul (hcardF hF) t x]
    exact mul_le_mul_of_nonneg_left (le_secondSymanzikTrop_of_mem_twoForestSets x hF hfl) hnn
  · rw [htermM hT _]; exact mul_le_mul_of_nonneg_left
      (le_secondSymanzikTrop_of_massive x hT he hm) hnn
  · obtain ⟨hne_u, hmax⟩ := secondSymanzikTrop_eq_max_terms G D P m x hp
    rw [hmax]
    have hr := Finset.max'_mem _ hne_u
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      G.finite_twoForestSets.mem_toFinset, G.finite_spanningTreeSets.mem_toFinset,
      (Set.toFinite E(G)).mem_toFinset] at hr
    rcases hr with ⟨F, ⟨hF, hfl⟩, hreq⟩ | ⟨⟨T, e⟩, ⟨⟨hT, he⟩, hm⟩, hreq⟩
    · rw [← hreq, ← finprod_sdiff_smul (hcardF hF) t x]
      exact le_secondSymanzikTrop_of_mem_twoForestSets _ hF hfl
    · rw [← hreq, ← htermM hT e]; exact le_secondSymanzikTrop_of_massive _ hT he hm

/-- Homogeneity of `tropSecondSymanzikPoly` of degree `G.cyclomaticNumber + 1`. -/
theorem tropSecondSymanzikPoly_smul {G : Graph α β} [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (hp : (G.secondSymanzikMvPoly D P (fun e ↦ m e ^ 2)).support.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (x : β → ℝ) :
    tropSecondSymanzikPoly G D P m (fun e ↦ t * x e) =
      t ^ (G.cyclomaticNumber + 1) * tropSecondSymanzikPoly G D P m x := by
  rw [← secondSymanzikTrop_eq_tropSecondSymanzikPoly D P m _ hp,
    ← secondSymanzikTrop_eq_tropSecondSymanzikPoly D P m x hp]
  exact secondSymanzikTrop_smul hG D P m hp ht x

/-- Homogeneity of `tropV` of degree `1`. -/
theorem tropV_smul {G : Graph α β} [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (hp : (G.secondSymanzikMvPoly D P (fun e ↦ m e ^ 2)).support.Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (x : β → ℝ) :
    tropV G D P m (fun e ↦ t * x e) = t * tropV G D P m x := by
  rw [tropV_def, tropV_def, tropSecondSymanzikPoly_smul hG D P m hp ht x,
    ← firstSymanzikTrop_eq_tropFirstSymanzikPoly hG,
    ← firstSymanzikTrop_eq_tropFirstSymanzikPoly hG, firstSymanzikTrop_smul hG ht x, pow_succ]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [mul_assoc, mul_div_mul_left _ _ (pow_pos ht_pos _).ne', mul_div_assoc]

private lemma sum_edgeSet_eq_finsum {G : Graph α β} [Fintype E(G)] (ν : β → ℝ) :
    ∑ e : E(G), ν e.1 = ∑ᶠ e ∈ E(G), ν e := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G))]
  exact Finset.sum_bij (fun e _ ↦ e.1) (fun e _ ↦ (Set.toFinite E(G)).mem_toFinset.mpr e.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Set.toFinite E(G)).mem_toFinset.mp hb⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

private lemma secondSymanzikMvPoly_support_nonempty_of_not_mms {G : Graph α β} [Finite V(G)]
    [Finite E(G)] (hG : G.Connected) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ} (hne : ¬ IsMassMomentumSpanning G P m ∅) :
    (G.secondSymanzikMvPoly D P (fun e ↦ m e ^ 2)).support.Nonempty := by
  have _ : Fintype E(G) := Fintype.ofFinite E(G)
  let π : Fin (Fintype.card E(G)) ≃ E(G) := (Fintype.equivFin E(G)).symm
  obtain ⟨r, hr, _⟩ := exists_twoForest_or_massive_eq_tropAlgU_mul_tropAlgV hG hP hne π (fun _ ↦ 1)
  rcases hr with ⟨F, ⟨hF, hfl⟩, _⟩ | ⟨T, hT, e, he, hm, _⟩
  · exact ⟨_, (support_secondSymanzikMvPoly G D P m).mpr (Or.inl ⟨F, hF, hfl, rfl⟩)⟩
  · exact ⟨_, (support_secondSymanzikMvPoly G D P m).mpr (Or.inr ⟨T, hT, e, he, hm, rfl⟩)⟩

/-- Homogeneity of `tropEdgeDensity` of degree `-|E(G)|` on positive edge vectors. -/
theorem tropEdgeDensity_smul {G : Graph α β} [Finite V(G)] [Fintype E(G)] (hG : G.Connected)
    (D : ℕ) (ν : β → ℝ) {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0)
    {m : β → ℝ} (hne : ¬ IsMassMomentumSpanning G P m ∅) {t : ℝ} (ht : 0 < t)
    {x : E(G) → ℝ} (hx : ∀ e, 0 < x e) :
    tropEdgeDensity G D ν P m (t • x) =
      t ^ (-(Fintype.card E(G) : ℝ)) * tropEdgeDensity G D ν P m x := by
  have hp := secondSymanzikMvPoly_support_nonempty_of_not_mms hG hP hne
  have hext : edgeExtend G (t • x) = fun b ↦ t * edgeExtend G x b := funext fun b ↦ by
    by_cases hb : b ∈ E(G)
    · rw [← Subtype.coe_mk b hb, edgeExtend_coe, edgeExtend_coe, Pi.smul_apply, smul_eq_mul]
    · rw [edgeExtend_of_notMem _ _ hb, edgeExtend_of_notMem _ _ hb, mul_zero]
  have hxpos : ∀ b ∈ E(G), 0 < edgeExtend G x b := fun b hb ↦ by
    rw [← Subtype.coe_mk b hb, edgeExtend_coe]; exact hx ⟨b, hb⟩
  have hUpos := firstSymanzikTrop_pos hG hxpos
  have hVpos : 0 < tropV G D P m (edgeExtend G x) := by
    rw [← symanzikTropQuot_eq_tropV hG D P m _ hp, symanzikTropQuot_def]
    exact div_pos (secondSymanzikTrop_pos hp hxpos) hUpos
  have hnum : (∏ e : E(G), (t * x e) ^ (ν e.1 - 1)) =
      t ^ ((∑ᶠ e ∈ E(G), ν e) - (Fintype.card E(G) : ℝ)) * ∏ e : E(G), x e ^ (ν e.1 - 1) := by
    simp_rw [Real.mul_rpow ht.le (hx _).le, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos ht,
      Finset.sum_sub_distrib, sum_edgeSet_eq_finsum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
  have hden : (t ^ G.cyclomaticNumber * firstSymanzikTrop G (edgeExtend G x)) ^ ((D : ℝ) / 2) *
      (t * tropV G D P m (edgeExtend G x)) ^ superficialDeg G D ν =
      t ^ (∑ᶠ e ∈ E(G), ν e) * (firstSymanzikTrop G (edgeExtend G x) ^ ((D : ℝ) / 2) *
        tropV G D P m (edgeExtend G x) ^ superficialDeg G D ν) := by
    rw [Real.mul_rpow (pow_nonneg ht.le _) hUpos.le, Real.mul_rpow ht.le hVpos.le,
      ← Real.rpow_natCast t G.cyclomaticNumber, ← Real.rpow_mul ht.le]
    calc t ^ ((G.cyclomaticNumber : ℝ) * ((D : ℝ) / 2)) *
          firstSymanzikTrop G (edgeExtend G x) ^ ((D : ℝ) / 2) *
          (t ^ superficialDeg G D ν * tropV G D P m (edgeExtend G x) ^ superficialDeg G D ν)
      _ = (t ^ ((G.cyclomaticNumber : ℝ) * ((D : ℝ) / 2)) * t ^ superficialDeg G D ν) *
          (firstSymanzikTrop G (edgeExtend G x) ^ ((D : ℝ) / 2) *
            tropV G D P m (edgeExtend G x) ^ superficialDeg G D ν) := by ring
      _ = _ := by rw [← Real.rpow_add ht, superficialDeg_def]; congr 2; ring
  rw [tropEdgeDensity_def, tropEdgeDensity_def, hext, firstSymanzikTrop_smul hG ht.le,
    tropV_smul hG D P m hp ht.le]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hnum, hden, Real.rpow_sub ht, div_eq_mul_inv (t ^ (∑ᶠ e ∈ E(G), ν e)),
    ← Real.rpow_neg ht.le]
  field_simp [(Real.rpow_pos_of_pos ht _).ne', (Real.rpow_pos_of_pos hUpos _).ne',
    (Real.rpow_pos_of_pos hVpos _).ne']

/-- Vector of generalized degrees of divergence `ω(γ_1), ..., ω(γ_{E-1})` along `π`. -/
noncomputable def sectorOmegaVec (G : Graph α β) [Fintype E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (π : Fin (Fintype.card E(G)) ≃ E(G))
    (k : Fin (Fintype.card E(G) - 1)) : ℝ :=
  genDeg G D ν P m (remEdgeSet π ⟨k.1 + 1, by have := k.isLt; omega⟩)

/-- Unfolding characterization of `sectorOmegaVec`. -/
theorem sectorOmegaVec_def (G : Graph α β) [Fintype E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (π : Fin (Fintype.card E(G)) ≃ E(G))
    (k : Fin (Fintype.card E(G) - 1)) :
    sectorOmegaVec G D ν P m π k =
      genDeg G D ν P m (remEdgeSet π ⟨k.1 + 1, by have := k.isLt; omega⟩) := by
  rw [sectorOmegaVec]

/-- Step-1 simplex sampler map `ξ ∈ (0, 1)^{|E|-1} ↦ z ∈ openSimplex` on sector `π`. -/
noncomputable def step1SamplerMap (G : Graph α β) [Fintype E(G)] (hE : 1 ≤ Fintype.card E(G))
    (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (π : Fin (Fintype.card E(G)) ≃ E(G)) (ξ : Fin (Fintype.card E(G) - 1) → ℝ) :
    Fin (Fintype.card E(G) - 1) → ℝ :=
  let e0 : E(G) ≃ Fin (Fintype.card E(G) - 1 + 1) :=
    Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos hE).symm
  let c : Fin (Fintype.card E(G) - 1 + 1) ≃ Fin (Fintype.card E(G)) :=
    finCongr (Nat.sub_add_cancel hE)
  permSimplex (c.trans (π.trans e0))
    (projSimplexMap (tropFlatten (sectorOmegaVec G D ν P m π) ξ))

/-- Unfolding characterization of `step1SamplerMap`. -/
theorem step1SamplerMap_def (G : Graph α β) [Fintype E(G)] (hE : 1 ≤ Fintype.card E(G))
    (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (π : Fin (Fintype.card E(G)) ≃ E(G)) (ξ : Fin (Fintype.card E(G) - 1) → ℝ) :
    step1SamplerMap G hE D ν P m π ξ =
      permSimplex ((finCongr (Nat.sub_add_cancel hE)).trans
        (π.trans (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos hE).symm)))
        (projSimplexMap (tropFlatten (sectorOmegaVec G D ν P m π) ξ)) := by
  rw [step1SamplerMap]

/-- Edge-parameter evaluation of `step1SamplerMap` for positive `ξ`. -/
theorem simplexParam_step1SamplerMap (G : Graph α β) [Fintype E(G)] (hE : 1 ≤ Fintype.card E(G))
    (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ)
    (π : Fin (Fintype.card E(G)) ≃ E(G)) {ξ : Fin (Fintype.card E(G) - 1) → ℝ}
    (hξ : ∀ i, 0 < ξ i) (e : E(G)) :
    let y_gauge := tropFlatten (sectorOmegaVec G D ν P m π) ξ
    simplexParam hE (step1SamplerMap G hE D ν P m π ξ) e =
      (1 + ∑ k, y_gauge k)⁻¹ *
        (Fin.cons (α := fun _ ↦ ℝ) 1 y_gauge)
          ((finCongr (Nat.sub_add_cancel hE)).symm (π.symm e)) := by
  intro y_gauge
  have hsum : 1 + ∑ k, y_gauge k ≠ 0 := by
    have : 0 ≤ ∑ k, y_gauge k := Finset.sum_nonneg fun k _ ↦ (tropFlatten_pos _ hξ k).le
    linarith
  rw [step1SamplerMap_def, simplexParam_apply, simplexLift_eq_unitSimplexLift,
    unitSimplexLift_permSimplex, unitSimplexLift_projSimplexMap _ hsum,
    Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  rfl

private lemma sectorOmegaVec_pos {G : Graph α β} [Fintype E(G)] (D : ℕ) (ν : β → ℝ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (π : Fin (Fintype.card E(G)) ≃ E(G))
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G))))
    (k : Fin (Fintype.card E(G) - 1)) : 0 < sectorOmegaVec G D ν P m π k := by
  rw [sectorOmegaVec_def, remEdgeSet_def]
  refine hω _ (Finset.card_pos.mp ?_) fun h ↦ ?_
  · rw [card_remSubgraph]; dsimp; omega
  · have hc := congrArg Finset.card h; rw [card_remSubgraph, Finset.card_univ] at hc; dsimp at hc
    omega

private lemma tropEdgeDensity_gaugeSector_eq_prod_rpow {G : Graph α β} [Finite V(G)] [Fintype E(G)]
    (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) (D : ℕ) (ν : β → ℝ)
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ}
    (hne : ¬ IsMassMomentumSpanning G P m ∅) (π : Fin (Fintype.card E(G)) ≃ E(G))
    {y : Fin (Fintype.card E(G) - 1) → ℝ} (hy : y ∈ tropGaugeSector (Fintype.card E(G) - 1)) :
    let ωs := sectorOmegaVec G D ν P m π
    let c := finCongr (Nat.sub_add_cancel hE)
    tropEdgeDensity G D ν P m (fun e ↦ Fin.cons (α := fun _ ↦ ℝ) 1 y (c.symm (π.symm e))) =
      ∏ k : Fin (Fintype.card E(G) - 1), (y k) ^ (ωs k - omegaNext ωs k - 1) := by
  classical
  intro ωs c; let n := Fintype.card E(G) - 1; let π' : Fin (n + 1) ≃ E(G) := c.trans π
  let x : E(G) → ℝ := fun e ↦ Fin.cons (α := fun _ ↦ ℝ) 1 y (π'.symm e)
  have hy' := (mem_tropGaugeSector_iff n y).mp hy
  have hxpos : ∀ b ∈ E(G), 0 < edgeExtend G x b := fun b hb ↦ by
    rw [← Subtype.coe_mk b hb, edgeExtend_coe]; dsimp only [x]
    cases π'.symm ⟨b, hb⟩ using Fin.cases <;> simp [hy'.1]
  have hxant : ∀ i j : Fin (n + 1), i ≤ j →
      edgeExtend G x (π' j).1 ≤ edgeExtend G x (π' i).1 := fun i j hij ↦ by
    simp only [edgeExtend_coe]; dsimp only [x]; simp only [Equiv.symm_apply_apply]
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact le_rfl
      | succ k => exact (hy'.2.1 k).le
    | succ a => cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ b =>
        rcases eq_or_lt_of_le (Fin.succ_le_succ_iff.mp hij) with rfl | hlt
        · exact le_rfl
        · exact (hy'.2.2 a b hlt).le
  have hrem_eq (k : Fin n) : remEdgeSet π' k.succ.castSucc =
      remEdgeSet π ⟨k.1 + 1, by have := k.isLt; omega⟩ := by
    simp only [remEdgeSet_def]; congr 2; ext e
    simp only [mem_remSubgraph_iff, Fin.val_castSucc, Fin.val_succ, π', Equiv.symm_trans_apply]
    dsimp only [c]; simp [Fin.val_cast]
  let dL (k : Fin n) : ℝ :=
    (loopCount G (remEdgeSet π' k.succ.castSucc) : ℝ) -
      (loopCount G (remEdgeSet π' k.succ.succ) : ℝ)
  have hdL (k : Fin n) :
      (if loopCount G (remEdgeSet π' k.succ.succ) < loopCount G (remEdgeSet π' k.succ.castSucc)
        then y k else 1) = (y k) ^ (dL k) := by
    have hL_le := loopCount_mono (G := G) (remEdgeSet_anti π' (Fin.castSucc_le_succ k.succ))
    rcases loopCount_sdiff_singleton_eq_or (G := G) (remEdgeSet π' k.succ.castSucc) (π' k.succ).1
        with h | h <;> rw [← remEdgeSet_succ] at h
    · have h1 : dL k = 0 := by simp [dL, h]
      rw [h1, Real.rpow_zero, ite_eq_right_iff.mpr fun hlt ↦ absurd h hlt.ne]
    · have hlt : loopCount G (remEdgeSet π' k.succ.succ) <
          loopCount G (remEdgeSet π' k.succ.castSucc) := by omega
      have h1 : dL k = 1 := by dsimp only [dL]; rw [← h]; simp
      rw [h1, Real.rpow_one, ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn]
  have hU_eq : firstSymanzikTrop G (edgeExtend G x) = ∏ k : Fin n, (y k) ^ (dL k) := by
    rw [firstSymanzikTrop_eq_tropFirstSymanzikPoly hG,
      ← tropAlgU_eq_tropFirstSymanzikPoly hG π' hxpos hxant, tropAlgU_def]
    simp only [edgeExtend_coe]; dsimp only [x]; simp only [Equiv.symm_apply_apply]
    rw [Finset.prod_filter, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, ite_self, one_mul, Fin.cons_succ]
    exact Finset.prod_congr rfl fun k _ ↦ hdL k
  obtain ⟨i₀, hi₁, hi₀⟩ := exists_transition_of_isMassMomentumSpanning hG hP m hne π'
  let dM (k : Fin n) : ℝ :=
    deltaMM G P m (remEdgeSet π' k.succ.castSucc) - deltaMM G P m (remEdgeSet π' k.succ.succ)
  have hdM (k : Fin n) : dM k = if k.succ = i₀ then 1 else 0 := by
    dsimp only [dM]; rcases lt_trichotomy k.succ i₀ with hlt | heq | hgt
    · have h1 := hi₁.mono (remEdgeSet_anti π' (Fin.castSucc_le_castSucc_iff.mpr hlt.le))
        (remEdgeSet_subset_edgeSet _ _)
      have h2 := hi₁.mono (remEdgeSet_anti π' (Fin.succ_le_castSucc_iff.mpr hlt))
        (remEdgeSet_subset_edgeSet _ _)
      rw [(deltaMM_eq_one_iff ..).mpr h1, (deltaMM_eq_one_iff ..).mpr h2, sub_self,
        ite_eq_right hlt.ne]
    · rw [heq, (deltaMM_eq_one_iff ..).mpr hi₁, (deltaMM_eq_zero_iff ..).mpr hi₀, sub_zero,
        ite_eq_left rfl]
    · have h1 : ¬ IsMassMomentumSpanning G P m (remEdgeSet π' k.succ.castSucc) := fun hs ↦
        hi₀ (hs.mono (remEdgeSet_anti π' (Fin.succ_le_castSucc_iff.mpr hgt))
          (remEdgeSet_subset_edgeSet _ _))
      have h2 : ¬ IsMassMomentumSpanning G P m (remEdgeSet π' k.succ.succ) := fun hs ↦
        hi₀ (hs.mono (remEdgeSet_anti π' (Fin.succ_le_succ_iff.mpr hgt.le))
          (remEdgeSet_subset_edgeSet _ _))
      rw [(deltaMM_eq_zero_iff ..).mpr h1, (deltaMM_eq_zero_iff ..).mpr h2, sub_zero,
        ite_eq_right hgt.ne']
  have hV_eq : tropV G D P m (edgeExtend G x) ^ superficialDeg G D ν =
      ∏ k : Fin n, (y k) ^ (superficialDeg G D ν * dM k) := by
    rw [tropV_eq_tropAlgV hG hP hne π' hxpos hxant, tropAlgV_eq_of_transition P m π' _ hi₁ hi₀,
      edgeExtend_coe]; dsimp only [x]; rw [Equiv.symm_apply_apply]
    simp_rw [hdM, mul_ite, mul_one, mul_zero]
    cases i₀ using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Real.one_rpow]
      exact (Finset.prod_eq_one fun k _ ↦ by
        rw [ite_eq_right (Fin.succ_ne_zero k), Real.rpow_zero]).symm
    | succ k₀ =>
      simp only [Fin.cons_succ]
      symm
      refine (Finset.prod_eq_single k₀ (fun k _ hk ↦ ?_)
        fun h ↦ absurd (Finset.mem_univ k₀) h).trans (by rw [ite_eq_left rfl])
      rw [ite_eq_right (fun h ↦ hk (Fin.succ_injective _ h)), Real.rpow_zero]
  have hnum_eq : ∏ e : E(G), x e ^ (ν e.1 - 1) =
      ∏ k : Fin n, (y k) ^ (ν (π' k.succ).1 - 1) := by
    rw [(Fintype.prod_equiv π' (fun i ↦ x (π' i) ^ (ν (π' i).1 - 1))
        (fun e ↦ x e ^ (ν e.1 - 1)) fun _ ↦ rfl).symm, Fin.prod_univ_succ]
    simp only [x, Equiv.symm_apply_apply, Fin.cons_zero, Real.one_rpow, one_mul, Fin.cons_succ]
  have hU_pow : firstSymanzikTrop G (edgeExtend G x) ^ ((D : ℝ) / 2) =
      ∏ k : Fin n, (y k) ^ ((D : ℝ) * dL k / 2) := by
    rw [hU_eq, ← Real.finsetProd_rpow _ _ fun k _ ↦ Real.rpow_nonneg (hy'.1 k).le _]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_mul (hy'.1 k).le]; congr 1; ring
  have hexp (k : Fin n) : ν (π' k.succ).1 - 1 - (D : ℝ) * dL k / 2 -
      superficialDeg G D ν * dM k = ωs k - omegaNext ωs k - 1 := by
    have he_mem : (π' k.succ).1 ∈ remEdgeSet π' k.succ.castSucc ∩ E(G) :=
      ⟨by rw [remEdgeSet_def]; exact ⟨π' k.succ, Finset.mem_coe.mpr
        ((mem_remSubgraph_iff ..).mpr (by simp [Equiv.symm_apply_apply])), rfl⟩, (π' k.succ).2⟩
    by_cases hk : k.1 + 1 < n
    · have hk' : (remEdgeSet π' k.succ.succ).Nonempty :=
        ⟨(π' ⟨k.1 + 2, by omega⟩).1, by rw [remEdgeSet_def]; exact ⟨π' ⟨k.1 + 2, by omega⟩,
          Finset.mem_coe.mpr ((mem_remSubgraph_iff ..).mpr (by simp [Equiv.symm_apply_apply])),
          rfl⟩⟩
      have hω_sub := genDeg_sub_sdiff_singleton D ν P m he_mem (remEdgeSet_succ π' k.succ ▸ hk')
      rw [← remEdgeSet_succ] at hω_sub
      have hωs_next : omegaNext ωs k = genDeg G D ν P m (remEdgeSet π' k.succ.succ) := by
        rw [omegaNext_def]; split_ifs with hk0
        · dsimp only [ωs]; rw [sectorOmegaVec_def]
          congr 1; ext b; simp [remEdgeSet_def, mem_remSubgraph_iff, Fin.val_succ, π', c]
        · exact absurd hk hk0
      rw [hωs_next]; dsimp only [ωs]; rw [sectorOmegaVec_def, ← hrem_eq, hω_sub]; ring
    · have hrem_emp : remEdgeSet π' k.succ.succ = ∅ := by
        rw [show k.succ.succ = Fin.last (n + 1) from Fin.ext (by simp; omega), remEdgeSet_last]
      have hrem_sing : remEdgeSet π' k.succ.castSucc = {(π' k.succ).1} := by
        ext b; simp only [remEdgeSet_def, mem_image, Finset.mem_coe, mem_remSubgraph_iff,
          Fin.val_castSucc, Fin.val_succ, mem_singleton_iff]
        refine ⟨fun ⟨e, he, hb⟩ ↦ ?_, fun hb ↦ ⟨π' k.succ, by simp, hb.symm⟩⟩
        have hlt := (π'.symm e).isLt
        rw [← hb, ← Equiv.apply_symm_apply π' e,
          show π'.symm e = k.succ from Fin.ext (by simp; omega)]
      rw [omegaNext_def]; split_ifs with hk0
      · exact absurd hk0 hk
      · rw [sub_zero]; dsimp only [ωs]
        rw [sectorOmegaVec_def, ← hrem_eq, genDeg_of_nonempty G D ν P m ⟨_, he_mem.1⟩,
          hrem_sing, Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr he_mem.2),
          finsum_mem_singleton]
        dsimp only [dL, dM]
        rw [hrem_emp, loopCount_empty G, (deltaMM_eq_zero_iff ..).mpr hne, hrem_sing]; ring
  change (∏ e : E(G), x e ^ (ν e.1 - 1)) /
      (firstSymanzikTrop G (edgeExtend G x) ^ ((D : ℝ) / 2) *
        tropV G D P m (edgeExtend G x) ^ superficialDeg G D ν) = _
  rw [hnum_eq, hU_pow, hV_eq, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [← Real.rpow_add (hy'.1 k), ← Real.rpow_sub (hy'.1 k), ← sub_sub, hexp k]

private lemma lintegral_tropSimplexSector_mul {G : Graph α β} [Finite V(G)] [Fintype E(G)]
    (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) (D : ℕ) (ν : β → ℝ)
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ}
    (hne : ¬ IsMassMomentumSpanning G P m ∅) (π : Fin (Fintype.card E(G)) ≃ E(G))
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G))))
    (φ : (Fin (Fintype.card E(G) - 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ z in tropSimplexSector hE π,
      ENNReal.ofReal (tropSimplexDensity G hE D ν P m z) * φ z =
      (∏ k : Fin (Fintype.card E(G) - 1),
        ENNReal.ofReal (sectorOmegaVec G D ν P m π k)⁻¹) *
        ∫⁻ ξ in Set.univ.pi (fun _ ↦ Set.Ioo (0 : ℝ) 1),
          φ (step1SamplerMap G hE D ν P m π ξ) := by
  let n := Fintype.card E(G) - 1
  let e0 : E(G) ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos hE).symm
  let c : Fin (n + 1) ≃ Fin (Fintype.card E(G)) := finCongr (Nat.sub_add_cancel hE)
  let σ : Equiv.Perm (Fin (n + 1)) := c.trans (π.trans e0)
  have hsub : tropSimplexSector hE π ⊆ unitOpenSimplex n := fun _ hz ↦
    openSimplex_eq_unitOpenSimplex n ▸ ((mem_tropSimplexSector_iff hE π _).mp hz).1
  rw [show ∫⁻ z in tropSimplexSector hE π,
      ENNReal.ofReal (tropSimplexDensity G hE D ν P m z) * φ z =
    ∫⁻ z in unitOpenSimplex n, (tropSimplexSector hE π).indicator
      (fun z ↦ ENNReal.ofReal (tropSimplexDensity G hE D ν P m z) * φ z) z from by
    rw [setLIntegral_indicator (measurableSet_tropSimplexSector hE π),
      Set.inter_eq_left.mpr hsub],
    lintegral_unitOpenSimplex_permSimplex σ, lintegral_unitOpenSimplex_projSimplexMap]
  have hmem_iff {y : Fin n → ℝ} (hy : y ∈ posOrthant n) :
      permSimplex σ (projSimplexMap y) ∈ tropSimplexSector hE π ↔ y ∈ tropGaugeSector n := by
    have hmem_os : permSimplex σ (projSimplexMap y) ∈ openSimplex n := by
      rw [openSimplex_eq_unitOpenSimplex]; exact permSimplex_mem σ (projSimplexMap_mem hy)
    have hy' := (mem_posOrthant_iff n y).mp hy
    have hs : 0 < 1 + ∑ k, y k := by
      have : 0 ≤ ∑ k, y k := Finset.sum_nonneg fun k _ ↦ (hy' k).le; linarith
    have hparam (i : Fin (Fintype.card E(G))) :
        simplexParam hE (permSimplex σ (projSimplexMap y)) (π i) =
          (1 + ∑ k, y k)⁻¹ * (Fin.cons (α := fun _ ↦ ℝ) 1 y) (c.symm i) := by
      rw [simplexParam_apply, simplexLift_eq_unitSimplexLift, unitSimplexLift_permSimplex,
        unitSimplexLift_projSimplexMap _ hs.ne']
      dsimp only [σ]
      rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
      rfl
    rw [mem_tropSimplexSector_iff, mem_tropGaugeSector_iff]
    refine ⟨fun ⟨_, hanti⟩ ↦ ⟨hy', fun k ↦ ?_, fun i j hij ↦ ?_⟩, fun ⟨_, hlt1, hanti⟩ ↦
      ⟨hmem_os, fun i j hij ↦ ?_⟩⟩
    · have hk := hanti (c 0) (c k.succ) (Fin.lt_def.mpr (Nat.zero_lt_succ k.1))
      rw [hparam, hparam, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hk
      simpa using (mul_lt_mul_iff_right₀ (inv_pos.mpr hs)).mp hk
    · have hk := hanti (c i.succ) (c j.succ)
        (Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp hij)))
      rw [hparam, hparam, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hk
      simpa using (mul_lt_mul_iff_right₀ (inv_pos.mpr hs)).mp hk
    · rw [hparam, hparam]; refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hs)
      have hc_lt : c.symm i < c.symm j := Fin.lt_def.mpr hij
      cases ha : c.symm i using Fin.cases <;> cases hb : c.symm j using Fin.cases
      · exact absurd (ha ▸ hb ▸ hc_lt) (lt_irrefl _)
      · simpa using hlt1 _
      · exact absurd (ha ▸ hb ▸ hc_lt) (Fin.not_lt_zero _)
      · exact hanti _ _ (Fin.succ_lt_succ_iff.mp (ha ▸ hb ▸ hc_lt))
  have hsubG : tropGaugeSector n ⊆ posOrthant n := fun y hy ↦
    (mem_posOrthant_iff n y).mpr ((mem_tropGaugeSector_iff n y).mp hy).1
  have hpos_eq : ∫⁻ y in posOrthant n,
      ENNReal.ofReal ((1 + ∑ k, y k) ^ (-((n + 1 : ℕ) : ℝ))) *
        (tropSimplexSector hE π).indicator
          (fun z ↦ ENNReal.ofReal (tropSimplexDensity G hE D ν P m z) * φ z)
          (permSimplex σ (projSimplexMap y)) =
      ∫⁻ y in tropGaugeSector n,
        (∏ k : Fin n, ENNReal.ofReal ((y k) ^ (sectorOmegaVec G D ν P m π k -
          omegaNext (sectorOmegaVec G D ν P m π) k - 1))) *
          φ (permSimplex σ (projSimplexMap y)) := by
    conv_rhs =>
      rw [← Set.inter_eq_left.mpr hsubG,
        ← setLIntegral_indicator (measurableSet_tropGaugeSector n)]
    refine setLIntegral_congr_fun (measurableSet_posOrthant n) fun y hy ↦ ?_
    by_cases hyG : y ∈ tropGaugeSector n
    · rw [Set.indicator_of_mem ((hmem_iff hy).mpr hyG), Set.indicator_of_mem hyG]
      have hs : 0 < 1 + ∑ k, y k := by
        have : 0 ≤ ∑ k, y k := Finset.sum_nonneg fun k _ ↦ ((mem_posOrthant_iff n y).mp hy k).le
        linarith
      let x_y : E(G) → ℝ := fun e ↦ Fin.cons (α := fun _ ↦ ℝ) 1 y (c.symm (π.symm e))
      have hx_y : ∀ e, 0 < x_y e := fun e ↦
        Fin.cases (motive := fun i ↦ 0 < Fin.cons (α := fun _ ↦ ℝ) 1 y i)
          one_pos (fun k ↦ (mem_posOrthant_iff n y).mp hy k) (c.symm (π.symm e))
      have hparam_eq : simplexParam hE (permSimplex σ (projSimplexMap y)) =
          (1 + ∑ k, y k)⁻¹ • x_y := by
        ext e; rw [simplexParam_apply, simplexLift_eq_unitSimplexLift, unitSimplexLift_permSimplex,
          unitSimplexLift_projSimplexMap _ hs.ne']
        dsimp only [σ, e0, x_y, Pi.smul_apply, smul_eq_mul]
        rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
      have hd_smul : tropSimplexDensity G hE D ν P m (permSimplex σ (projSimplexMap y)) =
          (1 + ∑ k, y k) ^ (n + 1 : ℕ) * tropEdgeDensity G D ν P m x_y := by
        rw [tropSimplexDensity_def, hparam_eq,
          tropEdgeDensity_smul hG D ν hP hne (inv_pos.mpr hs) hx_y,
          Real.inv_rpow hs.le, Real.rpow_neg hs.le, inv_inv,
          show (Fintype.card E(G) : ℝ) = ((n + 1 : ℕ) : ℝ) from by
            rw [show n + 1 = Fintype.card E(G) from Nat.sub_add_cancel hE],
          Real.rpow_natCast]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), hd_smul, ← mul_assoc,
        Real.rpow_neg hs.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hs _).ne', one_mul,
        tropEdgeDensity_gaugeSector_eq_prod_rpow hG hE D ν hP hne π hyG,
        ENNReal.ofReal_prod_of_nonneg fun k _ ↦
          Real.rpow_nonneg (((mem_tropGaugeSector_iff n y).mp hyG).1 k).le _]
    · rw [Set.indicator_of_notMem (mt (hmem_iff hy).mp hyG), Set.indicator_of_notMem hyG, mul_zero]
  rw [hpos_eq, lintegral_tropGaugeSector_tropFlatten (sectorOmegaVec_pos D ν P m π hω)
    fun _ ↦ rfl]
  rfl

/-- Contribution of sector `π` to the tropical integral:
`∫⁻ z in tropSimplexSector hE π, tropSimplexDensity z = ∏ k, (ω(γ_{k+1}))⁻¹`. -/
theorem lintegral_tropSimplexSector_tropSimplexDensity {G : Graph α β} [Finite V(G)] [Fintype E(G)]
    (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) (D : ℕ) (ν : β → ℝ)
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ}
    (hne : ¬ IsMassMomentumSpanning G P m ∅) (π : Fin (Fintype.card E(G)) ≃ E(G))
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    ∫⁻ z in tropSimplexSector hE π,
      ENNReal.ofReal (tropSimplexDensity G hE D ν P m z) =
      ∏ k : Fin (Fintype.card E(G) - 1),
        ENNReal.ofReal (genDeg G D ν P m (remEdgeSet π ⟨k.1 + 1, by have := k.isLt; omega⟩))⁻¹ := by
  have h1 := lintegral_tropSimplexSector_mul hG hE D ν hP hne π hω (fun _ ↦ 1)
  simp only [mul_one, sectorOmegaVec_def] at h1
  have hvol : ∫⁻ _ in Set.univ.pi (fun _ : Fin (Fintype.card E(G) - 1) ↦ Set.Ioo (0 : ℝ) 1),
      (1 : ℝ≥0∞) = 1 := by
    rw [setLIntegral_one, volume_pi, Measure.pi_pi]
    exact Finset.prod_eq_one fun _ _ ↦ by rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  rwa [hvol, mul_one] at h1

/-- **Tropical Normalization Identity (`I^tr = J(G)`)**:
integrating `tropSimplexDensity` over `openSimplex` equals `heppBound G D ν P m`. -/
theorem lintegral_openSimplex_tropSimplexDensity_eq_heppBound {G : Graph α β} [Finite V(G)]
    [Fintype E(G)] (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) (D : ℕ) (ν : β → ℝ)
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ}
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    ∫⁻ z in openSimplex (Fintype.card E(G) - 1),
      ENNReal.ofReal (tropSimplexDensity G hE D ν P m z) =
      ENNReal.ofReal (heppBound G D ν P m) := by
  let _ := Classical.decEq E(G)
  rw [lintegral_openSimplex_eq_sum_tropSimplexSector hE,
    heppBound_eq_sum_inv_prod_genDeg G D ν P m hE]
  have hterm (π : Fin (Fintype.card E(G)) ≃ E(G)) :
      (∫⁻ z in tropSimplexSector hE π, ENNReal.ofReal (tropSimplexDensity G hE D ν P m z)) =
      ENNReal.ofReal (∏ i : Fin (Fintype.card E(G) - 1), (sectorOmegaVec G D ν P m π i)⁻¹) := by
    rw [lintegral_tropSimplexSector_tropSimplexDensity hG hE D ν hP hne π hω,
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (inv_pos.mpr (sectorOmegaVec_pos D ν P m π hω i)).le]
    rfl
  simp_rw [hterm]
  exact (ENNReal.ofReal_sum_of_nonneg fun π _ ↦ Finset.prod_nonneg fun i _ ↦
    (inv_pos.mpr (sectorOmegaVec_pos D ν P m π hω i)).le).symm

end HomogeneityAndHepp

/-! ### 5. Tropical Measure `μ^tr`, Step-1 Sampler Law, and Schwinger Bridge -/

section TropicalMeasureAndBridge

variable {α β : Type*}

/-- The normalized tropical probability measure `μ^tr` on `Fin (|E(G)| - 1) → ℝ`. -/
noncomputable def tropMeasure (G : Graph α β) [Fintype E(G)] (hE : 1 ≤ Fintype.card E(G))
    (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) :
    Measure (Fin (Fintype.card E(G) - 1) → ℝ) :=
  (ENNReal.ofReal (heppBound G D ν P m))⁻¹ •
    (volume.restrict (openSimplex (Fintype.card E(G) - 1))).withDensity
      (fun y ↦ ENNReal.ofReal (tropSimplexDensity G hE D ν P m y))

/-- Unfolding characterization of `tropMeasure`. -/
theorem tropMeasure_def (G : Graph α β) [Fintype E(G)] (hE : 1 ≤ Fintype.card E(G))
    (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) :
    tropMeasure G hE D ν P m = (ENNReal.ofReal (heppBound G D ν P m))⁻¹ •
      (volume.restrict (openSimplex (Fintype.card E(G) - 1))).withDensity
        (fun y ↦ ENNReal.ofReal (tropSimplexDensity G hE D ν P m y)) := by
  rw [tropMeasure]

/-- `tropMeasure` is a probability measure whenever `G` is connected, `P` is conserved, `∅` is
not mass-momentum spanning, and every proper subgraph has positive `ω(γ)`. -/
theorem isProbabilityMeasure_tropMeasure {G : Graph α β} [Finite V(G)] [Fintype E(G)]
    (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) (D : ℕ) (ν : β → ℝ)
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ}
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    IsProbabilityMeasure (tropMeasure G hE D ν P m) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [tropMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    lintegral_openSimplex_tropSimplexDensity_eq_heppBound hG hE D ν hP hne hω]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (heppBound_pos G D ν P m hω)).ne'
    ENNReal.ofReal_ne_top

/-- Pushed-forward mixture law of Step 1 of the tropical sampling algorithm
(`feynsamp.tex:149-166`): sample `π` with probability `sectorProb` and push forward
`ξ ∈ (0, 1)^{|E|-1}` via `step1SamplerMap`. -/
noncomputable def step1SamplerMeasure (G : Graph α β) [Fintype E(G)] (hE : 1 ≤ Fintype.card E(G))
    (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) :
    Measure (Fin (Fintype.card E(G) - 1) → ℝ) :=
  let _ := Classical.decEq E(G)
  ∑ π : Fin (Fintype.card E(G)) ≃ E(G),
    (ENNReal.ofReal (sectorProb G D ν P m π)) •
      ((Measure.pi fun _ : Fin (Fintype.card E(G) - 1) ↦ uniformMeasure 0 1).map
        (step1SamplerMap G hE D ν P m π))

/-- Unfolding characterization of `step1SamplerMeasure`. -/
theorem step1SamplerMeasure_def (G : Graph α β) [Fintype E(G)] [DecidableEq E(G)]
    (hE : 1 ≤ Fintype.card E(G)) (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D))
    (m : β → ℝ) :
    step1SamplerMeasure G hE D ν P m =
      ∑ π : Fin (Fintype.card E(G)) ≃ E(G),
        (ENNReal.ofReal (sectorProb G D ν P m π)) •
          ((Measure.pi fun _ : Fin (Fintype.card E(G) - 1) ↦ uniformMeasure 0 1).map
            (step1SamplerMap G hE D ν P m π)) := by
  rw [step1SamplerMeasure]; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

private lemma measurable_step1SamplerMap (G : Graph α β) [Fintype E(G)]
    (hE : 1 ≤ Fintype.card E(G)) (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D))
    (m : β → ℝ) (π : Fin (Fintype.card E(G)) ≃ E(G)) :
    Measurable (step1SamplerMap G hE D ν P m π) := by
  let σ := (finCongr (Nat.sub_add_cancel hE)).trans
    (π.trans (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos hE).symm))
  have hperm : Continuous (permSimplex σ) :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasFDerivAt_permSimplex σ z).continuousAt
  have hproj : Measurable (projSimplexMap (m := Fintype.card E(G) - 1)) := by
    rw [show projSimplexMap (m := Fintype.card E(G) - 1) = fun y i ↦ (1 + ∑ k, y k)⁻¹ * y i from
      funext fun y ↦ funext fun i ↦ projSimplexMap_apply y i]
    fun_prop
  have hflat : Measurable (tropFlatten (sectorOmegaVec G D ν P m π)) := by
    rw [show tropFlatten (sectorOmegaVec G D ν P m π) = fun ξ j ↦
        ∏ k ∈ Finset.Iic j, (ξ k) ^ (sectorOmegaVec G D ν P m π k)⁻¹ from
      funext fun ξ ↦ funext fun j ↦ tropFlatten_apply _ ξ j]
    fun_prop
  rw [show step1SamplerMap G hE D ν P m π = permSimplex σ ∘ projSimplexMap ∘
      tropFlatten (sectorOmegaVec G D ν P m π) from funext fun ξ ↦ step1SamplerMap_def ..]
  exact hperm.measurable.comp (hproj.comp hflat)

/-- **Step-1 Sampler Equivalence Theorem (`feynsamp.tex:149-166, 374`)**:
the mixture law produced by Step 1 equals `tropMeasure`. -/
theorem step1SamplerMeasure_eq_tropMeasure {G : Graph α β} [Finite V(G)] [Fintype E(G)]
    (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) (D : ℕ) (ν : β → ℝ)
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ}
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    step1SamplerMeasure G hE D ν P m = tropMeasure G hE D ν P m := by
  let _ := Classical.decEq E(G)
  have hpi : (Measure.pi fun _ : Fin (Fintype.card E(G) - 1) ↦ uniformMeasure 0 1) =
      volume.restrict (Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1) := by
    have hu : uniformMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
      rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
      exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    simp_rw [hu, volume_pi, Measure.restrict_pi_pi]
  have hsum_apply (s : Finset (Fin (Fintype.card E(G)) ≃ E(G)))
      (μ : (Fin (Fintype.card E(G)) ≃ E(G)) → Measure (Fin (Fintype.card E(G) - 1) → ℝ))
      (t : Set (Fin (Fintype.card E(G) - 1) → ℝ)) : (∑ π ∈ s, μ π) t = ∑ π ∈ s, μ π t := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, FunLike.coe_zero, Pi.zero_apply]
    | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
  ext s hs
  rw [step1SamplerMeasure_def, hsum_apply]
  have hterm (π : Fin (Fintype.card E(G)) ≃ E(G)) :
      ((ENNReal.ofReal (sectorProb G D ν P m π)) •
          ((Measure.pi fun _ : Fin (Fintype.card E(G) - 1) ↦ uniformMeasure 0 1).map
            (step1SamplerMap G hE D ν P m π))) s =
        (ENNReal.ofReal (heppBound G D ν P m))⁻¹ *
          ∫⁻ z in tropSimplexSector hE π,
            ENNReal.ofReal (tropSimplexDensity G hE D ν P m z) * s.indicator 1 z := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_step1SamplerMap G hE D ν P m π) hs,
      hpi, Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo),
      ← setLIntegral_one, ← setLIntegral_indicator (hs.preimage
        (measurable_step1SamplerMap G hE D ν P m π)),
      show (step1SamplerMap G hE D ν P m π ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) =
        fun ξ ↦ s.indicator 1 (step1SamplerMap G hE D ν P m π ξ) from by
        ext ξ; by_cases h : step1SamplerMap G hE D ν P m π ξ ∈ s <;> simp [h],
      sectorProb_def]
    simp_rw [← sectorOmegaVec_def]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (heppBound_pos G D ν P m hω).le),
      ENNReal.ofReal_inv_of_pos (heppBound_pos G D ν P m hω),
      ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (inv_pos.mpr
        (sectorOmegaVec_pos D ν P m π hω i)).le,
      mul_assoc, ← lintegral_tropSimplexSector_mul hG hE D ν hP hne π hω (s.indicator 1)]
  simp_rw [hterm, ← Finset.mul_sum, ← lintegral_openSimplex_eq_sum_tropSimplexSector hE,
    tropMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hs]
  congr 1
  rw [show (fun z ↦ ENNReal.ofReal (tropSimplexDensity G hE D ν P m z) * s.indicator 1 z) =
      s.indicator (fun z ↦ ENNReal.ofReal (tropSimplexDensity G hE D ν P m z)) from by
      ext z; by_cases h : z ∈ s <;> simp [h],
    setLIntegral_indicator hs, Measure.restrict_restrict hs, Set.inter_comm]

private lemma card_eq_cyclomaticNumber_of_isUnimodularCycleBasis {G : Graph α β} [Fintype V(G)]
    [Fintype E(G)] {ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι] (hG : G.Connected)
    {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ} (hM : o.IsUnimodularCycleBasis v₀ M) :
    Fintype.card ι = G.cyclomaticNumber := by
  obtain ⟨_, eqv, _⟩ := (Graph.Orientation.isUnimodularCycleBasis_def o v₀ M).mp hM
  have hc := Fintype.card_congr eqv
  rw [Fintype.card_sum, Fintype.card_subtype_compl (fun v : V(G) ↦ v = v₀),
    Fintype.card_subtype_eq] at hc
  have h1 : 1 ≤ Fintype.card V(G) := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hE := G.ncard_vertexSet_add_cyclomaticNumber
  have hcnt := Graph.componentCount_eq_one_iff.mpr hG
  rw [← Nat.card_coe_set_eq V(G), ← Nat.card_coe_set_eq E(G),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hE
  omega

private lemma superficialDeg_eq_sub {G : Graph α β} [Fintype V(G)] [Fintype E(G)] {ι : Type*}
    [Fintype ι] [DecidableEq α] [DecidableEq ι] (hG : G.Connected) {o : G.Orientation} {v₀ : V(G)}
    {M : Matrix E(G) ι ℝ} (hM : o.IsUnimodularCycleBasis v₀ M) (D : ℕ) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) :
    (∑ e : E(G), νE e) - (D * Fintype.card ι : ℝ) / 2 = superficialDeg G D ν := by
  rw [superficialDeg_def, card_eq_cyclomaticNumber_of_isUnimodularCycleBasis hG hM,
    ← sum_edgeSet_eq_finsum, Finset.sum_congr rfl fun e _ ↦ hνE e]

private lemma secondSymanzikPoly_dite_sq_eq {G : Graph α β} [Finite E(G)] (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) {m : β → ℝ} {mE : E(G) → ℝ}
    (hmE : ∀ e : E(G), mE e = m e.1) (x : β → ℝ) :
    G.secondSymanzikPoly D P (fun b ↦ @dite ℝ (b ∈ E(G)) (Classical.propDecidable _)
        (fun h ↦ mE ⟨b, h⟩ ^ 2) (fun _ ↦ 0)) x = G.secondSymanzikPoly D P (fun b ↦ m b ^ 2) x := by
  have _ := Fintype.ofFinite E(G)
  rw [Graph.secondSymanzikPoly_def, Graph.secondSymanzikPoly_def]
  congr 2; rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G)),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G))]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbG := (Set.toFinite E(G)).mem_toFinset.mp hb
  by_cases h : b ∈ E(G)
  · simp [h, hmE ⟨b, h⟩]
  · exact absurd hbG h

/-- Pointwise bridge equating `Gamma(ω₀) * simplexWeight` to
`(Z_G / J(G)) * symanzikWeight * tropSimplexDensity` on `openSimplex`. -/
theorem simplexWeight_eq_prefactor_mul_symanzikWeight_mul_tropSimplexDensity
    {G : Graph α β} [Fintype V(G)] [Fintype E(G)] {ι : Type*} [Fintype ι] [DecidableEq α]
    [DecidableEq ι] (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) {o : G.Orientation}
    {v₀ : V(G)} {M : Matrix E(G) ι ℝ} (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0)
    {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) {m : β → ℝ}
    {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G))))
    {y : Fin (Fintype.card E(G) - 1) → ℝ} (hy : y ∈ openSimplex (Fintype.card E(G) - 1)) :
    Real.Gamma (superficialDeg G D ν) * simplexWeight hE M p mE νE y =
      (feynmanPrefactor G D ν P m / heppBound G D ν P m) *
        symanzikWeight G D P m ν (edgeExtend G (simplexParam hE y)) *
        tropSimplexDensity G hE D ν P m y := by
  let _ := Classical.decEq β
  let x := edgeExtend G (simplexParam hE y)
  have hx : ∀ b ∈ E(G), 0 < x b := fun b hb ↦ by
    dsimp only [x]; rw [edgeExtend_coe G (simplexParam hE y) ⟨b, hb⟩]
    exact simplexParam_pos_of_mem hE hy ⟨b, hb⟩
  have hU_eq : (schwingerLaplacian M (simplexParam hE y)).det = G.firstSymanzikPoly x := by
    rw [schwingerLaplacian_eq_loopLaplacian, ← Graph.det_loopLaplacian_eq_firstSymanzikPoly hG hM x]
    congr 2; ext e; exact (edgeExtend_coe G (simplexParam hE y) e).symm
  have hV_eq : schurPolyV M p mE (simplexParam hE y) = symanzikQuot G D P m x := by
    have hmul := schurPolyV_eq_secondSymanzikPoly_div hG hM hP hp mE hx
    rw [secondSymanzikPoly_dite_sq_eq D P hmE,
      show (fun e : E(G) ↦ x e.1) = simplexParam hE y from funext fun e ↦ edgeExtend_coe ..]
      at hmul
    rw [symanzikQuot_def, ← hmul, mul_div_cancel_left₀ _ (G.firstSymanzikPoly_pos hG hx).ne']
  have hsupp := secondSymanzikMvPoly_support_nonempty_of_not_mms hG hP hne
  have hUpos := G.firstSymanzikPoly_pos hG hx
  have hUtr_pos := firstSymanzikTrop_pos hG hx
  have hFtr_pos := secondSymanzikTrop_pos hsupp hx
  have hVpos : 0 < symanzikQuot G D P m x := by
    rw [symanzikQuot_def]
    exact div_pos (lt_of_lt_of_le (mul_pos (secondSymanzikMinScale_pos hsupp) hFtr_pos)
      (secondSymanzikMinScale_mul_trop_le hsupp fun b hb ↦ (hx b hb).le)) hUpos
  have hVtr_pos : 0 < tropV G D P m x := by
    rw [← symanzikTropQuot_eq_tropV hG D P m x hsupp, symanzikTropQuot_def]
    exact div_pos hFtr_pos hUtr_pos
  have hprod_eq : (∏ e : E(G), simplexParam hE y e ^ (νE e - 1) / Real.Gamma (νE e)) =
      (∏ e : E(G), Real.Gamma (ν e.1))⁻¹ * ∏ e : E(G), simplexParam hE y e ^ (ν e.1 - 1) := by
    simp_rw [hνE, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]; ring
  have hpref : feynmanPrefactor G D ν P m / heppBound G D ν P m =
      (∏ e : E(G), Real.Gamma (ν e.1))⁻¹ * Real.Gamma (superficialDeg G D ν) := by
    rw [feynmanPrefactor_def]; field_simp [(heppBound_pos G D ν P m hω).ne']
  rw [simplexWeight_def, hU_eq, hV_eq, superficialDeg_eq_sub hG hM D hνE, hprod_eq, hpref,
    symanzikWeight_def, tropWeight_def, symanzikTropQuot_eq_tropV hG D P m x hsupp,
    tropSimplexDensity_def, tropEdgeDensity_def]
  rw [Real.div_rpow hUtr_pos.le hUpos.le, Real.div_rpow hVtr_pos.le hVpos.le]
  have hUt0 : firstSymanzikTrop G x ^ ((D : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hUtr_pos _).ne'
  have hVt0 : tropV G D P m x ^ superficialDeg G D ν ≠ 0 := (Real.rpow_pos_of_pos hVtr_pos _).ne'
  have hcancel : ∀ a b c d u v g : ℝ, u ≠ 0 → v ≠ 0 →
      a * ((g⁻¹ * b) / (c * d)) = (g⁻¹ * a) * ((u / c) * (v / d)) * (b / (u * v)) :=
    fun a b c d u v g hu hv ↦ by
      simp only [div_eq_mul_inv, mul_inv]
      calc a * (g⁻¹ * b * (c⁻¹ * d⁻¹))
          = a * (g⁻¹ * b * (c⁻¹ * d⁻¹)) * (u * u⁻¹) * (v * v⁻¹) := by
              rw [mul_inv_cancel₀ hu, mul_inv_cancel₀ hv, mul_one, mul_one]
        _ = _ := by ring
  exact hcancel _ _ _ _ _ _ _ hUt0 hVt0

private lemma continuous_edgeExtend {G : Graph α β} (b : β) :
    Continuous fun x : E(G) → ℝ ↦ edgeExtend G x b := by
  by_cases hb : b ∈ E(G)
  · exact (continuous_apply ⟨b, hb⟩).congr fun x ↦ (edgeExtend_coe G x ⟨b, hb⟩).symm
  · exact continuous_const.congr fun x ↦ (edgeExtend_of_notMem G x hb).symm

private lemma continuous_sup'_monomialEval {G : Graph α β} (s : Finset (β →₀ ℕ))
    (hs : s.Nonempty) :
    Continuous fun x : E(G) → ℝ ↦ s.sup' hs fun q ↦ monomialEval (edgeExtend G x) q := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton q =>
    simp only [Finset.sup'_singleton, monomialEval_def, Finsupp.prod]
    exact continuous_finsetProd _ fun b _ ↦ (continuous_edgeExtend b).pow _
  | cons q s hnq hs' ih =>
    simp_rw [Finset.sup'_cons hs']
    have hq : Continuous fun x : E(G) → ℝ ↦ monomialEval (edgeExtend G x) q := by
      simp only [monomialEval_def, Finsupp.prod]
      exact continuous_finsetProd _ fun b _ ↦ (continuous_edgeExtend b).pow _
    exact hq.sup ih

private lemma continuous_tropicalApprox_edgeExtend {G : Graph α β} (p0 : MvPolynomial β ℝ) :
    Continuous fun x : E(G) → ℝ ↦ tropicalApprox p0 (edgeExtend G x) := by
  rw [show (fun x : E(G) → ℝ ↦ tropicalApprox p0 (edgeExtend G x)) = fun x ↦
      if h : p0.support.Nonempty then p0.support.sup' h (fun q ↦ monomialEval (edgeExtend G x) q)
      else 0 from funext fun x ↦ tropicalApprox_def p0 _]
  split_ifs with hp0
  · exact continuous_sup'_monomialEval p0.support hp0
  · exact continuous_const

private lemma continuous_eval_edgeExtend {G : Graph α β} (p0 : MvPolynomial β ℝ) :
    Continuous fun x : E(G) → ℝ ↦ MvPolynomial.eval (edgeExtend G x) p0 := by
  rw [show (fun x : E(G) → ℝ ↦ MvPolynomial.eval (edgeExtend G x) p0) = fun x ↦
      ∑ q ∈ p0.support, p0.coeff q * q.prod fun b k ↦ (edgeExtend G x b) ^ k from
    funext fun x ↦ by
      conv_lhs => rw [MvPolynomial.as_sum p0]
      simp only [map_sum, MvPolynomial.eval_monomial]]
  exact continuous_finsetSum _ fun q _ ↦
    continuous_const.mul (continuous_finsetProd _ fun b _ ↦ (continuous_edgeExtend b).pow _)

private lemma measurable_simplexWeight {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    {D : ℕ} (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ) (p : E → EuclideanSpace ℝ (Fin D))
    (m ν : E → ℝ) : Measurable (simplexWeight hE M p m ν) := by
  have hL : Continuous (schwingerLaplacian M) :=
    continuous_pi fun _ ↦ continuous_pi fun _ ↦ by simp_rw [schwingerLaplacian_apply]; fun_prop
  have hu (ℓ : ι) : Continuous fun x : E → ℝ ↦ loopShiftVec M p x ℓ := by
    simp_rw [loopShiftVec_apply]; fun_prop
  have hinv (ℓ ℓ' : ι) : Measurable fun x : E → ℝ ↦ (schwingerLaplacian M x)⁻¹ ℓ ℓ' := by
    rw [show (fun x : E → ℝ ↦ (schwingerLaplacian M x)⁻¹ ℓ ℓ') =
        fun x ↦ (schwingerLaplacian M x).det⁻¹ * (schwingerLaplacian M x).adjugate ℓ ℓ' from
      funext fun x ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
    exact hL.matrix_det.measurable.inv.mul
      ((continuous_apply ℓ').comp ((continuous_apply ℓ).comp hL.matrix_adjugate)).measurable
  have hsp := measurable_simplexParam hE
  have hmV : Measurable fun y ↦ schurPolyV M p m (simplexParam hE y) := by
    simp_rw [schurPolyV_def]
    exact ((Finset.measurable_sum _ fun e _ ↦ ((measurable_pi_apply e).comp hsp).mul
      measurable_const).sub (Finset.measurable_sum _ fun ℓ _ ↦ Finset.measurable_sum _ fun ℓ' _ ↦
        (((hu ℓ).inner (hu ℓ')).measurable.comp hsp).mul ((hinv ℓ ℓ').comp hsp)))
  rw [show simplexWeight hE M p m ν = fun y ↦
      (∏ e : E, simplexParam hE y e ^ (ν e - 1) / Real.Gamma (ν e)) /
        ((schwingerLaplacian M (simplexParam hE y)).det ^ ((D : ℝ) / 2) *
          schurPolyV M p m (simplexParam hE y) ^
            ((∑ e : E, ν e) - (D * Fintype.card ι : ℝ) / 2)) from
    funext fun y ↦ simplexWeight_def hE M p m ν y]
  exact (Finset.measurable_prod _ fun e _ ↦
      (((measurable_pi_apply e).comp hsp).pow_const _).div_const _).div
    (((hL.matrix_det.measurable.comp hsp).pow_const _).mul (hmV.pow_const _))

/-- **Tropical-Schwinger Feynman Integral Identity (`feynsamp.tex:342-375`)**:
expresses `feynmanIntegralENNReal` as `Z_G` times the expectation over `gammaMeasure`,
`tropMeasure`, and `stdGaussian` weighted by `symanzikWeight`. -/
theorem feynmanIntegralENNReal_eq_tropMeasure_integral
    {G : Graph α β} [Fintype V(G)] [Fintype E(G)] {ι : Type*} [Fintype ι] [DecidableEq α]
    [DecidableEq ι] [LinearOrder ι] (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G))
    {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ} (hM : o.IsUnimodularCycleBasis v₀ M)
    {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0)
    {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) {m : β → ℝ}
    {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) (hν : ∀ e, 0 < νE e) (hω₀ : 0 < superficialDeg G D ν)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G))))
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞} (hf : Measurable f) :
    feynmanIntegralENNReal D M p mE νE f =
      ENNReal.ofReal (feynmanPrefactor G D ν P m) *
        ∫⁻ lam, (∫⁻ y,
          ENNReal.ofReal (symanzikWeight G D P m ν (edgeExtend G (simplexParam hE y))) *
            ∫⁻ q : ι → EuclideanSpace ℝ (Fin D),
              f (simplexLoopMom hE M p mE y lam q)
                ∂(Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D)))
          ∂(tropMeasure G hE D ν P m))
          ∂(gammaMeasure (superficialDeg G D ν) 1) := by
  let _ := Classical.decEq β
  have hdeg := superficialDeg_eq_sub hG hM D hνE
  have hsupp := secondSymanzikMvPoly_support_nonempty_of_not_mms hG hP hne
  have hL : ∀ y ∈ openSimplex (Fintype.card E(G) - 1),
      (schwingerLaplacian M (simplexParam hE y)).PosDef := fun y hy ↦ by
    rw [schwingerLaplacian_eq_loopLaplacian,
      show simplexParam hE y = fun e : E(G) ↦ edgeExtend G (simplexParam hE y) e.1 from
        funext fun e ↦ (edgeExtend_coe ..).symm]
    exact Graph.posDef_loopLaplacian hG hM fun b hb ↦ by
      rw [← Subtype.coe_mk b hb, edgeExtend_coe]; exact simplexParam_pos_of_mem hE hy ⟨b, hb⟩
  have hV : ∀ y ∈ openSimplex (Fintype.card E(G) - 1),
      0 < schurPolyV M p mE (simplexParam hE y) := fun y hy ↦ by
    let x := edgeExtend G (simplexParam hE y)
    have hx : ∀ b ∈ E(G), 0 < x b := fun b hb ↦ by
      dsimp only [x]; rw [edgeExtend_coe G (simplexParam hE y) ⟨b, hb⟩]
      exact simplexParam_pos_of_mem hE hy ⟨b, hb⟩
    have hmul := schurPolyV_eq_secondSymanzikPoly_div hG hM hP hp mE hx
    rw [secondSymanzikPoly_dite_sq_eq D P hmE,
      show (fun e : E(G) ↦ x e.1) = simplexParam hE y from funext fun e ↦ edgeExtend_coe ..]
      at hmul
    have hFpos : 0 < G.secondSymanzikPoly D P (fun b ↦ m b ^ 2) x := lt_of_lt_of_le
      (mul_pos (secondSymanzikMinScale_pos hsupp) (secondSymanzikTrop_pos hsupp hx))
      (secondSymanzikMinScale_mul_trop_le hsupp fun b hb ↦ (hx b hb).le)
    exact pos_of_mul_pos_right (hmul ▸ hFpos) (G.firstSymanzikPoly_pos hG hx).le
  have hD := ae_propagator_pos_of_genDeg_pos hG hM hP hp hmE hνE hν hne hω
  rw [feynmanIntegralENNReal_eq_gamma_simplex_gaussian D hE M p mE νE hD hν
    (hdeg ▸ hω₀) hL hV hf]
  simp_rw [← simplexWeight_def, ← simplexLoopMom_def, hdeg]
  have hsp : Measurable (simplexParam hE) := measurable_simplexParam hE
  have hmU : Measurable fun y ↦ G.firstSymanzikPoly (edgeExtend G (simplexParam hE y)) := by
    simp_rw [← Graph.eval_firstSymanzikMvPoly (R := ℝ) G]
    exact (continuous_eval_edgeExtend G.firstSymanzikMvPoly).measurable.comp hsp
  have hmF : Measurable fun y ↦
      G.secondSymanzikPoly D P (fun e ↦ m e ^ 2) (edgeExtend G (simplexParam hE y)) := by
    simp_rw [← Graph.eval_secondSymanzikMvPoly G D P (fun e ↦ m e ^ 2)]
    exact (continuous_eval_edgeExtend
      (G.secondSymanzikMvPoly D P (fun e ↦ m e ^ 2))).measurable.comp hsp
  have hmUtr : Measurable fun y ↦ firstSymanzikTrop G (edgeExtend G (simplexParam hE y)) := by
    simp_rw [firstSymanzikTrop_def]
    exact (continuous_tropicalApprox_edgeExtend G.firstSymanzikMvPoly).measurable.comp hsp
  have hmFtr :
      Measurable fun y ↦ secondSymanzikTrop G D P m (edgeExtend G (simplexParam hE y)) := by
    simp_rw [secondSymanzikTrop_def]
    exact (continuous_tropicalApprox_edgeExtend
      (G.secondSymanzikMvPoly D P (fun e ↦ m e ^ 2))).measurable.comp hsp
  have hmeas_trop : AEMeasurable (fun y ↦ ENNReal.ofReal (tropSimplexDensity G hE D ν P m y))
      (volume.restrict (openSimplex (Fintype.card E(G) - 1))) := by
    have hm1 : Measurable fun y ↦ ∏ e : E(G), simplexParam hE y e ^ (ν e.1 - 1) :=
      Finset.measurable_prod _ fun e _ ↦ ((measurable_pi_apply e).comp hsp).pow_const _
    have heq_V (y) : tropV G D P m (edgeExtend G (simplexParam hE y)) =
        symanzikTropQuot G D P m (edgeExtend G (simplexParam hE y)) :=
      (symanzikTropQuot_eq_tropV hG D P m _ hsupp).symm
    simp_rw [tropSimplexDensity_def, tropEdgeDensity_def, heq_V, symanzikTropQuot_def]
    exact (hm1.div
      ((hmUtr.pow_const _).mul ((hmFtr.div hmUtr).pow_const _))).ennreal_ofReal.aemeasurable
  have hmeas_W : Measurable fun y ↦
      ENNReal.ofReal (symanzikWeight G D P m ν (edgeExtend G (simplexParam hE y))) := by
    simp_rw [symanzikWeight_def, tropWeight_def, symanzikQuot_def, symanzikTropQuot_def]
    exact (((hmUtr.div hmU).pow_const _).mul
      (((hmFtr.div hmUtr).div (hmF.div hmU)).pow_const _)).ennreal_ofReal
  have hGamma : 0 < Real.Gamma (superficialDeg G D ν) := Real.Gamma_pos_of_pos hω₀
  have hJ : 0 < heppBound G D ν P m := heppBound_pos G D ν P m hω
  have hZ : 0 < feynmanPrefactor G D ν P m :=
    feynmanPrefactor_pos G D ν P m hω₀ (fun b hb ↦ by simpa only [hνE] using hν ⟨b, hb⟩) hω
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_pos_gammaMeasure (superficialDeg G D ν) 1] with lam hlam
  rw [tropMeasure_def, lintegral_smul_measure, smul_eq_mul]
  have hmeas_q : AEMeasurable (fun y ↦
      ENNReal.ofReal (symanzikWeight G D P m ν (edgeExtend G (simplexParam hE y))) *
        ∫⁻ q : ι → EuclideanSpace ℝ (Fin D), f (simplexLoopMom hE M p mE y lam q)
          ∂(Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))))
      (volume.restrict (openSimplex (Fintype.card E(G) - 1))) := by
    have hae_q : (fun y ↦ ∫⁻ q : ι → EuclideanSpace ℝ (Fin D),
        f (simplexLoopMom hE M p mE y lam q)
          ∂(Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D)))) =ᵐ[
            volume.restrict (openSimplex (Fintype.card E(G) - 1))]
        fun y ↦ schwingerReducedKernel hE M p mE νE f lam y /
          ENNReal.ofReal (simplexWeight hE M p mE νE y) := by
      filter_upwards [ae_restrict_mem (measurableSet_openSimplex _)] with y hy
      have hw_pos : 0 < simplexWeight hE M p mE νE y := by
        rw [simplexWeight_def]
        exact div_pos (Finset.prod_pos fun e _ ↦ div_pos (Real.rpow_pos_of_pos
          (simplexParam_pos_of_mem hE hy e) _) (Real.Gamma_pos_of_pos (hν e)))
          (mul_pos (Real.rpow_pos_of_pos (hL y hy).det_pos _) (Real.rpow_pos_of_pos (hV y hy) _))
      rw [schwingerReducedKernel_eq_stdGaussian hE M p mE νE hy (hL y hy) (hV y hy) hν hf hlam,
        mul_comm (ENNReal.ofReal _), mul_div_assoc,
        ENNReal.div_self (ENNReal.ofReal_pos.mpr hw_pos).ne' ENNReal.ofReal_ne_top, mul_one]
    exact hmeas_W.aemeasurable.mul (AEMeasurable.congr
      ((measurable_schwingerReducedKernel_y hE M p mE νE hf lam).div
        (measurable_simplexWeight hE M p mE νE).ennreal_ofReal).aemeasurable hae_q.symm)
  rw [lintegral_withDensity_eq_lintegral_mul₀ hmeas_trop hmeas_q, ← mul_assoc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hJ).ne'))]
  refine setLIntegral_congr_fun (measurableSet_openSimplex _) fun y hy ↦ ?_
  have hD_nn : 0 ≤ tropSimplexDensity G hE D ν P m y := by
    rw [tropSimplexDensity_def, tropEdgeDensity_def]
    have hx_nn : ∀ b ∈ E(G), 0 ≤ edgeExtend G (simplexParam hE y) b := fun b hb ↦ by
      rw [← Subtype.coe_mk b hb, edgeExtend_coe]; exact (simplexParam_pos_of_mem hE hy ⟨b, hb⟩).le
    exact div_nonneg (Finset.prod_nonneg fun e _ ↦ Real.rpow_nonneg
      (simplexParam_pos_of_mem hE hy e).le _) (mul_nonneg (Real.rpow_nonneg
        (firstSymanzikTrop_nonneg G hx_nn) _) (Real.rpow_nonneg (by
          rw [← symanzikTropQuot_eq_tropV hG D P m _ hsupp, symanzikTropQuot_def]
          exact div_nonneg (secondSymanzikTrop_nonneg G D P m hx_nn)
            (firstSymanzikTrop_nonneg G hx_nn)) _))
  have hfac := simplexWeight_eq_prefactor_mul_symanzikWeight_mul_tropSimplexDensity hG hE hM hP hp
    hmE hνE hne hω hy
  have hfac' : ENNReal.ofReal (Real.Gamma (superficialDeg G D ν)) *
      ENNReal.ofReal (simplexWeight hE M p mE νE y) =
      ENNReal.ofReal (feynmanPrefactor G D ν P m) * (ENNReal.ofReal (heppBound G D ν P m))⁻¹ *
        (ENNReal.ofReal (tropSimplexDensity G hE D ν P m y) *
          ENNReal.ofReal (symanzikWeight G D P m ν (edgeExtend G (simplexParam hE y)))) := by
    rw [← ENNReal.ofReal_mul hGamma.le, hfac, ← ENNReal.ofReal_inv_of_pos hJ,
      ← ENNReal.ofReal_mul hZ.le, ← ENNReal.ofReal_mul hD_nn,
      ← ENNReal.ofReal_mul (mul_nonneg hZ.le (inv_pos.mpr hJ).le), div_eq_mul_inv]; ring_nf
  dsimp only [Pi.mul_apply]; rw [← mul_assoc, hfac']; simp only [mul_assoc]

end TropicalMeasureAndBridge

end Papers.arxiv_2504_09613
