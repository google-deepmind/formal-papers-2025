module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Optimal Algorithms for
   Nonlinear Estimation with Convex Models", arXiv:2512.20826 (v1),
   https://arxiv.org/abs/2512.20826.
   Original paper copyright (c) 2025 Simon Foucart (retained under CC BY 4.0), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the legalcode). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2512_20826.ConvexPrograms

import PaperLib.Optimization.LinearProgramming.RobustDuality
import Papers.arxiv_2512_20826.Separation

/-!
# Polytopal Models and Linear Programs in `ℓ_∞`-Spaces (`arxiv-2512.20826`)

Section 3.2 of `arXiv:2512.20826v1`: polytopal model sets `K^{poly}` in `ℓ_∞^N`,
linear-programming strong-duality formulas for their support functions against `ℓ_1^N`
functionals, and linear programs for optimal sup-affine algorithm construction (Eq. (11))
and fixed sup-affine error evaluation (Eq. (12)) over `Convexity.StdSimplex`.

## Main declarations

* `Papers.«arxiv-2512.20826».norm_sum_mul_le_norm_mul`,
  `Papers.«arxiv-2512.20826».linfPairing`, `Papers.«arxiv-2512.20826».norm_linfPairing`,
  `Papers.«arxiv-2512.20826».polytopeModel`, `Papers.«arxiv-2512.20826».zero_mem_polytopeModel`,
  `Papers.«arxiv-2512.20826».convex_polytopeModel`,
  `Papers.«arxiv-2512.20826».isClosed_polytopeModel`: `ℓ_1^N`--`ℓ_∞^N` pairing, dual norm, and
  polytopal model `K^{poly}`.
* `Papers.«arxiv-2512.20826».esupportFun_polytopeModel_le_iff`,
  `Papers.«arxiv-2512.20826».esupportFun_polytopeModel_eq_iInf`,
  `Papers.«arxiv-2512.20826».bddAbove_polytopeModel_iff_exists_dual`,
  `Papers.«arxiv-2512.20826».isLeast_polytopeModel_dual`,
  `Papers.«arxiv-2512.20826».supportFun_polytopeModel_eq_sInf`: LP strong-duality formulas for
  extended-real and real-valued support functions of `K^{poly}`.
* `Papers.«arxiv-2512.20826».polytopeObs`,
  `Papers.«arxiv-2512.20826».IsPolytopeOptLPFeasible`,
  `Papers.«arxiv-2512.20826».exists_st_isPolytopeOptLPFeasible_iff`,
  `Papers.«arxiv-2512.20826».worstCaseError_le_of_isPolytopeOptLPFeasible`,
  `Papers.«arxiv-2512.20826».exists_optimal_polytopeOptLP`,
  `Papers.«arxiv-2512.20826».optimal_supAffine_of_isLeast_polytopeOptLP`: LP for optimal
  sup-affine recovery.
* `Papers.«arxiv-2512.20826».polytopeObsAdjoint`,
  `Papers.«arxiv-2512.20826».IsPolytopeFixedLPFeasible`,
  `Papers.«arxiv-2512.20826».exists_st_isPolytopeFixedLPFeasible_iff`,
  `Papers.«arxiv-2512.20826».isLeast_polytopeFixedLP`,
  `Papers.«arxiv-2512.20826».worstCaseError_polytopeModel_supAffineFun_eq_sInf`: LP for fixed
  sup-affine estimation error `e(δ_{b, z})`.

## Source correspondence

Read against `OR_NonlinearQ_v3.tex` (`arXiv:2512.20826v1`):

* Section 3.2 (lines 1145--1165): `Papers.«arxiv-2512.20826».linfPairing`,
  `Papers.«arxiv-2512.20826».norm_linfPairing`, `Papers.«arxiv-2512.20826».polytopeModel`,
  `Papers.«arxiv-2512.20826».esupportFun_polytopeModel_le_iff`,
  `Papers.«arxiv-2512.20826».esupportFun_polytopeModel_eq_iInf`,
  `Papers.«arxiv-2512.20826».bddAbove_polytopeModel_iff_exists_dual`,
  `Papers.«arxiv-2512.20826».isLeast_polytopeModel_dual`,
  `Papers.«arxiv-2512.20826».supportFun_polytopeModel_eq_sInf`.
* Section 3.2 (lines 1166--1223, Eq. (11), Eq. (12)):
  `Papers.«arxiv-2512.20826».polytopeObs`, `Papers.«arxiv-2512.20826».IsPolytopeOptLPFeasible`,
  `Papers.«arxiv-2512.20826».exists_st_isPolytopeOptLPFeasible_iff`,
  `Papers.«arxiv-2512.20826».worstCaseError_le_of_isPolytopeOptLPFeasible`,
  `Papers.«arxiv-2512.20826».exists_optimal_polytopeOptLP`,
  `Papers.«arxiv-2512.20826».optimal_supAffine_of_isLeast_polytopeOptLP`,
  `Papers.«arxiv-2512.20826».polytopeObsAdjoint`,
  `Papers.«arxiv-2512.20826».IsPolytopeFixedLPFeasible`,
  `Papers.«arxiv-2512.20826».exists_st_isPolytopeFixedLPFeasible_iff`,
  `Papers.«arxiv-2512.20826».isLeast_polytopeFixedLP`,
  `Papers.«arxiv-2512.20826».worstCaseError_polytopeModel_supAffineFun_eq_sInf`.

## Formalization Notes

None.
-/

public section

open Set
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2512_20826

/-! ### 1. `ℓ_1^N`--`ℓ_∞^N` duality pairing and polytopal model `K^{poly}` -/

section PolytopeModel

variable {N : ℕ}

/-- Hölder bound `‖∑ j : Fin N, g j * f j‖ ≤ ‖g‖ * ‖f‖` pairing `g ∈ ℓ_1^N` with `f ∈ ℓ_∞^N`. -/
theorem norm_sum_mul_le_norm_mul (g : PiLp 1 (fun _ : Fin N ↦ ℝ))
    (f : PiLp ∞ (fun _ : Fin N ↦ ℝ)) : ‖∑ j : Fin N, g j * f j‖ ≤ ‖g‖ * ‖f‖ := by
  rw [Real.norm_eq_abs, PiLp.norm_eq_of_L1, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, ← Real.norm_eq_abs (g j), ← Real.norm_eq_abs (f j)]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le f j) (norm_nonneg (g j))

/-- Continuous linear functional `f ↦ ∑ j : Fin N, g j * f j` on `ℓ_∞^N` induced by `g ∈ ℓ_1^N`. -/
noncomputable def linfPairing (g : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    StrongDual ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑ j : Fin N, g j * f j
      map_add' := fun f₁ f₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by simp [Finset.mul_sum, mul_left_comm] }
    ‖g‖ (norm_sum_mul_le_norm_mul g)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».linfPairing`. -/
theorem linfPairing_def (g : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    linfPairing g =
      LinearMap.mkContinuous
        { toFun := fun f ↦ ∑ j : Fin N, g j * f j
          map_add' := fun f₁ f₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c f ↦ by simp [Finset.mul_sum, mul_left_comm] }
        ‖g‖ (norm_sum_mul_le_norm_mul g) := by rfl

@[simp, grind =]
theorem linfPairing_apply (g : PiLp 1 (fun _ : Fin N ↦ ℝ)) (f : PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    linfPairing g f = ∑ j : Fin N, g j * f j := by rfl

@[simp, grind =]
theorem linfPairing_zero : linfPairing (0 : PiLp 1 (fun _ : Fin N ↦ ℝ)) = 0 := by ext f; simp

@[simp, grind =]
theorem linfPairing_add (g₁ g₂ : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    linfPairing (g₁ + g₂) = linfPairing g₁ + linfPairing g₂ := by
  ext f; simp [add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem linfPairing_smul (c : ℝ) (g : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    linfPairing (c • g) = c • linfPairing g := by ext f; simp [Finset.mul_sum, mul_assoc]

@[simp, grind =]
theorem linfPairing_neg (g : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    linfPairing (-g) = -linfPairing g := by ext f; simp [Finset.sum_neg_distrib]

@[simp, grind =]
theorem linfPairing_sub (g₁ g₂ : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    linfPairing (g₁ - g₂) = linfPairing g₁ - linfPairing g₂ := by
  ext f; simp [sub_mul, Finset.sum_sub_distrib]

theorem linfPairing_sum {ι : Type*} (s : Finset ι) (g : ι → PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    linfPairing (∑ i ∈ s, g i) = ∑ i ∈ s, linfPairing (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Pairing with the `j`-th `ℓ_1^N` basis vector extracts coordinate `f j`. -/
@[grind =]
theorem linfPairing_single_one (j : Fin N) (f : PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    linfPairing (WithLp.toLp 1 (Pi.single j (1 : ℝ))) f = f j := by simp

/-- The operator norm of `linfPairing g` on `ℓ_∞^N` equals the `ℓ_1^N` norm `‖g‖`. -/
@[simp]
theorem norm_linfPairing (g : PiLp 1 (fun _ : Fin N ↦ ℝ)) : ‖linfPairing g‖ = ‖g‖ := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) (norm_sum_mul_le_norm_mul g)) ?_
  rcases isEmpty_or_nonempty (Fin N) with hEmpty | hNe
  · simp [Subsingleton.elim g 0]
  · let f : PiLp ∞ (fun _ : Fin N ↦ ℝ) :=
      WithLp.toLp ∞ (fun j ↦ if 0 ≤ g j then (1 : ℝ) else -1)
    have hf_norm : ‖f‖ ≤ 1 := by
      rw [PiLp.norm_eq_ciSup]
      exact ciSup_le fun j ↦ by by_cases hj : 0 ≤ g j <;> simp [f, hj]
    have hpair : linfPairing g f = ‖g‖ := by
      rw [linfPairing_apply, PiLp.norm_eq_of_L1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : 0 ≤ g j
      · simp [f, hj, Real.norm_eq_abs, abs_of_nonneg hj]
      · simp [f, hj, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hj)]
    calc ‖g‖ = linfPairing g f := hpair.symm
      _ ≤ ‖linfPairing g f‖ := Real.le_norm_self _
      _ ≤ ‖linfPairing g‖ * ‖f‖ := (linfPairing g).le_opNorm f
      _ ≤ ‖linfPairing g‖ * 1 := mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)
      _ = ‖linfPairing g‖ := mul_one _

/-- The polytopal model set `K^{poly} = {f ∈ ℓ_∞^N | ∀ ℓ : L, ⟨a ℓ, f⟩ ≤ 1}` associated with a
family `a : L → ℓ_1^N`. -/
def polytopeModel {L : Type*} (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    Set (PiLp ∞ (fun _ : Fin N ↦ ℝ)) :=
  {f | ∀ ℓ : L, linfPairing (a ℓ) f ≤ 1}

/-- Definitional expansion of `Papers.«arxiv-2512.20826».polytopeModel`. -/
theorem polytopeModel_def {L : Type*} (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    polytopeModel a = {f | ∀ ℓ : L, linfPairing (a ℓ) f ≤ 1} := by rfl

@[simp, grind =]
theorem mem_polytopeModel_iff {L : Type*} {a : L → PiLp 1 (fun _ : Fin N ↦ ℝ)}
    {f : PiLp ∞ (fun _ : Fin N ↦ ℝ)} :
    f ∈ polytopeModel a ↔ ∀ ℓ : L, linfPairing (a ℓ) f ≤ 1 := Iff.rfl

/-- The origin `0 ∈ ℓ_∞^N` always belongs to `polytopeModel a`. -/
theorem zero_mem_polytopeModel {L : Type*} (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    (0 : PiLp ∞ (fun _ : Fin N ↦ ℝ)) ∈ polytopeModel a := by simp

/-- Every polytopal model `polytopeModel a` is nonempty. -/
theorem polytopeModel_nonempty {L : Type*} (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    (polytopeModel a).Nonempty := ⟨0, zero_mem_polytopeModel a⟩

/-- Every polytopal model `polytopeModel a` is convex in `ℓ_∞^N`. -/
theorem convex_polytopeModel {L : Type*} (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    Convex ℝ (polytopeModel a) := by
  intro f₁ hf₁ f₂ hf₂ c₁ c₂ hc₁ hc₂ hsum ℓ
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  calc c₁ * linfPairing (a ℓ) f₁ + c₂ * linfPairing (a ℓ) f₂
      ≤ c₁ * 1 + c₂ * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hf₁ ℓ) hc₁) (mul_le_mul_of_nonneg_left (hf₂ ℓ) hc₂)
    _ = 1 := by linarith

/-- Every polytopal model `polytopeModel a` is closed in `ℓ_∞^N`. -/
theorem isClosed_polytopeModel {L : Type*} (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    IsClosed (polytopeModel a) := by
  have hEq : polytopeModel a = ⋂ ℓ : L, {f | linfPairing (a ℓ) f ≤ 1} := by ext f; simp
  rw [hEq]
  exact isClosed_iInter fun ℓ ↦ isClosed_le (linfPairing (a ℓ)).continuous continuous_const

end PolytopeModel

/-! ### 2. Linear-programming strong-duality support function formulas -/

section SupportDuality

variable {N : ℕ} {L : Type*} [Fintype L]

/-- Linear-programming strong-duality threshold characterization for `esupportFun` on
`polytopeModel a`: `sup_{f ∈ K^{poly}} ⟨g, f⟩ ≤ κ` holds if and only if there exists a
nonnegative dual weight vector `s : L → ℝ` decomposing `g = ∑ ℓ, s ℓ • a ℓ` with `∑ ℓ, s ℓ ≤ κ`. -/
theorem esupportFun_polytopeModel_le_iff (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (g : PiLp 1 (fun _ : Fin N ↦ ℝ)) (κ : ℝ) :
    esupportFun (polytopeModel a) (linfPairing g) ≤ (κ : EReal) ↔
      ∃ s : L → ℝ, (∀ ℓ, 0 ≤ s ℓ) ∧ ∑ ℓ : L, s ℓ • a ℓ = g ∧ ∑ ℓ : L, s ℓ ≤ κ := by
  let G : Matrix L (Fin N) ℝ := Matrix.of fun ℓ j ↦ a ℓ j
  let rhs : L → ℝ := fun _ ↦ 1
  have hne : (Matrix.matrixPolyhedron G rhs).Nonempty :=
    ⟨0, Matrix.zero_mem_matrixPolyhedron_iff.mpr fun _ ↦ zero_le_one⟩
  have hprimal : esupportFun (polytopeModel a) (linfPairing g) ≤ (κ : EReal) ↔
      ∀ fRaw ∈ Matrix.matrixPolyhedron G rhs, (fun j ↦ g j) ⬝ᵥ fRaw ≤ κ := by
    rw [esupportFun_le_coe_iff]
    refine ⟨fun h fRaw hfRaw ↦ ?_, fun h f hf ↦ ?_⟩
    · have hf : WithLp.toLp ∞ fRaw ∈ polytopeModel a := fun ℓ ↦ by
        simpa [G, rhs, Matrix.mulVec, dotProduct] using hfRaw ℓ
      simpa [dotProduct] using h (WithLp.toLp ∞ fRaw) hf
    · have hfRaw : WithLp.ofLp f ∈ Matrix.matrixPolyhedron G rhs := fun ℓ ↦ by
        simpa [G, rhs, Matrix.mulVec, dotProduct] using hf ℓ
      simpa [dotProduct] using h (WithLp.ofLp f) hfRaw
  rw [hprimal, Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hne (fun j ↦ g j) κ]
  refine exists_congr fun s ↦ ?_
  have hsum_eq : (Gᵀ *ᵥ s = fun j ↦ g j) ↔ ∑ ℓ : L, s ℓ • a ℓ = g := by
    refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩ <;> ext j
    · simpa [G, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using congrFun hEq j
    · simpa [G, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using
        congrArg (fun v : PiLp 1 (fun _ : Fin N ↦ ℝ) ↦ v j) hEq
  have hnn : (0 ≤ s) ↔ ∀ ℓ, 0 ≤ s ℓ := Pi.le_def
  have hdot : s ⬝ᵥ rhs = ∑ ℓ : L, s ℓ := by simp [rhs, dotProduct]
  rw [hnn, hsum_eq, hdot]

/-- Extended-real linear-programming strong-duality identity for the support function of
`polytopeModel a` at `linfPairing g`. -/
theorem esupportFun_polytopeModel_eq_iInf (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (g : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    esupportFun (polytopeModel a) (linfPairing g) =
      ⨅ (s : L → ℝ) (_ : (∀ ℓ, 0 ≤ s ℓ) ∧ ∑ ℓ : L, s ℓ • a ℓ = g),
        ((∑ ℓ : L, s ℓ : ℝ) : EReal) := by
  refine le_antisymm
    (le_iInf₂ fun s ⟨hs_nn, hs_eq⟩ ↦
      (esupportFun_polytopeModel_le_iff a g (∑ ℓ : L, s ℓ)).mpr ⟨s, hs_nn, hs_eq, le_rfl⟩) ?_
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨κ, hκ_gt, hκ_lt⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨s, hs_nn, hs_eq, hs_le⟩ := (esupportFun_polytopeModel_le_iff a g κ).mp hκ_gt.le
  exact not_le_of_gt hκ_lt ((iInf₂_le s ⟨hs_nn, hs_eq⟩).trans (EReal.coe_le_coe_iff.mpr hs_le))

/-- A linear functional `linfPairing g` is bounded above on `polytopeModel a` if and only if `g`
belongs to the conic hull of `{a ℓ | ℓ : L}`. -/
theorem bddAbove_polytopeModel_iff_exists_dual (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (g : PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    BddAbove ((linfPairing g) '' polytopeModel a) ↔
      ∃ s : L → ℝ, (∀ ℓ, 0 ≤ s ℓ) ∧ ∑ ℓ : L, s ℓ • a ℓ = g := by
  constructor
  · rintro ⟨κ, hκ⟩
    obtain ⟨s, hs_nn, hs_eq, _⟩ := (esupportFun_polytopeModel_le_iff a g κ).mp
      (esupportFun_le_coe_iff.mpr fun f hf ↦ hκ ⟨f, hf, rfl⟩)
    exact ⟨s, hs_nn, hs_eq⟩
  · rintro ⟨s, hs_nn, hs_eq⟩
    have hle := (esupportFun_polytopeModel_le_iff a g (∑ ℓ : L, s ℓ)).mpr ⟨s, hs_nn, hs_eq, le_rfl⟩
    exact ⟨∑ ℓ : L, s ℓ, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ esupportFun_le_coe_iff.mp hle f hf⟩

/-- When `linfPairing g` is bounded above on `polytopeModel a`, the dual linear program attains
its minimum at `supportFun (polytopeModel a) (linfPairing g)`. -/
theorem isLeast_polytopeModel_dual (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (g : PiLp 1 (fun _ : Fin N ↦ ℝ))
    (hbdd : BddAbove ((linfPairing g) '' polytopeModel a)) :
    IsLeast ((fun s : L → ℝ ↦ ∑ ℓ : L, s ℓ) ''
        {s | (∀ ℓ, 0 ≤ s ℓ) ∧ ∑ ℓ : L, s ℓ • a ℓ = g})
      (supportFun (polytopeModel a) (linfPairing g)) := by
  have hcoe := esupportFun_eq_coe_supportFun (polytopeModel_nonempty a) hbdd
  have hlower : ∀ s : L → ℝ, (∀ ℓ, 0 ≤ s ℓ) → ∑ ℓ : L, s ℓ • a ℓ = g →
      supportFun (polytopeModel a) (linfPairing g) ≤ ∑ ℓ : L, s ℓ := fun s hs_nn hs_eq ↦
    EReal.coe_le_coe_iff.mp (hcoe ▸
      (esupportFun_polytopeModel_le_iff a g (∑ ℓ : L, s ℓ)).mpr ⟨s, hs_nn, hs_eq, le_rfl⟩)
  obtain ⟨s₀, hs₀_nn, hs₀_eq, hs₀_le⟩ :=
    (esupportFun_polytopeModel_le_iff a g (supportFun (polytopeModel a) (linfPairing g))).mp
      hcoe.le
  refine ⟨⟨s₀, ⟨hs₀_nn, hs₀_eq⟩, le_antisymm hs₀_le (hlower s₀ hs₀_nn hs₀_eq)⟩, ?_⟩
  rintro _ ⟨s, ⟨hs_nn, hs_eq⟩, rfl⟩; exact hlower s hs_nn hs_eq

/-- Real-valued linear-programming strong-duality formula for `supportFun` on `polytopeModel a`
whenever `linfPairing g` is bounded above on `polytopeModel a`. -/
theorem supportFun_polytopeModel_eq_sInf (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (g : PiLp 1 (fun _ : Fin N ↦ ℝ))
    (hbdd : BddAbove ((linfPairing g) '' polytopeModel a)) :
    supportFun (polytopeModel a) (linfPairing g) =
      sInf ((fun s : L → ℝ ↦ ∑ ℓ : L, s ℓ) ''
        {s | (∀ ℓ, 0 ≤ s ℓ) ∧ ∑ ℓ : L, s ℓ • a ℓ = g}) :=
  (isLeast_polytopeModel_dual a g hbdd).csInf_eq.symm

end SupportDuality

/-! ### 3. Linear program for optimal estimation of `γ = sup_{i ∈ I} γ_i` on `K^{poly}` -/

section OptimalSupLinearLP

section Obs
variable {N m : ℕ}

/-- Linear observation operator `Λ : ℓ_∞^N →ₗ[ℝ] ℝ^m` defined coordinatewise by
`(polytopeObs u f) k = ⟨u k, f⟩` for `u : Fin m → ℓ_1^N`. -/
noncomputable def polytopeObs (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun k ↦ (linfPairing (u k) : PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] ℝ)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».polytopeObs`. -/
theorem polytopeObs_def (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) :
    polytopeObs u =
      LinearMap.pi fun k ↦ (linfPairing (u k) : PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] ℝ) := by rfl

@[simp, grind =]
theorem polytopeObs_apply (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (f : PiLp ∞ (fun _ : Fin N ↦ ℝ)) (k : Fin m) :
    polytopeObs u f k = linfPairing (u k) f := by rfl

end Obs

section Feasible
variable {N m : ℕ} {I L : Type*} [Fintype I] [Fintype L]

/-- Feasibility predicate for the linear program constructing an optimal sup-affine estimator for
`γ(f) = sup_{i ∈ I} ⟨w i, f⟩` from observations `polytopeObs u` over `polytopeModel a`. -/
def IsPolytopeOptLPFeasible (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) (w : I → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (e : ℝ) (e' e'' : I → ℝ) (c : I → Fin m → ℝ) (σ : I → Convexity.StdSimplex ℝ I)
    (s t : I → L → ℝ) : Prop :=
  (∀ iStar ℓ, 0 ≤ s iStar ℓ) ∧ (∀ iStar ℓ, 0 ≤ t iStar ℓ) ∧
  (∀ iStar, e' iStar + e'' iStar ≤ 2 * e) ∧
  (∀ iStar, ∑ ℓ : L, s iStar ℓ ≤ e' iStar) ∧ (∀ iStar, ∑ ℓ : L, t iStar ℓ ≤ e'' iStar) ∧
  (∀ iStar, ∑ ℓ : L, s iStar ℓ • a ℓ = w iStar - ∑ k : Fin m, c iStar k • u k) ∧
  (∀ iStar, ∑ ℓ : L, t iStar ℓ • a ℓ =
    -∑ i : I, (σ iStar).weights i • w i + ∑ k : Fin m, c iStar k • u k)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».IsPolytopeOptLPFeasible`. -/
theorem isPolytopeOptLPFeasible_def (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) (w : I → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (e : ℝ) (e' e'' : I → ℝ) (c : I → Fin m → ℝ) (σ : I → Convexity.StdSimplex ℝ I)
    (s t : I → L → ℝ) :
    IsPolytopeOptLPFeasible a u w e e' e'' c σ s t =
      ((∀ iStar ℓ, 0 ≤ s iStar ℓ) ∧ (∀ iStar ℓ, 0 ≤ t iStar ℓ) ∧
       (∀ iStar, e' iStar + e'' iStar ≤ 2 * e) ∧
       (∀ iStar, ∑ ℓ : L, s iStar ℓ ≤ e' iStar) ∧ (∀ iStar, ∑ ℓ : L, t iStar ℓ ≤ e'' iStar) ∧
       (∀ iStar, ∑ ℓ : L, s iStar ℓ • a ℓ = w iStar - ∑ k : Fin m, c iStar k • u k) ∧
       (∀ iStar, ∑ ℓ : L, t iStar ℓ • a ℓ =
         -∑ i : I, (σ iStar).weights i • w i + ∑ k : Fin m, c iStar k • u k)) := by rfl

@[simp, grind =]
theorem isPolytopeOptLPFeasible_iff {a : L → PiLp 1 (fun _ : Fin N ↦ ℝ)}
    {u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)} {w : I → PiLp 1 (fun _ : Fin N ↦ ℝ)}
    {e : ℝ} {e' e'' : I → ℝ} {c : I → Fin m → ℝ} {σ : I → Convexity.StdSimplex ℝ I}
    {s t : I → L → ℝ} :
    IsPolytopeOptLPFeasible a u w e e' e'' c σ s t ↔
      (∀ iStar ℓ, 0 ≤ s iStar ℓ) ∧ (∀ iStar ℓ, 0 ≤ t iStar ℓ) ∧
      (∀ iStar, e' iStar + e'' iStar ≤ 2 * e) ∧
      (∀ iStar, ∑ ℓ : L, s iStar ℓ ≤ e' iStar) ∧ (∀ iStar, ∑ ℓ : L, t iStar ℓ ≤ e'' iStar) ∧
      (∀ iStar, ∑ ℓ : L, s iStar ℓ • a ℓ = w iStar - ∑ k : Fin m, c iStar k • u k) ∧
      (∀ iStar, ∑ ℓ : L, t iStar ℓ • a ℓ =
        -∑ i : I, (σ iStar).weights i • w i + ∑ k : Fin m, c iStar k • u k) := Iff.rfl

/-- Exact equivalence between existence of dual multipliers `(s, t)` in `IsPolytopeOptLPFeasible`
and feasibility of `(e, e', e'', c, σ)` in `IsSupLinearProgFeasible` over `polytopeModel a`. -/
theorem exists_st_isPolytopeOptLPFeasible_iff (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) (w : I → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (e : ℝ) (e' e'' : I → ℝ) (c : I → Fin m → ℝ) (σ : I → Convexity.StdSimplex ℝ I) :
    (∃ s t : I → L → ℝ, IsPolytopeOptLPFeasible a u w e e' e'' c σ s t) ↔
      IsSupLinearProgFeasible (polytopeModel a) (polytopeObs u)
        (fun i ↦ (linfPairing (w i) : PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] ℝ)) e e' e'' c σ := by
  have hfun₁ : ∀ iStar : I,
      (fun f : PiLp ∞ (fun _ : Fin N ↦ ℝ) ↦
        linfPairing (w iStar) f - ∑ k : Fin m, c iStar k * polytopeObs u f k) =
      linfPairing (w iStar - ∑ k : Fin m, c iStar k • u k) :=
    fun _ ↦ by ext f; simp [linfPairing_sum]
  have hfun₂ : ∀ iStar : I,
      (fun f : PiLp ∞ (fun _ : Fin N ↦ ℝ) ↦
        -∑ i : I, (σ iStar).weights i * linfPairing (w i) f +
          ∑ k : Fin m, c iStar k * polytopeObs u f k) =
      linfPairing (-∑ i : I, (σ iStar).weights i • w i + ∑ k : Fin m, c iStar k • u k) :=
    fun _ ↦ by ext f; simp [linfPairing_sum]
  rw [isSupLinearProgFeasible_iff]
  simp_rw [ContinuousLinearMap.coe_coe, hfun₁, hfun₂, esupportFun_polytopeModel_le_iff]
  constructor
  · rintro ⟨s, t, hs_nn, ht_nn, hsum, hs_le, ht_le, hs_eq, ht_eq⟩
    exact ⟨hsum, fun iStar ↦ ⟨s iStar, hs_nn iStar, hs_eq iStar, hs_le iStar⟩,
      fun iStar ↦ ⟨t iStar, ht_nn iStar, ht_eq iStar, ht_le iStar⟩⟩
  · rintro ⟨hsum, hs_ex, ht_ex⟩
    choose s hs_nn hs_eq hs_le using hs_ex
    choose t ht_nn ht_eq ht_le using ht_ex
    exact ⟨s, t, hs_nn, ht_nn, hsum, hs_le, ht_le, hs_eq, ht_eq⟩

end Feasible

section Optimal
variable {N m : ℕ} {I L : Type*} [Fintype I] [Nonempty I] [Fintype L]

/-- Every feasible tuple `(e, e', e'', c, σ, s, t)` of `IsPolytopeOptLPFeasible` yields a
sup-affine estimator `supAffineFun (fun i ↦ e - e'' i) c` on `polytopeModel a` with worst-case
error at most `e`, whence `intrinsicError ≤ e`. -/
theorem worstCaseError_le_of_isPolytopeOptLPFeasible {a : L → PiLp 1 (fun _ : Fin N ↦ ℝ)}
    {u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)} {w : I → PiLp 1 (fun _ : Fin N ↦ ℝ)}
    {e : ℝ} {e' e'' : I → ℝ} {c : I → Fin m → ℝ} {σ : I → Convexity.StdSimplex ℝ I}
    {s t : I → L → ℝ}
    (hfeas : IsPolytopeOptLPFeasible a u w e e' e'' c σ s t) :
    BddAbove ((fun f ↦ dist (⨆ i : I, linfPairing (w i) f)
      (supAffineFun (fun i ↦ e - e'' i) c (polytopeObs u f))) '' polytopeModel a) ∧
      worstCaseError (polytopeModel a) (polytopeObs u)
        (fun f ↦ ⨆ i : I, linfPairing (w i) f) (supAffineFun (fun i ↦ e - e'' i) c) ≤ e ∧
      intrinsicError (polytopeModel a) (polytopeObs u)
        (fun f ↦ ⨆ i : I, linfPairing (w i) f) ≤ e :=
  worstCaseError_le_of_isSupLinearProgFeasible (polytopeModel_nonempty a)
    (isSupLinear_iff.mpr fun _ ↦ rfl)
    ((exists_st_isPolytopeOptLPFeasible_iff a u w e e' e'' c σ).mp ⟨s, t, hfeas⟩)

/-- Existence of an optimal solution to the polytope sup-linear estimation linear program: when the
intrinsic error of `γ(f) = sup_{i ∈ I} ⟨w i, f⟩` on `polytopeModel a` is bounded above, the
minimum value of `e` in `IsPolytopeOptLPFeasible` is attained and equals `intrinsicError`. -/
theorem exists_optimal_polytopeOptLP (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) (w : I → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (hbdd_eb : BddAbove ((fun p : PiLp ∞ (fun _ : Fin N ↦ ℝ) × PiLp ∞ (fun _ : Fin N ↦ ℝ) ↦
      dist (⨆ i : I, linfPairing (w i) p.1) (⨆ i : I, linfPairing (w i) p.2) / 2) ''
      sameObsPairs (polytopeModel a) (polytopeObs u))) :
    (∃ (e' e'' : I → ℝ) (c : I → Fin m → ℝ) (σ : I → Convexity.StdSimplex ℝ I) (s t : I → L → ℝ),
      IsPolytopeOptLPFeasible a u w
        (intrinsicError (polytopeModel a) (polytopeObs u) (fun f ↦ ⨆ i : I, linfPairing (w i) f))
        e' e'' c σ s t) ∧
    IsLeast {e : ℝ | ∃ e' e'' c σ s t, IsPolytopeOptLPFeasible a u w e e' e'' c σ s t}
      (intrinsicError (polytopeModel a) (polytopeObs u) (fun f ↦ ⨆ i : I, linfPairing (w i) f)) ∧
    sInf {e : ℝ | ∃ e' e'' c σ s t, IsPolytopeOptLPFeasible a u w e e' e'' c σ s t} =
      intrinsicError (polytopeModel a) (polytopeObs u) (fun f ↦ ⨆ i : I, linfPairing (w i) f) := by
  let γ : PiLp ∞ (fun _ : Fin N ↦ ℝ) → ℝ := fun f ↦ ⨆ i : I, linfPairing (w i) f
  have hγ : IsSupLinear γ (fun i ↦ (linfPairing (w i) : PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] ℝ)) :=
    isSupLinear_iff.mpr fun _ ↦ rfl
  obtain ⟨⟨e', e'', c, σ, hfeas⟩, hisLeast, hsInf⟩ :=
    exists_optimal_supLinearProg (convex_polytopeModel a) (zero_mem_polytopeModel a) hγ hbdd_eb
  have hset : {e : ℝ | ∃ e' e'' c σ s t, IsPolytopeOptLPFeasible a u w e e' e'' c σ s t} =
      {e : ℝ | ∃ e' e'' c σ, IsSupLinearProgFeasible (polytopeModel a) (polytopeObs u)
        (fun i ↦ (linfPairing (w i) : PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] ℝ)) e e' e'' c σ} := by
    ext e; simp only [Set.mem_ofPred_eq, exists_st_isPolytopeOptLPFeasible_iff]
  obtain ⟨s, t, hst⟩ := (exists_st_isPolytopeOptLPFeasible_iff a u w _ e' e'' c σ).mpr hfeas
  exact ⟨⟨e', e'', c, σ, s, t, hst⟩, hset ▸ hisLeast, hset ▸ hsInf⟩

/-- Every minimizer `(eHat, eHat', eHat'', cHat, σHat, sHat, tHat)` of `IsPolytopeOptLPFeasible`
satisfies `eHat = intrinsicError`, and `supAffineFun (fun i ↦ eHat - eHat'' i) cHat` achieves
optimal worst-case error equal to `intrinsicError`. -/
theorem optimal_supAffine_of_isLeast_polytopeOptLP {a : L → PiLp 1 (fun _ : Fin N ↦ ℝ)}
    {u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)} {w : I → PiLp 1 (fun _ : Fin N ↦ ℝ)}
    (hbdd_eb : BddAbove ((fun p : PiLp ∞ (fun _ : Fin N ↦ ℝ) × PiLp ∞ (fun _ : Fin N ↦ ℝ) ↦
      dist (⨆ i : I, linfPairing (w i) p.1) (⨆ i : I, linfPairing (w i) p.2) / 2) ''
      sameObsPairs (polytopeModel a) (polytopeObs u)))
    {eHat : ℝ} {eHat' eHat'' : I → ℝ} {cHat : I → Fin m → ℝ}
    {σHat : I → Convexity.StdSimplex ℝ I} {sHat tHat : I → L → ℝ}
    (hfeas : IsPolytopeOptLPFeasible a u w eHat eHat' eHat'' cHat σHat sHat tHat)
    (hmin : IsLeast {e : ℝ | ∃ e' e'' c σ s t,
      IsPolytopeOptLPFeasible a u w e e' e'' c σ s t} eHat) :
    eHat = intrinsicError (polytopeModel a) (polytopeObs u)
        (fun f ↦ ⨆ i : I, linfPairing (w i) f) ∧
      BddAbove ((fun f ↦ dist (⨆ i : I, linfPairing (w i) f)
        (supAffineFun (fun i ↦ eHat - eHat'' i) cHat (polytopeObs u f))) '' polytopeModel a) ∧
      worstCaseError (polytopeModel a) (polytopeObs u) (fun f ↦ ⨆ i : I, linfPairing (w i) f)
        (supAffineFun (fun i ↦ eHat - eHat'' i) cHat) =
      intrinsicError (polytopeModel a) (polytopeObs u) (fun f ↦ ⨆ i : I, linfPairing (w i) f) := by
  have hfeas_sup :=
    (exists_st_isPolytopeOptLPFeasible_iff a u w eHat eHat' eHat'' cHat σHat).mp ⟨sHat, tHat, hfeas⟩
  have hset : {e : ℝ | ∃ e' e'' c σ s t, IsPolytopeOptLPFeasible a u w e e' e'' c σ s t} =
      {e : ℝ | ∃ e' e'' c σ, IsSupLinearProgFeasible (polytopeModel a) (polytopeObs u)
        (fun i ↦ (linfPairing (w i) : PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] ℝ)) e e' e'' c σ} := by
    ext e; simp only [Set.mem_ofPred_eq, exists_st_isPolytopeOptLPFeasible_iff]
  exact optimal_supAffine_of_isLeast_supLinearProg (convex_polytopeModel a)
    (polytopeModel_nonempty a) (isSupLinear_iff.mpr fun _ ↦ rfl) hbdd_eb hfeas_sup (hset ▸ hmin)

end Optimal
end OptimalSupLinearLP

/-! ### 4. Linear program for fixed sup-affine estimation error `e(δ_{b, z})` on `K^{poly}` -/

section FixedSupAffineLP

section Adjoint
variable {N m : ℕ}

/-- Adjoint map `Λ^* : ℝ^m → ℓ_1^N` sending `z` to `∑ k : Fin m, z k • u k`, satisfying
`⟨Λ^* z, f⟩ = ⟨z, Λ f⟩`. -/
noncomputable def polytopeObsAdjoint (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (z : Fin m → ℝ) : PiLp 1 (fun _ : Fin N ↦ ℝ) :=
  ∑ k : Fin m, z k • u k

/-- Definitional expansion of `Papers.«arxiv-2512.20826».polytopeObsAdjoint`. -/
theorem polytopeObsAdjoint_def (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) (z : Fin m → ℝ) :
    polytopeObsAdjoint u z = ∑ k : Fin m, z k • u k := by rfl

/-- Duality adjointness identity `⟨polytopeObsAdjoint u z, f⟩ = ∑ k, z k * (polytopeObs u f) k`. -/
theorem linfPairing_polytopeObsAdjoint (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (z : Fin m → ℝ) (f : PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    linfPairing (polytopeObsAdjoint u z) f = ∑ k : Fin m, z k * polytopeObs u f k := by
  simp [polytopeObsAdjoint_def, linfPairing_sum]

end Adjoint

section Feasible
variable {N m : ℕ} {I L : Type*} [Fintype I] [Fintype L]

/-- Feasibility predicate for the linear program computing the worst-case estimation error
`e(δ_{b, z})` of a fixed sup-affine functional `supAffineFun b z` on `polytopeModel a`. -/
def IsPolytopeFixedLPFeasible (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) (w : I → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (b : I → ℝ) (z : I → Fin m → ℝ) (e : ℝ) (σ τ : I → Convexity.StdSimplex ℝ I)
    (s t : I → L → ℝ) : Prop :=
  (∀ iStar ℓ, 0 ≤ s iStar ℓ) ∧ (∀ iStar ℓ, 0 ≤ t iStar ℓ) ∧
  (∀ iStar, ∑ ℓ : L, s iStar ℓ ≤ e + ∑ i : I, (σ iStar).weights i * b i) ∧
  (∀ iStar, ∑ ℓ : L, t iStar ℓ ≤ e - b iStar) ∧
  (∀ iStar, ∑ ℓ : L, s iStar ℓ • a ℓ =
    w iStar - ∑ i : I, (σ iStar).weights i • polytopeObsAdjoint u (z i)) ∧
  (∀ iStar, ∑ ℓ : L, t iStar ℓ • a ℓ =
    polytopeObsAdjoint u (z iStar) - ∑ i : I, (τ iStar).weights i • w i)

/-- Definitional expansion of `Papers.«arxiv-2512.20826».IsPolytopeFixedLPFeasible`. -/
theorem isPolytopeFixedLPFeasible_def (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) (w : I → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (b : I → ℝ) (z : I → Fin m → ℝ) (e : ℝ) (σ τ : I → Convexity.StdSimplex ℝ I)
    (s t : I → L → ℝ) :
    IsPolytopeFixedLPFeasible a u w b z e σ τ s t =
      ((∀ iStar ℓ, 0 ≤ s iStar ℓ) ∧ (∀ iStar ℓ, 0 ≤ t iStar ℓ) ∧
       (∀ iStar, ∑ ℓ : L, s iStar ℓ ≤ e + ∑ i : I, (σ iStar).weights i * b i) ∧
       (∀ iStar, ∑ ℓ : L, t iStar ℓ ≤ e - b iStar) ∧
       (∀ iStar, ∑ ℓ : L, s iStar ℓ • a ℓ =
         w iStar - ∑ i : I, (σ iStar).weights i • polytopeObsAdjoint u (z i)) ∧
       (∀ iStar, ∑ ℓ : L, t iStar ℓ • a ℓ =
         polytopeObsAdjoint u (z iStar) - ∑ i : I, (τ iStar).weights i • w i)) := by rfl

@[simp, grind =]
theorem isPolytopeFixedLPFeasible_iff {a : L → PiLp 1 (fun _ : Fin N ↦ ℝ)}
    {u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)} {w : I → PiLp 1 (fun _ : Fin N ↦ ℝ)}
    {b : I → ℝ} {z : I → Fin m → ℝ} {e : ℝ} {σ τ : I → Convexity.StdSimplex ℝ I}
    {s t : I → L → ℝ} :
    IsPolytopeFixedLPFeasible a u w b z e σ τ s t ↔
      (∀ iStar ℓ, 0 ≤ s iStar ℓ) ∧ (∀ iStar ℓ, 0 ≤ t iStar ℓ) ∧
      (∀ iStar, ∑ ℓ : L, s iStar ℓ ≤ e + ∑ i : I, (σ iStar).weights i * b i) ∧
      (∀ iStar, ∑ ℓ : L, t iStar ℓ ≤ e - b iStar) ∧
      (∀ iStar, ∑ ℓ : L, s iStar ℓ • a ℓ =
        w iStar - ∑ i : I, (σ iStar).weights i • polytopeObsAdjoint u (z i)) ∧
      (∀ iStar, ∑ ℓ : L, t iStar ℓ • a ℓ =
        polytopeObsAdjoint u (z iStar) - ∑ i : I, (τ iStar).weights i • w i) := Iff.rfl

/-- Equivalence between existence of dual multipliers `(s, t)` in `IsPolytopeFixedLPFeasible` and
feasibility of `(e, σ, τ)` in `IsFixedErrorProgFeasible` over `polytopeModel a`. -/
theorem exists_st_isPolytopeFixedLPFeasible_iff (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) (w : I → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (b : I → ℝ) (z : I → Fin m → ℝ) (e : ℝ) (σ τ : I → Convexity.StdSimplex ℝ I) :
    (∃ s t : I → L → ℝ, IsPolytopeFixedLPFeasible a u w b z e σ τ s t) ↔
      IsFixedErrorProgFeasible (polytopeModel a)
        (fun i ↦ (linfPairing (w i) : PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] ℝ))
        (fun i ↦ (linfPairing (polytopeObsAdjoint u (z i)) : PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] ℝ))
        b e σ τ := by
  have hfun₁ : ∀ iStar : I,
      (fun f : PiLp ∞ (fun _ : Fin N ↦ ℝ) ↦
        linfPairing (w iStar) f -
          ∑ i : I, (σ iStar).weights i * linfPairing (polytopeObsAdjoint u (z i)) f) =
      linfPairing (w iStar - ∑ i : I, (σ iStar).weights i • polytopeObsAdjoint u (z i)) :=
    fun _ ↦ by ext f; simp [linfPairing_sum]
  have hfun₂ : ∀ iStar : I,
      (fun f : PiLp ∞ (fun _ : Fin N ↦ ℝ) ↦
        linfPairing (polytopeObsAdjoint u (z iStar)) f -
          ∑ i : I, (τ iStar).weights i * linfPairing (w i) f) =
      linfPairing (polytopeObsAdjoint u (z iStar) - ∑ i : I, (τ iStar).weights i • w i) :=
    fun _ ↦ by ext f; simp [linfPairing_sum]
  rw [isFixedErrorProgFeasible_iff]
  simp_rw [ContinuousLinearMap.coe_coe, hfun₁, hfun₂, esupportFun_polytopeModel_le_iff]
  constructor
  · rintro ⟨s, t, hs_nn, ht_nn, hs_le, ht_le, hs_eq, ht_eq⟩
    exact ⟨fun iStar ↦ ⟨s iStar, hs_nn iStar, hs_eq iStar, hs_le iStar⟩,
      fun iStar ↦ ⟨t iStar, ht_nn iStar, ht_eq iStar, ht_le iStar⟩⟩
  · rintro ⟨hs_ex, ht_ex⟩
    choose s hs_nn hs_eq hs_le using hs_ex
    choose t ht_nn ht_eq ht_le using ht_ex
    exact ⟨s, t, hs_nn, ht_nn, hs_le, ht_le, hs_eq, ht_eq⟩

end Feasible

section Optimal
variable {N m : ℕ} {I L : Type*} [Fintype I] [Nonempty I] [Fintype L]

/-- Attainment of the fixed sup-affine estimation error linear program at
`worstCaseError (polytopeModel a) (polytopeObs u) γ (supAffineFun b z)` whenever the estimation
error is bounded above on `polytopeModel a`. -/
theorem isLeast_polytopeFixedLP (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) (w : I → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (b : I → ℝ) (z : I → Fin m → ℝ)
    (hbdd : BddAbove ((fun f ↦ dist (⨆ i : I, linfPairing (w i) f)
      (supAffineFun b z (polytopeObs u f))) '' polytopeModel a)) :
    IsLeast {e : ℝ | ∃ σ τ s t, IsPolytopeFixedLPFeasible a u w b z e σ τ s t}
      (worstCaseError (polytopeModel a) (polytopeObs u)
        (fun f ↦ ⨆ i : I, linfPairing (w i) f) (supAffineFun b z)) := by
  let γ : PiLp ∞ (fun _ : Fin N ↦ ℝ) → ℝ := fun f ↦ ⨆ i : I, linfPairing (w i) f
  let ν : PiLp ∞ (fun _ : Fin N ↦ ℝ) → ℝ := fun f ↦ supAffineFun b z (polytopeObs u f)
  have himg : ((fun f ↦ dist (γ f) (ν f)) '' polytopeModel a) =
      ((fun f ↦ |γ f - ν f|) '' polytopeModel a) := by ext r; simp [Real.dist_eq]
  have hν : ∀ f ∈ polytopeModel a,
      ν f = ⨆ i : I, (linfPairing (polytopeObsAdjoint u (z i)) f + b i) := fun f _ ↦ by
    change supAffineFun b z (polytopeObs u f) = _
    rw [supAffineFun_def]
    exact iSup_congr fun i ↦ by rw [linfPairing_polytopeObsAdjoint, add_comm]
  have hset : {e : ℝ | ∃ σ τ s t, IsPolytopeFixedLPFeasible a u w b z e σ τ s t} =
      {e : ℝ | ∃ σ τ, IsFixedErrorProgFeasible (polytopeModel a)
        (fun i ↦ (linfPairing (w i) : PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] ℝ))
        (fun i ↦ (linfPairing (polytopeObsAdjoint u (z i)) : PiLp ∞ (fun _ : Fin N ↦ ℝ) →ₗ[ℝ] ℝ))
        b e σ τ} := by
    ext e; simp only [Set.mem_ofPred_eq, exists_st_isPolytopeFixedLPFeasible_iff]
  rw [worstCaseError_def, show (fun f ↦ dist (⨆ i : I, linfPairing (w i) f)
      (supAffineFun b z (polytopeObs u f))) = fun f ↦ dist (γ f) (ν f) from rfl, himg, hset]
  exact isLeast_fixedErrorProg (convex_polytopeModel a) (polytopeModel_nonempty a)
    (fun _ _ ↦ rfl) hν (himg ▸ hbdd)

/-- Worst-case estimation error of a fixed sup-affine functional `supAffineFun b z` on
`polytopeModel a` equals the optimal value of the linear program `IsPolytopeFixedLPFeasible`. -/
theorem worstCaseError_polytopeModel_supAffineFun_eq_sInf (a : L → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (u : Fin m → PiLp 1 (fun _ : Fin N ↦ ℝ)) (w : I → PiLp 1 (fun _ : Fin N ↦ ℝ))
    (b : I → ℝ) (z : I → Fin m → ℝ)
    (hbdd : BddAbove ((fun f ↦ dist (⨆ i : I, linfPairing (w i) f)
      (supAffineFun b z (polytopeObs u f))) '' polytopeModel a)) :
    worstCaseError (polytopeModel a) (polytopeObs u)
        (fun f ↦ ⨆ i : I, linfPairing (w i) f) (supAffineFun b z) =
      sInf {e : ℝ | ∃ σ τ s t, IsPolytopeFixedLPFeasible a u w b z e σ τ s t} :=
  (isLeast_polytopeFixedLP a u w b z hbdd).csInf_eq.symm

end Optimal
end FixedSupAffineLP

end Papers.arxiv_2512_20826

end
