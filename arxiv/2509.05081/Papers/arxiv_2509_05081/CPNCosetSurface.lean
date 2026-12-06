module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Michele Galli, Zejun
   Huang, Gabriele Tartaglino-Mazzucchelli, "Soliton Surfaces and the Geometry of Integrable
   Deformations of the $\mathbb{CP}^{N-1}$ Model", arXiv:2509.05081 (v1),
   https://arxiv.org/abs/2509.05081. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05081.SSSMBase
public import Papers.arxiv_2509_05081.CPNComplex

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# $\mathbb{CP}^{N-1}$ Coset Section, Deformed $\mathbb{CP}^1$ Soliton Surfaces, and Instantons

Formalizes Sections 5.2.1 (lines 2000–2036), 5.2.2
(lines 2075–2143), and 5.3.1 (lines 2150–2161) of
`current_draft.tex` (`arXiv:2509.05081v1`).
-/

public section
open Matrix Set Complex
open scoped Topology
namespace Papers.arxiv_2509_05081
noncomputable section

local notation "Mat" m:max => Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ
local notation "G0" => cpnCosetG0
local notation "G2" => cpnCosetG2
local notation "p0c" => proj0
local notation "p2c" => cpnProj2

/-! ### 1. Coset section $A(\phi) \in U(n + 1)$ and Maurer–Cartan currents -/
section CPNCosetSection
variable {n : ℕ}

/-- Local coset representative $A(\phi) \in U(n + 1)$ for $\mathbb{CP}^n$ (lines 2009–2015). -/
@[expose]
def cpnCosetSection (φ : Multiplet (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 0 then φ 0 else (φ 0 / (‖φ 0‖ : ℂ)) * starRingEnd ℂ (φ j)
    else if j = 0 then φ i
    else (1 / (1 + (‖φ 0‖ : ℂ))) * φ i * starRingEnd ℂ (φ j) - if i = j then 1 else 0

theorem cpnCosetSection_def (φ : Multiplet (n + 1)) :
    cpnCosetSection φ = Matrix.of fun i j ↦
      if i = 0 then if j = 0 then φ 0 else (φ 0 / (‖φ 0‖ : ℂ)) * starRingEnd ℂ (φ j)
      else if j = 0 then φ i
      else (1 / (1 + (‖φ 0‖ : ℂ))) * φ i * starRingEnd ℂ (φ j) - if i = j then 1 else 0 := rfl

@[simp]
theorem cpnCosetSection_apply (φ : Multiplet (n + 1)) (i j : Fin (n + 1)) :
    cpnCosetSection φ i j =
      if i = 0 then if j = 0 then φ 0 else (φ 0 / (‖φ 0‖ : ℂ)) * starRingEnd ℂ (φ j)
      else if j = 0 then φ i
      else (1 / (1 + (‖φ 0‖ : ℂ))) * φ i * starRingEnd ℂ (φ j) - if i = j then 1 else 0 := rfl

private lemma cpnCosetSection_col_zero (φ : Multiplet (n + 1)) (i : Fin (n + 1)) :
    cpnCosetSection φ i 0 = φ i := by by_cases hi : i = 0 <;> simp [hi]

private lemma norm_zero_add_one_ne_zero (z : ℂ) : 1 + (‖z‖ : ℂ) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; simp at hre; linarith [norm_nonneg z]

private lemma sum_conj_mul_eq_one {φ : Multiplet (n + 1)} (hunit : ‖φ‖ ^ 2 = 1) :
    ∑ k : Fin (n + 1), starRingEnd ℂ (φ k) * φ k = 1 := by
  have hc : ∑ k : Fin (n + 1), (‖φ k‖ : ℂ) ^ 2 = 1 := by
    exact_mod_cast (by simpa [PiLp.norm_sq_eq_of_L2] using hunit : ∑ k, ‖φ k‖ ^ 2 = 1)
  exact (Finset.sum_congr rfl fun k _ ↦ by rw [Complex.conj_mul']).trans hc

private lemma sum_erase_conj_mul {φ : Multiplet (n + 1)} (hunit : ‖φ‖ ^ 2 = 1) :
    ∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)), starRingEnd ℂ (φ k) * φ k =
      1 - (‖φ 0‖ : ℂ) ^ 2 := by
  have htot := sum_conj_mul_eq_one hunit
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))] at htot
  have h0 : starRingEnd ℂ (φ 0) * φ 0 = (‖φ 0‖ : ℂ) ^ 2 := Complex.conj_mul' (φ 0)
  linear_combination htot - h0

/-- Left unitarity $A(\phi)^\dagger A(\phi) = 1$ on unit multiplets with $\phi_0 \neq 0$. -/
theorem cpnCosetSection_conjTranspose_mul_self {φ : Multiplet (n + 1)}
    (hunit : ‖φ‖ ^ 2 = 1) (hφ0 : φ 0 ≠ 0) :
    (cpnCosetSection φ)ᴴ * cpnCosetSection φ = 1 := by
  let r : ℂ := (‖φ 0‖ : ℂ); let c : ℂ := 1 / (1 + r)
  have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hφ0).ne'
  have hr1_ne : 1 + r ≠ 0 := norm_zero_add_one_ne_zero (φ 0)
  have h0_sq : starRingEnd ℂ (φ 0) * φ 0 = r ^ 2 := Complex.conj_mul' (φ 0)
  have hrest := sum_erase_conj_mul hunit
  have h1c : starRingEnd ℂ c = c := by simp [c, r]
  have hc_eq : ∀ {a b : Fin (n + 1)}, a ≠ 0 → b ≠ 0 →
      cpnCosetSection φ a b = c * φ a * starRingEnd ℂ (φ b) - (if a = b then 1 else 0) :=
    fun ha hb ↦ by simp [ha, hb, c, r]
  have hca : ∀ {a b : Fin (n + 1)}, a ≠ 0 → b ≠ 0 →
      starRingEnd ℂ (cpnCosetSection φ a b) =
        c * starRingEnd ℂ (φ a) * φ b - (if a = b then 1 else 0) :=
    fun ha hb ↦ by rw [hc_eq ha hb]; simp only [map_sub, map_mul, h1c, RingHomCompTriple.comp_apply,
      RingHom.id_apply]; split_ifs <;> simp
  have hrow0 : ∀ j : Fin (n + 1),
      ((cpnCosetSection φ)ᴴ * cpnCosetSection φ) 0 j = if 0 = j then 1 else 0 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        cpnCosetSection_col_zero, Complex.star_def, ↓reduceIte]; exact sum_conj_mul_eq_one hunit
    · rw [Matrix.mul_apply,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      have hf : starRingEnd ℂ (cpnCosetSection φ 0 0) * cpnCosetSection φ 0 j =
          r * starRingEnd ℂ (φ j) := by
        simp only [cpnCosetSection_apply, hj, ↓reduceIte]
        calc starRingEnd ℂ (φ 0) * (φ 0 / r * starRingEnd ℂ (φ j))
            = (starRingEnd ℂ (φ 0) * φ 0) / r * starRingEnd ℂ (φ j) := by ring
          _ = r * starRingEnd ℂ (φ j) := by rw [h0_sq]; field_simp [hr_ne]
      have ht0 : ∀ k ∈ Finset.univ.erase (0 : Fin (n + 1)),
          starRingEnd ℂ (cpnCosetSection φ k 0) * cpnCosetSection φ k j =
            (c * starRingEnd ℂ (φ j)) * (starRingEnd ℂ (φ k) * φ k) -
              (if k = j then starRingEnd ℂ (φ k) else 0) := fun k hk ↦ by
        rw [cpnCosetSection_col_zero, hc_eq (Finset.ne_of_mem_erase hk) hj]; split_ifs <;> ring
      have hs : ∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)),
          starRingEnd ℂ (cpnCosetSection φ k 0) * cpnCosetSection φ k j =
          (c * starRingEnd ℂ (φ j)) * (1 - r ^ 2) - starRingEnd ℂ (φ j) := by
        rw [Finset.sum_congr rfl ht0, Finset.sum_sub_distrib, ← Finset.mul_sum, hrest,
          Finset.sum_ite_eq']
        simp only [Finset.mem_erase, ne_eq, hj, not_false_eq_true, Finset.mem_univ, and_self,
          ↓reduceIte]; rfl
      have halg : r + c * (1 - r ^ 2) - 1 = 0 := by dsimp [c]; field_simp [hr1_ne]; ring
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Ne.symm hj, ↓reduceIte]
      rw [hf, hs]; linear_combination (starRingEnd ℂ (φ j)) * halg
  ext i j; rw [Matrix.one_apply]
  by_cases hi : i = 0
  · subst hi; exact hrow0 j
  · by_cases hj : j = 0
    · subst hj
      have hh : ((cpnCosetSection φ)ᴴ * cpnCosetSection φ)ᴴ =
          (cpnCosetSection φ)ᴴ * cpnCosetSection φ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hsym := (congrFun (congrFun hh i) 0).symm
      simp only [Matrix.conjTranspose_apply] at hsym
      rw [hsym, hrow0 i]; simp [hi, Ne.symm hi]
    · rw [Matrix.mul_apply,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      have hf : starRingEnd ℂ (cpnCosetSection φ 0 i) * cpnCosetSection φ 0 j =
          φ i * starRingEnd ℂ (φ j) := by
        simp only [cpnCosetSection_apply, hi, hj, ↓reduceIte, map_mul, map_div₀,
          Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
        calc (starRingEnd ℂ (φ 0) / r * φ i) * (φ 0 / r * starRingEnd ℂ (φ j))
            = (starRingEnd ℂ (φ 0) * φ 0) / r ^ 2 * (φ i * starRingEnd ℂ (φ j)) := by ring
          _ = φ i * starRingEnd ℂ (φ j) := by rw [h0_sq]; field_simp [hr_ne]
      have hterm : ∀ k ∈ Finset.univ.erase (0 : Fin (n + 1)),
          starRingEnd ℂ (cpnCosetSection φ k i) * cpnCosetSection φ k j =
            ((c ^ 2 * (φ i * starRingEnd ℂ (φ j))) * (starRingEnd ℂ (φ k) * φ k) -
              if k = j then c * φ i * starRingEnd ℂ (φ k) else 0) -
              (if k = i then c * φ k * starRingEnd ℂ (φ j) else 0) +
              if k = i then (if k = j then 1 else 0) else 0 := fun k hk ↦ by
        rw [hca (Finset.ne_of_mem_erase hk) hi, hc_eq (Finset.ne_of_mem_erase hk) hj]
        split_ifs <;> ring
      have hs : ∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)),
          starRingEnd ℂ (cpnCosetSection φ k i) * cpnCosetSection φ k j =
          (c ^ 2 * (φ i * starRingEnd ℂ (φ j))) * (1 - r ^ 2) -
            c * (φ i * starRingEnd ℂ (φ j)) - c * (φ i * starRingEnd ℂ (φ j)) +
            if i = j then 1 else 0 := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, hrest, Finset.sum_ite_eq', Finset.sum_ite_eq',
          Finset.sum_ite_eq']
        simp only [Finset.mem_erase, ne_eq, hi, hj, not_false_eq_true, Finset.mem_univ, and_self,
          ↓reduceIte]; dsimp only [r]; ring
      have halg : 1 + c ^ 2 * (1 - r ^ 2) - 2 * c = 0 := by dsimp [c]; field_simp [hr1_ne]; ring
      simp only [Matrix.conjTranspose_apply, Complex.star_def]
      rw [hf, hs]; linear_combination (φ i * starRingEnd ℂ (φ j)) * halg

/-- Right unitarity $A(\phi) A(\phi)^\dagger = 1$ and membership in `Matrix.unitaryGroup`. -/
theorem cpnCosetSection_mul_conjTranspose {φ : Multiplet (n + 1)}
    (hunit : ‖φ‖ ^ 2 = 1) (hφ0 : φ 0 ≠ 0) : cpnCosetSection φ * (cpnCosetSection φ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp
    (Matrix.mem_unitaryGroup_iff'.mpr (cpnCosetSection_conjTranspose_mul_self hunit hφ0))

theorem cpnCosetSection_mem_unitaryGroup {φ : Multiplet (n + 1)}
    (hunit : ‖φ‖ ^ 2 = 1) (hφ0 : φ 0 ≠ 0) :
    cpnCosetSection φ ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  Matrix.mem_unitaryGroup_iff'.mpr (cpnCosetSection_conjTranspose_mul_self hunit hφ0)

/-- Coset Maurer–Cartan current $j_\mu = A^\dagger \partial_\mu A$ (Eq. (2020)). -/
@[expose]
def cpnCosetCurrent (μ : Fin 2) (φ : Spacetime2D → Multiplet (n + 1))
    (x : Spacetime2D) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (cpnCosetSection (φ x))ᴴ *
    Matrix.of fun i j ↦ coordDeriv μ (fun y ↦ cpnCosetSection (φ y) i j) x

theorem cpnCosetCurrent_def (μ : Fin 2) (φ : Spacetime2D → Multiplet (n + 1)) (x : Spacetime2D) :
    cpnCosetCurrent μ φ x = (cpnCosetSection (φ x))ᴴ *
      Matrix.of fun i j ↦ coordDeriv μ (fun y ↦ cpnCosetSection (φ y) i j) x := rfl

@[simp]
theorem cpnCosetCurrent_apply (μ : Fin 2) (φ : Spacetime2D → Multiplet (n + 1))
    (x : Spacetime2D) (i j : Fin (n + 1)) :
    cpnCosetCurrent μ φ x i j = ∑ k : Fin (n + 1), starRingEnd ℂ (cpnCosetSection (φ x) k i) *
      coordDeriv μ (fun y ↦ cpnCosetSection (φ y) k j) x := by
  simp [cpnCosetCurrent_def, Matrix.mul_apply]

private lemma differentiableAt_cpnCosetSection {φ : Spacetime2D → Multiplet (n + 1)}
    {x : Spacetime2D} (hφ : DifferentiableAt ℝ φ x) (hφ0 : φ x 0 ≠ 0) :
    ∀ i j : Fin (n + 1), DifferentiableAt ℝ (fun y ↦ cpnCosetSection (φ y) i j) x := by
  have hc : ∀ k, DifferentiableAt ℝ (fun y ↦ φ y k) x := fun k ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).differentiableAt.comp x hφ
  have hcj : ∀ k, DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (φ y k)) x :=
    fun k ↦ Complex.conjCLE.differentiableAt.comp x (hc k)
  have hn : DifferentiableAt ℝ (fun y ↦ (‖φ y 0‖ : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x ((hc 0).norm ℂ hφ0)
  have hinv := hn.fun_inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφ0))
  have hinv1 := ((differentiableAt_const (𝕜 := ℝ) (1 : ℂ)).fun_add hn).fun_inv
    (norm_zero_add_one_ne_zero (φ x 0))
  intro i j; by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj; simpa only [cpnCosetSection_apply, ↓reduceIte] using hc 0
  · subst hi; simpa only [cpnCosetSection_apply, ↓reduceIte, hj, div_eq_mul_inv] using
      ((hc 0).fun_mul hinv).fun_mul (hcj j)
  · subst hj; exact (hc i).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ cpnCosetSection_col_zero (φ y) i)
  · simpa only [cpnCosetSection_apply, hi, hj, ↓reduceIte, one_div] using
      ((hinv1.fun_mul (hc i)).fun_mul (hcj j)).fun_sub (differentiableAt_const _)

/-- Skew-adjointness $j_\mu^\dagger = -j_\mu$ and $\mathfrak{u}(n+1)$ membership. -/
theorem cpnCosetCurrent_conjTranspose (μ : Fin 2) {φ : Spacetime2D → Multiplet (n + 1)}
    {x : Spacetime2D} (hφ : DifferentiableAt ℝ φ x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (hφ0 : φ x 0 ≠ 0) :
    (cpnCosetCurrent μ φ x)ᴴ = -cpnCosetCurrent μ φ x := by
  have hdA := differentiableAt_cpnCosetSection hφ hφ0
  have hφ0_cont : ContinuousAt (fun y ↦ φ y 0) x :=
    (((EuclideanSpace.proj (𝕜 := ℂ) 0).restrictScalars ℝ).continuous.continuousAt).comp
      hφ.continuousAt
  have hev : ∀ᶠ y in 𝓝 x, (cpnCosetSection (φ y))ᴴ * cpnCosetSection (φ y) = 1 :=
    (hunit.and (hφ0_cont.eventually_ne hφ0)).mono fun y ⟨hyu, hy0⟩ ↦
      cpnCosetSection_conjTranspose_mul_self hyu hy0
  have hsum_zero : (Matrix.of fun a b ↦ coordDeriv μ (fun y ↦ cpnCosetSection (φ y) a b) x)ᴴ *
      cpnCosetSection (φ x) + cpnCosetCurrent μ φ x = 0 := by
    ext i j
    have hconst : (fun y ↦ ∑ k : Fin (n + 1),
        starRingEnd ℂ (cpnCosetSection (φ y) k i) * cpnCosetSection (φ y) k j) =ᶠ[𝓝 x]
        fun _ ↦ (1 : Mat n) i j := hev.mono fun y hy ↦ by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hy i) j
    have hdk : ∀ k, DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (cpnCosetSection (φ y) k i) *
        cpnCosetSection (φ y) k j) x :=
      fun k ↦ (Complex.conjCLE.differentiableAt.comp x (hdA k i)).mul (hdA k j)
    have hd_prod : ∀ k, coordDeriv μ (fun y ↦ starRingEnd ℂ (cpnCosetSection (φ y) k i) *
        cpnCosetSection (φ y) k j) x =
        starRingEnd ℂ (coordDeriv μ (fun y ↦ cpnCosetSection (φ y) k i) x) *
          cpnCosetSection (φ x) k j +
        starRingEnd ℂ (cpnCosetSection (φ x) k i) *
          coordDeriv μ (fun y ↦ cpnCosetSection (φ y) k j) x := fun k ↦ by
      have hck : DifferentiableAt ℝ (fun y ↦ starRingEnd ℂ (cpnCosetSection (φ y) k i)) x :=
        Complex.conjCLE.differentiableAt.comp x (hdA k i)
      have hcomp := Complex.conjCLE.hasFDerivAt.comp x (hdA k i).hasFDerivAt
      have hfn : (fun y ↦ starRingEnd ℂ (cpnCosetSection (φ y) k i)) =
          Complex.conjCLE ∘ fun y ↦ cpnCosetSection (φ y) k i := rfl
      rw [coordDeriv_mul hck (hdA k j) μ, show coordDeriv μ
          (fun y ↦ starRingEnd ℂ (cpnCosetSection (φ y) k i)) x =
          starRingEnd ℂ (coordDeriv μ (fun y ↦ cpnCosetSection (φ y) k i) x) from by
        rw [coordDeriv_def, hfn, hcomp.fderiv, ContinuousLinearMap.comp_apply, coordDeriv_def]
        rfl]
    have hd_sum : ∑ k : Fin (n + 1), coordDeriv μ (fun y ↦
        starRingEnd ℂ (cpnCosetSection (φ y) k i) * cpnCosetSection (φ y) k j) x = 0 := by
      have h0 : coordDeriv μ (fun y ↦ ∑ k : Fin (n + 1),
          starRingEnd ℂ (cpnCosetSection (φ y) k i) * cpnCosetSection (φ y) k j) x = 0 := by
        rw [coordDeriv_def, Filter.EventuallyEq.fderiv_eq hconst]
        simp [(hasFDerivAt_const _ x).fderiv]
      rw [coordDeriv_def, fderiv_fun_sum fun k _ ↦ hdk k] at h0
      simpa [coordDeriv_def] using h0
    simp_rw [hd_prod, Finset.sum_add_distrib] at hd_sum
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, cpnCosetCurrent_def]
      using hd_sum
  rw [cpnCosetCurrent_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  exact eq_neg_of_add_eq_zero_left hsum_zero

theorem cpnCosetCurrent_mem_skewAdjoint (μ : Fin 2) {φ : Spacetime2D → Multiplet (n + 1)}
    {x : Spacetime2D} (hφ : DifferentiableAt ℝ φ x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (hφ0 : φ x 0 ≠ 0) :
    cpnCosetCurrent μ φ x ∈ skewAdjoint (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  change star (cpnCosetCurrent μ φ x) = -cpnCosetCurrent μ φ x
  rw [Matrix.star_eq_conjTranspose]; exact cpnCosetCurrent_conjTranspose μ hφ hunit hφ0

/-- Entrywise formula for `cpnProj2` and explicit block decomposition (Eq. (2028)). -/
theorem cpnProj2_apply (hcompl : IsCompl (G0 n) (G2 n)) (M : Mat n) (i j : Fin (n + 1)) :
    p2c hcompl M i j = if (i = 0 ↔ j = 0) then 0 else M i j := by
  let M0 : Mat n := Matrix.of fun a b ↦ if (a = 0 ↔ b = 0) then M a b else 0
  let M2 : Mat n := Matrix.of fun a b ↦ if (a = 0 ↔ b = 0) then 0 else M a b
  have hM0 : M0 ∈ G0 n :=
    (mem_cpnCosetG0_iff M0).mpr fun a b hab ↦ by dsimp [M0]; split_ifs <;> tauto
  have hM2 : M2 ∈ G2 n := (mem_cpnCosetG2_iff M2).mpr fun a b hab ↦ by simp [M2, hab]
  have hsum : (p0c (G0 n) (G2 n) hcompl M - M0) + (p2c hcompl M - M2) = 0 := by
    have hM : M0 + M2 = M := by ext a b; dsimp [M0, M2]; split_ifs <;> ring
    rw [show (p0c (G0 n) (G2 n) hcompl M - M0) + (p2c hcompl M - M2) =
        (p0c (G0 n) (G2 n) hcompl M + p2c hcompl M) - (M0 + M2) by abel,
      proj0_add_proj2, hM, sub_self]
  have hz := (eq_zero_of_add_mem_g0_g2 hcompl
    ((G0 n).sub_mem (proj0_mem ..) hM0) ((G2 n).sub_mem (proj2_mem ..) hM2) hsum).2
  simpa [M2] using congrFun (congrFun (sub_eq_zero.mp hz) i) j

theorem cpnCosetCurrent_proj2_apply (μ : Fin 2) (φ : Spacetime2D → Multiplet (n + 1))
    (x : Spacetime2D) (i j : Fin (n + 1)) :
    proj2 (G0 n) (G2 n) (isSymmZ2Grading_cpnCoset n).isCompl (cpnCosetCurrent μ φ x) i j =
      if (i = 0 ↔ j = 0) then 0 else cpnCosetCurrent μ φ x i j :=
  cpnProj2_apply (isSymmZ2Grading_cpnCoset n).isCompl (cpnCosetCurrent μ φ x) i j

private lemma cpnCosetSection_mulVec_covDeriv {φ : Spacetime2D → Multiplet (n + 1)}
    {x : Spacetime2D} (hφ : DifferentiableAt ℝ φ x) (hunit : ‖φ x‖ ^ 2 = 1)
    (hφ0 : φ x 0 ≠ 0) (μ : Fin 2) :
    ((cpnCosetSection (φ x))ᴴ *ᵥ (covDeriv μ φ x).ofLp) 0 = 0 ∧
      ∀ {i : Fin (n + 1)}, i ≠ 0 →
        ((cpnCosetSection (φ x))ᴴ *ᵥ (covDeriv μ φ x).ofLp) i = cpnCosetCurrent μ φ x i 0 := by
  refine ⟨?_, fun {i} hi ↦ ?_⟩
  · have horth := inner_multiplet_covDeriv hunit μ; rw [PiLp.inner_apply] at horth
    rw [Matrix.mulVec, dotProduct, ← horth]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.conjTranspose_apply, cpnCosetSection_col_zero, RCLike.inner_apply, mul_comm]; rfl
  · have hU_orth : ∑ k : Fin (n + 1), starRingEnd ℂ (cpnCosetSection (φ x) k i) * φ x k = 0 := by
      have hU := congrFun (congrFun (cpnCosetSection_conjTranspose_mul_self hunit hφ0) i) 0
      rw [Matrix.mul_apply, Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hi] at hU
      rw [← hU]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.conjTranspose_apply, cpnCosetSection_col_zero]; rfl
    have hd_col0 : ∀ k, coordDeriv μ (fun y ↦ cpnCosetSection (φ y) k 0) x = coordDeriv μ φ x k :=
      fun k ↦ by
        have hproj :=
          ((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).hasFDerivAt.comp x hφ.hasFDerivAt
        have hfn : (fun y ↦ cpnCosetSection (φ y) k 0) =
            ((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ) ∘ φ :=
          funext fun y ↦ cpnCosetSection_col_zero (φ y) k
        rw [hfn, coordDeriv_def, hproj.fderiv]; simp [coordDeriv_def]
    have hdrop : ∑ k : Fin (n + 1), starRingEnd ℂ (cpnCosetSection (φ x) k i) *
        (inner ℂ (φ x) (coordDeriv μ φ x) * φ x k) = 0 := by
      rw [show (∑ k : Fin (n + 1), starRingEnd ℂ (cpnCosetSection (φ x) k i) *
          (inner ℂ (φ x) (coordDeriv μ φ x) * φ x k)) = inner ℂ (φ x) (coordDeriv μ φ x) *
          ∑ k, starRingEnd ℂ (cpnCosetSection (φ x) k i) * φ x k from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring, hU_orth, mul_zero]
    calc ((cpnCosetSection (φ x))ᴴ *ᵥ (covDeriv μ φ x).ofLp) i
        = ∑ k, starRingEnd ℂ (cpnCosetSection (φ x) k i) * coordDeriv μ φ x k -
            ∑ k, starRingEnd ℂ (cpnCosetSection (φ x) k i) *
              (inner ℂ (φ x) (coordDeriv μ φ x) * φ x k) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def,
            covDeriv_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_sub,
            Finset.sum_sub_distrib]
      _ = cpnCosetCurrent μ φ x i 0 := by
          rw [hdrop, sub_zero, cpnCosetCurrent_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hd_col0]

private lemma cpnCosetG2_mul_trace {V W : Mat n} (hV : V ∈ G2 n) :
    (V * W).trace =
      ∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (V 0 k * W k 0 + V k 0 * W 0 k) := by
  have hV' := (mem_cpnCosetG2_iff V).mp hV
  rw [Matrix.trace, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1))),
    Matrix.diag_apply, Matrix.mul_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1))),
    hV' 0 0 Iff.rfl, zero_mul, zero_add]
  have hdiag : ∀ k ∈ Finset.univ.erase (0 : Fin (n + 1)), Matrix.diag (V * W) k = V k 0 * W 0 k :=
    fun k hk ↦ by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_eq_single 0
        (fun r _ hr0 ↦ by rw [hV' k r (by simp [Finset.ne_of_mem_erase hk, hr0]), zero_mul])
        (by simp)
  rw [Finset.sum_congr rfl hdiag, ← Finset.sum_add_distrib]

/-- Trace inner-product identity
$\mathrm{tr}(j_\mu^{(2)} j_\nu^{(2)}) = -(\langle D_\mu\phi, D_\nu\phi\rangle +
\langle D_\nu\phi, D_\mu\phi\rangle)$. -/
theorem cpnCosetCurrent_proj2_mul_trace (μ ν : Fin 2) {φ : Spacetime2D → Multiplet (n + 1)}
    {x : Spacetime2D} (hφ : DifferentiableAt ℝ φ x)
    (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (hφ0 : φ x 0 ≠ 0) :
    ((p2c (isSymmZ2Grading_cpnCoset n).isCompl (cpnCosetCurrent μ φ x)) *
      (p2c (isSymmZ2Grading_cpnCoset n).isCompl (cpnCosetCurrent ν φ x))).trace =
      -(inner ℂ (covDeriv μ φ x) (covDeriv ν φ x) +
        inner ℂ (covDeriv ν φ x) (covDeriv μ φ x)) := by
  have hx := hunit.self_of_nhds; let A := cpnCosetSection (φ x)
  let w : Fin 2 → Fin (n + 1) → ℂ := fun α i ↦ (Aᴴ *ᵥ (covDeriv α φ x).ofLp) i
  have hw := fun α ↦ cpnCosetSection_mulVec_covDeriv hφ hx hφ0 α
  have h0i : ∀ (α : Fin 2) {i : Fin (n + 1)}, i ≠ 0 →
      cpnCosetCurrent α φ x 0 i = -starRingEnd ℂ (w α i) := fun α {i} hi ↦ by
    have hsk := congrFun (congrFun (cpnCosetCurrent_conjTranspose α hφ hunit hφ0) i) 0
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at hsk
    have h0' := congrArg (starRingEnd ℂ) hsk; simp only [map_neg, starRingEnd_self_apply] at h0'
    rwa [← (hw α).2 hi] at h0'
  have htr : ((p2c (isSymmZ2Grading_cpnCoset n).isCompl (cpnCosetCurrent μ φ x)) *
      (p2c (isSymmZ2Grading_cpnCoset n).isCompl (cpnCosetCurrent ν φ x))).trace =
      -(∑ k : Fin (n + 1), starRingEnd ℂ (w μ k) * w ν k +
        ∑ k : Fin (n + 1), starRingEnd ℂ (w ν k) * w μ k) := by
    rw [cpnCosetG2_mul_trace (proj2_mem ..)]
    have hterm : ∀ k ∈ Finset.univ.erase (0 : Fin (n + 1)),
        p2c (isSymmZ2Grading_cpnCoset n).isCompl (cpnCosetCurrent μ φ x) 0 k *
          p2c (isSymmZ2Grading_cpnCoset n).isCompl (cpnCosetCurrent ν φ x) k 0 +
        p2c (isSymmZ2Grading_cpnCoset n).isCompl (cpnCosetCurrent μ φ x) k 0 *
          p2c (isSymmZ2Grading_cpnCoset n).isCompl (cpnCosetCurrent ν φ x) 0 k =
        -(starRingEnd ℂ (w μ k) * w ν k + starRingEnd ℂ (w ν k) * w μ k) := fun k hk ↦ by
      have hk0 := Finset.ne_of_mem_erase hk
      simp only [cpnProj2_apply, hk0, iff_false, iff_true, not_true_eq_false, ↓reduceIte,
        h0i μ hk0, h0i ν hk0]
      dsimp only [w]; rw [← (hw μ).2 hk0, ← (hw ν).2 hk0]; ring
    have hadd0 : ∀ α β : Fin 2,
        ∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)), starRingEnd ℂ (w α k) * w β k =
          ∑ k : Fin (n + 1), starRingEnd ℂ (w α k) * w β k := fun α β ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      dsimp only [w]; rw [(hw α).1, map_zero, zero_mul, zero_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      hadd0 μ ν, hadd0 ν μ]
  have hinner_w : ∀ α β : Fin 2,
      ∑ k : Fin (n + 1), starRingEnd ℂ (w α k) * w β k =
        inner ℂ (covDeriv α φ x) (covDeriv β φ x) := fun α β ↦ by
    change dotProduct (star (Aᴴ *ᵥ (covDeriv α φ x).ofLp)) (Aᴴ *ᵥ (covDeriv β φ x).ofLp) = _
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, cpnCosetSection_mul_conjTranspose hx hφ0, Matrix.vecMul_one,
      PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [RCLike.inner_apply, mul_comm]
  rw [htr, hinner_w μ ν, hinner_w ν μ]

/-- Euclidean coset Lagrangian identity (Eq. (2033)). -/
theorem cpnCoset_lagrangian_eq {φ : Spacetime2D → Multiplet (n + 1)} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (hφ0 : φ x 0 ≠ 0) :
    (1 / 2 : ℂ) * ∑ μ : Fin 2,
        ((p2c (isSymmZ2Grading_cpnCoset n).isCompl (cpnCosetCurrent μ φ x)) ^ 2).trace =
      -(cpnLagrangian φ x : ℂ) := by
  have hterm : ∀ μ : Fin 2,
      ((p2c (isSymmZ2Grading_cpnCoset n).isCompl (cpnCosetCurrent μ φ x)) ^ 2).trace =
        -2 * ((‖covDeriv μ φ x‖ ^ 2 : ℝ) : ℂ) := fun μ ↦ by
    rw [sq, cpnCosetCurrent_proj2_mul_trace μ μ hφ hunit hφ0, inner_multiplet_self]; ring
  simp_rw [hterm, cpnLagrangian_def]; push_cast; rw [← Finset.mul_sum, Fin.sum_univ_two]; ring

/-- Complexified coset current $j_+ = \frac{1}{2}(j_0 - i j_1)$. -/
@[expose]
def cpnCosetCurrentPlus (φ : Spacetime2D → Multiplet (n + 1)) (x : Spacetime2D) : Mat n :=
  (1 / 2 : ℂ) • (cpnCosetCurrent 0 φ x - Complex.I • cpnCosetCurrent 1 φ x)

/-- Complexified coset current $j_- = \frac{1}{2}(j_0 + i j_1)$. -/
@[expose]
def cpnCosetCurrentMinus (φ : Spacetime2D → Multiplet (n + 1)) (x : Spacetime2D) : Mat n :=
  (1 / 2 : ℂ) • (cpnCosetCurrent 0 φ x + Complex.I • cpnCosetCurrent 1 φ x)

theorem cpnCosetCurrentPlus_def (φ : Spacetime2D → Multiplet (n + 1)) (x : Spacetime2D) :
    cpnCosetCurrentPlus φ x =
      (1 / 2 : ℂ) • (cpnCosetCurrent 0 φ x - Complex.I • cpnCosetCurrent 1 φ x) := rfl

theorem cpnCosetCurrentMinus_def (φ : Spacetime2D → Multiplet (n + 1)) (x : Spacetime2D) :
    cpnCosetCurrentMinus φ x =
      (1 / 2 : ℂ) • (cpnCosetCurrent 0 φ x + Complex.I • cpnCosetCurrent 1 φ x) := rfl

@[simp]
theorem cpnCosetCurrentPlus_apply (φ : Spacetime2D → Multiplet (n + 1)) (x : Spacetime2D)
    (i j : Fin (n + 1)) : cpnCosetCurrentPlus φ x i j =
      (1 / 2 : ℂ) * (cpnCosetCurrent 0 φ x i j - Complex.I * cpnCosetCurrent 1 φ x i j) := by
  simp [cpnCosetCurrentPlus_def]

@[simp]
theorem cpnCosetCurrentMinus_apply (φ : Spacetime2D → Multiplet (n + 1)) (x : Spacetime2D)
    (i j : Fin (n + 1)) : cpnCosetCurrentMinus φ x i j =
      (1 / 2 : ℂ) * (cpnCosetCurrent 0 φ x i j + Complex.I * cpnCosetCurrent 1 φ x i j) := by
  simp [cpnCosetCurrentMinus_def]

private lemma trace_lin_comb (a b c d : ℂ) (J0 J1 : Mat n) :
    ((a • J0 + b • J1) * (c • J0 + d • J1)).trace =
      a * c * (J0 * J0).trace + (a * d + b * c) * (J0 * J1).trace +
        b * d * (J1 * J1).trace := by
  rw [add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm J1 J0]; ring

/-- Exact chiral coset trace identities correcting the factor $-2$ in Eqs. (2153)–(2154). -/
theorem cpnCoset_trace_pm {φ : Spacetime2D → Multiplet (n + 1)} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (hφ0 : φ x 0 ≠ 0) :
    let hcompl := (isSymmZ2Grading_cpnCoset n).isCompl
    ((p2c hcompl (cpnCosetCurrentPlus φ x)) ^ 2).trace =
        -2 * inner ℂ (covDerivMinus φ x) (covDerivPlus φ x) ∧
      ((p2c hcompl (cpnCosetCurrentPlus φ x)) ^ 2).trace = -cpnStressTensorPP φ x ∧
      ((p2c hcompl (cpnCosetCurrentMinus φ x)) ^ 2).trace =
        -2 * inner ℂ (covDerivPlus φ x) (covDerivMinus φ x) ∧
      ((p2c hcompl (cpnCosetCurrentMinus φ x)) ^ 2).trace = -cpnStressTensorMM φ x ∧
      (p2c hcompl (cpnCosetCurrentPlus φ x) * p2c hcompl (cpnCosetCurrentMinus φ x)).trace =
        -(1 / 2 : ℂ) * (cpnLagrangian φ x : ℂ) := by
  intro hcompl
  let J0 := p2c hcompl (cpnCosetCurrent 0 φ x); let J1 := p2c hcompl (cpnCosetCurrent 1 φ x)
  have hp_lin : p2c hcompl (cpnCosetCurrentPlus φ x) =
      (1 / 2 : ℂ) • J0 + (-Complex.I / 2) • J1 := by
    rw [cpnCosetCurrentPlus_def, map_smul, map_sub, map_smul, smul_sub, smul_smul,
      sub_eq_add_neg, ← neg_smul]; congr 2; ring
  have hm_lin : p2c hcompl (cpnCosetCurrentMinus φ x) =
      (1 / 2 : ℂ) • J0 + (Complex.I / 2) • J1 := by
    rw [cpnCosetCurrentMinus_def, map_smul, map_add, map_smul, smul_add, smul_smul]; congr 2; ring
  have h00 := cpnCosetCurrent_proj2_mul_trace 0 0 hφ hunit hφ0
  have h11 := cpnCosetCurrent_proj2_mul_trace 1 1 hφ hunit hφ0
  have h01 := cpnCosetCurrent_proj2_mul_trace 0 1 hφ hunit hφ0
  have hpp : ((p2c hcompl (cpnCosetCurrentPlus φ x)) ^ 2).trace =
      -2 * inner ℂ (covDerivMinus φ x) (covDerivPlus φ x) := by
    rw [hp_lin, sq, trace_lin_comb, h00, h11, h01, covDerivMinus_def, covDerivPlus_def,
      inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [map_div₀, map_one, map_ofNat, Complex.conj_I]; ring_nf
  have hmm : ((p2c hcompl (cpnCosetCurrentMinus φ x)) ^ 2).trace =
      -2 * inner ℂ (covDerivPlus φ x) (covDerivMinus φ x) := by
    rw [hm_lin, sq, trace_lin_comb, h00, h11, h01, covDerivPlus_def, covDerivMinus_def,
      inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [map_div₀, map_one, map_ofNat, Complex.conj_I]; ring_nf
  have hpm : (p2c hcompl (cpnCosetCurrentPlus φ x) *
      p2c hcompl (cpnCosetCurrentMinus φ x)).trace = -(1 / 2 : ℂ) * (cpnLagrangian φ x : ℂ) := by
    rw [hp_lin, hm_lin, trace_lin_comb, h00, h11, cpnLagrangian_def, inner_multiplet_self,
      inner_multiplet_self]; push_cast; rw [Fin.sum_univ_two]; ring_nf; rw [Complex.I_sq]; ring
  exact ⟨hpp, by rw [hpp, cpnStressTensorPP_eq_inner]; ring, hmm,
    by rw [hmm, cpnStressTensorMM_eq_inner]; ring, hpm⟩

/-- **Counterexample witness for Eq. (2153)** (`current_draft.tex`, line 2153): on the smooth
unit $n = 1$ multiplet $\phi(x) = (\cos x^0, \sin x^0)$ at $x = 0$,
$\mathrm{tr}((j_+^{(2)})^2) = -\frac{1}{2} \neq \frac{1}{4} = (D_-\phi)^\dagger (D_+\phi)$. -/
theorem erratum_eq_2153_counterexample :
    let φ : Spacetime2D → Multiplet 2 :=
      fun y ↦ WithLp.toLp 2 ![(Real.cos (y 0) : ℂ), (Real.sin (y 0) : ℂ)]
    ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ y, ‖φ y‖ ^ 2 = 1) ∧ φ 0 0 ≠ 0 ∧
      ((p2c (isSymmZ2Grading_cpnCoset 1).isCompl (cpnCosetCurrentPlus φ 0)) ^ 2).trace ≠
        inner ℂ (covDerivMinus φ 0) (covDerivPlus φ 0) := by
  intro φ
  let p0 : Spacetime2D →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let e0 : Multiplet 2 := EuclideanSpace.single 0 1
  let e1 : Multiplet 2 := EuclideanSpace.single 1 1
  have hφ_eq : φ = fun y ↦ (Real.cos (y 0) : ℂ) • e0 + (Real.sin (y 0) : ℂ) • e1 := by
    ext y i; fin_cases i <;> simp [φ, e0, e1]
  have hcd : ContDiff ℝ (⊤ : ℕ∞) φ := by
    rw [hφ_eq]
    exact ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp p0.contDiff)).smul
      contDiff_const).add ((Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp p0.contDiff)).smul contDiff_const)
  have hunit : ∀ y, ‖φ y‖ ^ 2 = 1 := fun y ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.cos_sq_add_sin_sq]
  have hφ0 : φ 0 0 ≠ 0 := by simp [φ]
  have hfd_φ : HasFDerivAt φ ((Complex.ofRealCLM.comp p0).smulRight e1) 0 := by
    have hc := Complex.ofRealCLM.hasFDerivAt.comp 0
      ((Real.hasDerivAt_cos ((0 : Spacetime2D) 0)).comp_hasFDerivAt (0 : Spacetime2D)
        p0.hasFDerivAt)
    have hs := Complex.ofRealCLM.hasFDerivAt.comp 0
      ((Real.hasDerivAt_sin ((0 : Spacetime2D) 0)).comp_hasFDerivAt (0 : Spacetime2D)
        p0.hasFDerivAt)
    exact (((hc.smul_const e0).add (hs.smul_const e1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by
        ext i; fin_cases i <;> simp [φ, e0, e1, p0])).congr_fderiv
      (by ext v i; fin_cases i <;> simp [p0, e0, e1])
  have hd0 : coordDeriv 0 φ 0 = e1 := by
    rw [coordDeriv_def, hfd_φ.fderiv]; ext i; fin_cases i <;> simp [p0, e1]
  have hd1 : coordDeriv 1 φ 0 = 0 := by
    rw [coordDeriv_def, hfd_φ.fderiv]; ext i; fin_cases i <;> simp [p0, e1]
  have hφ_at0 : φ 0 = e0 := by ext i; fin_cases i <;> simp [φ, e0]
  have he01 : inner ℂ e0 e1 = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e0, e1]
  have he11 : inner ℂ e1 e1 = (1 : ℂ) := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e1]
  have hc0 : covDeriv 0 φ 0 = e1 := by rw [covDeriv_def, hd0, hφ_at0, he01, zero_smul, sub_zero]
  have hc1 : covDeriv 1 φ 0 = 0 := by
    rw [covDeriv_def, hd1, hφ_at0, inner_zero_right, zero_smul, sub_zero]
  have hin : inner ℂ (covDerivMinus φ 0) (covDerivPlus φ 0) = (1 / 4 : ℂ) := by
    rw [covDerivMinus_def, covDerivPlus_def, hc0, hc1]
    simp only [smul_zero, add_zero, sub_zero, inner_smul_left, inner_smul_right, he11,
      map_div₀, map_one, map_ofNat]; norm_num
  have htr := (cpnCoset_trace_pm (hcd.differentiable (by simp) 0)
    (Filter.Eventually.of_forall hunit) hφ0).1
  refine ⟨hcd, hunit, hφ0, ?_⟩; rw [htr, hin]; norm_num

/-- Chiral instanton trace vanishing (Eq. (2159)). -/
theorem cpnCoset_instanton_trace_zero {φ : Spacetime2D → Multiplet (n + 1)} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (hφ0 : φ x 0 ≠ 0)
    (hchiral : covDerivMinus φ x = 0 ∨ covDerivPlus φ x = 0) :
    let hcompl := (isSymmZ2Grading_cpnCoset n).isCompl
    ((p2c hcompl (cpnCosetCurrentPlus φ x)) ^ 2).trace = 0 ∧
      ((p2c hcompl (cpnCosetCurrentMinus φ x)) ^ 2).trace = 0 := by
  have hpm := cpnCoset_trace_pm hφ hunit hφ0
  rcases hchiral with h | h <;> simp [hpm.1, hpm.2.2.1, h]

end CPNCosetSection

/-! ### 2. Deformed $\mathbb{CP}^1$ soliton surfaces in the AFSM (Sec 5.2.2) -/
section DeformedCP1SolitonSurface
variable {n : ℕ}

/-- Eliminated AFSM Lax connection $L_\pm(z)$ (Eq. (2079)). -/
@[expose]
def cpnElimLax (j0p j0m vp vm : Mat n) (E' z : ℂ) (μ : Fin 2) : Mat n :=
  if μ = 0 then
    -j0p + ((z - 1) / (z + 1)) • vp + (((z + 1) / (z - 1)) * (2 * E' * (vp ^ 2).trace)) • vm
  else
    -j0m + ((z + 1) / (z - 1)) • vm + (((z - 1) / (z + 1)) * (2 * E' * (vm ^ 2).trace)) • vp

theorem cpnElimLax_def (j0p j0m vp vm : Mat n) (E' z : ℂ) (μ : Fin 2) :
    cpnElimLax j0p j0m vp vm E' z μ = if μ = 0 then
      -j0p + ((z - 1) / (z + 1)) • vp + (((z + 1) / (z - 1)) * (2 * E' * (vp ^ 2).trace)) • vm
    else -j0m + ((z + 1) / (z - 1)) • vm +
      (((z - 1) / (z + 1)) * (2 * E' * (vm ^ 2).trace)) • vp := rfl

@[simp] theorem cpnElimLax_zero (j0p j0m vp vm : Mat n) (E' z : ℂ) :
    cpnElimLax j0p j0m vp vm E' z 0 = -j0p + ((z - 1) / (z + 1)) • vp +
      (((z + 1) / (z - 1)) * (2 * E' * (vp ^ 2).trace)) • vm := by simp [cpnElimLax_def]

@[simp] theorem cpnElimLax_one (j0p j0m vp vm : Mat n) (E' z : ℂ) :
    cpnElimLax j0p j0m vp vm E' z 1 = -j0m + ((z + 1) / (z - 1)) • vm +
      (((z - 1) / (z + 1)) * (2 * E' * (vm ^ 2).trace)) • vp := by simp [cpnElimLax_def]

private lemma nz_pm {z : ℂ} (hz1 : z ^ 2 - 1 ≠ 0) : z + 1 ≠ 0 ∧ z - 1 ≠ 0 :=
  ⟨fun h ↦ hz1 (by linear_combination (z - 1) * h),
    fun h ↦ hz1 (by linear_combination (z + 1) * h)⟩

/-- `afSSSMLax` reduces to `cpnElimLax` under the auxiliary-field EOM with `cpnDeltaNu2`. -/
theorem afSSSMLax_eq_cpnElimLax {S : Type*} (hcompl : IsCompl (G0 n) (G2 n))
    (j v : Fin 2 → S → Mat n) (E' z : ℂ) (μ : Fin 2) (x : S) (hz1 : z ^ 2 - 1 ≠ 0)
    (hv : afSSSMvEOM (fun α ↦ p2c hcompl (j α x)) (fun α ↦ p2c hcompl (v α x))
      (fun α ↦ if α = 0 then cpnDeltaNu2 E' (p2c hcompl (v 0 x)) (p2c hcompl (v 1 x))
        else cpnDeltaNu2 E' (p2c hcompl (v 1 x)) (p2c hcompl (v 0 x)))) :
    afSSSMLax (G0 n) (G2 n) hcompl j v z μ x =
      cpnElimLax (p0c (G0 n) (G2 n) hcompl (j 0 x)) (p0c (G0 n) (G2 n) hcompl (j 1 x))
        (p2c hcompl (v 0 x)) (p2c hcompl (v 1 x)) E' z μ := by
  obtain ⟨hzp, hzm⟩ := nz_pm hz1
  have hj0 : p2c hcompl (j 0 x) =
      -p2c hcompl (v 0 x) - (2 * E' * (p2c hcompl (v 0 x) ^ 2).trace) • p2c hcompl (v 1 x) := by
    have h0 := (afSSSMvEOM_iff ..).mp hv 0; simp only [↓reduceIte, cpnDeltaNu2_def] at h0
    exact eq_sub_iff_add_eq.mpr (eq_neg_iff_add_eq_zero.mpr (by rw [← h0]; abel))
  have hj1 : p2c hcompl (j 1 x) =
      -p2c hcompl (v 1 x) - (2 * E' * (p2c hcompl (v 1 x) ^ 2).trace) • p2c hcompl (v 0 x) := by
    have h1 := (afSSSMvEOM_iff ..).mp hv 1
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, cpnDeltaNu2_def] at h1
    exact eq_sub_iff_add_eq.mpr (eq_neg_iff_add_eq_zero.mpr (by rw [← h1]; abel))
  have hz2 : z ^ 2 - 1 = (z + 1) * (z - 1) := by ring
  set vp := p2c hcompl (v 0 x); set vm := p2c hcompl (v 1 x)
  rcases (show μ = 0 ∨ μ = 1 by fin_cases μ <;> simp) with rfl | rfl
  · rw [afSSSMLax_def, afSSSMJ_def]; simp only [cpnElimLax_zero, ↓reduceIte, hj0]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [vp, vm]; rw [hz2]; field_simp [hzp, hzm]; ring
  · rw [afSSSMLax_def, afSSSMJ_def]
    simp only [cpnElimLax_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hj1]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [vp, vm]; rw [hz2]; field_simp [hzp, hzm]; ring

/-- Local mixing matrix $\Lambda$ relating the deformed Lax to $E' = 0$ (Eq. (2095)). -/
@[expose]
def cpnLaxLambda (E' : ℂ) (vp vm : Mat n) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 2 * E' * (vp ^ 2).trace; 2 * E' * (vm ^ 2).trace, 1]

theorem cpnLaxLambda_def (E' : ℂ) (vp vm : Mat n) :
    cpnLaxLambda E' vp vm = !![1, 2 * E' * (vp ^ 2).trace; 2 * E' * (vm ^ 2).trace, 1] := rfl

@[simp] theorem cpnLaxLambda_apply (E' : ℂ) (vp vm : Mat n) (i j : Fin 2) :
    cpnLaxLambda E' vp vm i j = if i = 0 then if j = 0 then 1 else 2 * E' * (vp ^ 2).trace
      else if j = 0 then 2 * E' * (vm ^ 2).trace else 1 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem cpnLaxLambda_det (E' : ℂ) (vp vm : Mat n) :
    (cpnLaxLambda E' vp vm).det = 1 - 4 * E' ^ 2 * cpnNu2 vp vm := by
  rw [cpnLaxLambda_def, Matrix.det_fin_two, cpnNu2_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring

private lemma cpnProj2_eq_self_of_mem (hcompl : IsCompl (G0 n) (G2 n)) {V : Mat n}
    (hV : V ∈ G2 n) : p2c hcompl V = V := by
  ext i j; rw [cpnProj2_apply]; split_ifs with h
  · exact ((mem_cpnCosetG2_iff V).mp hV i j h).symm
  · rfl

private lemma cpnProj2_eq_zero_of_mem (hcompl : IsCompl (G0 n) (G2 n)) {M : Mat n}
    (hM : M ∈ G0 n) : p2c hcompl M = 0 := by
  ext i j; rw [cpnProj2_apply]; split_ifs with h
  · rfl
  · exact (mem_cpnCosetG0_iff M).mp hM i j (by tauto)

/-- Coset Lax transformation $L_\mu^{(2)} = \sum_\nu \Lambda_\mu{}^\nu L_\nu^{(2)}|_{E'=0}$
(Eq. (2091)). -/
theorem cpnElimLax_proj2_eq_lambda_mul (hcompl : IsCompl (G0 n) (G2 n)) {j0p j0m vp vm : Mat n}
    (hj0p : j0p ∈ G0 n) (hj0m : j0m ∈ G0 n) (hvp : vp ∈ G2 n) (hvm : vm ∈ G2 n)
    (E' z : ℂ) (μ : Fin 2) :
    p2c hcompl (cpnElimLax j0p j0m vp vm E' z μ) =
      ∑ ν : Fin 2, cpnLaxLambda E' vp vm μ ν • p2c hcompl (cpnElimLax j0p j0m vp vm 0 z ν) := by
  have hp0 := cpnProj2_eq_zero_of_mem hcompl hj0p; have hm0 := cpnProj2_eq_zero_of_mem hcompl hj0m
  have hp2 := cpnProj2_eq_self_of_mem hcompl hvp; have hm2 := cpnProj2_eq_self_of_mem hcompl hvm
  rcases (show μ = 0 ∨ μ = 1 by fin_cases μ <;> simp) with rfl | rfl <;>
    · simp only [Fin.sum_univ_two, cpnElimLax_zero, cpnElimLax_one, map_add, map_neg, map_smul,
        hp0, hm0, hp2, hm2, cpnLaxLambda_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
        mul_zero, neg_zero, zero_add, one_smul]
      ext a b; simp [smul_eq_mul]; ring

/-- Spectral derivative $\partial_z L_\mu(z)$ of `cpnElimLax`. -/
@[expose]
def cpnElimLaxDerivZ (vp vm : Mat n) (E' z : ℂ) (μ : Fin 2) : Mat n :=
  if μ = 0 then (2 / (z + 1) ^ 2) • vp - ((2 / (z - 1) ^ 2) * (2 * E' * (vp ^ 2).trace)) • vm
  else -(2 / (z - 1) ^ 2) • vm + ((2 / (z + 1) ^ 2) * (2 * E' * (vm ^ 2).trace)) • vp

theorem cpnElimLaxDerivZ_def (vp vm : Mat n) (E' z : ℂ) (μ : Fin 2) :
    cpnElimLaxDerivZ vp vm E' z μ = if μ = 0 then
      (2 / (z + 1) ^ 2) • vp - ((2 / (z - 1) ^ 2) * (2 * E' * (vp ^ 2).trace)) • vm
    else -(2 / (z - 1) ^ 2) • vm + ((2 / (z + 1) ^ 2) * (2 * E' * (vm ^ 2).trace)) • vp := rfl

@[simp] theorem cpnElimLaxDerivZ_zero (vp vm : Mat n) (E' z : ℂ) :
    cpnElimLaxDerivZ vp vm E' z 0 =
      (2 / (z + 1) ^ 2) • vp - ((2 / (z - 1) ^ 2) * (2 * E' * (vp ^ 2).trace)) • vm := by
  simp [cpnElimLaxDerivZ_def]

@[simp] theorem cpnElimLaxDerivZ_one (vp vm : Mat n) (E' z : ℂ) :
    cpnElimLaxDerivZ vp vm E' z 1 =
      -(2 / (z - 1) ^ 2) • vm + ((2 / (z + 1) ^ 2) * (2 * E' * (vm ^ 2).trace)) • vp := by
  simp [cpnElimLaxDerivZ_def]

/-- Entrywise $z$-derivative of `cpnElimLax` equals `cpnElimLaxDerivZ`. -/
theorem hasDerivAt_cpnElimLax (j0p j0m vp vm : Mat n) (E' : ℂ) {z : ℂ} (hz1 : z ^ 2 - 1 ≠ 0)
    (μ : Fin 2) (a b : Fin (n + 1)) :
    HasDerivAt (fun w ↦ cpnElimLax j0p j0m vp vm E' w μ a b)
      (cpnElimLaxDerivZ vp vm E' z μ a b) z := by
  obtain ⟨hzp, hzm⟩ := nz_pm hz1
  have hd_p : HasDerivAt (fun w : ℂ ↦ (w - 1) / (w + 1)) (2 / (z + 1) ^ 2) z :=
    (show (1 * (id z + 1) - (id z - 1) * 1) / (id z + 1) ^ 2 = 2 / (z + 1) ^ 2 by
      simp only [id]; ring) ▸
      ((hasDerivAt_id z).sub_const 1).div ((hasDerivAt_id z).add_const 1) hzp
  have hd_m : HasDerivAt (fun w : ℂ ↦ (w + 1) / (w - 1)) (-(2 / (z - 1) ^ 2)) z :=
    (show (1 * (id z - 1) - (id z + 1) * 1) / (id z - 1) ^ 2 = -(2 / (z - 1) ^ 2) by
      simp only [id]; ring) ▸
      ((hasDerivAt_id z).add_const 1).div ((hasDerivAt_id z).sub_const 1) hzm
  rcases (show μ = 0 ∨ μ = 1 by fin_cases μ <;> simp) with rfl | rfl
  · simp only [cpnElimLax_zero, cpnElimLaxDerivZ_zero]
    convert ((hasDerivAt_const z (-j0p a b)).add (hd_p.mul_const (vp a b))).add
        ((hd_m.mul_const (2 * E' * (vp ^ 2).trace)).mul_const (vm a b)) using 1
    · funext w; simp only [Pi.add_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · simp only [cpnElimLax_one, cpnElimLaxDerivZ_one]
    convert ((hasDerivAt_const z (-j0m a b)).add (hd_m.mul_const (vm a b))).add
        ((hd_p.mul_const (2 * E' * (vm ^ 2).trace)).mul_const (vp a b)) using 1
    · funext w; simp only [Pi.add_apply, Matrix.add_apply, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem cpnElimLaxDerivZ_eq_lambda_mul (vp vm : Mat n) (E' z : ℂ) (μ : Fin 2) :
    cpnElimLaxDerivZ vp vm E' z μ =
      ∑ ν : Fin 2, cpnLaxLambda E' vp vm μ ν • cpnElimLaxDerivZ vp vm 0 z ν := by
  rcases (show μ = 0 ∨ μ = 1 by fin_cases μ <;> simp) with rfl | rfl <;>
    · simp only [Fin.sum_univ_two, cpnElimLaxDerivZ_zero, cpnElimLaxDerivZ_one,
        cpnLaxLambda_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, mul_zero, one_smul]
      ext a b; simp [smul_eq_mul]; ring

theorem cpnElimLaxDerivZ_mem_cpnCosetG2 {vp vm : Mat n} (hvp : vp ∈ G2 n) (hvm : vm ∈ G2 n)
    (E' z : ℂ) (μ : Fin 2) : cpnElimLaxDerivZ vp vm E' z μ ∈ G2 n := by
  rcases (show μ = 0 ∨ μ = 1 by fin_cases μ <;> simp) with rfl | rfl
  · rw [cpnElimLaxDerivZ_zero]; exact (G2 n).sub_mem ((G2 n).smul_mem _ hvp) ((G2 n).smul_mem _ hvm)
  · rw [cpnElimLaxDerivZ_one]; exact (G2 n).add_mem ((G2 n).smul_mem _ hvm) ((G2 n).smul_mem _ hvp)

/-- Soliton surface pullback metric
$g_{\mu\nu} = -\mathrm{tr}((\partial_z L_\mu)(\partial_z L_\nu))$. -/
@[expose]
def cosetPullbackMetric (dLz : Fin 2 → Mat n) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun μ ν ↦ -(dLz μ * dLz ν).trace

theorem cosetPullbackMetric_def (dLz : Fin 2 → Mat n) :
    cosetPullbackMetric dLz = Matrix.of fun μ ν ↦ -(dLz μ * dLz ν).trace := rfl

@[simp] theorem cosetPullbackMetric_apply (dLz : Fin 2 → Mat n) (μ ν : Fin 2) :
    cosetPullbackMetric dLz μ ν = -(dLz μ * dLz ν).trace := rfl

/-- Tensorial transformation $g = \Lambda g_0 \Lambda^T$ (Eq. (2114)). -/
theorem cosetPullbackMetric_eq_lambda_mul (Λ : Matrix (Fin 2) (Fin 2) ℂ)
    (dLz dLz0 : Fin 2 → Mat n) (hdLz : ∀ μ : Fin 2, dLz μ = ∑ ν : Fin 2, Λ μ ν • dLz0 ν) :
    cosetPullbackMetric dLz = Λ * cosetPullbackMetric dLz0 * Λᵀ := by
  ext μ ν
  rw [cosetPullbackMetric_apply, hdLz μ, hdLz ν, Matrix.mul_assoc, Matrix.mul_apply,
    Finset.sum_mul, Matrix.trace_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.mul_apply, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    cosetPullbackMetric_apply, Matrix.transpose_apply]; ring

theorem cpnDeformedSolitonMetric_eq_lambda_mul (vp vm : Mat n) (E' z : ℂ) :
    cosetPullbackMetric (cpnElimLaxDerivZ vp vm E' z) =
      cpnLaxLambda E' vp vm * cosetPullbackMetric (cpnElimLaxDerivZ vp vm 0 z) *
        (cpnLaxLambda E' vp vm)ᵀ :=
  cosetPullbackMetric_eq_lambda_mul (cpnLaxLambda E' vp vm) (cpnElimLaxDerivZ vp vm E' z)
    (cpnElimLaxDerivZ vp vm 0 z) (cpnElimLaxDerivZ_eq_lambda_mul vp vm E' z)

/-- Explicit entries of the deformed soliton surface metric (Eqs. (2107)–(2109)). -/
theorem cpnDeformedSolitonMetric_entries (vp vm : Mat n) (E' : ℂ) {z : ℂ} (hz1 : z ^ 2 - 1 ≠ 0) :
    let g := cosetPullbackMetric (cpnElimLaxDerivZ vp vm E' z)
    g 0 0 = -4 * (vp * vp).trace *
        (1 / (z + 1) ^ 4 - 4 * E' / (z ^ 2 - 1) ^ 2 * (vp * vm).trace +
          4 / (z - 1) ^ 4 * E' ^ 2 * cpnNu2 vp vm) ∧
      g 1 1 = -4 * (vm * vm).trace *
        (1 / (z - 1) ^ 4 - 4 * E' / (z ^ 2 - 1) ^ 2 * (vp * vm).trace +
          4 / (z + 1) ^ 4 * E' ^ 2 * cpnNu2 vp vm) ∧
      g 0 1 = 4 / (z ^ 2 - 1) ^ 2 * (vp * vm).trace * (1 + 4 * E' ^ 2 * cpnNu2 vp vm) -
        8 * E' * cpnNu2 vp vm * (1 / (z + 1) ^ 4 + 1 / (z - 1) ^ 4) ∧
      g 1 0 = g 0 1 := by
  obtain ⟨hzp, hzm⟩ := nz_pm hz1
  have hz2 : z ^ 2 - 1 = (z + 1) * (z - 1) := by ring
  have hvp_sq : (vp ^ 2).trace = (vp * vp).trace := by rw [sq]
  have hvm_sq : (vm ^ 2).trace = (vm * vm).trace := by rw [sq]
  have hmp : (vm * vp).trace = (vp * vm).trace := Matrix.trace_mul_comm vm vp
  refine ⟨?_, ?_, ?_, by rw [cosetPullbackMetric_apply, cosetPullbackMetric_apply,
    Matrix.trace_mul_comm]⟩ <;>
  · simp only [cosetPullbackMetric_apply, cpnElimLaxDerivZ_zero, cpnElimLaxDerivZ_one, sub_mul,
      mul_sub, add_mul, mul_add, Matrix.trace_add, Matrix.trace_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hmp, ← hvp_sq, ← hvm_sq, cpnNu2_def]
    rw [hz2]; field_simp [hzp, hzm]; ring

/-- Trace orthogonality $\mathrm{tr}(\mathfrak{g}^{(2)} \mathfrak{g}^{(0)}) = 0$ (Eq. (1890)). -/
theorem cpnCosetG2_cpnCosetG0_trace_zero {X Y : Mat n} (hX : X ∈ G2 n) (hY : Y ∈ G0 n) :
    (X * Y).trace = 0 := by
  have hX' := (mem_cpnCosetG2_iff X).mp hX; have hY' := (mem_cpnCosetG0_iff Y).mp hY
  rw [Matrix.trace]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h : i = 0 ↔ k = 0
  · rw [hX' i k h, zero_mul]
  · rw [hY' k i (by tauto), mul_zero]

/-- Full second fundamental form matrix on the coset soliton surface (Eq. (2118)). -/
@[expose]
def secondFundFormCoset (dmuL : Fin 2 → Fin 2 → Mat n) (L dLz : Fin 2 → Mat n)
    (sqComm : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun μ ν ↦ -(((dmuL μ ν + ⁅dLz ν, L μ⁆) * ⁅dLz 0, dLz 1⁆).trace) / sqComm

/-- Reduced second fundamental form matrix on the coset soliton surface (Eq. (2122)). -/
@[expose]
def secondFundFormCosetRed (L2 dLz : Fin 2 → Mat n) (sqComm : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun μ ν ↦ -((⁅dLz ν, L2 μ⁆ * ⁅dLz 0, dLz 1⁆).trace) / sqComm

theorem secondFundFormCoset_def (dmuL : Fin 2 → Fin 2 → Mat n) (L dLz : Fin 2 → Mat n)
    (sqComm : ℂ) : secondFundFormCoset dmuL L dLz sqComm =
      Matrix.of fun μ ν ↦ -(((dmuL μ ν + ⁅dLz ν, L μ⁆) * ⁅dLz 0, dLz 1⁆).trace) / sqComm := rfl

theorem secondFundFormCosetRed_def (L2 dLz : Fin 2 → Mat n) (sqComm : ℂ) :
    secondFundFormCosetRed L2 dLz sqComm =
      Matrix.of fun μ ν ↦ -((⁅dLz ν, L2 μ⁆ * ⁅dLz 0, dLz 1⁆).trace) / sqComm := rfl

@[simp] theorem secondFundFormCoset_apply (dmuL : Fin 2 → Fin 2 → Mat n) (L dLz : Fin 2 → Mat n)
    (sqComm : ℂ) (μ ν : Fin 2) : secondFundFormCoset dmuL L dLz sqComm μ ν =
      -(((dmuL μ ν + ⁅dLz ν, L μ⁆) * ⁅dLz 0, dLz 1⁆).trace) / sqComm := rfl

@[simp] theorem secondFundFormCosetRed_apply (L2 dLz : Fin 2 → Mat n) (sqComm : ℂ)
    (μ ν : Fin 2) : secondFundFormCosetRed L2 dLz sqComm μ ν =
      -((⁅dLz ν, L2 μ⁆ * ⁅dLz 0, dLz 1⁆).trace) / sqComm := rfl

/-- Off-shell coset reduction of the second fundamental form (Eq. (2118) → Eq. (2122)). -/
theorem secondFundFormCoset_eq_red {dmuL : Fin 2 → Fin 2 → Mat n} {L0 L2 dLz : Fin 2 → Mat n}
    (hdmu : ∀ μ ν : Fin 2, dmuL μ ν ∈ G2 n) (hL0 : ∀ μ : Fin 2, L0 μ ∈ G0 n)
    (hdLz : ∀ μ : Fin 2, dLz μ ∈ G2 n) (sqComm : ℂ) :
    secondFundFormCoset dmuL (fun μ ↦ L0 μ + L2 μ) dLz sqComm =
      secondFundFormCosetRed L2 dLz sqComm := by
  have := isSymmZ2Grading_cpnCoset n
  have hc0 : ⁅dLz 0, dLz 1⁆ ∈ G0 n := IsSymmZ2Grading.lie_mem_two_two (hdLz 0) (hdLz 1)
  ext μ ν; simp only [secondFundFormCoset_apply, secondFundFormCosetRed_apply]
  have hl0 : ⁅dLz ν, L0 μ⁆ ∈ G2 n := IsSymmZ2Grading.lie_mem_two_zero (hdLz ν) (hL0 μ)
  rw [IsLieRingBracket.lie_add, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add,
    cpnCosetG2_cpnCosetG0_trace_zero (hdmu μ ν) hc0,
    cpnCosetG2_cpnCosetG0_trace_zero hl0 hc0, zero_add, zero_add]

private lemma lie_smul_smul (a b : ℂ) (X Y : Mat n) : ⁅a • X, b • Y⁆ = (a * b) • ⁅X, Y⁆ := by
  ext i j; simp only [Ring.lie_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_mul,
    Matrix.mul_smul, smul_eq_mul]; ring

private lemma lie_sum_two (c a : Fin 2 → ℂ) (d l : Fin 2 → Mat n) :
    ⁅∑ β : Fin 2, c β • d β, ∑ α : Fin 2, a α • l α⁆ =
      ∑ α : Fin 2, ∑ β : Fin 2, (a α * c β) • ⁅d β, l α⁆ := by
  simp only [Fin.sum_univ_two, IsLieRingBracket.add_lie, IsLieRingBracket.lie_add, lie_smul_smul,
    mul_comm]

theorem commutator_lambda_mul (Λ : Matrix (Fin 2) (Fin 2) ℂ) (dLz dLz0 : Fin 2 → Mat n)
    (hdLz : ∀ μ : Fin 2, dLz μ = ∑ ν : Fin 2, Λ μ ν • dLz0 ν) :
    ⁅dLz 0, dLz 1⁆ = Λ.det • ⁅dLz0 0, dLz0 1⁆ := by
  rw [hdLz 0, hdLz 1, Fin.sum_univ_two, Fin.sum_univ_two, Matrix.det_fin_two]
  ext i j
  simp only [Ring.lie_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- $\Lambda$-scaling of the coset second fundamental form:
$h = \mathrm{sgn}\,\Lambda h_0 \Lambda^T$ (Eq. (2126), giving $h = \Lambda h_0 \Lambda^T$ on
the $\mathrm{sgn} = 1$ branch). -/
theorem cpnDeformedSecondFund_eq_lambda_mul (Λ : Matrix (Fin 2) (Fin 2) ℂ)
    (L2 L20 dLz dLz0 : Fin 2 → Mat n)
    (hL2 : ∀ μ : Fin 2, L2 μ = ∑ α : Fin 2, Λ μ α • L20 α)
    (hdLz : ∀ μ : Fin 2, dLz μ = ∑ β : Fin 2, Λ μ β • dLz0 β)
    {sqComm sqComm0 sgn : ℂ} (hΛ : Λ.det ≠ 0) (hsq0 : sqComm0 ≠ 0)
    (hsgn : sqComm = sgn * Λ.det * sqComm0) (hsgn2 : sgn ^ 2 = 1) :
    secondFundFormCosetRed L2 dLz sqComm =
      sgn • (Λ * secondFundFormCosetRed L20 dLz0 sqComm0 * Λᵀ) := by
  have hsgn_ne : sgn ≠ 0 := fun h ↦ by simp [h] at hsgn2
  have hcomm := commutator_lambda_mul Λ dLz dLz0 hdLz
  ext μ ν
  rw [secondFundFormCosetRed_apply, hL2 μ, hdLz ν, hcomm, lie_sum_two, Matrix.smul_apply,
    Matrix.mul_assoc, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
    Matrix.trace_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_mul, Matrix.trace_sum, ← Finset.sum_neg_distrib, Finset.sum_div,
    Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    secondFundFormCosetRed_apply, Matrix.transpose_apply, hsgn]
  field_simp [hsgn_ne, hΛ, hsq0]
  linear_combination (Λ μ α * Λ ν β * (⁅dLz0 β, L20 α⁆ * ⁅dLz0 0, dLz0 1⁆).trace) * hsgn2

/-- Polynomial determinant–trace identity in $\mathbb{CP}^1$ ($n = 1$):
$\mathrm{tr}(v_+^2)\mathrm{tr}(v_-^2) - \mathrm{tr}(v_+ v_-)^2 =
-\frac{1}{2}\mathrm{tr}([v_+, v_-]^2)$ for $v_\pm \in \mathfrak{g}^{(2)}$. -/
theorem cpnCosetG2_finTwo_det_trace_eq {vp vm : Mat 1} (hvp : vp ∈ G2 1) (hvm : vm ∈ G2 1) :
    (vp ^ 2).trace * (vm ^ 2).trace - (vp * vm).trace ^ 2 =
      -(1 / 2 : ℂ) * (⁅vp, vm⁆ ^ 2).trace := by
  have hp := (mem_cpnCosetG2_iff vp).mp hvp; have hm := (mem_cpnCosetG2_iff vm).mp hvm
  have hp00 : vp 0 0 = 0 := hp 0 0 Iff.rfl
  have hp11 : vp 1 1 = 0 := hp 1 1 (by decide)
  have hm00 : vm 0 0 = 0 := hm 0 0 Iff.rfl
  have hm11 : vm 1 1 = 0 := hm 1 1 (by decide)
  simp only [Matrix.trace, Matrix.diag_apply, sq, Ring.lie_def, Matrix.mul_apply, Matrix.sub_apply,
    Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Fin.succ_zero_eq_one, hp00, hp11, hm00, hm11]
  ring

private lemma comm_dLz0 {vp vm : Mat n} {z : ℂ} (hz1 : z ^ 2 - 1 ≠ 0) :
    ⁅cpnElimLaxDerivZ vp vm 0 z 0, cpnElimLaxDerivZ vp vm 0 z 1⁆ =
      -(4 / (z ^ 2 - 1) ^ 2) • ⁅vp, vm⁆ := by
  obtain ⟨hzp, hzm⟩ := nz_pm hz1
  simp only [cpnElimLaxDerivZ_zero, cpnElimLaxDerivZ_one, mul_zero, zero_mul, zero_smul, sub_zero,
    add_zero, lie_smul_smul]
  rw [show z ^ 2 - 1 = (z + 1) * (z - 1) by ring]; congr 1; field_simp [hzp, hzm]; ring

private theorem deformed_cp1_g0_det {vp vm : Mat 1} (hvp : vp ∈ G2 1) (hvm : vm ∈ G2 1)
    {z : ℂ} (hz1 : z ^ 2 - 1 ≠ 0) :
    (cosetPullbackMetric (cpnElimLaxDerivZ vp vm 0 z)).det =
      -(8 / (z ^ 2 - 1) ^ 4) * (⁅vp, vm⁆ ^ 2).trace := by
  obtain ⟨hzp, hzm⟩ := nz_pm hz1
  have hdet := cpnCosetG2_finTwo_det_trace_eq hvp hvm
  rw [Matrix.det_fin_two, cosetPullbackMetric_apply, cosetPullbackMetric_apply,
    cosetPullbackMetric_apply, cosetPullbackMetric_apply]
  simp only [cpnElimLaxDerivZ_zero, cpnElimLaxDerivZ_one, mul_zero, zero_mul, zero_smul, sub_zero,
    add_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm vm vp]
  trans (16 / ((z + 1) * (z - 1)) ^ 4) *
      ((vp ^ 2).trace * (vm ^ 2).trace - (vp * vm).trace ^ 2)
  · rw [sq (vp : Mat 1), sq (vm : Mat 1)]; field_simp [hzp, hzm]; ring
  · rw [hdet, show z ^ 2 - 1 = (z + 1) * (z - 1) by ring]; ring

private lemma lie_cpnElim0 {vp vm : Mat n} {z : ℂ} (hz1 : z ^ 2 - 1 ≠ 0) (μ ν : Fin 2) :
    ⁅cpnElimLaxDerivZ vp vm 0 z ν, cpnElimLax (0 : Mat n) 0 vp vm 0 z μ⁆ =
      if μ = ν then 0 else (2 / (z ^ 2 - 1)) • ⁅vp, vm⁆ := by
  obtain ⟨hzp, hzm⟩ := nz_pm hz1
  have hskew : ⁅vm, vp⁆ = -⁅vp, vm⁆ := by rw [Ring.lie_def, Ring.lie_def]; abel
  rcases (show μ = 0 ∨ μ = 1 by fin_cases μ <;> simp) with rfl | rfl <;>
    rcases (show ν = 0 ∨ ν = 1 by fin_cases ν <;> simp) with rfl | rfl
  · simp [lie_smul_smul, IsLieRingBracket.lie_self]
  · simp only [Fin.isValue, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, cpnElimLax_zero,
      cpnElimLaxDerivZ_one, neg_zero, mul_zero, zero_mul, zero_smul, add_zero, zero_add,
      lie_smul_smul, hskew, smul_neg]
    rw [← neg_smul, show z ^ 2 - 1 = (z + 1) * (z - 1) by ring]; congr 1; field_simp [hzp, hzm]
  · simp only [Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, cpnElimLax_one,
      cpnElimLaxDerivZ_zero, neg_zero, mul_zero, zero_mul, zero_smul, sub_zero, zero_add,
      lie_smul_smul, add_zero]
    rw [show z ^ 2 - 1 = (z + 1) * (z - 1) by ring]; congr 1; field_simp [hzp, hzm]
  · simp only [↓reduceIte, cpnElimLax_one, cpnElimLaxDerivZ_one, neg_zero, mul_zero, zero_mul,
      zero_smul, add_zero, zero_add, lie_smul_smul, IsLieRingBracket.lie_self, smul_zero]

private theorem deformed_cp1_h0_eq {vp vm : Mat 1} {z sqComm0 : ℂ} (hz1 : z ^ 2 - 1 ≠ 0)
    (hsq0 : sqComm0 ^ 2 = -(⁅vp, vm⁆ ^ 2).trace) (hsq0_ne : sqComm0 ≠ 0) :
    secondFundFormCosetRed (cpnElimLax (0 : Mat 1) 0 vp vm 0 z) (cpnElimLaxDerivZ vp vm 0 z)
        ((4 / (z ^ 2 - 1) ^ 2) * sqComm0) =
      !![0, -(2 / (z ^ 2 - 1)) * sqComm0; -(2 / (z ^ 2 - 1)) * sqComm0, 0] := by
  have htr_sq : (⁅vp, vm⁆ * ⁅vp, vm⁆).trace = -sqComm0 ^ 2 := by
    rw [← sq]; linear_combination hsq0
  ext μ ν; rw [secondFundFormCosetRed_apply, lie_cpnElim0 hz1 μ ν, comm_dLz0 hz1]
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.trace_smul, htr_sq] <;> field_simp [hz1, hsq0_ne]

private theorem deformed_cp1_hg_conj {vp vm : Mat 1} (hvp : vp ∈ G2 1) (hvm : vm ∈ G2 1)
    (Λ : Matrix (Fin 2) (Fin 2) ℂ) (hΛ : Λ.det ≠ 0) {z sqComm sqComm0 sgn : ℂ}
    (hz1 : z ^ 2 - 1 ≠ 0) (hcomm : (⁅vp, vm⁆ ^ 2).trace ≠ 0)
    (hsq0 : sqComm0 ^ 2 = -(⁅vp, vm⁆ ^ 2).trace) (hsgn2 : sgn ^ 2 = 1)
    (hsq : sqComm = sgn * (4 / (z ^ 2 - 1) ^ 2) * Λ.det * sqComm0) :
    let dLz : Fin 2 → Mat 1 := fun μ ↦ ∑ ν : Fin 2, Λ μ ν • cpnElimLaxDerivZ vp vm 0 z ν
    let L2 : Fin 2 → Mat 1 := fun μ ↦ ∑ ν : Fin 2, Λ μ ν • cpnElimLax 0 0 vp vm 0 z ν
    let g := cosetPullbackMetric dLz
    let h := secondFundFormCosetRed L2 dLz sqComm
    let g0 := cosetPullbackMetric (cpnElimLaxDerivZ vp vm 0 z)
    let h0 := !![0, -(2 / (z ^ 2 - 1)) * sqComm0; -(2 / (z ^ 2 - 1)) * sqComm0, 0]
    IsUnit g.det ∧ g0.det = -(8 / (z ^ 2 - 1) ^ 4) * (⁅vp, vm⁆ ^ 2).trace ∧
      g0 0 1 = (4 / (z ^ 2 - 1) ^ 2) * (vp * vm).trace ∧
      (h * g⁻¹).det = (h0 * g0⁻¹).det ∧ (h * g⁻¹).trace = sgn * (h0 * g0⁻¹).trace := by
  intro dLz L2 g h g0 h0
  obtain ⟨hzp, hzm⟩ := nz_pm hz1
  have hsq0_ne : sqComm0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq0; exact hcomm (neg_eq_zero.mp hsq0.symm)
  let sqU : ℂ := (4 / (z ^ 2 - 1) ^ 2) * sqComm0
  have hsqU_ne : sqU ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 2 hz1)) hsq0_ne
  have hg_eq : g = Λ * g0 * Λᵀ :=
    cosetPullbackMetric_eq_lambda_mul Λ dLz (cpnElimLaxDerivZ vp vm 0 z) (fun _ ↦ rfl)
  have hg0_det := deformed_cp1_g0_det hvp hvm hz1
  have hg0_ne : g0.det ≠ 0 := by
    rw [hg0_det]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (by norm_num) (pow_ne_zero 4 hz1))) hcomm
  have hh_eq : h = sgn • (Λ * h0 * Λᵀ) := by
    change secondFundFormCosetRed L2 dLz sqComm = sgn • (Λ * h0 * Λᵀ)
    rw [show h0 = secondFundFormCosetRed (cpnElimLax 0 0 vp vm 0 z) (cpnElimLaxDerivZ vp vm 0 z)
        sqU from (deformed_cp1_h0_eq hz1 hsq0 hsq0_ne).symm]
    exact cpnDeformedSecondFund_eq_lambda_mul Λ L2 (cpnElimLax 0 0 vp vm 0 z) dLz
      (cpnElimLaxDerivZ vp vm 0 z) (fun _ ↦ rfl) (fun _ ↦ rfl) hΛ hsqU_ne
      (by dsimp only [sqU]; rw [hsq]; ring) hsgn2
  have hΛ_unit : IsUnit Λ.det := hΛ.isUnit
  have hΛT_unit : IsUnit Λᵀ.det := by rw [Matrix.det_transpose]; exact hΛ_unit
  have hg_unit : IsUnit g.det := by
    rw [hg_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (mul_ne_zero (mul_ne_zero hΛ hg0_ne) hΛ).isUnit
  have hg_inv : g⁻¹ = (Λᵀ)⁻¹ * g0⁻¹ * Λ⁻¹ := Matrix.inv_eq_left_inv <| by
    rw [hg_eq]; calc ((Λᵀ)⁻¹ * g0⁻¹ * Λ⁻¹) * (Λ * g0 * Λᵀ)
        = (Λᵀ)⁻¹ * (g0⁻¹ * ((Λ⁻¹ * Λ) * g0) * Λᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hΛ_unit, Matrix.one_mul,
          Matrix.nonsing_inv_mul _ hg0_ne.isUnit, Matrix.one_mul,
          Matrix.nonsing_inv_mul _ hΛT_unit]
  have hconj : h * g⁻¹ = sgn • (Λ * (h0 * g0⁻¹) * Λ⁻¹) := by
    rw [hh_eq, hg_inv, Matrix.smul_mul]; congr 1
    calc (Λ * h0 * Λᵀ) * ((Λᵀ)⁻¹ * g0⁻¹ * Λ⁻¹)
        = Λ * h0 * (Λᵀ * (Λᵀ)⁻¹) * (g0⁻¹ * Λ⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Λ * (h0 * g0⁻¹) * Λ⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hΛT_unit, Matrix.mul_one]; simp only [← Matrix.mul_assoc]
  refine ⟨hg_unit, hg0_det, ?_, ?_, ?_⟩
  · dsimp only [g0]
    simp only [cosetPullbackMetric_apply, cpnElimLaxDerivZ_zero, cpnElimLaxDerivZ_one,
      mul_zero, zero_mul, zero_smul, sub_zero, add_zero, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, show z ^ 2 - 1 = (z + 1) * (z - 1) by ring]
    field_simp [hzp, hzm]; ring
  · rw [hconj, Matrix.det_smul, Fintype.card_fin, hsgn2, one_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv]; field_simp [hΛ]
  · rw [hconj, Matrix.trace_smul, smul_eq_mul]; congr 1
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hΛ_unit, Matrix.one_mul]

/-- Deformed $\mathbb{CP}^1$ ($n = 1$) Gauss curvature $K = \det(h\, g^{-1}) =
-\frac{1}{2}(z^2 - 1)^2$ (Eq. (2139)). -/
theorem cpnDeformedGaussCurvature_eq {vp vm : Mat 1} (hvp : vp ∈ G2 1) (hvm : vm ∈ G2 1)
    (Λ : Matrix (Fin 2) (Fin 2) ℂ) (hΛ : Λ.det ≠ 0) {z sqComm : ℂ} (hz1 : z ^ 2 - 1 ≠ 0)
    (hcomm : (⁅vp, vm⁆ ^ 2).trace ≠ 0)
    (hsq : sqComm ^ 2 = -(⁅∑ ν : Fin 2, Λ 0 ν • cpnElimLaxDerivZ vp vm 0 z ν,
      ∑ ν : Fin 2, Λ 1 ν • cpnElimLaxDerivZ vp vm 0 z ν⁆ ^ 2).trace) :
    let dLz : Fin 2 → Mat 1 := fun μ ↦ ∑ ν : Fin 2, Λ μ ν • cpnElimLaxDerivZ vp vm 0 z ν
    let L2 : Fin 2 → Mat 1 := fun μ ↦ ∑ ν : Fin 2, Λ μ ν • cpnElimLax 0 0 vp vm 0 z ν
    let g := cosetPullbackMetric dLz
    let h := secondFundFormCosetRed L2 dLz sqComm
    IsUnit g.det ∧ (h * g⁻¹).det = -(1 / 2 : ℂ) * (z ^ 2 - 1) ^ 2 := by
  intro dLz L2 g h
  let sqComm0 : ℂ := sqComm / ((4 / (z ^ 2 - 1) ^ 2) * Λ.det)
  have hfac_ne : (4 / (z ^ 2 - 1) ^ 2) * Λ.det ≠ 0 :=
    mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero 2 hz1)) hΛ
  have hsq_eq : sqComm ^ 2 = ((4 / (z ^ 2 - 1) ^ 2) * Λ.det) ^ 2 * (-(⁅vp, vm⁆ ^ 2).trace) := by
    rw [hsq, commutator_lambda_mul Λ dLz (cpnElimLaxDerivZ vp vm 0 z) (fun _ ↦ rfl),
      comm_dLz0 hz1, smul_smul, smul_pow, Matrix.trace_smul, smul_eq_mul]; ring
  have hsq0 : sqComm0 ^ 2 = -(⁅vp, vm⁆ ^ 2).trace := by
    dsimp only [sqComm0]; rw [div_pow, hsq_eq]; field_simp [hfac_ne]
  have hrel := deformed_cp1_hg_conj (sqComm := sqComm) (sqComm0 := sqComm0) (sgn := 1)
    hvp hvm Λ hΛ hz1 hcomm hsq0 (one_pow 2)
    (by dsimp only [sqComm0]; field_simp [hfac_ne])
  refine ⟨hrel.1, ?_⟩
  rw [hrel.2.2.2.1, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
    Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  rw [hrel.2.1, show (⁅vp, vm⁆ ^ 2).trace = -sqComm0 ^ 2 from by linear_combination hsq0]
  have hsq0_ne : sqComm0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq0; exact hcomm (neg_eq_zero.mp hsq0.symm)
  field_simp [hz1, hsq0_ne]; ring

/-- Deformed $\mathbb{CP}^1$ ($n = 1$) mean curvature $H = -\mathrm{sgn}\,(z^2 - 1)\,
\frac{\langle v_+, v_-\rangle}{\mathrm{sqComm}_0}$, correcting the sign of Eq. (2138). -/
theorem cpnDeformedMeanCurvature_eq {vp vm : Mat 1} (hvp : vp ∈ G2 1) (hvm : vm ∈ G2 1)
    (Λ : Matrix (Fin 2) (Fin 2) ℂ) (hΛ : Λ.det ≠ 0) {z sqComm sqComm0 sgn : ℂ}
    (hz1 : z ^ 2 - 1 ≠ 0) (hcomm : (⁅vp, vm⁆ ^ 2).trace ≠ 0)
    (hsq0 : sqComm0 ^ 2 = -(⁅vp, vm⁆ ^ 2).trace) (hsgn2 : sgn ^ 2 = 1)
    (hsq : sqComm = sgn * (4 / (z ^ 2 - 1) ^ 2) * Λ.det * sqComm0) :
    let dLz : Fin 2 → Mat 1 := fun μ ↦ ∑ ν : Fin 2, Λ μ ν • cpnElimLaxDerivZ vp vm 0 z ν
    let L2 : Fin 2 → Mat 1 := fun μ ↦ ∑ ν : Fin 2, Λ μ ν • cpnElimLax 0 0 vp vm 0 z ν
    let g := cosetPullbackMetric dLz
    let h := secondFundFormCosetRed L2 dLz sqComm
    IsUnit g.det ∧ (1 / 2 : ℂ) * (h * g⁻¹).trace =
      -sgn * (z ^ 2 - 1) * (-(vp * vm).trace) / sqComm0 := by
  intro dLz L2 g h
  have hsq0_ne : sqComm0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq0; exact hcomm (neg_eq_zero.mp hsq0.symm)
  have hrel := deformed_cp1_hg_conj hvp hvm Λ hΛ hz1 hcomm hsq0 hsgn2 hsq
  let g0 := cosetPullbackMetric (cpnElimLaxDerivZ vp vm 0 z)
  have hg0_inv : g0⁻¹ 1 0 = -(g0 1 0) / g0.det ∧ g0⁻¹ 0 1 = -(g0 0 1) / g0.det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
    simp [Matrix.adjugate_fin_two, div_eq_mul_inv, mul_comm]
  have hg0_10 : g0 1 0 = g0 0 1 := by
    dsimp only [g0]
    rw [cosetPullbackMetric_apply, cosetPullbackMetric_apply, Matrix.trace_mul_comm]
  dsimp only [g0] at hg0_inv hg0_10
  refine ⟨hrel.1, ?_⟩
  rw [hrel.2.2.2.2, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, zero_mul, zero_add, add_zero]
  rw [hg0_inv.1, hg0_inv.2, hg0_10, hrel.2.2.1, hrel.2.1,
    show (⁅vp, vm⁆ ^ 2).trace = -sqComm0 ^ 2 from by linear_combination hsq0]
  field_simp [hz1, hsq0_ne]; ring

/-- **Counterexample witness for Eq. (2138)** (`current_draft.tex`, line 2138): for $n = 1$,
$z = 0$, $E' = 0$ ($\Lambda = 1$), $v_+ = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, and
$v_- = \begin{pmatrix} 0 & 1+i \\ -1+i & 0 \end{pmatrix}$, taking $\mathrm{sqComm} = 8\sqrt{2}$
gives $K = -\frac{1}{2}$ and $H = +\frac{1}{\sqrt{2}} \neq -\frac{1}{\sqrt{2}}$. -/
theorem erratum_eq_2138_meanCurvature_counterexample :
    let vp : Mat 1 := !![0, 1; -1, 0]
    let vm : Mat 1 := !![0, 1 + Complex.I; -1 + Complex.I, 0]
    let dLz := cpnElimLaxDerivZ vp vm 0 0
    let L2 := cpnElimLax 0 0 vp vm 0 0
    let g := cosetPullbackMetric dLz
    let sqComm : ℂ := (Real.sqrt 128 : ℂ)
    let sqComm0 : ℂ := (Real.sqrt 8 : ℂ)
    let h := secondFundFormCosetRed L2 dLz sqComm
    vp ∈ G2 1 ∧ vm ∈ G2 1 ∧ vpᴴ = -vp ∧ vmᴴ = -vm ∧
      -(⁅vp, vm⁆ ^ 2).trace = 8 ∧ sqComm0 ^ 2 = -(⁅vp, vm⁆ ^ 2).trace ∧
      -(⁅dLz 0, dLz 1⁆ ^ 2).trace = 128 ∧ sqComm ^ 2 = -(⁅dLz 0, dLz 1⁆ ^ 2).trace ∧
      sqComm = 8 * (Real.sqrt 2 : ℂ) ∧ IsUnit g.det ∧ (h * g⁻¹).det = -(1 / 2 : ℂ) ∧
      (1 / 2 : ℂ) * (h * g⁻¹).trace = 1 / (Real.sqrt 2 : ℂ) ∧
      ((0 : ℂ) ^ 2 - 1) * (-(vp * vm).trace) / sqComm0 = -(1 / (Real.sqrt 2 : ℂ)) ∧
      (1 / 2 : ℂ) * (h * g⁻¹).trace ≠
        ((0 : ℂ) ^ 2 - 1) * (-(vp * vm).trace) / sqComm0 := by
  intro vp vm dLz L2 g sqComm sqComm0 h
  have hvp : vp ∈ G2 1 := (mem_cpnCosetG2_iff vp).mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [vp]
  have hvm : vm ∈ G2 1 := (mem_cpnCosetG2_iff vm).mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [vm]
  have hvp_adj : vpᴴ = -vp := by ext i j; fin_cases i <;> fin_cases j <;> simp [vp]
  have hvm_adj : vmᴴ = -vm := by ext i j; fin_cases i <;> fin_cases j <;> simp [vm, Complex.ext_iff]
  have hcomm0 : -(⁅vp, vm⁆ ^ 2).trace = 8 := by
    change -((!![(0 : ℂ), 1; -1, 0] * !![0, 1 + Complex.I; -1 + Complex.I, 0] -
      !![0, 1 + Complex.I; -1 + Complex.I, 0] * !![0, 1; -1, 0]) ^ 2).trace = 8
    simp only [sq, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring_nf; rw [Complex.I_sq]; ring
  have hcomm_dLz : -(⁅dLz 0, dLz 1⁆ ^ 2).trace = 128 := by
    have hd0 : dLz 0 = (2 : ℂ) • vp := by simp [dLz]
    have hd1 : dLz 1 = (-2 : ℂ) • vm := by simp [dLz]
    rw [hd0, hd1, lie_smul_smul, smul_pow, Matrix.trace_smul, smul_eq_mul,
      show (2 * (-2 : ℂ)) ^ 2 = 16 by norm_num,
      show -(16 * (⁅vp, vm⁆ ^ 2).trace) = 16 * -(⁅vp, vm⁆ ^ 2).trace by ring, hcomm0]; norm_num
  have h8 : sqComm0 ^ 2 = 8 := by
    dsimp only [sqComm0]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)
  have h128 : sqComm ^ 2 = 128 := by
    dsimp only [sqComm]; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 128)
  have hsq0_eq : sqComm0 = 2 * (Real.sqrt 2 : ℂ) := by
    dsimp only [sqComm0]; exact_mod_cast (show Real.sqrt 8 = 2 * Real.sqrt 2 by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)])
  have hsq_eq : sqComm = 8 * (Real.sqrt 2 : ℂ) := by
    dsimp only [sqComm]; exact_mod_cast (show Real.sqrt 128 = 8 * Real.sqrt 2 by
      rw [show (128 : ℝ) = 8 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)])
  have hrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hcomm_ne : (⁅vp, vm⁆ ^ 2).trace ≠ 0 := fun h0 ↦ by
    rw [h0, neg_zero] at hcomm0; norm_num at hcomm0
  have hcurv := cpnDeformedMeanCurvature_eq hvp hvm (1 : Matrix (Fin 2) (Fin 2) ℂ) (by simp)
    (z := 0) (sqComm := sqComm) (sqComm0 := sqComm0) (sgn := 1) (by norm_num) hcomm_ne
    (h8.trans hcomm0.symm) (by norm_num) (by rw [hsq_eq, hsq0_eq]; norm_num; ring)
  have hgauss := cpnDeformedGaussCurvature_eq hvp hvm (1 : Matrix (Fin 2) (Fin 2) ℂ) (by simp)
    (z := 0) (sqComm := sqComm) (by norm_num) hcomm_ne (by
      simp only [Matrix.one_apply, Fin.sum_univ_two, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, zero_smul, one_smul, add_zero, zero_add]
      exact h128.trans hcomm_dLz.symm)
  have hdLz_eq : dLz = fun μ ↦ ∑ ν : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℂ) μ ν •
      cpnElimLaxDerivZ vp vm 0 0 ν := funext fun μ ↦ by
    rcases (show μ = 0 ∨ μ = 1 by fin_cases μ <;> simp) with rfl | rfl <;> simp [dLz]
  have hL2_eq : L2 = fun μ ↦ ∑ ν : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℂ) μ ν •
      cpnElimLax 0 0 vp vm 0 0 ν := funext fun μ ↦ by
    rcases (show μ = 0 ∨ μ = 1 by fin_cases μ <;> simp) with rfl | rfl <;> simp [L2]
  have htr_vpvm : -(vp * vm).trace = 2 := by
    change -(!![(0 : ℂ), 1; -1, 0] * !![0, 1 + Complex.I; -1 + Complex.I, 0]).trace = 2
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring
  have hH_val : (1 / 2 : ℂ) * (h * g⁻¹).trace = 1 / (Real.sqrt 2 : ℂ) := by
    have hh := hcurv.2; rw [← hdLz_eq, ← hL2_eq] at hh
    change (1 / 2 : ℂ) * (h * g⁻¹).trace = _ at hh
    rw [hh, htr_vpvm, hsq0_eq]; field_simp [hrt2_ne]; ring
  have hRHS_val :
      ((0 : ℂ) ^ 2 - 1) * (-(vp * vm).trace) / sqComm0 = -(1 / (Real.sqrt 2 : ℂ)) := by
    rw [htr_vpvm, hsq0_eq]; field_simp [hrt2_ne]; ring
  have hK_val : (h * g⁻¹).det = -(1 / 2 : ℂ) := by
    have hk := hgauss.2; rw [← hdLz_eq, ← hL2_eq] at hk
    change (h * g⁻¹).det = _ at hk; rw [hk]; norm_num
  refine ⟨hvp, hvm, hvp_adj, hvm_adj, hcomm0, h8.trans hcomm0.symm, hcomm_dLz,
    h128.trans hcomm_dLz.symm, hsq_eq, by have hu := hcurv.1; rwa [← hdLz_eq] at hu,
    hK_val, hH_val, hRHS_val, ?_⟩
  rw [hH_val, hRHS_val]; intro heq
  have h2 : (1 / (Real.sqrt 2 : ℂ)) * 2 = 0 := by linear_combination heq
  simp [hrt2_ne] at h2

end DeformedCP1SolitonSurface
end
end Papers.arxiv_2509_05081
