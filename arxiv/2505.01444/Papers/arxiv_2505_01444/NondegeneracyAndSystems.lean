module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Order
   Structures around Evolution Algebras", arXiv:2505.01444v1, https://arxiv.org/abs/2505.01444.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2505_01444.NondegeneracyAndBrauer
public import PaperLib.Algebra.EvolutionAlgebra.Idempotent
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Idempotent Polynomial Systems, CFET Derivations, and FSEANI

This module formalizes the second half of Section 4.1 (lines 758–927) of Alejandro González
Nevado's *Order Structures around Evolution Algebras* (`arXiv:2505.01444v1`) under standard Lean
axioms, building on `Papers.arxiv_2505_01444.NondegeneracyAndBrauer`.

## Main declarations

- **Idempotent systems, CFET derivations, and FSEANI**: `idempPolyOfMatrix`,
  `idempotent_ofMatrix_iff_eval`, `muMatrix`, `ZeroAxisForm`, `CFETDerives`, `IsCFET`,
  `CFETDerives.aeval_eq`, `IsCFET.eq_zero_of_aeval`, worked CFET/non-CFET examples,
  `IsNonTrivialZeroAxis`, `isNonTrivialZeroAxis_of_isSimple`, `IsNnidempMatrix`, `IsFSEANI`,
  `not_isFSEANI_two_zmod3`, `not_isFSEANI_two_rat`, `not_isFSEANI_three_real`,
  `exists_isNonzeroIdempotent_simple_of_isRealClosed`,
  `exists_isNonzeroIdempotent_simple_of_isAlgClosed`,
  `exists_isNonzeroIdempotent_simple_real`, `exists_isNonzeroIdempotent_simple_complex`.

## Source correspondence

`main.tex`, Section 4.1 (lines 758–927): Construction 45 L758 & Eq. (6) L792
(`idempPolyOfMatrix`, `idempotent_ofMatrix_iff_eval`, `muMatrix`); Def 46 L804, Exs 47–55
L820–860, Def 56 L866, Thm 57 L882 (`ZeroAxisForm`, `CFETDerives`, `IsCFET`,
`CFETDerives.aeval_eq`, `IsNonTrivialZeroAxis`, `isNonTrivialZeroAxis_of_isSimple`); Def 58 L910,
Def 59 L914, Conjecture 60 L920, L926 (`IsNnidempMatrix`, `IsFSEANI`, `not_isFSEANI_two_zmod3`,
`not_isFSEANI_two_rat`, `not_isFSEANI_three_real`, `exists_isNonzeroIdempotent_simple_real`,
`exists_isNonzeroIdempotent_simple_complex`).

## Formalization notes

- Definition 58 / Conjecture 60 (lines 910–922): the system
  `x = x^2 - y^2, y = -z^2, z = x^2 - y^2 + z^2` is not CFET (having a nonzero complex solution)
  yet has only `(0, 0, 0)` in `ℝ`, refuting `IsFSEANI 3 ℝ` (`not_isFSEANI_three_real`); over `ℝ`
  and `ℂ`, every finite-dimensional simple evolution algebra nevertheless admits a nonzero
  idempotent (`exists_isNonzeroIdempotent_simple_real`,
  `exists_isNonzeroIdempotent_simple_complex`).
-/

public section

namespace Papers.arxiv_2505_01444

/-! ### 3. Idempotent systems, CFET derivations, soundness, and `n`-FSEANI -/

section IdempPolySystems

/-- The quadratic idempotent polynomial system `p_j = ∑ k, ω k j * X k ^ 2` attached to `ω`. -/
noncomputable def idempPolyOfMatrix {n : ℕ} {K : Type*} [CommSemiring K]
    (ω : Matrix (Fin n) (Fin n) K) (j : Fin n) : MvPolynomial (Fin n) K :=
  ∑ k : Fin n, MvPolynomial.C (ω k j) * MvPolynomial.X k ^ 2

theorem idempPolyOfMatrix_def {n : ℕ} {K : Type*} [CommSemiring K]
    (ω : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    idempPolyOfMatrix ω j = ∑ k : Fin n, MvPolynomial.C (ω k j) * MvPolynomial.X k ^ 2 := by rfl

@[simp] theorem aeval_idempPolyOfMatrix {n : ℕ} {K L : Type*} [CommSemiring K]
    [CommSemiring L] [Algebra K L] (ω : Matrix (Fin n) (Fin n) K) (v : Fin n → L) (j : Fin n) :
    MvPolynomial.aeval v (idempPolyOfMatrix ω j) =
      ∑ k : Fin n, algebraMap K L (ω k j) * v k ^ 2 := by
  rw [idempPolyOfMatrix_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]

theorem idempotent_ofMatrix_iff_eval {n : ℕ} {K : Type*} [CommRing K]
    (ω : Matrix (Fin n) (Fin n) K) (x : EvolutionAlgebra.OfMatrix ω) :
    x * x = x ↔ ∀ j : Fin n, x j = MvPolynomial.aeval (fun i ↦ x i) (idempPolyOfMatrix ω j) := by
  rw [← NonAssocAlgebra.mem_idempotents_iff, EvolutionAlgebra.mem_idempotents_ofMatrix_iff]
  simp only [aeval_idempPolyOfMatrix, Algebra.algebraMap_self, RingHom.id_apply]

/-- Structure matrix for the non-simple system `x = x² - y², y = x² - y²` over `K`. -/
def muMatrix (K : Type*) [CommRing K] : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else -1

@[simp] theorem muMatrix_apply {K : Type*} [CommRing K] (i j : Fin 2) :
    muMatrix K i j = if i = 0 then 1 else -1 := by rfl

theorem not_isSimple_ofMatrix_muMatrix {K : Type*} [Field K] :
    ¬ NonAssocAlgebra.IsSimple K (EvolutionAlgebra.OfMatrix (muMatrix K)) := by
  intro hS
  let ω := muMatrix K
  let e₀ := EvolutionAlgebra.stdBasis ω 0
  let e₁ := EvolutionAlgebra.stdBasis ω 1
  let I : Submodule K (EvolutionAlgebra.OfMatrix ω) := Submodule.span K {e₀ + e₁}
  have hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule K I := by
    rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_span_singleton_iff]
    have hmul : ∀ a : EvolutionAlgebra.OfMatrix ω, (e₀ + e₁) * a = (a 0 - a 1) • (e₀ + e₁) :=
      fun a ↦ funext fun j ↦ by
        rw [EvolutionAlgebra.ofMatrix_mul_apply, EvolutionAlgebra.ofMatrix_smul_apply,
          Fin.sum_univ_two]
        fin_cases j <;>
        · simp [e₀, e₁, ω, EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.stdBasis_apply]
          ring
    exact ⟨fun a ↦ by
        rw [(EvolutionAlgebra.isNaturalBasis_stdBasis ω).comm a (e₀ + e₁), hmul a]
        exact I.smul_mem _ (Submodule.subset_span (Set.mem_singleton _)),
      fun a ↦ by rw [hmul a]; exact I.smul_mem _ (Submodule.subset_span (Set.mem_singleton _))⟩
  rcases hS.2 I hI with hbot | htop
  · have hmem : e₀ + e₁ ∈ I := Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    simp [e₀, e₁, EvolutionAlgebra.ofMatrix_add_apply, EvolutionAlgebra.stdBasis_apply,
      EvolutionAlgebra.ofMatrix_zero_apply] at h0
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top : e₀ ∈ I)
    have h0 : r = 1 := by
      simpa [e₀, e₁, EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.ofMatrix_add_apply,
        EvolutionAlgebra.stdBasis_apply] using congrFun hr 0
    have h1 : r = 0 := by
      simpa [e₀, e₁, EvolutionAlgebra.ofMatrix_smul_apply, EvolutionAlgebra.ofMatrix_add_apply,
        EvolutionAlgebra.stdBasis_apply] using congrFun hr 1
    exact one_ne_zero (h0.symm.trans h1)

theorem muMatrix_only_zero_sol {K L : Type*} [Field K] [CommRing L] [Algebra K L]
    (v : Fin 2 → L)
    (hv : ∀ j : Fin 2, v j = MvPolynomial.aeval v (idempPolyOfMatrix (muMatrix K) j)) :
    v = 0 := by
  have hv0 := hv 0; have hv1 := hv 1
  simp only [aeval_idempPolyOfMatrix, Fin.sum_univ_two, muMatrix_apply, Fin.isValue, ↓reduceIte,
    map_one, one_mul, Fin.reduceEq, map_neg, neg_mul] at hv0 hv1
  have heq : v 0 = v 1 := hv0.trans hv1.symm
  have hzero0 : v 0 = 0 := by rw [hv0, ← heq]; ring
  ext j; fin_cases j
  · exact hzero0
  · exact heq.symm.trans hzero0

end IdempPolySystems

section CFETSystems

/-- A polynomial `f : MvPolynomial (Fin n) K` is in zero-intersect-evolution-axis form if it has
the form `∑ k, C (a k) * X k ^ 2`. -/
def ZeroAxisForm {n : ℕ} {K : Type*} [CommSemiring K] (f : MvPolynomial (Fin n) K) : Prop :=
  ∃ a : Fin n → K, f = ∑ k : Fin n, MvPolynomial.C (a k) * MvPolynomial.X k ^ 2

theorem zeroAxisForm_def {n : ℕ} {K : Type*} [CommSemiring K] (f : MvPolynomial (Fin n) K) :
    ZeroAxisForm f =
      (∃ a : Fin n → K, f = ∑ k : Fin n, MvPolynomial.C (a k) * MvPolynomial.X k ^ 2) := by rfl

theorem zeroAxisForm_idempPolyOfMatrix {n : ℕ} {K : Type*} [CommSemiring K]
    (ω : Matrix (Fin n) (Fin n) K) (j : Fin n) : ZeroAxisForm (idempPolyOfMatrix ω j) :=
  ⟨fun k ↦ ω k j, idempPolyOfMatrix_def ω j⟩

/-- Formal derivation relation for compatible formally evaluative trivializing (CFET) equational
reasoning from `X i = p i`. -/
inductive CFETDerives {n : ℕ} {K : Type*} [Field K]
    (p : Fin n → MvPolynomial (Fin n) K) :
    MvPolynomial (Fin n) K → MvPolynomial (Fin n) K → Prop
  | eq_sys (i : Fin n) : CFETDerives p (MvPolynomial.X i) (p i)
  | refl (f : MvPolynomial (Fin n) K) : CFETDerives p f f
  | symm {f g : MvPolynomial (Fin n) K} : CFETDerives p f g → CFETDerives p g f
  | trans {f g h : MvPolynomial (Fin n) K} :
      CFETDerives p f g → CFETDerives p g h → CFETDerives p f h
  | add {f₁ g₁ f₂ g₂ : MvPolynomial (Fin n) K} :
      CFETDerives p f₁ g₁ → CFETDerives p f₂ g₂ → CFETDerives p (f₁ + f₂) (g₁ + g₂)
  | neg {f g : MvPolynomial (Fin n) K} :
      CFETDerives p f g → CFETDerives p (-f) (-g)
  | eval_p (i : Fin n) (u v : Fin n → MvPolynomial (Fin n) K) :
      (∀ j, u j = 0 ∨ ∃ k, u j = MvPolynomial.X k) →
      (∀ j, v j = 0 ∨ ∃ k, v j = MvPolynomial.X k) →
      (∀ j, CFETDerives p (u j) (v j)) →
      CFETDerives p (MvPolynomial.bind₁ u (p i)) (MvPolynomial.bind₁ v (p i))
  | smul_eq_zero_cancel (c : K) (hc : c ≠ 0) (f : MvPolynomial (Fin n) K) :
      CFETDerives p (MvPolynomial.C c * f) 0 → CFETDerives p f 0

theorem CFETDerives.sub {n : ℕ} {K : Type*} [Field K]
    {p : Fin n → MvPolynomial (Fin n) K} {f₁ g₁ f₂ g₂ : MvPolynomial (Fin n) K}
    (h₁ : CFETDerives p f₁ g₁) (h₂ : CFETDerives p f₂ g₂) :
    CFETDerives p (f₁ - f₂) (g₁ - g₂) := by
  simpa only [sub_eq_add_neg] using CFETDerives.add h₁ (CFETDerives.neg h₂)

theorem CFETDerives.sub_eq_zero_of_eq {n : ℕ} {K : Type*} [Field K]
    {p : Fin n → MvPolynomial (Fin n) K} {f g : MvPolynomial (Fin n) K}
    (h : CFETDerives p f g) : CFETDerives p (f - g) 0 := by
  simpa only [sub_self] using CFETDerives.sub h (CFETDerives.refl g)

theorem CFETDerives.eq_of_sub_eq_zero {n : ℕ} {K : Type*} [Field K]
    {p : Fin n → MvPolynomial (Fin n) K} {f g : MvPolynomial (Fin n) K}
    (h : CFETDerives p (f - g) 0) : CFETDerives p f g := by
  simpa only [sub_add_cancel, zero_add] using CFETDerives.add h (CFETDerives.refl g)

/-- Soundness of CFET derivations over any field extension `L / K`. -/
theorem CFETDerives.aeval_eq {n : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p : Fin n → MvPolynomial (Fin n) K} {v : Fin n → L}
    (hv : ∀ i : Fin n, v i = MvPolynomial.aeval v (p i))
    {f g : MvPolynomial (Fin n) K} (h : CFETDerives p f g) :
    MvPolynomial.aeval v f = MvPolynomial.aeval v g := by
  induction h with
  | eq_sys i => simp [hv i]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | neg _ ih => simp only [map_neg, ih]
  | eval_p i u w _ _ _ ih =>
    rw [MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁,
      show (fun j ↦ MvPolynomial.aeval v (u j)) = (fun j ↦ MvPolynomial.aeval v (w j)) from
        funext ih]
  | smul_eq_zero_cancel c hc f _ ih =>
    simp only [map_mul, MvPolynomial.aeval_C, map_zero] at ih ⊢
    have hca : algebraMap K L c ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]
    exact (mul_eq_zero.mp ih).resolve_left hca

/-- A polynomial system `X i = p i` is CFET if every `X i` derives `0` under `CFETDerives p`. -/
def IsCFET {n : ℕ} (K : Type*) [Field K] (p : Fin n → MvPolynomial (Fin n) K) : Prop :=
  ∀ i : Fin n, CFETDerives p (MvPolynomial.X i) 0

theorem isCFET_def {n : ℕ} (K : Type*) [Field K] (p : Fin n → MvPolynomial (Fin n) K) :
    IsCFET K p = (∀ i : Fin n, CFETDerives p (MvPolynomial.X i) 0) := by rfl

@[grind =] theorem isCFET_iff {n : ℕ} (K : Type*) [Field K]
    (p : Fin n → MvPolynomial (Fin n) K) :
    IsCFET K p ↔ ∀ i : Fin n, CFETDerives p (MvPolynomial.X i) 0 := Iff.rfl

/-- Every CFET system over `K` admits only the zero solution in every field extension `L / K`. -/
theorem IsCFET.eq_zero_of_aeval {n : ℕ} {K L : Type*} [Field K] [Field L] [Algebra K L]
    {p : Fin n → MvPolynomial (Fin n) K} (hp : IsCFET K p) {v : Fin n → L}
    (hv : ∀ i : Fin n, v i = MvPolynomial.aeval v (p i)) : v = 0 := by
  ext i; simpa using (hp i).aeval_eq hv

end CFETSystems

section CFETExamples

private lemma false_of_nat_mul_cube_eq_one {k : ℕ} (hcube : ∀ d : ℕ, d ^ 3 ≠ k)
    {x : ℚ} (hx : (k : ℚ) * x ^ 3 = 1) : False := by
  have hrat : (k : ℚ) * x.num ^ 3 = x.den ^ 3 := by
    have hq : x = x.num / x.den := (Rat.num_div_den x).symm
    have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    rw [hq] at hx; field_simp [hden0] at hx; exact hx
  have hint : (k : ℤ) * x.num ^ 3 = (x.den : ℤ) ^ 3 := by exact_mod_cast hrat
  have hnat : k * x.num.natAbs ^ 3 = x.den ^ 3 := by
    have := congrArg Int.natAbs hint; simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hcop : Nat.Coprime (x.num.natAbs ^ 3) (x.den ^ 3) := x.reduced.pow 3 3
  have hdvd : x.num.natAbs ^ 3 ∣ x.den ^ 3 := ⟨k, by linarith⟩
  have hnum1 : x.num.natAbs ^ 3 = 1 := by
    refine Nat.eq_one_of_dvd_one ?_; rw [← hcop]; exact Nat.dvd_gcd dvd_rfl hdvd
  rw [hnum1, mul_one] at hnat
  exact hcube x.den hnat.symm

theorem isCFET_zero (K : Type*) [Field K] :
    IsCFET K (fun _ : Fin 1 ↦ (0 : MvPolynomial (Fin 1) K)) := fun i ↦ by
  fin_cases i; exact CFETDerives.eq_sys 0

theorem not_isCFET_id (K : Type*) [Field K] :
    ¬ IsCFET K (fun i : Fin 1 ↦ MvPolynomial.X i) := fun h ↦ by
  have hv : ∀ i : Fin 1, (1 : K) = MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : K))
      (MvPolynomial.X i : MvPolynomial (Fin 1) K) := fun _ ↦ by simp
  exact one_ne_zero (congrFun (h.eq_zero_of_aeval (L := K) hv) 0)

theorem not_isCFET_id_zmod2 : ¬ IsCFET (ZMod 2) (fun i : Fin 1 ↦ MvPolynomial.X i) :=
  not_isCFET_id (ZMod 2)

theorem isCFET_two_mul (K : Type*) [Field K] :
    IsCFET K (fun i : Fin 1 ↦ (2 : MvPolynomial (Fin 1) K) * MvPolynomial.X i) := fun i ↦ by
  fin_cases i
  have hsub := (CFETDerives.eq_sys (p := fun j : Fin 1 ↦
    (2 : MvPolynomial (Fin 1) K) * MvPolynomial.X j) 0).symm.sub_eq_zero_of_eq
  rwa [show (2 : MvPolynomial (Fin 1) K) * MvPolynomial.X 0 - MvPolynomial.X 0 =
    MvPolynomial.X 0 by ring] at hsub

theorem not_isCFET_two_mul_sq (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ IsCFET K (fun i : Fin 1 ↦ (2 : MvPolynomial (Fin 1) K) * MvPolynomial.X i ^ 2) := fun h ↦ by
  let v : Fin 1 → K := fun _ ↦ (2 : K)⁻¹
  have hv : ∀ i : Fin 1, v i =
      MvPolynomial.aeval v ((2 : MvPolynomial (Fin 1) K) * MvPolynomial.X i ^ 2) := fun i ↦ by
    fin_cases i; simp only [map_mul, map_ofNat, map_pow, MvPolynomial.aeval_X, v]; field_simp [h2]
  exact inv_ne_zero h2 (congrFun (h.eq_zero_of_aeval hv) 0)

theorem not_isCFET_two_mul_sq_real :
    ¬ IsCFET ℝ (fun i : Fin 1 ↦ (2 : MvPolynomial (Fin 1) ℝ) * MvPolynomial.X i ^ 2) :=
  not_isCFET_two_mul_sq ℝ two_ne_zero

theorem isCFET_half_mul (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    IsCFET K (fun i : Fin 1 ↦ MvPolynomial.C (1 / 2 : K) * MvPolynomial.X i) := fun i ↦ by
  fin_cases i
  let p : Fin 1 → MvPolynomial (Fin 1) K := fun j ↦ MvPolynomial.C (1 / 2 : K) * MvPolynomial.X j
  have hsub := (CFETDerives.eq_sys (p := p) 0).sub_eq_zero_of_eq
  have heq : MvPolynomial.X (0 : Fin 1) - p 0 = MvPolynomial.C (1 / 2 : K) * MvPolynomial.X 0 := by
    have h12 : (1 : K) - 1 / 2 = 1 / 2 := by field_simp [h2]; ring
    calc MvPolynomial.X (0 : Fin 1) - MvPolynomial.C (1 / 2 : K) * MvPolynomial.X 0
        = (MvPolynomial.C (1 : K) - MvPolynomial.C (1 / 2 : K)) * MvPolynomial.X 0 := by
          rw [map_one]; ring
      _ = MvPolynomial.C (1 / 2 : K) * MvPolynomial.X 0 := by rw [← map_sub, h12]
  rw [heq] at hsub
  exact CFETDerives.smul_eq_zero_cancel (1 / 2 : K) (one_div_ne_zero h2) (MvPolynomial.X 0) hsub

/-- The rational system `x = 7y², y = 5x²` over `ℚ`. -/
noncomputable def qqSysPoly : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![7 * MvPolynomial.X 1 ^ 2, 5 * MvPolynomial.X 0 ^ 2]

theorem qqSysPoly_only_zero_rat :
    ∀ x : Fin 2 → ℚ, (∀ j : Fin 2, x j = MvPolynomial.aeval x (qqSysPoly j)) → x = 0 := by
  intro x hx
  have hx0 : x 0 = 7 * x 1 ^ 2 := by simpa [qqSysPoly] using hx 0
  have hx1 : x 1 = 5 * x 0 ^ 2 := by simpa [qqSysPoly] using hx 1
  by_cases h0 : x 0 = 0
  · have h1 : x 1 = 0 := by rw [hx1, h0]; ring
    ext j; fin_cases j <;> assumption
  · exfalso
    have h175 : ((175 : ℕ) : ℚ) * x 0 ^ 3 = 1 := by
      have hmul : 175 * x 0 ^ 4 = x 0 := by
        calc 175 * x 0 ^ 4 = 7 * (5 * x 0 ^ 2) ^ 2 := by ring
          _ = 7 * x 1 ^ 2 := by rw [← hx1]
          _ = x 0 := hx0.symm
      exact mul_right_cancel₀ h0 (by linear_combination hmul)
    exact false_of_nat_mul_cube_eq_one (fun d hd ↦ by
      rcases le_or_gt d 5 with hle | hgt
      · interval_cases d <;> omega
      · nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℕ) ≤ 6) hgt 3]) h175

theorem exists_nonzero_sol_qqSysPoly_real :
    ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ ∀ j : Fin 2, x j = MvPolynomial.aeval x (qqSysPoly j) := by
  let f : Polynomial ℝ := Polynomial.C 175 * Polynomial.X ^ 3 - Polynomial.C 1
  have hdeg : f.natDegree = 3 := by
    rw [show f = Polynomial.C 175 * Polynomial.X ^ 3 - Polynomial.C 1 from rfl,
      Polynomial.natDegree_sub_C, Polynomial.natDegree_C_mul_X_pow 3 (175 : ℝ) (by norm_num)]
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := f) (hdeg ▸ ⟨1, rfl⟩)
  have hr_eq : 175 * r ^ 3 = 1 := by
    have h := hr
    simp only [Polynomial.IsRoot, f, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] at h
    exact h
  have hr_ne : r ≠ 0 := fun h0 ↦ by rw [h0] at hr_eq; norm_num at hr_eq
  let v : Fin 2 → ℝ := ![r, 5 * r ^ 2]
  have hv0 : v 0 = MvPolynomial.aeval v (qqSysPoly 0) := by
    simp only [qqSysPoly, Fin.isValue, Matrix.cons_val_zero, map_mul, map_ofNat, map_pow,
      MvPolynomial.aeval_X, v, Matrix.cons_val_one]
    calc r = 1 * r := (one_mul r).symm
      _ = (175 * r ^ 3) * r := by rw [hr_eq]
      _ = 7 * (5 * r ^ 2) ^ 2 := by ring
  have hv1 : v 1 = MvPolynomial.aeval v (qqSysPoly 1) := by simp [qqSysPoly, v]
  refine ⟨v, fun h0 ↦ hr_ne (congrFun h0 0), fun j ↦ ?_⟩
  fin_cases j
  · exact hv0
  · exact hv1

theorem not_isCFET_qqSysPoly : ¬ IsCFET ℚ qqSysPoly := fun hcfet ↦ by
  obtain ⟨v, hvne, hv⟩ := exists_nonzero_sol_qqSysPoly_real
  exact hvne (hcfet.eq_zero_of_aeval (L := ℝ) fun j ↦ by
    have hj := hv j; fin_cases j <;> simpa [qqSysPoly] using hj)

theorem isCFET_muMatrix (K : Type*) [Field K] :
    IsCFET K (idempPolyOfMatrix (muMatrix K)) := by
  let p := idempPolyOfMatrix (muMatrix K)
  have hp0 : p 0 = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 := by
    simp [p, idempPolyOfMatrix_def, Fin.sum_univ_two, sub_eq_add_neg]
  have hp1 : p 1 = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 := by
    simp [p, idempPolyOfMatrix_def, Fin.sum_univ_two, sub_eq_add_neg]
  have h10 : CFETDerives p (MvPolynomial.X 1) (MvPolynomial.X 0) :=
    CFETDerives.trans (CFETDerives.eq_sys 1)
      (by rw [hp1, ← hp0]; exact (CFETDerives.eq_sys 0).symm)
  let u : Fin 2 → MvPolynomial (Fin 2) K := ![MvPolynomial.X 0, MvPolynomial.X 1]
  let v : Fin 2 → MvPolynomial (Fin 2) K := ![MvPolynomial.X 0, MvPolynomial.X 0]
  have huv : ∀ j : Fin 2, CFETDerives p (u j) (v j) := fun j ↦ by
    fin_cases j
    · exact CFETDerives.refl _
    · exact h10
  have heval := CFETDerives.eval_p (p := p) 0 u v
    (fun j ↦ by fin_cases j <;> exact Or.inr ⟨_, rfl⟩)
    (fun j ↦ by fin_cases j <;> exact Or.inr ⟨0, rfl⟩) huv
  have hbu : MvPolynomial.bind₁ u (p 0) = p 0 := by
    rw [hp0, map_sub, map_pow, map_pow, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]; rfl
  have hbv : MvPolynomial.bind₁ v (p 0) = 0 := by
    rw [hp0, map_sub, map_pow, map_pow, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right]
    simp [v]
  rw [hbu, hbv] at heval
  have hx0 : CFETDerives p (MvPolynomial.X 0) 0 := CFETDerives.trans (CFETDerives.eq_sys 0) heval
  intro i; fin_cases i
  · exact hx0
  · exact CFETDerives.trans h10 hx0

end CFETExamples

section NonTrivialZeroAxisAndTheoremTHE

/-- A polynomial system `p` is a non-trivial zero-intersect-evolution-axis system if every
polynomial is in zero-axis form and `p` is not CFET. -/
def IsNonTrivialZeroAxis {n : ℕ} {K : Type*} [Field K]
    (p : Fin n → MvPolynomial (Fin n) K) : Prop :=
  (∀ j : Fin n, ZeroAxisForm (p j)) ∧ ¬ IsCFET K p

theorem isNonTrivialZeroAxis_def {n : ℕ} {K : Type*} [Field K]
    (p : Fin n → MvPolynomial (Fin n) K) :
    IsNonTrivialZeroAxis p = ((∀ j : Fin n, ZeroAxisForm (p j)) ∧ ¬ IsCFET K p) := by rfl

@[grind =] theorem isNonTrivialZeroAxis_iff {n : ℕ} {K : Type*} [Field K]
    (p : Fin n → MvPolynomial (Fin n) K) :
    IsNonTrivialZeroAxis p ↔ (∀ j : Fin n, ZeroAxisForm (p j)) ∧ ¬ IsCFET K p := Iff.rfl

/-- For any finite-dimensional simple evolution `K`-algebra `A` with natural basis `b`, its
idempotent polynomial system is not CFET. -/
theorem not_isCFET_of_isSimple {n : ℕ} {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hS : NonAssocAlgebra.IsSimple K A) (b : Module.Basis (Fin n) K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b) :
    ¬ IsCFET K (idempPolyOfMatrix (EvolutionAlgebra.structureMatrix b)) := by
  intro hcfet
  let ω := EvolutionAlgebra.structureMatrix b
  have hSω : NonAssocAlgebra.IsSimple K (EvolutionAlgebra.OfMatrix ω) :=
    (NonAssocAlgebra.isSimple_congr (EvolutionAlgebra.equivOfMatrix b hb)).mp hS
  have hSL : NonAssocAlgebra.IsSimple (AlgebraicClosure K)
      (EvolutionAlgebra.OfMatrix (ω.map (algebraMap K (AlgebraicClosure K)))) :=
    (EvolutionAlgebra.isSimple_baseChange_iff ω).mp hSω
  have hne : Nonempty (Fin n) := by
    by_contra h; have : IsEmpty (Fin n) := not_nonempty_iff.mp h
    obtain ⟨x, _, hxy⟩ := hSL.1
    exact hxy (by simp [show x = 0 from funext fun i ↦ isEmptyElim i])
  obtain ⟨u, hune, husq⟩ := EvolutionAlgebra.exists_isNonzeroIdempotent_of_isAlgClosed
    (EvolutionAlgebra.stdBasis (ω.map (algebraMap K (AlgebraicClosure K))))
    (EvolutionAlgebra.isNaturalBasis_stdBasis _) (isPerfect_of_isSimple hSL)
  have hsol : ∀ j : Fin n, u j =
      MvPolynomial.aeval (fun i ↦ u i) (idempPolyOfMatrix ω j) := fun j ↦ by
    have hmem := (EvolutionAlgebra.mem_idempotents_ofMatrix_iff
      (ω.map (algebraMap K (AlgebraicClosure K))) u).mp husq j
    simpa [aeval_idempPolyOfMatrix, Matrix.map_apply] using hmem
  exact hune (funext fun j ↦ congrFun (hcfet.eq_zero_of_aeval (L := AlgebraicClosure K) hsol) j)

/-- The idempotent polynomial system of any finite-dimensional simple evolution algebra is a
non-trivial zero-intersect-evolution-axis system. -/
theorem isNonTrivialZeroAxis_of_isSimple {n : ℕ} {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hS : NonAssocAlgebra.IsSimple K A) (b : Module.Basis (Fin n) K A)
    (hb : EvolutionAlgebra.IsNaturalBasis b) :
    IsNonTrivialZeroAxis (idempPolyOfMatrix (EvolutionAlgebra.structureMatrix b)) :=
  ⟨zeroAxisForm_idempPolyOfMatrix (EvolutionAlgebra.structureMatrix b),
    not_isCFET_of_isSimple hS b hb⟩

end NonTrivialZeroAxisAndTheoremTHE

section FSEANIAndConjecture

/-- A matrix `ω` yields a nonzero idempotent over `K` (`K`-nnidempassevalg matrix) if
`idempPolyOfMatrix ω` has a nonzero solution in `K`. -/
def IsNnidempMatrix {n : ℕ} {K : Type*} [CommRing K] (ω : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ x : Fin n → K, x ≠ 0 ∧ ∀ j : Fin n, x j = MvPolynomial.aeval x (idempPolyOfMatrix ω j)

theorem isNnidempMatrix_def {n : ℕ} {K : Type*} [CommRing K] (ω : Matrix (Fin n) (Fin n) K) :
    IsNnidempMatrix ω = (∃ x : Fin n → K, x ≠ 0 ∧
      ∀ j : Fin n, x j = MvPolynomial.aeval x (idempPolyOfMatrix ω j)) := by
  rfl

@[grind =] theorem isNnidempMatrix_iff {n : ℕ} {K : Type*} [CommRing K]
    (ω : Matrix (Fin n) (Fin n) K) :
    IsNnidempMatrix ω ↔
      ∃ x : Fin n → K, x ≠ 0 ∧ ∀ j : Fin n, x j = MvPolynomial.aeval x (idempPolyOfMatrix ω j) :=
  Iff.rfl

theorem isNnidempMatrix_iff_exists_isNonzeroIdempotent {n : ℕ} {K : Type*} [CommRing K]
    (ω : Matrix (Fin n) (Fin n) K) :
    IsNnidempMatrix ω ↔
      ∃ x : EvolutionAlgebra.OfMatrix ω, NonAssocAlgebra.IsNonzeroIdempotent x := by
  constructor
  · rintro ⟨x, hne, hx⟩
    exact ⟨(EvolutionAlgebra.ofMatrixEquiv ω).symm x, hne,
      (idempotent_ofMatrix_iff_eval ω ((EvolutionAlgebra.ofMatrixEquiv ω).symm x)).mpr hx⟩
  · rintro ⟨x, hne, hx⟩
    exact ⟨fun i ↦ x i, hne, (idempotent_ofMatrix_iff_eval ω x).mp hx⟩

/-- A field `K` is an `n`-FSEANI if every matrix `ω : Matrix (Fin n) (Fin n) K` whose
idempotent system is a non-trivial zero-axis system admits a nonzero solution over `K`. -/
def IsFSEANI (n : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ ω : Matrix (Fin n) (Fin n) K,
    IsNonTrivialZeroAxis (idempPolyOfMatrix ω) → IsNnidempMatrix ω

theorem isFSEANI_def (n : ℕ) (K : Type*) [Field K] :
    IsFSEANI n K =
      (∀ ω : Matrix (Fin n) (Fin n) K,
        IsNonTrivialZeroAxis (idempPolyOfMatrix ω) → IsNnidempMatrix ω) := by rfl

@[grind =] theorem isFSEANI_iff (n : ℕ) (K : Type*) [Field K] :
    IsFSEANI n K ↔
      ∀ ω : Matrix (Fin n) (Fin n) K,
        IsNonTrivialZeroAxis (idempPolyOfMatrix ω) → IsNnidempMatrix ω := Iff.rfl

theorem not_isFSEANI_two_zmod3 : ¬ IsFSEANI 2 (ZMod 3) := by
  intro hfseani
  have hnt : IsNonTrivialZeroAxis (idempPolyOfMatrix exaMatrix) := by
    have heq := isNonTrivialZeroAxis_of_isSimple isSimple_ofMatrix_exaMatrix
      (EvolutionAlgebra.stdBasis exaMatrix) (EvolutionAlgebra.isNaturalBasis_stdBasis exaMatrix)
    rwa [EvolutionAlgebra.structureMatrix_stdBasis] at heq
  obtain ⟨u, hne, husq⟩ := (isNnidempMatrix_iff_exists_isNonzeroIdempotent exaMatrix).mp
    (hfseani exaMatrix hnt)
  exact hne (eq_zero_of_mul_self_ofMatrix_exaMatrix u husq)

/-- Structure matrix for `x = 3y², y = 2x²` over `ℚ`. -/
def ratNonNnidempMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 3 else if i = 0 ∧ j = 1 then 2 else 0

@[simp] theorem ratNonNnidempMatrix_apply (i j : Fin 2) :
    ratNonNnidempMatrix i j = if i = 1 ∧ j = 0 then 3 else if i = 0 ∧ j = 1 then 2 else 0 := by rfl

theorem not_isFSEANI_two_rat : ¬ IsFSEANI 2 ℚ := by
  intro hfseani
  let ω := ratNonNnidempMatrix
  have hdet : ω.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [ω]
  have hsc : (EvolutionAlgebra.matrixDigraph ω).IsStronglyConnected := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.head (b := (1 : Fin 2))
        (by simp [ω]) (Relation.ReflTransGen.single (by simp [ω]))
    · exact Relation.ReflTransGen.single (by simp [ω])
    · exact Relation.ReflTransGen.single (by simp [ω])
    · exact Relation.ReflTransGen.head (b := (0 : Fin 2))
        (by simp [ω]) (Relation.ReflTransGen.single (by simp [ω]))
  have hsimp : NonAssocAlgebra.IsSimple ℚ (EvolutionAlgebra.OfMatrix ω) :=
    (EvolutionAlgebra.isSimple_ofMatrix_iff ω).mpr ⟨inferInstance, hdet, hsc⟩
  have hnt : IsNonTrivialZeroAxis (idempPolyOfMatrix ω) := by
    have h := isNonTrivialZeroAxis_of_isSimple hsimp
      (EvolutionAlgebra.stdBasis ω) (EvolutionAlgebra.isNaturalBasis_stdBasis ω)
    rwa [EvolutionAlgebra.structureMatrix_stdBasis] at h
  obtain ⟨x, hxne, hx⟩ := hfseani ω hnt
  have hx0 : x 0 = 3 * x 1 ^ 2 := by simpa [ω, Fin.sum_univ_two] using hx 0
  have hx1 : x 1 = 2 * x 0 ^ 2 := by simpa [ω, Fin.sum_univ_two] using hx 1
  by_cases h0 : x 0 = 0
  · have h1 : x 1 = 0 := by rw [hx1, h0]; ring
    apply hxne; ext j; fin_cases j <;> assumption
  · have h12 : ((12 : ℕ) : ℚ) * x 0 ^ 3 = 1 := by
      have hmul : 12 * x 0 ^ 4 = x 0 := by
        calc 12 * x 0 ^ 4 = 3 * (2 * x 0 ^ 2) ^ 2 := by ring
          _ = 3 * x 1 ^ 2 := by rw [← hx1]
          _ = x 0 := hx0.symm
      exact mul_right_cancel₀ h0 (by linear_combination hmul)
    exact false_of_nat_mul_cube_eq_one (fun d hd ↦ by
      rcases le_or_gt d 2 with hle | hgt
      · interval_cases d <;> omega
      · nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℕ) ≤ 3) hgt 3]) h12

/-- Structure matrix for the real system `x = x² - y², y = -z², z = x² - y² + z²`, which has a
nonzero complex solution yet only `(0, 0, 0)` in `ℝ`, refuting `IsFSEANI 3 ℝ`. -/
def conjCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then 1 else if i = 1 then -1 else 0)
    else if j = 1 then (if i = 2 then -1 else 0)
    else (if i = 0 then 1 else if i = 1 then -1 else 1)

@[simp] theorem conjCounterexampleMatrix_apply (i j : Fin 3) :
    conjCounterexampleMatrix i j =
      if j = 0 then (if i = 0 then 1 else if i = 1 then -1 else 0)
      else if j = 1 then (if i = 2 then -1 else 0)
      else (if i = 0 then 1 else if i = 1 then -1 else 1) := by rfl

/-- Disproof of the `n`-FSEANI conjecture over `ℝ` (`n = 3`): `conjCounterexampleMatrix` yields a
non-CFET zero-axis system with no nonzero solution over `ℝ`. -/
theorem not_isFSEANI_three_real : ¬ IsFSEANI 3 ℝ := by
  intro hfseani
  let ω := conjCounterexampleMatrix
  have hncfet : ¬ IsCFET ℝ (idempPolyOfMatrix ω) := by
    intro hcfet
    let v : Fin 3 → ℂ := ![1 / 2, -Complex.I / 2, (1 + Complex.I) / 2]
    have hvsol : ∀ j : Fin 3, v j = MvPolynomial.aeval v (idempPolyOfMatrix ω j) := fun j ↦ by
      rw [aeval_idempPolyOfMatrix, Fin.sum_univ_three]
      fin_cases j <;> (apply Complex.ext <;>
        simp [ω, v, Complex.coe_algebraMap, sq] <;> norm_num)
    have hv0 := congrFun (hcfet.eq_zero_of_aeval (L := ℂ) hvsol) 0
    simp [v] at hv0
  have hnt : IsNonTrivialZeroAxis (idempPolyOfMatrix ω) :=
    ⟨zeroAxisForm_idempPolyOfMatrix ω, hncfet⟩
  obtain ⟨x, hxne, hx⟩ := hfseani ω hnt
  have hx0 : x 0 = x 0 ^ 2 - x 1 ^ 2 := by
    simpa [ω, Fin.sum_univ_three, sub_eq_add_neg] using hx 0
  have hx1 : x 1 = -(x 2 ^ 2) := by simpa [ω, Fin.sum_univ_three] using hx 1
  have hx2 : x 2 = x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 := by
    simpa [ω, Fin.sum_univ_three, sub_eq_add_neg] using hx 2
  have hx0_sub : x 0 = x 2 - x 2 ^ 2 := by linarith
  have hpoly : x 2 * (2 * x 2 ^ 2 - 2 * x 2 + 1) = 0 := by
    have hcalc : x 2 - x 2 ^ 2 = (x 2 - x 2 ^ 2) ^ 2 - (-(x 2 ^ 2)) ^ 2 := by
      rw [← hx0_sub, ← hx1]; exact hx0
    linarith [show (x 2 - x 2 ^ 2) ^ 2 - (-(x 2 ^ 2)) ^ 2 = x 2 ^ 2 - 2 * x 2 ^ 3 by ring]
  have hpos : 0 < 2 * x 2 ^ 2 - 2 * x 2 + 1 := by nlinarith [sq_nonneg (x 2 - 1), sq_nonneg (x 2)]
  have hz2 : x 2 = 0 := (mul_eq_zero.mp hpoly).resolve_right hpos.ne'
  have hz1 : x 1 = 0 := by rw [hx1, hz2]; ring
  have hz0 : x 0 = 0 := by rw [hx0_sub, hz2]; ring
  apply hxne; ext j; fin_cases j <;> assumption

private lemma nonempty_index_of_isSimple {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] (b : Module.Basis ι K A) (hS : NonAssocAlgebra.IsSimple K A) : Nonempty ι := by
  by_contra h; have : IsEmpty ι := not_nonempty_iff.mp h
  obtain ⟨x, _, hxy⟩ := hS.1
  have hx0 : x = 0 := b.repr.injective (Finsupp.ext fun i ↦ isEmptyElim i)
  exact hxy (by simp [hx0])

/-- Every finite-dimensional simple evolution algebra over a real closed field `R` admits a
nonzero (hence minimal) idempotent generating the algebra as a two-sided ideal. -/
theorem exists_isNonzeroIdempotent_simple_of_isRealClosed {R A : Type*} [Field R] [IsRealClosed R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [Module.Finite R A] (hA : EvolutionAlgebra.IsEvolutionAlgebra R A)
    (hS : NonAssocAlgebra.IsSimple R A) :
    ∃ e : A, NonAssocAlgebra.IsNonzeroIdempotent e ∧ IsMinimalIdempotent R e ∧
      tidSpan R {e} = ⊤ := by
  rcases hA with ⟨s, b, hb⟩
  have hfin : Finite s := Module.Finite.finite_basis b
  have hne : Nonempty s := nonempty_index_of_isSimple b hS
  obtain ⟨e, he⟩ := EvolutionAlgebra.exists_isNonzeroIdempotent_of_isRealClosed b hb
    (isPerfect_of_isSimple hS)
  obtain ⟨hmin, htid⟩ := isMinimalIdempotent_of_isSimple_of_isNonzeroIdempotent hS he
  exact ⟨e, he, hmin, htid⟩

/-- Every finite-dimensional simple evolution algebra over an algebraically closed field `K`
admits a nonzero (hence minimal) idempotent generating the algebra as a two-sided ideal. -/
theorem exists_isNonzeroIdempotent_simple_of_isAlgClosed {K A : Type*} [Field K] [IsAlgClosed K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [Module.Finite K A] (hA : EvolutionAlgebra.IsEvolutionAlgebra K A)
    (hS : NonAssocAlgebra.IsSimple K A) :
    ∃ e : A, NonAssocAlgebra.IsNonzeroIdempotent e ∧ IsMinimalIdempotent K e ∧
      tidSpan K {e} = ⊤ := by
  rcases hA with ⟨s, b, hb⟩
  have hfin : Finite s := Module.Finite.finite_basis b
  have hne : Nonempty s := nonempty_index_of_isSimple b hS
  obtain ⟨e, he⟩ := EvolutionAlgebra.exists_isNonzeroIdempotent_of_isAlgClosed b hb
    (isPerfect_of_isSimple hS)
  obtain ⟨hmin, htid⟩ := isMinimalIdempotent_of_isSimple_of_isNonzeroIdempotent hS he
  exact ⟨e, he, hmin, htid⟩

theorem exists_isNonzeroIdempotent_simple_real {A : Type*} [NonUnitalNonAssocRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [Module.Finite ℝ A]
    (hA : EvolutionAlgebra.IsEvolutionAlgebra ℝ A) (hS : NonAssocAlgebra.IsSimple ℝ A) :
    ∃ e : A, NonAssocAlgebra.IsNonzeroIdempotent e ∧ IsMinimalIdempotent ℝ e ∧
      tidSpan ℝ {e} = ⊤ :=
  exists_isNonzeroIdempotent_simple_of_isRealClosed hA hS

theorem exists_isNonzeroIdempotent_simple_complex {A : Type*} [NonUnitalNonAssocRing A]
    [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Module.Finite ℂ A]
    (hA : EvolutionAlgebra.IsEvolutionAlgebra ℂ A) (hS : NonAssocAlgebra.IsSimple ℂ A) :
    ∃ e : A, NonAssocAlgebra.IsNonzeroIdempotent e ∧ IsMinimalIdempotent ℂ e ∧
      tidSpan ℂ {e} = ⊤ :=
  exists_isNonzeroIdempotent_simple_of_isAlgClosed hA hS

end FSEANIAndConjecture

end Papers.arxiv_2505_01444
