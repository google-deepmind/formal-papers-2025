module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Nemirovsky, Lee Peleg, Amit Ben
   Kish, Yotam Shapira, "Reduced constant-cost implementations of Clifford operations using
   global interactions", arXiv:2510.13761, https://arxiv.org/abs/2510.13761. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Symmetric Matrix Factorization (Taussky–Zassenhaus Theorem)

This module proves the classical Frobenius–Voss–Taussky–Zassenhaus factorization theorem cited in
`arXiv:2510.13761` (`main.tex:190`, `main.tex:287`): every square matrix `B` over an arbitrary
field `K` factors as a product `B = S₂ * S₁` of two symmetric matrices with `S₂` invertible (and
both `S₁` and `S₂` invertible whenever `B` is invertible).

The proof constructs a nondegenerate symmetric `K`-bilinear form on each primary cyclic quotient
`K[X] ⧸ Ideal.span {q}` via `(u, v) ↦ ((u * v) %ₘ q).coeff (q.natDegree - 1)`, making
multiplication by `X` self-adjoint, assembles the orthogonal direct sum across the PID structure
decomposition of `Module.AEval' B.mulVecLin`, and transports the resulting invertible symmetric
symmetrizer matrix `T` back to `Fin n → K` so that `T * B` is symmetric and `B = T⁻¹ * (T * B)`.

## Main results

- `Papers.arxiv_2510_13761.exists_isUnit_isSymm_mul_isSymm`: over any field `K`, every
  `B : Matrix (Fin n) (Fin n) K` has an invertible symmetric symmetrizer `T` with `(T * B).IsSymm`.
- `Papers.arxiv_2510_13761.exists_isSymm_mul_isSymm`: over any field `K`, every
  `B : Matrix (Fin n) (Fin n) K` factors as `B = S₂ * S₁` with `S₁.IsSymm`, `S₂.IsSymm`, and
  `IsUnit S₂`.
- `Papers.arxiv_2510_13761.exists_isSymm_isUnit_mul_of_isUnit`: over any field `K`, every
  invertible `B` factors as `B = S₂ * S₁` with both `S₁` and `S₂` symmetric and invertible.
- `Papers.arxiv_2510_13761.exists_symm_factorization_zmod_two`: specialization to `ZMod 2`
  yielding `B = S₂ * S₁` and `A = S₂⁻¹ * S₁⁻¹` whenever `Bᵀ * A = 1` (Eq. (19),
  `main.tex:290`).
- `Papers.arxiv_2510_13761.symm_factorization_iff_symmetrizer`: exact characterization of the
  degrees of freedom in symmetric factorizations (`main.tex:229`).
-/

public section

namespace Papers.arxiv_2510_13761

open scoped DirectSum Matrix Polynomial

section CyclicQuotientForm

variable {K : Type*} [Field K]

private noncomputable def quotTopCoeff (q : K[X]) (hq : q.Monic) :
    (K[X] ⧸ Ideal.span ({q} : Set K[X])) →ₗ[K] K :=
  let evalRem : K[X] →ₗ[K] K :=
    { toFun := fun f ↦ (f %ₘ q).coeff (q.natDegree - 1)
      map_add' := fun f g ↦ by
        rw [Polynomial.add_modByMonic, Polynomial.coeff_add]
      map_smul' := fun c f ↦ by
        simp [Polynomial.smul_modByMonic] }
  { toFun := Quotient.lift evalRem fun f₁ f₂ hrel ↦ by
      have hsub : f₁ - f₂ ∈ Ideal.span ({q} : Set K[X]) := (Submodule.quotientRel_def _).mp hrel
      rw [Ideal.mem_span_singleton] at hsub
      have hzero : (f₁ - f₂) %ₘ q = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hq).mpr hsub
      have heq : evalRem (f₁ - f₂) = 0 := by
        change ((f₁ - f₂) %ₘ q).coeff (q.natDegree - 1) = 0
        rw [hzero, Polynomial.coeff_zero]
      exact sub_eq_zero.mp (by rw [← map_sub]; exact heq)
    map_add' := fun x y ↦ by
      obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact map_add evalRem f₁ f₂
    map_smul' := fun c x ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact map_smul evalRem c f }

private lemma quotTopCoeff_mk (q : K[X]) (hq : q.Monic) (f : K[X]) :
    quotTopCoeff q hq (Ideal.Quotient.mk (Ideal.span ({q} : Set K[X])) f) =
      (f %ₘ q).coeff (q.natDegree - 1) :=
  rfl

private noncomputable def quotSymmForm (q : K[X]) (hq : q.Monic) :
    (K[X] ⧸ Ideal.span ({q} : Set K[X])) →ₗ[K]
      (K[X] ⧸ Ideal.span ({q} : Set K[X])) →ₗ[K] K :=
  LinearMap.mk₂ K (fun u v ↦ quotTopCoeff q hq (u * v))
    (fun u₁ u₂ v ↦ by rw [add_mul, map_add])
    (fun c u v ↦ by
      have h : (c • u) * v = c • (u * v) := smul_mul_assoc c u v
      rw [h, map_smul])
    (fun u v₁ v₂ ↦ by rw [mul_add, map_add])
    (fun c u v ↦ by
      have h : u * (c • v) = c • (u * v) := mul_smul_comm c u v
      rw [h, map_smul])

private lemma quotSymmForm_apply (q : K[X]) (hq : q.Monic)
    (u v : K[X] ⧸ Ideal.span ({q} : Set K[X])) :
    quotSymmForm q hq u v = quotTopCoeff q hq (u * v) :=
  rfl

private lemma quotSymmForm_symm (q : K[X]) (hq : q.Monic)
    (u v : K[X] ⧸ Ideal.span ({q} : Set K[X])) :
    quotSymmForm q hq u v = quotSymmForm q hq v u := by
  simp only [quotSymmForm_apply, mul_comm]

private lemma quotSymmForm_X_smul (q : K[X]) (hq : q.Monic)
    (u v : K[X] ⧸ Ideal.span ({q} : Set K[X])) :
    quotSymmForm q hq ((Polynomial.X : K[X]) • u) v =
      quotSymmForm q hq u ((Polynomial.X : K[X]) • v) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
  change quotTopCoeff q hq (Ideal.Quotient.mk _ (Polynomial.X * f) * Ideal.Quotient.mk _ g) =
    quotTopCoeff q hq (Ideal.Quotient.mk _ f * Ideal.Quotient.mk _ (Polynomial.X * g))
  rw [← map_mul, ← map_mul]
  congr 2
  ring

private lemma quotSymmForm_nondegenerate (q : K[X]) (hq : q.Monic)
    (u : K[X] ⧸ Ideal.span ({q} : Set K[X]))
    (hu : ∀ v, quotSymmForm q hq u v = 0) : u = 0 := by
  by_cases hdeg : q.natDegree = 0
  · have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq hdeg
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [Ideal.Quotient.eq_zero_iff_mem, hq1, Ideal.span_singleton_one]
    exact Submodule.mem_top
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
    set r : K[X] := f %ₘ q
    have hmk_eq : Ideal.Quotient.mk (Ideal.span ({q} : Set K[X])) f =
        Ideal.Quotient.mk (Ideal.span ({q} : Set K[X])) r := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have hdiv := Polynomial.modByMonic_add_div f q
      refine ⟨f /ₘ q, ?_⟩
      have : f - r = q * (f /ₘ q) := by
        calc f - r = (r + q * (f /ₘ q)) - r := by rw [hdiv]
          _ = q * (f /ₘ q) := by ring
      exact this
    rw [hmk_eq]
    by_contra hr_ne
    have hr0 : r ≠ 0 := by
      intro h0
      apply hr_ne
      rw [h0, map_zero]
    have hr_deg_lt : r.degree < q.degree := Polynomial.degree_modByMonic_lt f hq
    have hr_natDeg_lt : r.natDegree < q.natDegree := by
      rw [Polynomial.degree_eq_natDegree hr0,
        Polynomial.degree_eq_natDegree hq.ne_zero] at hr_deg_lt
      exact WithBot.coe_lt_coe.mp hr_deg_lt
    set k : ℕ := q.natDegree - 1 - r.natDegree
    have hdeg_eq : r.natDegree + k = q.natDegree - 1 := by omega
    set g : K[X] := r * Polynomial.X ^ k
    have hg_ne : g ≠ 0 := mul_ne_zero hr0 (pow_ne_zero k Polynomial.X_ne_zero)
    have hg_natDeg : g.natDegree = q.natDegree - 1 := by
      rw [Polynomial.natDegree_mul hr0 (pow_ne_zero k Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow, hdeg_eq]
    have hg_deg_lt : g.degree < q.degree := by
      rw [Polynomial.degree_eq_natDegree hg_ne, Polynomial.degree_eq_natDegree hq.ne_zero,
        hg_natDeg]
      exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hdeg) Nat.one_pos)
    have hrem_g : g %ₘ q = g := Polynomial.modByMonic_eq_self_iff hq |>.mpr hg_deg_lt
    have hv := hu (Ideal.Quotient.mk (Ideal.span ({q} : Set K[X])) (Polynomial.X ^ k))
    rw [hmk_eq, quotSymmForm_apply, ← map_mul, quotTopCoeff_mk] at hv
    change (g %ₘ q).coeff (q.natDegree - 1) = 0 at hv
    rw [hrem_g, ← hg_natDeg] at hv
    exact Polynomial.leadingCoeff_ne_zero.mpr hg_ne hv

end CyclicQuotientForm

section GeneralField

universe u

/-- **Symmetric symmetrizer theorem (Frobenius–Voss–Taussky–Zassenhaus)**:
over any field `K`, every square matrix `B : Matrix (Fin n) (Fin n) K` admits an invertible
symmetric matrix `T` such that `T * B` is symmetric. -/
theorem exists_isUnit_isSymm_mul_isSymm {K : Type u} [Field K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) :
    ∃ T : Matrix (Fin n) (Fin n) K, IsUnit T ∧ T.IsSymm ∧ (T * B).IsSymm := by
  classical
  let φ : Module.End K (Fin n → K) := B.mulVecLin
  have htor : Module.IsTorsion K[X] (Module.AEval' φ) := fun m ↦ by
    refine ⟨⟨LinearMap.charpoly φ, (LinearMap.charpoly_monic φ).mem_nonZeroDivisors⟩, ?_⟩
    obtain ⟨v, rfl⟩ := (Module.AEval'.of φ).surjective m
    change (LinearMap.charpoly φ : K[X]) • Module.AEval'.of φ v = 0
    rw [← Module.AEval.of_aeval_smul, LinearMap.aeval_self_charpoly φ, zero_smul, map_zero]
  obtain ⟨ι, fι, p, hp_irr, e, ⟨iso⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (R := K[X]) (M := Module.AEval' φ) htor
  let _ : Fintype ι := fι
  let _ : DecidableEq ι := Classical.decEq ι
  have hp_ne : ∀ i : ι, p i ≠ 0 := fun i ↦ (hp_irr i).ne_zero
  let q : ι → K[X] := fun i ↦ normalize (p i ^ e i)
  have hq_monic : ∀ i : ι, (q i).Monic := fun i ↦ by
    have hne : p i ^ e i ≠ 0 := pow_ne_zero (e i) (hp_ne i)
    exact Polynomial.monic_normalize hne
  have hspan_eq : ∀ i : ι, Ideal.span ({p i ^ e i} : Set K[X]) = Ideal.span ({q i} : Set K[X]) :=
    fun i ↦ Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize (p i ^ e i))
  let W : ι → Type u := fun i ↦ K[X] ⧸ Ideal.span ({p i ^ e i} : Set K[X])
  let W' : ι → Type u := fun i ↦ K[X] ⧸ Ideal.span ({q i} : Set K[X])
  let equivW : ∀ i : ι, W i ≃ₗ[K[X]] W' i := fun i ↦
    Submodule.quotEquivOfEq (Ideal.span ({p i ^ e i} : Set K[X]))
      (Ideal.span ({q i} : Set K[X])) (hspan_eq i)
  let dsEqv : (⨁ i : ι, W i) ≃ₗ[K] ∀ i : ι, W i := DirectSum.linearEquivFunOnFintype K ι W
  let e₁ : (Fin n → K) ≃ₗ[K] ∀ i : ι, W' i :=
    (Module.AEval'.of φ).trans <|
      (iso.restrictScalars K).trans <|
        dsEqv.trans (LinearEquiv.piCongrRight fun i ↦ (equivW i).restrictScalars K)
  have he₁_mulVec (v : Fin n → K) (i : ι) :
      e₁ (B *ᵥ v) i = (Polynomial.X : K[X]) • e₁ v i := by
    change equivW i (dsEqv (iso (Module.AEval'.of φ (φ v))) i) =
      (Polynomial.X : K[X]) • equivW i (dsEqv (iso (Module.AEval'.of φ v)) i)
    rw [← (equivW i).map_smul]
    congr 1
    change dsEqv (iso (Module.AEval'.of φ (φ v))) i =
      (Polynomial.X : K[X]) • dsEqv (iso (Module.AEval'.of φ v)) i
    rw [← Module.AEval'.X_smul_of, iso.map_smul]
    exact DFinsupp.smul_apply (Polynomial.X : K[X]) (iso (Module.AEval'.of φ v)) i
  let β : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K :=
    LinearMap.mk₂ K
      (fun u v ↦ ∑ i : ι, quotSymmForm (q i) (hq_monic i) (e₁ u i) (e₁ v i))
      (fun u₁ u₂ v ↦ by
        simp only [map_add, Pi.add_apply, LinearMap.add_apply, Finset.sum_add_distrib])
      (fun c u v ↦ by
        simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum])
      (fun u v₁ v₂ ↦ by
        simp only [map_add, Pi.add_apply, Finset.sum_add_distrib])
      (fun c u v ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum])
  have hβ_symm (u v : Fin n → K) : β u v = β v u := by
    change ∑ i : ι, quotSymmForm (q i) (hq_monic i) (e₁ u i) (e₁ v i) =
      ∑ i : ι, quotSymmForm (q i) (hq_monic i) (e₁ v i) (e₁ u i)
    exact Finset.sum_congr rfl fun i _ ↦ quotSymmForm_symm (q i) (hq_monic i) _ _
  have hβ_selfAdj (u v : Fin n → K) : β (B *ᵥ u) v = β u (B *ᵥ v) := by
    change ∑ i : ι, quotSymmForm (q i) (hq_monic i) (e₁ (B *ᵥ u) i) (e₁ v i) =
      ∑ i : ι, quotSymmForm (q i) (hq_monic i) (e₁ u i) (e₁ (B *ᵥ v) i)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [he₁_mulVec u i, he₁_mulVec v i]
    exact quotSymmForm_X_smul (q i) (hq_monic i) _ _
  have hβ_nondeg (u : Fin n → K) (hu : ∀ v, β u v = 0) : u = 0 := by
    apply e₁.injective
    ext i
    rw [map_zero, Pi.zero_apply]
    refine quotSymmForm_nondegenerate (q i) (hq_monic i) (e₁ u i) fun w ↦ ?_
    let g : ∀ j : ι, W' j := Pi.single i w
    have hgv := hu (e₁.symm g)
    change ∑ j : ι, quotSymmForm (q j) (hq_monic j) (e₁ u j) (e₁ (e₁.symm g) j) = 0 at hgv
    rw [e₁.apply_symm_apply] at hgv
    rw [Finset.sum_eq_single i] at hgv
    · simpa [g] using hgv
    · intro j _ hji
      simp [g, Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  let T : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ β (Pi.single i 1) (Pi.single j 1)
  have hT_dot (u v : Fin n → K) : u ⬝ᵥ (T *ᵥ v) = β u v := by
    have hu : u = ∑ i : Fin n, u i • Pi.single i (1 : K) := pi_eq_sum_univ' u
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : K) := pi_eq_sum_univ' v
    conv_rhs => rw [hu, hv]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec, T, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hT_symm : T.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, T, Matrix.of_apply]
    exact hβ_symm (Pi.single j 1) (Pi.single i 1)
  have hT_unit : IsUnit T := by
    rw [Matrix.isUnit_iff_isUnit_det]
    by_contra hdet
    have hnot : ¬ Function.Injective T.mulVecLin := by
      intro hinj
      have hbij : Function.Bijective T.mulVecLin :=
        (LinearMap.injective_iff_surjective.mp hinj) |> fun hsurj ↦ ⟨hinj, hsurj⟩
      have hunit : IsUnit T :=
        (Matrix.isUnit_iff_isUnit_det T).mpr (by
          rw [isUnit_iff_ne_zero]
          have hker : LinearMap.ker T.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
          intro h0
          obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
          exact hv_ne (hinj (by simpa [Matrix.mulVecLin_apply] using hv_ker)))
      exact hdet ((Matrix.isUnit_iff_isUnit_det T).mp hunit)
    rw [injective_iff_map_eq_zero] at hnot
    push Not at hnot
    obtain ⟨v, hv_zero, hv_ne⟩ := hnot
    apply hv_ne
    apply hβ_nondeg v
    intro u
    rw [hβ_symm, ← hT_dot u v]
    change u ⬝ᵥ (T.mulVecLin v) = 0
    rw [hv_zero, dotProduct_zero]
  have hTB_symm : (T * B).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply]
    have h1 : (T * B) j i = Pi.single j 1 ⬝ᵥ (T *ᵥ (B *ᵥ Pi.single i 1)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, single_dotProduct, one_mul,
        Matrix.col_apply]
    have h2 : (T * B) i j = Pi.single i 1 ⬝ᵥ (T *ᵥ (B *ᵥ Pi.single j 1)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, single_dotProduct, one_mul,
        Matrix.col_apply]
    rw [h1, h2, hT_dot, hT_dot, hβ_symm, hβ_selfAdj]
  exact ⟨T, hT_unit, hT_symm, hTB_symm⟩

/-- **Taussky–Zassenhaus factorization theorem** (Taussky–Zassenhaus 1972): over any field `K`,
every square matrix `B : Matrix (Fin n) (Fin n) K` factors as `B = S₂ * S₁` with `S₁` and `S₂`
symmetric and `S₂` invertible. -/
theorem exists_isSymm_mul_isSymm {K : Type u} [Field K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) :
    ∃ S₁ S₂ : Matrix (Fin n) (Fin n) K,
      S₁.IsSymm ∧ S₂.IsSymm ∧ IsUnit S₂ ∧ B = S₂ * S₁ := by
  obtain ⟨T, hT_unit, hT_symm, hTB_symm⟩ := exists_isUnit_isSymm_mul_isSymm B
  have hTinv_symm : T⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hT_symm.eq]
  have hTinv_unit : IsUnit T⁻¹ := by
    rw [Matrix.isUnit_iff_isUnit_det] at hT_unit ⊢
    rw [Matrix.det_nonsing_inv]
    exact hT_unit.ringInverse
  refine ⟨T * B, T⁻¹, hTB_symm, hTinv_symm, hTinv_unit, ?_⟩
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul T (Matrix.isUnit_iff_isUnit_det T |>.mp hT_unit),
    Matrix.one_mul]

/-- **Invertible Taussky–Zassenhaus factorization theorem** (`main.tex:287`): over any field `K`,
every invertible matrix `B` factors as `B = S₂ * S₁` with both `S₁` and `S₂` symmetric and
invertible. -/
theorem exists_isSymm_isUnit_mul_of_isUnit {K : Type u} [Field K] {n : ℕ}
    {B : Matrix (Fin n) (Fin n) K} (hB : IsUnit B) :
    ∃ S₁ S₂ : Matrix (Fin n) (Fin n) K,
      S₁.IsSymm ∧ S₂.IsSymm ∧ IsUnit S₁ ∧ IsUnit S₂ ∧ B = S₂ * S₁ := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hS₂_unit, hEq⟩ := exists_isSymm_mul_isSymm B
  have hS₁_unit : IsUnit S₁ := by
    rw [Matrix.isUnit_iff_isUnit_det] at hB hS₂_unit ⊢
    have hdet : S₂.det * S₁.det = B.det := by rw [← Matrix.det_mul, ← hEq]
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (hdet.symm ▸ hB.ne_zero))
  exact ⟨S₁, S₂, hS₁, hS₂, hS₁_unit, hS₂_unit, hEq⟩

end GeneralField

section BinarySpecialization

/-- Over `ZMod 2`, any symplectic pair `(A, B)` satisfying `Bᵀ * A = 1` (`main.tex:185, 290`) admits
invertible symmetric matrices `S₁, S₂` with `B = S₂ * S₁`, `S₁ * S₂ * A = 1`, and
`A = S₂⁻¹ * S₁⁻¹`. -/
theorem exists_symm_factorization_zmod_two {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) (ZMod 2)} (hBA : Bᵀ * A = 1) :
    ∃ S₁ S₂ : Matrix (Fin n) (Fin n) (ZMod 2),
      S₁.IsSymm ∧ S₂.IsSymm ∧ IsUnit S₁ ∧ IsUnit S₂ ∧
      B = S₂ * S₁ ∧ S₁ * S₂ * A = 1 ∧ A = S₂⁻¹ * S₁⁻¹ := by
  have hB_unit : IsUnit B := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : Bᵀ.det * A.det = 1 := by
      rw [← Matrix.det_mul, hBA, Matrix.det_one]
    rw [Matrix.det_transpose] at hdet
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  obtain ⟨S₁, S₂, hS₁, hS₂, hS₁_u, hS₂_u, hB_eq⟩ := exists_isSymm_isUnit_mul_of_isUnit hB_unit
  have hS₁S₂A : S₁ * S₂ * A = 1 := by
    calc S₁ * S₂ * A = S₁ᵀ * S₂ᵀ * A := by rw [hS₁.eq, hS₂.eq]
      _ = (S₂ * S₁)ᵀ * A := by rw [Matrix.transpose_mul]
      _ = Bᵀ * A := by rw [← hB_eq]
      _ = 1 := hBA
  have hS₁_det : IsUnit S₁.det := (Matrix.isUnit_iff_isUnit_det S₁).mp hS₁_u
  have hS₂_det : IsUnit S₂.det := (Matrix.isUnit_iff_isUnit_det S₂).mp hS₂_u
  have hA_eq : A = S₂⁻¹ * S₁⁻¹ := by
    calc A = 1 * A := (Matrix.one_mul A).symm
      _ = (S₂⁻¹ * S₂) * A := by rw [Matrix.nonsing_inv_mul S₂ hS₂_det]
      _ = S₂⁻¹ * (1 * (S₂ * A)) := by rw [Matrix.one_mul, Matrix.mul_assoc]
      _ = S₂⁻¹ * ((S₁⁻¹ * S₁) * (S₂ * A)) := by rw [Matrix.nonsing_inv_mul S₁ hS₁_det]
      _ = S₂⁻¹ * (S₁⁻¹ * (S₁ * S₂ * A)) := by simp only [Matrix.mul_assoc]
      _ = S₂⁻¹ * (S₁⁻¹ * 1) := by rw [hS₁S₂A]
      _ = S₂⁻¹ * S₁⁻¹ := by rw [Matrix.mul_one]
  exact ⟨S₁, S₂, hS₁, hS₂, hS₁_u, hS₂_u, hB_eq, hS₁S₂A, hA_eq⟩

/-- Characterization of the degrees of freedom in symmetric factorizations (`main.tex:229`):
for an invertible matrix `B` over any field `K`, an invertible symmetric matrix `S₂` extends to a
symmetric factorization `B = S₂ * S₁` (with `S₁` symmetric and invertible) if and only if
`S₂⁻¹` is a symmetrizer of `B`, i.e., `(S₂⁻¹ * B).IsSymm`. -/
theorem symm_factorization_iff_symmetrizer {K : Type*} [Field K] {n : ℕ}
    {B S₂ : Matrix (Fin n) (Fin n) K} (hB : IsUnit B) (hS₂_u : IsUnit S₂) :
    (∃ S₁ : Matrix (Fin n) (Fin n) K, S₁.IsSymm ∧ IsUnit S₁ ∧ B = S₂ * S₁) ↔
      (S₂⁻¹ * B).IsSymm := by
  have hS₂_det : IsUnit S₂.det := (Matrix.isUnit_iff_isUnit_det S₂).mp hS₂_u
  constructor
  · rintro ⟨S₁, hS₁, -, rfl⟩
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul S₂ hS₂_det, Matrix.one_mul]
    exact hS₁
  · intro hsymm
    have hS₂inv_u : IsUnit S₂⁻¹ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]
      exact hS₂_det.ringInverse
    refine ⟨S₂⁻¹ * B, hsymm, hS₂inv_u.mul hB, ?_⟩
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv S₂ hS₂_det, Matrix.one_mul]

end BinarySpecialization

end Papers.arxiv_2510_13761
