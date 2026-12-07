module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ou-azzou, Anna-Lena Horlemann, Nuh
   Aydin, "Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields", arXiv:2507.17571
   (v2), https://arxiv.org/abs/2507.17571. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import TauCeti.InformationTheory.Coding.Matrix
public import Papers.arxiv_2507_17571.LinearizedQuotients

/-!
# Right and Left Skew Polycyclic Codes over Finite Fields

This module formalizes skew polycyclic shifts, right and left skew polycyclic, trinomial, and
constacyclic codes, left-submodule and generator-polynomial characterizations, bases, generator
matrices, and central two-sided quotient ideal characterizations from Section 2.3 of Hassan
Ou-azzou, Anna-Lena Horlemann, and Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic Codes
over Finite Fields* (`arXiv:2507.17571v2`).

## Main declarations

- **Shifts and code classes**: `vecToSkewPoly`, `skewPolyToVec`, `modulusPoly`,
  `rightSkewPolycyclicShift`, `leftSkewPolycyclicShift`, `IsRightSkewPolycyclicCode`,
  `IsLeftSkewPolycyclicCode`, `trinomialModulus`, `IsRightSkewTrinomialCode`,
  `constacyclicModulus`, `IsRightSkewConstacyclicCode`.
- **Submodule realization, basis, and generator matrix**: `vecToQuotEquiv`,
  `isRightSkewPolycyclicCode_iff_smul_mem`, `skewPolycyclicCodeOfGen`, `skewPolycyclicCodeEquivFin`,
  `skewPolycyclicCodeBasis`, `finrank_skewPolycyclicCodeOfGen`, `skewPolycyclicGenMatrix`,
  `isGeneratorMatrix_skewPolycyclicGenMatrix`, `linearIndependent_rows_skewPolycyclicGenMatrix`,
  `existsUnique_monic_rightDvd_of_isRightSkewPolycyclicCode`,
  `rightDvdModulusEquivSkewPolycyclicCode`.
- **Central moduli and two-sided quotient left ideals**: `centralPolycyclicVecs`,
  `modulusPoly_mem_center_of_mem_centralPolycyclicVecs`, `vecToTwoSidedQuotEquiv`,
  `isRightSkewPolycyclicCode_iff_exists_leftIdeal_twoSidedQuot`,
  `skewPolycyclicCodeEquivLeftIdealTwoSidedQuot`, `trinomialModulus_mem_center`,
  `vecToTrinomialTwoSidedQuotEquiv`, `isRightSkewTrinomialCode_iff_exists_leftIdeal_twoSidedQuot`.

## Source correspondence

- Definition 2.18 & Remark 2.19 (`\label{remark1}`, `Version_2.tex:719-751`): polycyclic shifts
  and skew polycyclic, trinomial, and constacyclic code predicates.
- Equation `\ref{Realization}` & Theorem 2.20 (`\label{T2.3}`, Equation `\ref{eq10}`,
  `Version_2.tex:753-787`): left-submodule realization, monic generator polynomial, basis,
  dimension, generator matrix, and divisor bijection.
- Set $\mathcal{A}_\sigma$, Theorem 2.21, & Corollary 2.22 (`Version_2.tex:793-810`): central
  moduli and left-ideal characterizations in two-sided quotient rings.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

/-! ### §2.3 Vector-polynomial correspondence, shifts, and code predicates -/

section SkewPolycyclicCodes

variable {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] (σ : F →ₐ[k] F)

/-- Skew polynomial $\vec{a}(x) = \sum_{i = 0}^{n - 1} a_i x^i \in F[x; \sigma]$ of $v \in F^n$. -/
def vecToSkewPoly {n : ℕ} (v : Fin n → F) : SkewPoly σ := ∑ i : Fin n, monomial (i : ℕ) (v i)
theorem vecToSkewPoly_def {n : ℕ} (v : Fin n → F) :
    vecToSkewPoly σ v = ∑ i : Fin n, monomial (i : ℕ) (v i) := rfl

/-- Extraction of the first $n$ coefficients of $p \in F[x; \sigma]$ as a vector in $F^n$. -/
def skewPolyToVec (n : ℕ) (p : SkewPoly σ) : Fin n → F := fun i ↦ coeff p (i : ℕ)

@[simp, grind =] theorem coeff_vecToSkewPoly {n : ℕ} (v : Fin n → F) (j : ℕ) :
    coeff (vecToSkewPoly σ v) j = if hj : j < n then v ⟨j, hj⟩ else 0 := by
  dsimp [vecToSkewPoly]; rw [finsetSum_coeff]; by_cases hj : j < n
  · simp only [hj, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun i _ hij ↦ by
        rw [coeff_monomial]; exact ite_eq_right_iff.mpr fun h ↦ (hij (Fin.ext h)).elim)
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · simp only [hj, ↓reduceDIte]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [coeff_monomial]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

@[simp, grind =] theorem vecToSkewPoly_add {n : ℕ} (u v : Fin n → F) :
    vecToSkewPoly σ (u + v) = vecToSkewPoly σ u + vecToSkewPoly σ v := by
  ext j; by_cases hj : j < n <;> simp [coeff_vecToSkewPoly, hj]
@[simp, grind =] theorem vecToSkewPoly_zero {n : ℕ} : vecToSkewPoly σ (0 : Fin n → F) = 0 := by
  ext j; by_cases hj : j < n <;> simp [coeff_vecToSkewPoly, hj]
@[simp, grind =] theorem vecToSkewPoly_smul {n : ℕ} (b : F) (u : Fin n → F) :
    vecToSkewPoly σ (b • u) = C b * vecToSkewPoly σ u := by
  ext j; by_cases hj : j < n <;> simp [coeff_vecToSkewPoly, hj]
@[simp, grind =] theorem skewPolyToVec_zero (n : ℕ) : skewPolyToVec σ n 0 = 0 := by
  ext i; simp [skewPolyToVec]
@[simp, grind =] theorem skewPolyToVec_vecToSkewPoly {n : ℕ} (v : Fin n → F) :
    skewPolyToVec σ n (vecToSkewPoly σ v) = v := by ext i; simp [skewPolyToVec, i.2]

/-- Every `vecToSkewPoly σ v` ($n > 0$) has degree strictly less than $n$. -/
theorem natDegree_vecToSkewPoly_lt {n : ℕ} [NeZero n] (v : Fin n → F) :
    (vecToSkewPoly σ v).natDegree < n := by
  refine lt_of_le_of_lt (natDegree_le_iff.mpr fun j hj ↦ ?_)
    (Nat.sub_lt (NeZero.pos n) Nat.one_pos)
  simp [coeff_vecToSkewPoly, show ¬ (j < n) by omega]
/-- Any $P \in F[x; \sigma]$ of degree $< n$ equals `vecToSkewPoly σ (skewPolyToVec σ n P)`. -/
theorem eq_vecToSkewPoly_of_natDegree_lt {n : ℕ} {P : SkewPoly σ} (hdeg : P.natDegree < n) :
    vecToSkewPoly σ (skewPolyToVec σ n P) = P := by
  ext j; rw [coeff_vecToSkewPoly]; split_ifs with hj
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (not_lt.mp hj))).symm

/-- Modulus skew polynomial $f(x) = x^n - \vec{a}(x) \in F[x; \sigma]$ of $\vec{a} \in F^n$. -/
def modulusPoly {n : ℕ} (a : Fin n → F) : SkewPoly σ := X ^ n - vecToSkewPoly σ a
theorem modulusPoly_def {n : ℕ} (a : Fin n → F) : modulusPoly σ a = X ^ n - vecToSkewPoly σ a := rfl
@[simp, grind =] theorem coeff_modulusPoly_self {n : ℕ} (a : Fin n → F) :
    coeff (modulusPoly σ a) n = 1 := by simp [modulusPoly]
@[simp, grind =] theorem natDegree_modulusPoly {n : ℕ} [NeZero n] (a : Fin n → F) :
    (modulusPoly σ a).natDegree = n :=
  le_antisymm ((natDegree_sub_le _ _).trans (max_le (by simp)
    (le_of_lt (natDegree_vecToSkewPoly_lt σ a)))) (le_natDegree_of_ne_zero (by simp))
/-- For $n > 0$, `modulusPoly σ a` is monic. -/
theorem monic_modulusPoly {n : ℕ} [NeZero n] (a : Fin n → F) : (modulusPoly σ a).Monic := by
  rw [monic_iff, leadingCoeff_def, natDegree_modulusPoly, coeff_modulusPoly_self]
/-- For $n > 0$, `modulusPoly σ a` is nonzero. -/
theorem modulusPoly_ne_zero {n : ℕ} [NeZero n] (a : Fin n → F) : modulusPoly σ a ≠ 0 :=
  (monic_modulusPoly σ a).ne_zero

/-- Right $(\sigma, \vec{a})$-polycyclic shift $(0, \sigma(c_0), \ldots) + \sigma(c_{n-1}) a$. -/
def rightSkewPolycyclicShift {n : ℕ} (a c : Fin n → F) : Fin n → F := fun i ↦
  (if hi : 0 < (i : ℕ) then σ (c ⟨(i : ℕ) - 1, by omega⟩) else 0) +
    (if hlast : 0 < n then σ (c ⟨n - 1, Nat.sub_lt hlast Nat.one_pos⟩) * a i else 0)
/-- Left $(\sigma, \vec{a})$-polycyclic shift $(\sigma(c_1), \ldots, 0) + \sigma(c_0) a$. -/
def leftSkewPolycyclicShift {n : ℕ} (a c : Fin n → F) : Fin n → F := fun i ↦
  (if hi : (i : ℕ) + 1 < n then σ (c ⟨(i : ℕ) + 1, hi⟩) else 0) +
    (if h0 : 0 < n then σ (c ⟨0, h0⟩) * a i else 0)
/-- Additivity of the right $(\sigma, \vec{a})$-polycyclic shift. -/
theorem rightSkewPolycyclicShift_add {n : ℕ} (a u v : Fin n → F) :
    rightSkewPolycyclicShift σ a (u + v) =
      rightSkewPolycyclicShift σ a u + rightSkewPolycyclicShift σ a v := by
  ext i; dsimp [rightSkewPolycyclicShift]; split_ifs <;> simp [map_add, add_mul]; ring
/-- $\sigma$-semilinearity of the right $(\sigma, \vec{a})$-polycyclic shift. -/
theorem rightSkewPolycyclicShift_smul {n : ℕ} (a : Fin n → F) (α : F) (u : Fin n → F) :
    rightSkewPolycyclicShift σ a (α • u) = σ α • rightSkewPolycyclicShift σ a u := by
  ext i; dsimp [rightSkewPolycyclicShift]; split_ifs <;> simp [map_mul, mul_add, mul_assoc]
/-- Additivity of the left $(\sigma, \vec{a})$-polycyclic shift. -/
theorem leftSkewPolycyclicShift_add {n : ℕ} (a u v : Fin n → F) :
    leftSkewPolycyclicShift σ a (u + v) =
      leftSkewPolycyclicShift σ a u + leftSkewPolycyclicShift σ a v := by
  ext i; dsimp [leftSkewPolycyclicShift]; split_ifs <;> simp [map_add, add_mul]; ring
/-- $\sigma$-semilinearity of the left $(\sigma, \vec{a})$-polycyclic shift. -/
theorem leftSkewPolycyclicShift_smul {n : ℕ} (a : Fin n → F) (α : F) (u : Fin n → F) :
    leftSkewPolycyclicShift σ a (α • u) = σ α • leftSkewPolycyclicShift σ a u := by
  ext i; dsimp [leftSkewPolycyclicShift]; split_ifs <;> simp [map_mul, mul_add, mul_assoc]

/-- Right skew $(\sigma, \vec{a})$-polycyclic code predicate: invariance under $T_{\sigma, a}$. -/
def IsRightSkewPolycyclicCode {n : ℕ} (a : Fin n → F) (C : Submodule F (Fin n → F)) : Prop :=
  ∀ c ∈ C, rightSkewPolycyclicShift σ a c ∈ C
theorem isRightSkewPolycyclicCode_def {n : ℕ} (a : Fin n → F) (C : Submodule F (Fin n → F)) :
    IsRightSkewPolycyclicCode σ a C ↔ ∀ c ∈ C, rightSkewPolycyclicShift σ a c ∈ C := Iff.rfl

/-- Left skew $(\sigma, \vec{a})$-polycyclic code predicate. -/
def IsLeftSkewPolycyclicCode {n : ℕ} (a : Fin n → F) (C : Submodule F (Fin n → F)) : Prop :=
  ∀ c ∈ C, leftSkewPolycyclicShift σ a c ∈ C
theorem isLeftSkewPolycyclicCode_def {n : ℕ} (a : Fin n → F) (C : Submodule F (Fin n → F)) :
    IsLeftSkewPolycyclicCode σ a C ↔ ∀ c ∈ C, leftSkewPolycyclicShift σ a c ∈ C := Iff.rfl

/-- Trinomial vector $\vec{a} \in F^n$ with entries $a_0$ at $0$, $a_\ell$ at $\ell$, else $0$. -/
def trinomialVec (n ℓ : ℕ) (a₀ aℓ : F) : Fin n → F :=
  fun i ↦ if (i : ℕ) = 0 then a₀ else if (i : ℕ) = ℓ then aℓ else 0
@[simp] theorem trinomialVec_apply (n ℓ : ℕ) (a₀ aℓ : F) (i : Fin n) :
    trinomialVec n ℓ a₀ aℓ i = if (i : ℕ) = 0 then a₀ else if (i : ℕ) = ℓ then aℓ else 0 := rfl

/-- Skew trinomial modulus polynomial $x^n - a_\ell x^\ell - a_0 \in F[x; \sigma]$. -/
def trinomialModulus (n ℓ : ℕ) (a₀ aℓ : F) : SkewPoly σ := X ^ n - C aℓ * X ^ ℓ - C a₀
theorem trinomialModulus_def (n ℓ : ℕ) (a₀ aℓ : F) :
    trinomialModulus σ n ℓ a₀ aℓ = X ^ n - C aℓ * X ^ ℓ - C a₀ := rfl

/-- For $0 < \ell < n$, `modulusPoly σ (trinomialVec n ℓ a₀ aℓ)` equals `trinomialModulus`. -/
theorem modulusPoly_trinomialVec {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n) (a₀ aℓ : F) :
    modulusPoly σ (trinomialVec n ℓ a₀ aℓ) = trinomialModulus σ n ℓ a₀ aℓ := by
  ext j; rw [modulusPoly, trinomialModulus, sub_sub, coeff_sub, coeff_sub, coeff_vecToSkewPoly]
  congr 1; rw [coeff_add, C_mul_X_pow_eq_monomial, coeff_monomial, coeff_C]
  by_cases hj : j < n
  · simp only [hj, ↓reduceDIte, trinomialVec]
    by_cases hj0 : j = 0
    · subst hj0; simp [Ne.symm (ne_of_lt h0)]
    · by_cases hjℓ : j = ℓ
      · subst hjℓ; simp [hj0]
      · simp [hj0, hjℓ, Ne.symm hjℓ]
  · simp [hj, show j ≠ 0 by omega, show ℓ ≠ j by omega]

/-- Right skew $(\ell, \sigma)$-trinomial code predicate ($0 < \ell < n$, $a_0, a_\ell \ne 0$). -/
def IsRightSkewTrinomialCode {n : ℕ} (ℓ : ℕ) (a₀ aℓ : F) (C : Submodule F (Fin n → F)) : Prop :=
  0 < ℓ ∧ ℓ < n ∧ a₀ ≠ 0 ∧ aℓ ≠ 0 ∧ IsRightSkewPolycyclicCode σ (trinomialVec n ℓ a₀ aℓ) C
theorem isRightSkewTrinomialCode_def {n : ℕ} (ℓ : ℕ) (a₀ aℓ : F) (C : Submodule F (Fin n → F)) :
    IsRightSkewTrinomialCode σ ℓ a₀ aℓ C ↔ 0 < ℓ ∧ ℓ < n ∧ a₀ ≠ 0 ∧ aℓ ≠ 0 ∧
      IsRightSkewPolycyclicCode σ (trinomialVec n ℓ a₀ aℓ) C := Iff.rfl

/-- Constacyclic vector $\vec{a} = (\lambda, 0, \ldots, 0) \in F^n$. -/
def constacyclicVec (n : ℕ) (lam : F) : Fin n → F := fun i ↦ if (i : ℕ) = 0 then lam else 0
@[simp] theorem constacyclicVec_apply (n : ℕ) (lam : F) (i : Fin n) :
    constacyclicVec n lam i = if (i : ℕ) = 0 then lam else 0 := rfl

/-- Skew $\lambda$-constacyclic modulus polynomial $x^n - \lambda \in F[x; \sigma]$. -/
def constacyclicModulus (n : ℕ) (lam : F) : SkewPoly σ := X ^ n - C lam
theorem constacyclicModulus_def (n : ℕ) (lam : F) : constacyclicModulus σ n lam = X ^ n - C lam :=
  rfl

/-- For $n > 0$, `modulusPoly σ (constacyclicVec n lam)` equals `constacyclicModulus σ n lam`. -/
theorem modulusPoly_constacyclicVec {n : ℕ} [NeZero n] (lam : F) :
    modulusPoly σ (constacyclicVec n lam) = constacyclicModulus σ n lam := by
  ext j; rw [modulusPoly, constacyclicModulus, coeff_sub, coeff_sub, coeff_vecToSkewPoly, coeff_C]
  congr 1; by_cases hj : j < n
  · simp [hj, constacyclicVec]
  · have := NeZero.pos n; simp [hj, show j ≠ 0 by omega]

/-- Right skew $(\sigma, \lambda)$-constacyclic code predicate. -/
def IsRightSkewConstacyclicCode {n : ℕ} (lam : F) (C : Submodule F (Fin n → F)) : Prop :=
  IsRightSkewPolycyclicCode σ (constacyclicVec n lam) C
theorem isRightSkewConstacyclicCode_def {n : ℕ} (lam : F) (C : Submodule F (Fin n → F)) :
    IsRightSkewConstacyclicCode σ lam C ↔ IsRightSkewPolycyclicCode σ (constacyclicVec n lam) C :=
  Iff.rfl

/-- At $\sigma = \mathrm{id}$, `rightSkewPolycyclicShift` equals `TauCeti.constacyclicShift`. -/
theorem rightSkewPolycyclicShift_id_constacyclicVec {n : ℕ} [NeZero n] (c : Fˣ) (v : Fin n → F) :
    rightSkewPolycyclicShift (AlgHom.id k F) (constacyclicVec n (c : F)) v =
      TauCeti.constacyclicShift F n c v := by
  ext i; rw [rightSkewPolycyclicShift, TauCeti.constacyclicShift_apply]
  have hpos : 0 < n := NeZero.pos n
  by_cases hi : (i : ℕ) = 0
  · have hi_fin : (TauCeti.cyclicShiftPerm n).symm i = ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩ :=
      Fin.ext <| by rw [TauCeti.cyclicShiftPerm_symm_apply_val, hi, zero_add,
        Nat.mod_eq_of_lt (Nat.sub_lt hpos Nat.one_pos)]
    simp [hi, hi_fin, hpos, constacyclicVec]
  · have hi_fin : (TauCeti.cyclicShiftPerm n).symm i = ⟨(i : ℕ) - 1, by omega⟩ :=
      Fin.ext <| by rw [TauCeti.cyclicShiftPerm_symm_apply_val,
        show (i : ℕ) + (n - 1) = ((i : ℕ) - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp [hi, Nat.pos_of_ne_zero hi, hi_fin, hpos, constacyclicVec]

/-- At $\sigma = \mathrm{id}$, `IsRightSkewConstacyclicCode` is `TauCeti.IsConstacyclicCode`. -/
theorem isRightSkewConstacyclicCode_id_iff {n : ℕ} [NeZero n] (c : Fˣ)
    (C : Submodule F (Fin n → F)) :
    IsRightSkewConstacyclicCode (AlgHom.id k F) (c : F) C ↔ TauCeti.IsConstacyclicCode c C := by
  simp [isRightSkewConstacyclicCode_def, isRightSkewPolycyclicCode_def,
    TauCeti.isConstacyclicCode_iff, rightSkewPolycyclicShift_id_constacyclicVec]

/-- At $\sigma = \mathrm{id}$ and $\lambda = 1$, `IsRightSkewConstacyclicCode` is cyclic. -/
theorem isRightSkewConstacyclicCode_id_one_iff {n : ℕ} [NeZero n] (C : Submodule F (Fin n → F)) :
    IsRightSkewConstacyclicCode (AlgHom.id k F) (1 : F) C ↔ TauCeti.IsCyclicCode C := by
  rw [← Units.val_one, isRightSkewConstacyclicCode_id_iff,
    TauCeti.isConstacyclicCode_one_iff_isCyclicCode]

end SkewPolycyclicCodes

/-! ### §2.3 Submodule realization, basis, generator matrix, and central quotients -/

section SubmoduleRealizationAndCenter

variable {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] (σ : F →ₐ[k] F)

/-- Canonical $F$-linear isomorphism $\Phi : F^n \simeq_F F[x; \sigma] / \langle f(x) \rangle$. -/
def vecToQuotEquiv {n : ℕ} [NeZero n] (a : Fin n → F) :
    (Fin n → F) ≃ₗ[F] (SkewPoly σ ⧸ Ideal.span ({modulusPoly σ a} : Set (SkewPoly σ))) :=
  (LinearEquiv.funCongrLeft F F (finCongr (natDegree_modulusPoly σ a))).trans
    (quotSpanEquivFin (modulusPoly_ne_zero σ a)).symm

@[simp, grind =] theorem vecToQuotEquiv_apply {n : ℕ} [NeZero n] (a v : Fin n → F) :
    vecToQuotEquiv σ a v = Submodule.Quotient.mk (vecToSkewPoly σ v) := by
  dsimp [vecToQuotEquiv, vecToSkewPoly]
  exact congrArg Submodule.Quotient.mk
    (Fintype.sum_equiv (finCongr (natDegree_modulusPoly σ a)) _ _ fun _ ↦ rfl)

/-- Identity $X \cdot \vec{c}(x) = \widehat{T_{\sigma, a}(c)}(x) + \sigma(c_{n-1}) f(x)$. -/
theorem X_mul_vecToSkewPoly {n : ℕ} [NeZero n] (a c : Fin n → F) :
    X * vecToSkewPoly σ c = vecToSkewPoly σ (rightSkewPolycyclicShift σ a c) +
      C (σ (c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)) * modulusPoly σ a := by
  have hn : 0 < n := NeZero.pos n
  ext j; rw [coeff_add, coeff_vecToSkewPoly, coeff_C_mul, modulusPoly, coeff_sub, coeff_X_pow,
    coeff_vecToSkewPoly]
  rcases j with _ | k
  · have hX0 : coeff (X * vecToSkewPoly σ c) 0 = 0 := by rw [coeff_mul_zero_derivation]; simp
    rw [hX0]; simp [rightSkewPolycyclicShift, hn, Nat.ne_of_gt hn]
  · have hXk : coeff (X * vecToSkewPoly σ c) (k + 1) = σ (coeff (vecToSkewPoly σ c) k) := by
      rw [coeff_mul_zero_derivation, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun m r ↦
        coeff (X : SkewPoly σ) m * (σ : F → F)^[m] (coeff (vecToSkewPoly σ c) r),
        Finset.sum_eq_single 1 (fun b _ hb1 ↦ by
          simp [coeff_X, ite_eq_right_iff.mpr fun h ↦ (hb1 h).elim]) (by simp)]
      simp
    rw [hXk, coeff_vecToSkewPoly]; by_cases hkn : k + 1 < n
    · simp [rightSkewPolycyclicShift, hkn, ne_of_gt hkn, hn, show k < n by omega]
    · by_cases hkeq : n = k + 1
      · subst hkeq; simp [Nat.lt_succ_self k]
      · simp [hkn, hkeq, show ¬ (k < n) by omega]

/-- Under $\Phi$, $T_{\sigma, \vec{a}}$ corresponds to left multiplication by $X$. -/
theorem vecToQuotEquiv_rightSkewPolycyclicShift {n : ℕ} [NeZero n] (a c : Fin n → F) :
    vecToQuotEquiv σ a (rightSkewPolycyclicShift σ a c) =
      (X : SkewPoly σ) • vecToQuotEquiv σ a c := by
  rw [vecToQuotEquiv_apply, vecToQuotEquiv_apply]
  change Submodule.Quotient.mk (vecToSkewPoly σ (rightSkewPolycyclicShift σ a c)) =
    Submodule.Quotient.mk (X * vecToSkewPoly σ c)
  rw [Submodule.Quotient.eq, X_mul_vecToSkewPoly σ a c]
  have hsub : vecToSkewPoly σ (rightSkewPolycyclicShift σ a c) -
      (vecToSkewPoly σ (rightSkewPolycyclicShift σ a c) +
        C (σ (c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)) * modulusPoly σ a) =
      -(C (σ (c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)) * modulusPoly σ a) := by abel
  exact hsub ▸ Submodule.neg_mem _ (Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩)

/-- A linear code $C \subseteq F^n$ ($n > 0$) is right skew $(\sigma, \vec{a})$-polycyclic iff
$\Phi(C)$ is a left $F[x; \sigma]$-submodule of $F[x; \sigma] / \langle f(x) \rangle$. -/
theorem isRightSkewPolycyclicCode_iff_smul_mem {n : ℕ} [NeZero n] (a : Fin n → F)
    (C : Submodule F (Fin n → F)) :
    IsRightSkewPolycyclicCode σ a C ↔
      ∀ (p : SkewPoly σ), ∀ x ∈ C.map (vecToQuotEquiv σ a).toLinearMap,
        p • x ∈ C.map (vecToQuotEquiv σ a).toLinearMap := by
  constructor
  · intro hC p; induction p using induction_on with
    | zero => intro x _; rw [zero_smul]; exact Submodule.zero_mem _
    | add m b q _ _ ih =>
      intro x hx; rw [add_smul]; refine Submodule.add_mem _ ?_ (ih x hx)
      rw [← C_mul_X_pow_eq_monomial, mul_smul]
      have hXpow : ∀ k : ℕ, (X : SkewPoly σ) ^ k • x ∈ C.map (vecToQuotEquiv σ a).toLinearMap :=
        fun k ↦ by
        induction k with
        | zero => simpa using hx
        | succ k ihk =>
          rw [pow_succ', mul_smul]; obtain ⟨c, hcC, hcx⟩ := Submodule.mem_map.mp ihk
          rw [LinearEquiv.coe_toLinearMap] at hcx
          exact ⟨rightSkewPolycyclicShift σ a c, hC c hcC, by
            rw [LinearEquiv.coe_toLinearMap, vecToQuotEquiv_rightSkewPolycyclicShift, hcx]⟩
      obtain ⟨c, hcC, hcx⟩ := Submodule.mem_map.mp (hXpow m)
      have hsmul : ∀ y : SkewPoly σ ⧸ Ideal.span ({modulusPoly σ a} : Set (SkewPoly σ)),
          (TauCeti.OreExtension.C (σ := σ) (δ := 0) b) • y = b • y := by
        rintro ⟨p⟩; exact congrArg Submodule.Quotient.mk (smul_eq_C_mul b p).symm
      rw [LinearEquiv.coe_toLinearMap] at hcx
      exact ⟨b • c, C.smul_mem b hcC, by rw [LinearEquiv.coe_toLinearMap, map_smul, hsmul, hcx]⟩
  · intro hsmul c hcC
    have hx := hsmul X (vecToQuotEquiv σ a c) (Submodule.mem_map_of_mem hcC)
    rw [← vecToQuotEquiv_rightSkewPolycyclicShift] at hx
    obtain ⟨c', hc'C, hc'eq⟩ := Submodule.mem_map.mp hx
    exact (vecToQuotEquiv σ a).injective hc'eq ▸ hc'C

/-- Submodule of $F^n$ generated by $g \in F[x; \sigma]$ via `RightDvd g (vecToSkewPoly σ c)`. -/
def skewPolycyclicCodeOfGen {n : ℕ} (g : SkewPoly σ) : Submodule F (Fin n → F) where
  carrier := {c : Fin n → F | TauCeti.OreExtension.RightDvd g (vecToSkewPoly σ c)}
  add_mem' := fun {u v} ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦ ⟨q₁ + q₂, by
    change vecToSkewPoly σ (u + v) = (q₁ + q₂) * g; rw [vecToSkewPoly_add, hq₁, hq₂, add_mul]⟩
  zero_mem' := ⟨0, by change vecToSkewPoly σ 0 = 0 * g; simp⟩
  smul_mem' := fun b {u} ⟨q, hq⟩ ↦ ⟨C b * q, by
    change vecToSkewPoly σ (b • u) = (C b * q) * g; rw [vecToSkewPoly_smul, hq, mul_assoc]⟩
@[simp, grind =] theorem mem_skewPolycyclicCodeOfGen_iff {n : ℕ} {g : SkewPoly σ} {c : Fin n → F} :
    c ∈ skewPolycyclicCodeOfGen σ g ↔ TauCeti.OreExtension.RightDvd g (vecToSkewPoly σ c) := Iff.rfl

/-- When $g \mid_r x^n - \vec{a}(x)$, `skewPolycyclicCodeOfGen σ g` is right skew polycyclic. -/
theorem isRightSkewPolycyclicCode_skewPolycyclicCodeOfGen {n : ℕ} [NeZero n] {a : Fin n → F}
    {g : SkewPoly σ} (hg : TauCeti.OreExtension.RightDvd g (modulusPoly σ a)) :
    IsRightSkewPolycyclicCode σ a (skewPolycyclicCodeOfGen σ g) := by
  intro c ⟨q₁, hq₁⟩; rcases hg with ⟨q₂, hq₂⟩
  exact ⟨X * q₁ - C (σ (c ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)) * q₂, by
    rw [eq_sub_of_add_eq (X_mul_vecToSkewPoly σ a c).symm, hq₁, hq₂, sub_mul, mul_assoc, mul_assoc]⟩

/-- For monic $g \mid_r x^n - \vec{a}(x)$, the encoding map $q \mapsto q(x) g(x)$ is an $F$-linear
isomorphism $F^{n - \deg g} \simeq_F \mathrm{skewPolycyclicCodeOfGen}\ \sigma\ g$. -/
def skewPolycyclicCodeEquivFin {n : ℕ} [NeZero n] {a : Fin n → F} {g : SkewPoly σ}
    (hg_monic : g.Monic) (hg_dvd : TauCeti.OreExtension.RightDvd g (modulusPoly σ a)) :
    (Fin (n - g.natDegree) → F) ≃ₗ[F] skewPolycyclicCodeOfGen σ (n := n) g := by
  have hg_le : g.natDegree ≤ n :=
    natDegree_modulusPoly σ a ▸ hg_dvd.natDegree_le (modulusPoly_ne_zero σ a)
  have hdeg_mul_lt : ∀ q : Fin (n - g.natDegree) → F, (vecToSkewPoly σ q * g).natDegree < n :=
    fun q ↦ by
    by_cases hq0 : vecToSkewPoly σ q = 0
    · rw [hq0, zero_mul, natDegree_zero]; exact NeZero.pos n
    · rw [hg_monic.natDegree_mul hq0]
      have hnk : 0 < n - g.natDegree := by
        by_contra hle0
        exact hq0 (by ext m; simp [coeff_vecToSkewPoly, show ¬ (m < n - g.natDegree) by omega])
      have : NeZero (n - g.natDegree) := ⟨Nat.ne_of_gt hnk⟩
      have := natDegree_vecToSkewPoly_lt σ q; omega
  let ψ : (Fin (n - g.natDegree) → F) →ₗ[F] skewPolycyclicCodeOfGen σ (n := n) g :=
    { toFun := fun q ↦ ⟨skewPolyToVec σ n (vecToSkewPoly σ q * g),
        (mem_skewPolycyclicCodeOfGen_iff σ).mpr
          ⟨vecToSkewPoly σ q, eq_vecToSkewPoly_of_natDegree_lt σ (hdeg_mul_lt q)⟩⟩
      map_add' := fun u v ↦ Subtype.ext <| funext fun _ ↦ by simp [skewPolyToVec, add_mul]
      map_smul' := fun b u ↦ Subtype.ext <| funext fun i : Fin n ↦ by
        change coeff (vecToSkewPoly σ (b • u) * g) (i : ℕ) =
          b * coeff (vecToSkewPoly σ u * g) (i : ℕ)
        rw [vecToSkewPoly_smul, mul_assoc, coeff_C_mul] }
  refine LinearEquiv.ofBijective ψ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro q hq
    have h0 : skewPolyToVec σ n (vecToSkewPoly σ q * g) = 0 := congrArg Subtype.val hq
    have hmul0 : vecToSkewPoly σ q * g = 0 := by
      rw [← eq_vecToSkewPoly_of_natDegree_lt σ (hdeg_mul_lt q), h0, vecToSkewPoly_zero]
    have hq0 : vecToSkewPoly σ q = 0 := by by_contra hne; exact hg_monic.mul_ne_zero hne hmul0
    ext i; simpa [coeff_vecToSkewPoly, i.2] using congrArg (fun p ↦ coeff p (i : ℕ)) hq0
  · rintro ⟨c, ⟨q, hq⟩⟩; by_cases hq0 : q = 0
    · refine ⟨0, Subtype.ext ?_⟩
      have hc0 : c = 0 := by
        rw [← skewPolyToVec_vecToSkewPoly σ c, hq, hq0, zero_mul, skewPolyToVec_zero]
      simp [ψ, hc0]
    · have hdeg_lt : q.natDegree < n - g.natDegree := by
        have hmul_lt : (q * g).natDegree < n := hq ▸ natDegree_vecToSkewPoly_lt σ c
        rw [hg_monic.natDegree_mul hq0] at hmul_lt; omega
      refine ⟨skewPolyToVec σ (n - g.natDegree) q, Subtype.ext ?_⟩
      change skewPolyToVec σ n (vecToSkewPoly σ (skewPolyToVec σ (n - g.natDegree) q) * g) = c
      rw [eq_vecToSkewPoly_of_natDegree_lt σ hdeg_lt, ← hq, skewPolyToVec_vecToSkewPoly]
@[simp, grind =] theorem coe_skewPolycyclicCodeEquivFin_apply {n : ℕ} [NeZero n] {a : Fin n → F}
    {g : SkewPoly σ} (hg_monic : g.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd g (modulusPoly σ a)) (q : Fin (n - g.natDegree) → F) :
    ((skewPolycyclicCodeEquivFin σ hg_monic hg_dvd q : Fin n → F)) =
      skewPolyToVec σ n (vecToSkewPoly σ q * g) := by delta skewPolycyclicCodeEquivFin; rfl

/-- Basis $\{g(x), x g(x), \ldots, x^{k - 1} g(x)\}$ of `skewPolycyclicCodeOfGen σ g`. -/
def skewPolycyclicCodeBasis {n : ℕ} [NeZero n] {a : Fin n → F} {g : SkewPoly σ} (hg_monic : g.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd g (modulusPoly σ a)) :
    Module.Basis (Fin (n - g.natDegree)) F (skewPolycyclicCodeOfGen σ (n := n) g) :=
  (Pi.basisFun F (Fin (n - g.natDegree))).map (skewPolycyclicCodeEquivFin σ hg_monic hg_dvd)
@[simp] theorem coe_skewPolycyclicCodeBasis_apply {n : ℕ} [NeZero n] {a : Fin n → F}
    {g : SkewPoly σ} (hg_monic : g.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd g (modulusPoly σ a)) (j : Fin (n - g.natDegree)) :
    ((skewPolycyclicCodeBasis σ hg_monic hg_dvd j : Fin n → F)) =
      skewPolyToVec σ n ((X : SkewPoly σ) ^ (j : ℕ) * g) := by
  rw [skewPolycyclicCodeBasis, Module.Basis.map_apply, coe_skewPolycyclicCodeEquivFin_apply,
    Pi.basisFun_apply, vecToSkewPoly_def, Finset.sum_eq_single j
      (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij]) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp [← C_mul_X_pow_eq_monomial]

/-- Dimension formula $\dim_F(\mathrm{skewPolycyclicCodeOfGen}\ \sigma\ g) = n - \deg(g)$. -/
theorem finrank_skewPolycyclicCodeOfGen {n : ℕ} [NeZero n] {a : Fin n → F} {g : SkewPoly σ}
    (hg_monic : g.Monic) (hg_dvd : TauCeti.OreExtension.RightDvd g (modulusPoly σ a)) :
    Module.finrank F (skewPolycyclicCodeOfGen σ (n := n) g) = n - g.natDegree := by
  rw [← (skewPolycyclicCodeEquivFin σ hg_monic hg_dvd).finrank_eq, Module.finrank_fin_fun]

/-- For monic $g \mid_r x^n - \vec{a}(x)$ with $\deg(g) < n$, `skewPolycyclicCodeOfGen σ g ≠ ⊥`. -/
theorem skewPolycyclicCodeOfGen_ne_bot {n : ℕ} [NeZero n] {a : Fin n → F} {g : SkewPoly σ}
    (hg_monic : g.Monic) (hg_dvd : TauCeti.OreExtension.RightDvd g (modulusPoly σ a))
    (hdeg : g.natDegree < n) : skewPolycyclicCodeOfGen σ (n := n) g ≠ ⊥ := fun hbot ↦ by
  have hdim := finrank_skewPolycyclicCodeOfGen σ hg_monic hg_dvd
  rw [hbot, finrank_bot F (Fin n → F)] at hdim; omega

/-- Generator matrix of size $(n - \deg g) \times n$ with $G_{j, m} = \sigma^j(g_{m - j})$. -/
def skewPolycyclicGenMatrix (n : ℕ) (g : SkewPoly σ) : Matrix (Fin (n - g.natDegree)) (Fin n) F :=
  Matrix.of fun j m ↦
    if (j : ℕ) ≤ (m : ℕ) then (σ : F → F)^[(j : ℕ)] (coeff g ((m : ℕ) - (j : ℕ))) else 0

/-- Row $j$ of `skewPolycyclicGenMatrix σ n g` equals `skewPolyToVec σ n (X ^ j * g)`. -/
theorem skewPolycyclicGenMatrix_row (n : ℕ) (g : SkewPoly σ) (j : Fin (n - g.natDegree)) :
    (fun m : Fin n ↦ skewPolycyclicGenMatrix σ n g j m) =
      skewPolyToVec σ n ((X : SkewPoly σ) ^ (j : ℕ) * g) := by
  ext m; dsimp [skewPolycyclicGenMatrix, skewPolyToVec]
  rw [coeff_X_pow_mul]; split_ifs with h1 h2 <;> first | rfl | omega

private theorem matrix_of_skewPolycyclicCodeBasis {n : ℕ} [NeZero n] {a : Fin n → F}
    {g : SkewPoly σ} (hg_monic : g.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd g (modulusPoly σ a)) :
    (Matrix.of fun j ↦ (skewPolycyclicCodeBasis σ hg_monic hg_dvd j : Fin n → F)) =
      skewPolycyclicGenMatrix σ n g := by
  ext j m; rw [Matrix.of_apply, coe_skewPolycyclicCodeBasis_apply, ← skewPolycyclicGenMatrix_row]

/-- Generator-matrix property of `skewPolycyclicGenMatrix σ n g` for monic $g \mid_r f(x)$. -/
theorem isGeneratorMatrix_skewPolycyclicGenMatrix {n : ℕ} [NeZero n] {a : Fin n → F}
    {g : SkewPoly σ} (hg_monic : g.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd g (modulusPoly σ a)) :
    TauCeti.LinearCode.IsGeneratorMatrix (skewPolycyclicCodeOfGen σ (n := n) g)
      (skewPolycyclicGenMatrix σ n g) :=
  matrix_of_skewPolycyclicCodeBasis σ hg_monic hg_dvd ▸
    TauCeti.LinearCode.isGeneratorMatrix_of_basis (skewPolycyclicCodeBasis σ hg_monic hg_dvd)

/-- Linear independence of the rows of `skewPolycyclicGenMatrix σ n g` for monic $g \mid_r f(x)$. -/
theorem linearIndependent_rows_skewPolycyclicGenMatrix {n : ℕ} [NeZero n] {a : Fin n → F}
    {g : SkewPoly σ} (hg_monic : g.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd g (modulusPoly σ a)) :
    LinearIndependent F (skewPolycyclicGenMatrix σ n g).row :=
  matrix_of_skewPolycyclicCodeBasis σ hg_monic hg_dvd ▸
    TauCeti.LinearCode.linearIndependent_row_of_basis (skewPolycyclicCodeBasis σ hg_monic hg_dvd)

/-- Every right skew $(\sigma, \vec{a})$-polycyclic code $C \subseteq F^n$ equals
`skewPolycyclicCodeOfGen σ g` for a unique monic right divisor $g$ of $x^n - \vec{a}(x)$. -/
theorem existsUnique_monic_rightDvd_of_isRightSkewPolycyclicCode {n : ℕ} [NeZero n]
    (a : Fin n → F) {C : Submodule F (Fin n → F)} (hC : IsRightSkewPolycyclicCode σ a C) :
    ∃! g : SkewPoly σ, g.Monic ∧ TauCeti.OreExtension.RightDvd g (modulusPoly σ a) ∧
      C = skewPolycyclicCodeOfGen σ g := by
  have hsmul := (isRightSkewPolycyclicCode_iff_smul_mem σ a C).mp hC
  let I : Ideal (SkewPoly σ) :=
    { carrier := {p : SkewPoly σ | Submodule.Quotient.mk p ∈ C.map (vecToQuotEquiv σ a).toLinearMap}
      add_mem' := fun {p q} hp hq ↦ by
        change Submodule.Quotient.mk (p + q) ∈ C.map (vecToQuotEquiv σ a).toLinearMap
        rw [Submodule.Quotient.mk_add]; exact Submodule.add_mem _ hp hq
      zero_mem' := Submodule.zero_mem (C.map (vecToQuotEquiv σ a).toLinearMap)
      smul_mem' := fun r {p} hp ↦ hsmul r (Submodule.Quotient.mk p) hp }
  have hmod_mem : modulusPoly σ a ∈ I := by
    change Submodule.Quotient.mk (modulusPoly σ a) ∈ C.map (vecToQuotEquiv σ a).toLinearMap
    rw [(Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton_self _)]
    exact Submodule.zero_mem _
  have hI_ne_bot : I ≠ ⊥ := fun hbot ↦
    modulusPoly_ne_zero σ a ((Submodule.mem_bot _).mp (hbot ▸ hmod_mem))
  obtain ⟨g, hg_monic, hg_span⟩ := exists_monic_span_singleton_of_ne_bot hI_ne_bot
  have hg_dvd : TauCeti.OreExtension.RightDvd g (modulusPoly σ a) :=
    rightDvd_iff_mem_span.mpr (hg_span ▸ hmod_mem)
  have hC_eq : C = skewPolycyclicCodeOfGen σ g := by
    ext c; rw [mem_skewPolycyclicCodeOfGen_iff, rightDvd_iff_mem_span, ← hg_span]
    change c ∈ C ↔
      Submodule.Quotient.mk (vecToSkewPoly σ c) ∈ C.map (vecToQuotEquiv σ a).toLinearMap
    rw [← vecToQuotEquiv_apply]
    exact ⟨fun hc ↦ Submodule.mem_map_of_mem hc,
      fun ⟨c', hc', hcc'⟩ ↦ (vecToQuotEquiv σ a).injective hcc' ▸ hc'⟩
  refine ⟨g, ⟨hg_monic, hg_dvd, hC_eq⟩, fun g' ⟨hg'_monic, hg'_dvd, hC_eq'⟩ ↦ ?_⟩
  have hmod_g' : modulusPoly σ a ∈ Ideal.span ({g'} : Set (SkewPoly σ)) :=
    rightDvd_iff_mem_span.mp hg'_dvd
  refine eq_of_monic_span_singleton_eq hg'_monic hg_monic (hg_span ▸ le_antisymm ?_ ?_)
  · rw [Ideal.span_le]; rintro _ ⟨rfl⟩
    have hdeg_le : g'.natDegree ≤ n :=
      natDegree_modulusPoly σ a ▸ hg'_dvd.natDegree_le (modulusPoly_ne_zero σ a)
    obtain ⟨q, hq⟩ := hg'_dvd
    by_cases hdeg : g'.natDegree = n
    · have hqdeg := hg'_monic.natDegree_mul (left_ne_zero_of_mul (hq ▸ modulusPoly_ne_zero σ a))
      rw [← hq, natDegree_modulusPoly, hdeg] at hqdeg
      have hqC := eq_C_coeff_zero_of_natDegree_eq_zero (by omega : q.natDegree = 0)
      have hlc := hg'_monic.leadingCoeff_mul q
      rw [← hq, monic_iff.mp (monic_modulusPoly σ a), hqC, leadingCoeff_C] at hlc
      exact (show g' = modulusPoly σ a by rw [hq, hqC, ← hlc, C_one, one_mul]) ▸ hmod_mem
    · have hg'_vec := eq_vecToSkewPoly_of_natDegree_lt σ (lt_of_le_of_ne hdeg_le hdeg)
      have hmemC : skewPolyToVec σ n g' ∈ C := by
        rw [hC_eq', mem_skewPolycyclicCodeOfGen_iff, hg'_vec]; exact rightDvd_refl g'
      change Submodule.Quotient.mk g' ∈ C.map (vecToQuotEquiv σ a).toLinearMap
      rw [← hg'_vec, ← vecToQuotEquiv_apply]; exact Submodule.mem_map_of_mem hmemC
  · intro p hp; obtain ⟨c, hcC, hcp⟩ := Submodule.mem_map.mp hp
    rw [LinearEquiv.coe_toLinearMap, vecToQuotEquiv_apply, Submodule.Quotient.eq] at hcp
    rw [hC_eq', mem_skewPolycyclicCodeOfGen_iff, rightDvd_iff_mem_span] at hcC
    simpa using Submodule.sub_mem _ hcC ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmod_g') :
      Ideal.span ({modulusPoly σ a} : Set _) ≤ Ideal.span {g'}) hcp)

/-- Bijection between monic right divisors of $x^n - \vec{a}(x)$ and right skew
$(\sigma, \vec{a})$-polycyclic codes of length $n$ over $F$. -/
def rightDvdModulusEquivSkewPolycyclicCode {n : ℕ} [NeZero n] (a : Fin n → F) :
    {g : SkewPoly σ // g.Monic ∧ TauCeti.OreExtension.RightDvd g (modulusPoly σ a)} ≃
      {C : Submodule F (Fin n → F) // IsRightSkewPolycyclicCode σ a C} where
  toFun g :=
    ⟨skewPolycyclicCodeOfGen σ g.1, isRightSkewPolycyclicCode_skewPolycyclicCodeOfGen σ g.2.2⟩
  invFun C :=
    let h := existsUnique_monic_rightDvd_of_isRightSkewPolycyclicCode σ a C.2
    ⟨h.choose, h.choose_spec.1.1, h.choose_spec.1.2.1⟩
  left_inv g := Subtype.ext <| ((existsUnique_monic_rightDvd_of_isRightSkewPolycyclicCode σ a
    (isRightSkewPolycyclicCode_skewPolycyclicCodeOfGen σ g.2.2)).choose_spec.2 g.1
      ⟨g.2.1, g.2.2, rfl⟩).symm
  right_inv C := Subtype.ext
    (existsUnique_monic_rightDvd_of_isRightSkewPolycyclicCode σ a C.2).choose_spec.1.2.2.symm
@[simp] theorem coe_rightDvdModulusEquivSkewPolycyclicCode_apply {n : ℕ} [NeZero n] (a : Fin n → F)
    (g : {g : SkewPoly σ // g.Monic ∧ TauCeti.OreExtension.RightDvd g (modulusPoly σ a)}) :
    (rightDvdModulusEquivSkewPolycyclicCode σ a g : Submodule F (Fin n → F)) =
      skewPolycyclicCodeOfGen σ g.1 := rfl
@[simp] theorem skewPolycyclicCodeOfGen_rightDvdModulusEquivSkewPolycyclicCode_symm {n : ℕ}
    [NeZero n] (a : Fin n → F)
    (C : {C : Submodule F (Fin n → F) // IsRightSkewPolycyclicCode σ a C}) :
    skewPolycyclicCodeOfGen σ ((rightDvdModulusEquivSkewPolycyclicCode σ a).symm C : SkewPoly σ) =
      C.1 := congrArg Subtype.val ((rightDvdModulusEquivSkewPolycyclicCode σ a).apply_symm_apply C)
/-- The inverse of `rightDvdModulusEquivSkewPolycyclicCode` recovers the monic generator $g$. -/
theorem coe_rightDvdModulusEquivSkewPolycyclicCode_symm_of_gen {n : ℕ} [NeZero n]
    (a : Fin n → F) {g : SkewPoly σ} (hg_monic : g.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd g (modulusPoly σ a)) :
    ((rightDvdModulusEquivSkewPolycyclicCode σ a).symm
      ⟨skewPolycyclicCodeOfGen σ g, isRightSkewPolycyclicCode_skewPolycyclicCodeOfGen σ hg_dvd⟩ :
      SkewPoly σ) = g :=
  congrArg Subtype.val ((rightDvdModulusEquivSkewPolycyclicCode σ a).symm_apply_apply
    ⟨g, hg_monic, hg_dvd⟩)

/-- Set $\mathcal{A}_\sigma \subseteq F^n$ of $F^\sigma$-vectors supported at multiples of $\mu$. -/
def centralPolycyclicVecs (μ n : ℕ) : Set (Fin n → F) :=
  {a : Fin n → F | ∀ i : Fin n, a i ≠ 0 → σ (a i) = a i ∧ μ ∣ (i : ℕ)}
theorem mem_centralPolycyclicVecs_iff {μ n : ℕ} {a : Fin n → F} :
    a ∈ centralPolycyclicVecs σ μ n ↔
      ∀ i : Fin n, a i ≠ 0 → σ (a i) = a i ∧ μ ∣ (i : ℕ) := Iff.rfl

/-- For $\mathrm{ord}(\sigma) = \mu$, $\mu \mid n$, and $\vec{a} \in \mathcal{A}_\sigma$, the
modulus $x^n - \vec{a}(x)$ lies in $Z(F[x; \sigma])$. -/
theorem modulusPoly_mem_center_of_mem_centralPolycyclicVecs {μ n : ℕ}
    (hord : ∀ i : ℕ, (∀ b : F, (σ : F → F)^[i] b = b) ↔ μ ∣ i) (hn : μ ∣ n) {a : Fin n → F}
    (ha : a ∈ centralPolycyclicVecs σ μ n) : modulusPoly σ a ∈ Subring.center (SkewPoly σ) := by
  rw [mem_center_iff σ hord]; intro i hfi
  rw [modulusPoly, coeff_sub, coeff_X_pow, coeff_vecToSkewPoly] at hfi ⊢
  by_cases hin : n = i
  · subst hin; simp [hn]
  · by_cases hilt : i < n
    · simp only [hin, ↓reduceIte, hilt, ↓reduceDIte, zero_sub, neg_ne_zero] at hfi ⊢
      obtain ⟨hfix, hdvd⟩ := ha ⟨i, hilt⟩ hfi; exact ⟨by rw [map_neg, hfix], hdvd⟩
    · simp [hin, hilt] at hfi

/-- When $\sigma$ has order $\mu$, $\mu \mid n$, and $\vec{a} \in \mathcal{A}_\sigma$,
`(TwoSidedIdeal.span {modulusPoly σ a}).asIdeal = Ideal.span {modulusPoly σ a}`. -/
theorem asIdeal_twoSidedIdeal_modulusPoly_of_mem_centralPolycyclicVecs {μ n : ℕ}
    (hord : ∀ i : ℕ, (∀ b : F, (σ : F → F)^[i] b = b) ↔ μ ∣ i) (hn : μ ∣ n) {a : Fin n → F}
    (ha : a ∈ centralPolycyclicVecs σ μ n) :
    (TwoSidedIdeal.span ({modulusPoly σ a} : Set (SkewPoly σ))).asIdeal =
      Ideal.span ({modulusPoly σ a} : Set (SkewPoly σ)) :=
  asIdeal_twoSidedIdeal_span_singleton_of_mem_center
    (modulusPoly_mem_center_of_mem_centralPolycyclicVecs σ hord hn ha)

/-- Scalar multiplication of $F$ on `SkewPoly σ ⧸ I` via $b \cdot y = \overline{C(b)} y$. -/
scoped instance instSMulTwoSidedQuotientSkewPoly {σ' : F →ₐ[k] F}
    (I : TwoSidedIdeal (SkewPoly σ')) : SMul F (SkewPoly σ' ⧸ I) where
  smul b y := TwoSidedIdeal.Quotient.mk I (C b) * y
/-- Explicit formula $b \cdot y = \overline{C(b)} y$ for the $F$-action on `SkewPoly σ ⧸ I`. -/
theorem twoSidedQuot_smul {σ' : F →ₐ[k] F} (I : TwoSidedIdeal (SkewPoly σ')) (b : F)
    (y : SkewPoly σ' ⧸ I) : b • y = TwoSidedIdeal.Quotient.mk I (C b) * y := rfl

/-- Canonical $F$-vector space structure on the associative quotient ring `SkewPoly σ ⧸ I`. -/
scoped instance instModuleTwoSidedQuotientSkewPoly {σ' : F →ₐ[k] F}
    (I : TwoSidedIdeal (SkewPoly σ')) : Module F (SkewPoly σ' ⧸ I) where
  one_smul y := by rw [twoSidedQuot_smul, C_one, TwoSidedIdeal.Quotient.mk_one, one_mul]
  mul_smul a b y := by
    rw [twoSidedQuot_smul, twoSidedQuot_smul, twoSidedQuot_smul, C_mul, map_mul, mul_assoc]
  smul_zero b := by rw [twoSidedQuot_smul, mul_zero]
  smul_add b x y := by simp only [twoSidedQuot_smul, mul_add]
  add_smul a b y := by simp only [twoSidedQuot_smul, map_add, add_mul]
  zero_smul y := by rw [twoSidedQuot_smul, map_zero, map_zero, zero_mul]

/-- For any two-sided ideal $I$ with `I.asIdeal = Ideal.span {modulusPoly σ a}`, sending $v$ to
$\overline{\vec{v}(x)}$ gives an $F$-linear isomorphism `(Fin n → F) ≃ₗ[F] (SkewPoly σ ⧸ I)`. -/
def vecToTwoSidedQuotEquivOfAsIdealEq {n : ℕ} [NeZero n] (a : Fin n → F)
    {I : TwoSidedIdeal (SkewPoly σ)}
    (hI : I.asIdeal = Ideal.span ({modulusPoly σ a} : Set (SkewPoly σ))) :
    (Fin n → F) ≃ₗ[F] (SkewPoly σ ⧸ I) :=
  LinearEquiv.ofBijective
    { toFun := fun v ↦ TwoSidedIdeal.Quotient.mk I (vecToSkewPoly σ v)
      map_add' := fun u v ↦ by rw [vecToSkewPoly_add, map_add]
      map_smul' := fun b u ↦ by
        rw [RingHom.id_apply, twoSidedQuot_smul, vecToSkewPoly_smul, map_mul] }
    ⟨by
      rw [injective_iff_map_eq_zero]; intro v hv
      change TwoSidedIdeal.Quotient.mk I (vecToSkewPoly σ v) = 0 at hv
      rw [TwoSidedIdeal.Quotient.eq_zero_iff_mem, ← TwoSidedIdeal.mem_asIdeal, hI,
        ← Submodule.Quotient.mk_eq_zero, ← vecToQuotEquiv_apply] at hv
      exact (vecToQuotEquiv σ a).injective (hv.trans (map_zero _).symm),
     fun y ↦ TwoSidedIdeal.Quotient.induction_on y fun p ↦ by
      obtain ⟨v, hv⟩ := (vecToQuotEquiv σ a).surjective (Submodule.Quotient.mk p)
      rw [vecToQuotEquiv_apply, Submodule.Quotient.eq, ← hI, TwoSidedIdeal.mem_asIdeal,
        ← TwoSidedIdeal.Quotient.eq] at hv
      exact ⟨v, hv⟩⟩
@[simp, grind =] theorem vecToTwoSidedQuotEquivOfAsIdealEq_apply {n : ℕ} [NeZero n] (a : Fin n → F)
    {I : TwoSidedIdeal (SkewPoly σ)}
    (hI : I.asIdeal = Ideal.span ({modulusPoly σ a} : Set (SkewPoly σ))) (v : Fin n → F) :
    vecToTwoSidedQuotEquivOfAsIdealEq σ a hI v =
      TwoSidedIdeal.Quotient.mk I (vecToSkewPoly σ v) := by
  delta vecToTwoSidedQuotEquivOfAsIdealEq; rfl

/-- Canonical $F$-linear isomorphism $F^n \simeq_F F[x; \sigma] / \langle f(x) \rangle$ for central
$f(x) = x^n - \vec{a}(x)$. -/
def vecToTwoSidedQuotEquiv {n : ℕ} [NeZero n] (a : Fin n → F)
    (hf : modulusPoly σ a ∈ Subring.center (SkewPoly σ)) :
    (Fin n → F) ≃ₗ[F] (SkewPoly σ ⧸ TwoSidedIdeal.span ({modulusPoly σ a} : Set (SkewPoly σ))) :=
  vecToTwoSidedQuotEquivOfAsIdealEq σ a (asIdeal_twoSidedIdeal_span_singleton_of_mem_center hf)
@[simp, grind =] theorem vecToTwoSidedQuotEquiv_apply {n : ℕ} [NeZero n] (a : Fin n → F)
    (hf : modulusPoly σ a ∈ Subring.center (SkewPoly σ)) (v : Fin n → F) :
    vecToTwoSidedQuotEquiv σ a hf v = TwoSidedIdeal.Quotient.mk
      (TwoSidedIdeal.span ({modulusPoly σ a} : Set (SkewPoly σ))) (vecToSkewPoly σ v) := by
  simp [vecToTwoSidedQuotEquiv]

private theorem isRightSkewPolycyclicCode_iff_mul_mem_of_asIdealEq {n : ℕ} [NeZero n]
    (a : Fin n → F) {I : TwoSidedIdeal (SkewPoly σ)}
    (hI : I.asIdeal = Ideal.span ({modulusPoly σ a} : Set (SkewPoly σ)))
    (C : Submodule F (Fin n → F)) :
    IsRightSkewPolycyclicCode σ a C ↔ ∀ (r : SkewPoly σ ⧸ I),
      ∀ y ∈ C.map (vecToTwoSidedQuotEquivOfAsIdealEq σ a hI).toLinearMap,
        r * y ∈ C.map (vecToTwoSidedQuotEquivOfAsIdealEq σ a hI).toLinearMap := by
  set Φ := vecToTwoSidedQuotEquivOfAsIdealEq σ a hI
  have hXshift : ∀ c : Fin n → F,
      TwoSidedIdeal.Quotient.mk I X * Φ c = Φ (rightSkewPolycyclicShift σ a c) := fun c ↦ by
    have hmod0 : TwoSidedIdeal.Quotient.mk I (modulusPoly σ a) = 0 :=
      TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr
        (TwoSidedIdeal.mem_asIdeal.mp (hI ▸ Ideal.mem_span_singleton_self (modulusPoly σ a)))
    rw [vecToTwoSidedQuotEquivOfAsIdealEq_apply, vecToTwoSidedQuotEquivOfAsIdealEq_apply,
      ← map_mul, X_mul_vecToSkewPoly σ a c, map_add, map_mul, hmod0, mul_zero, add_zero]
  constructor
  · intro hC r; refine TwoSidedIdeal.Quotient.induction_on r fun p ↦ ?_
    induction p using induction_on with
    | zero => intro y _; rw [map_zero, zero_mul]; exact Submodule.zero_mem _
    | add m b q hm _ ih =>
      clear hm; intro y hy; rw [map_add, add_mul]; refine Submodule.add_mem _ ?_ (ih y hy)
      rw [← C_mul_X_pow_eq_monomial, map_mul, mul_assoc, ← twoSidedQuot_smul]
      refine (C.map Φ.toLinearMap).smul_mem b ?_
      induction m with
      | zero => rw [pow_zero, TwoSidedIdeal.Quotient.mk_one, one_mul]; exact hy
      | succ k ihk =>
        rw [pow_succ', map_mul, mul_assoc]
        obtain ⟨c, hcC, hcy⟩ := Submodule.mem_map.mp ihk
        rw [LinearEquiv.coe_toLinearMap] at hcy
        exact ⟨rightSkewPolycyclicShift σ a c, hC c hcC, by
          rw [LinearEquiv.coe_toLinearMap, ← hXshift c, hcy]⟩
  · intro hmul c hcC
    have hx := hmul (TwoSidedIdeal.Quotient.mk I X) (Φ c) (Submodule.mem_map_of_mem hcC)
    rw [hXshift c] at hx; obtain ⟨c', hc'C, hc'eq⟩ := Submodule.mem_map.mp hx
    exact Φ.injective hc'eq ▸ hc'C

private theorem mul_mem_iff_exists_leftIdeal {I : TwoSidedIdeal (SkewPoly σ)} {n : ℕ}
    (Φ : (Fin n → F) ≃ₗ[F] (SkewPoly σ ⧸ I)) (C : Submodule F (Fin n → F)) :
    (∀ (r : SkewPoly σ ⧸ I), ∀ y ∈ C.map Φ.toLinearMap, r * y ∈ C.map Φ.toLinearMap) ↔
      ∃ J : Ideal (SkewPoly σ ⧸ I),
        (Φ : (Fin n → F) → (SkewPoly σ ⧸ I)) '' (C : Set (Fin n → F)) =
          (J : Set (SkewPoly σ ⧸ I)) := by
  have himg : (Φ : (Fin n → F) → (SkewPoly σ ⧸ I)) '' (C : Set (Fin n → F)) =
      (C.map Φ.toLinearMap : Set (SkewPoly σ ⧸ I)) := by
    rw [← LinearEquiv.coe_toLinearMap]; exact (Submodule.map_coe Φ.toLinearMap C).symm
  refine ⟨fun hmul ↦ ⟨{
      carrier := C.map Φ.toLinearMap
      add_mem' := (C.map Φ.toLinearMap).add_mem
      zero_mem' := (C.map Φ.toLinearMap).zero_mem
      smul_mem' := fun r {_} hy ↦ hmul r _ hy }, himg⟩,
    fun ⟨J, hJ⟩ r y hy ↦ ?_⟩
  have hMJ := Set.ext_iff.mp (himg.symm.trans hJ)
  exact (hMJ (r * y)).mpr (J.smul_mem r ((hMJ y).mp hy))

/-- For central $f(x) = x^n - \vec{a}(x)$, $C \subseteq F^n$ is right skew polycyclic iff its image
in $F[x; \sigma] / \langle f(x) \rangle$ is closed under left multiplication. -/
theorem isRightSkewPolycyclicCode_iff_mul_mem_twoSidedQuot {n : ℕ} [NeZero n] (a : Fin n → F)
    (hf : modulusPoly σ a ∈ Subring.center (SkewPoly σ)) (C : Submodule F (Fin n → F)) :
    IsRightSkewPolycyclicCode σ a C ↔
      ∀ (r : SkewPoly σ ⧸ TwoSidedIdeal.span ({modulusPoly σ a} : Set (SkewPoly σ))),
        ∀ x ∈ C.map (vecToTwoSidedQuotEquiv σ a hf).toLinearMap,
          r * x ∈ C.map (vecToTwoSidedQuotEquiv σ a hf).toLinearMap :=
  isRightSkewPolycyclicCode_iff_mul_mem_of_asIdealEq σ a
    (asIdeal_twoSidedIdeal_span_singleton_of_mem_center hf) C

/-- When $\sigma$ has order $\mu$, $\mu \mid n$, and $\vec{a} \in \mathcal{A}_\sigma$, $C$ is right
skew polycyclic iff its image under `vecToTwoSidedQuotEquiv` is a left ideal. -/
theorem isRightSkewPolycyclicCode_iff_exists_leftIdeal_twoSidedQuot {μ n : ℕ} [NeZero n]
    (hord : ∀ i : ℕ, (∀ b : F, (σ : F → F)^[i] b = b) ↔ μ ∣ i) (hn : μ ∣ n) {a : Fin n → F}
    (ha : a ∈ centralPolycyclicVecs σ μ n) (C : Submodule F (Fin n → F)) :
    IsRightSkewPolycyclicCode σ a C ↔
      ∃ J : Ideal (SkewPoly σ ⧸ TwoSidedIdeal.span ({modulusPoly σ a} : Set (SkewPoly σ))),
        (vecToTwoSidedQuotEquiv σ a
          (modulusPoly_mem_center_of_mem_centralPolycyclicVecs σ hord hn ha)) ''
          (C : Set (Fin n → F)) =
          (J : Set (SkewPoly σ ⧸ TwoSidedIdeal.span ({modulusPoly σ a} : Set (SkewPoly σ)))) :=
  (isRightSkewPolycyclicCode_iff_mul_mem_twoSidedQuot σ a
    (modulusPoly_mem_center_of_mem_centralPolycyclicVecs σ hord hn ha) C).trans
    (mul_mem_iff_exists_leftIdeal σ _ C)

/-- Bijection between right skew $(\sigma, \vec{a})$-polycyclic codes of length $n$ and left ideals
of $F[x; \sigma] / \langle x^n - \vec{a}(x) \rangle$ when $x^n - \vec{a}(x)$ is central. -/
def skewPolycyclicCodeEquivLeftIdealTwoSidedQuot {n : ℕ} [NeZero n] (a : Fin n → F)
    (hf : modulusPoly σ a ∈ Subring.center (SkewPoly σ)) :
    {C : Submodule F (Fin n → F) // IsRightSkewPolycyclicCode σ a C} ≃
      Ideal (SkewPoly σ ⧸ TwoSidedIdeal.span ({modulusPoly σ a} : Set (SkewPoly σ))) where
  toFun C :=
    { carrier := C.1.map (vecToTwoSidedQuotEquiv σ a hf).toLinearMap
      add_mem' := (C.1.map (vecToTwoSidedQuotEquiv σ a hf).toLinearMap).add_mem
      zero_mem' := (C.1.map (vecToTwoSidedQuotEquiv σ a hf).toLinearMap).zero_mem
      smul_mem' := fun r {_} hx ↦
        (isRightSkewPolycyclicCode_iff_mul_mem_twoSidedQuot σ a hf C.1).mp C.2 r _ hx }
  invFun J :=
    let I := TwoSidedIdeal.span ({modulusPoly σ a} : Set (SkewPoly σ))
    let Φ := vecToTwoSidedQuotEquiv σ a hf
    let M : Submodule F (SkewPoly σ ⧸ I) :=
      { carrier := J, add_mem' := J.add_mem, zero_mem' := J.zero_mem,
        smul_mem' := fun b {_} hy ↦ by
          rw [twoSidedQuot_smul]; exact J.smul_mem (TwoSidedIdeal.Quotient.mk I (C b)) hy }
    ⟨M.comap Φ.toLinearMap, (isRightSkewPolycyclicCode_iff_mul_mem_twoSidedQuot σ a hf _).mpr
      fun r _ hx ↦ by
        rw [Submodule.map_comap_eq_of_surjective Φ.surjective] at hx ⊢; exact J.smul_mem r hx⟩
  left_inv C := Subtype.ext <| by
    ext c; change vecToTwoSidedQuotEquiv σ a hf c ∈
      C.1.map (vecToTwoSidedQuotEquiv σ a hf).toLinearMap ↔ c ∈ C.1
    exact ⟨fun ⟨c', hc', h⟩ ↦ (vecToTwoSidedQuotEquiv σ a hf).injective h ▸ hc',
      fun hc ↦ Submodule.mem_map_of_mem hc⟩
  right_inv J := by
    ext y; change y ∈ (Submodule.comap (vecToTwoSidedQuotEquiv σ a hf).toLinearMap
      { carrier := J, add_mem' := J.add_mem, zero_mem' := J.zero_mem, smul_mem' := _ }).map
      (vecToTwoSidedQuotEquiv σ a hf).toLinearMap ↔ y ∈ J
    rw [Submodule.map_comap_eq_of_surjective (vecToTwoSidedQuotEquiv σ a hf).surjective]; rfl
@[simp] theorem coe_skewPolycyclicCodeEquivLeftIdealTwoSidedQuot_apply {n : ℕ} [NeZero n]
    (a : Fin n → F) (hf : modulusPoly σ a ∈ Subring.center (SkewPoly σ))
    (C : {C : Submodule F (Fin n → F) // IsRightSkewPolycyclicCode σ a C}) :
    (skewPolycyclicCodeEquivLeftIdealTwoSidedQuot σ a hf C : Set _) =
      (vecToTwoSidedQuotEquiv σ a hf) '' (C.1 : Set (Fin n → F)) := by
  change SetLike.coe (C.1.map (vecToTwoSidedQuotEquiv σ a hf).toLinearMap) = _
  rw [Submodule.map_coe, LinearEquiv.coe_toLinearMap]

/-- When $0 < \ell < n$, $\mu \mid \ell$, $\mu \mid n$, and $a_0, a_\ell \in F^\sigma$, the
trinomial modulus $x^n - a_\ell x^\ell - a_0$ lies in $Z(F[x; \sigma])$. -/
theorem trinomialModulus_mem_center {μ n ℓ : ℕ}
    (hord : ∀ i : ℕ, (∀ b : F, (σ : F → F)^[i] b = b) ↔ μ ∣ i) (h0 : 0 < ℓ) (hℓ : ℓ < n)
    (hμℓ : μ ∣ ℓ) (hμn : μ ∣ n) {a₀ aℓ : F} (ha₀ : σ a₀ = a₀) (haℓ : σ aℓ = aℓ) :
    trinomialModulus σ n ℓ a₀ aℓ ∈ Subring.center (SkewPoly σ) := by
  rw [← modulusPoly_trinomialVec σ h0 hℓ]
  refine modulusPoly_mem_center_of_mem_centralPolycyclicVecs σ hord hμn fun i hi ↦ ?_
  dsimp [trinomialVec] at hi ⊢; split_ifs at hi ⊢ with hi0 hiℓ
  · exact ⟨ha₀, hi0 ▸ dvd_zero μ⟩
  · exact ⟨haℓ, hiℓ ▸ hμℓ⟩
  · exact (hi rfl).elim

/-- Underlying left ideal of `TwoSidedIdeal.span {trinomialModulus σ n ℓ a₀ aℓ}` for central
trinomial parameters. -/
theorem asIdeal_twoSidedIdeal_trinomialModulus {μ n ℓ : ℕ}
    (hord : ∀ i : ℕ, (∀ b : F, (σ : F → F)^[i] b = b) ↔ μ ∣ i) (h0 : 0 < ℓ) (hℓ : ℓ < n)
    (hμℓ : μ ∣ ℓ) (hμn : μ ∣ n) {a₀ aℓ : F} (hσ₀ : σ a₀ = a₀) (hσℓ : σ aℓ = aℓ) :
    (TwoSidedIdeal.span ({trinomialModulus σ n ℓ a₀ aℓ} : Set (SkewPoly σ))).asIdeal =
      Ideal.span ({modulusPoly σ (trinomialVec n ℓ a₀ aℓ)} : Set (SkewPoly σ)) := by
  rw [modulusPoly_trinomialVec σ h0 hℓ]
  exact asIdeal_twoSidedIdeal_span_singleton_of_mem_center
    (trinomialModulus_mem_center σ hord h0 hℓ hμℓ hμn hσ₀ hσℓ)

/-- Canonical $F$-linear isomorphism $F^n \simeq_F F[x; \sigma] / \langle x^n - a_\ell x^\ell - a_0
\rangle$ for a central skew trinomial modulus. -/
def vecToTrinomialTwoSidedQuotEquiv {μ n ℓ : ℕ}
    (hord : ∀ i : ℕ, (∀ b : F, (σ : F → F)^[i] b = b) ↔ μ ∣ i) (h0 : 0 < ℓ) (hℓ : ℓ < n)
    (hμℓ : μ ∣ ℓ) (hμn : μ ∣ n) {a₀ aℓ : F} (hσ₀ : σ a₀ = a₀) (hσℓ : σ aℓ = aℓ) :
    (Fin n → F) ≃ₗ[F]
      (SkewPoly σ ⧸ TwoSidedIdeal.span ({trinomialModulus σ n ℓ a₀ aℓ} : Set (SkewPoly σ))) :=
  let _ : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  vecToTwoSidedQuotEquivOfAsIdealEq σ (trinomialVec n ℓ a₀ aℓ)
    (asIdeal_twoSidedIdeal_trinomialModulus σ hord h0 hℓ hμℓ hμn hσ₀ hσℓ)
@[simp, grind =] theorem vecToTrinomialTwoSidedQuotEquiv_apply {μ n ℓ : ℕ}
    (hord : ∀ i : ℕ, (∀ b : F, (σ : F → F)^[i] b = b) ↔ μ ∣ i) (h0 : 0 < ℓ) (hℓ : ℓ < n)
    (hμℓ : μ ∣ ℓ) (hμn : μ ∣ n) {a₀ aℓ : F} (hσ₀ : σ a₀ = a₀) (hσℓ : σ aℓ = aℓ) (v : Fin n → F) :
    vecToTrinomialTwoSidedQuotEquiv σ hord h0 hℓ hμℓ hμn hσ₀ hσℓ v =
      TwoSidedIdeal.Quotient.mk
        (TwoSidedIdeal.span ({trinomialModulus σ n ℓ a₀ aℓ} : Set (SkewPoly σ)))
        (vecToSkewPoly σ v) := by simp [vecToTrinomialTwoSidedQuotEquiv]

/-- For $0 < \ell < n$ with $\mu \mid \ell$, $\mu \mid n$, and $a_0, a_\ell \in F^\sigma \setminus
\{0\}$, $C \subseteq F^n$ is a right skew $(\ell, \sigma)$-trinomial code iff its image under
`vecToTrinomialTwoSidedQuotEquiv` is a left ideal. -/
theorem isRightSkewTrinomialCode_iff_exists_leftIdeal_twoSidedQuot {μ n ℓ : ℕ}
    (hord : ∀ i : ℕ, (∀ b : F, (σ : F → F)^[i] b = b) ↔ μ ∣ i) (h0 : 0 < ℓ) (hℓ : ℓ < n)
    (hμℓ : μ ∣ ℓ) (hμn : μ ∣ n) {a₀ aℓ : F} (ha₀ : a₀ ≠ 0) (haℓ : aℓ ≠ 0) (hσ₀ : σ a₀ = a₀)
    (hσℓ : σ aℓ = aℓ) (C : Submodule F (Fin n → F)) :
    IsRightSkewTrinomialCode σ ℓ a₀ aℓ C ↔
      ∃ J : Ideal (SkewPoly σ ⧸
          TwoSidedIdeal.span ({trinomialModulus σ n ℓ a₀ aℓ} : Set (SkewPoly σ))),
        (vecToTrinomialTwoSidedQuotEquiv σ hord h0 hℓ hμℓ hμn hσ₀ hσℓ) '' (C : Set (Fin n → F)) =
          (J : Set (SkewPoly σ ⧸
            TwoSidedIdeal.span ({trinomialModulus σ n ℓ a₀ aℓ} : Set (SkewPoly σ)))) := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  have hiff := (isRightSkewPolycyclicCode_iff_mul_mem_of_asIdealEq σ (trinomialVec n ℓ a₀ aℓ)
    (asIdeal_twoSidedIdeal_trinomialModulus σ hord h0 hℓ hμℓ hμn hσ₀ hσℓ) C).trans
    (mul_mem_iff_exists_leftIdeal σ _ C)
  rw [isRightSkewTrinomialCode_def]
  exact ⟨fun ⟨_, _, _, _, hC⟩ ↦ hiff.mp hC, fun hJ ↦ ⟨h0, hℓ, ha₀, haℓ, hiff.mpr hJ⟩⟩

end SubmoduleRealizationAndCenter

end Papers.arxiv_2507_17571
