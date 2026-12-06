module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.CliffordAlgebra.BerezinIntegral
public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Grassmann Algebra, Berezin Gaussian Determinants, and Pfaffian Integrals

Formalization of the Grassmann algebra and Berezin Gaussian integral foundations in Section 5
(`chapter:5`, lines 2989–3136 and 3704–3737) of "Ising 100: review of solutions"
(`arXiv:2504.09661v1`), built directly on `CliffordAlgebra.berezinIntegral` at the zero quadratic
form and `Matrix.IsAlternating.pfaffian`.

## Main declarations
- `GrassmannAlg`, `grassmannGen`, `grassmannInt`, `grassmannExp`, `grassmannX`, `grassmannY`,
  `grassmannMap`: complex Grassmann algebra, Berezin top-degree integral, nilpotent exponential,
  and functorial linear maps.
- `grassmann_ι_sq`, `grassmann_ι_anticomm`, `grassmannGen_sq`, `grassmannGen_anticomm`,
  `grassmann_even_commute`, `even_grassmann_comm`, `grassmannInt_grassmannMap`,
  `grassmannInt_basis_change`:
  anticommutation, centrality of even elements, single- and two-variable Berezin evaluations, and
  linear change-of-variables Jacobian rules.
- `grassmannExp_sum_eq_prod`, `grassmannInt_unit_gaussian`, `grassmannInt_gaussian_eq_det`,
  `grassmannInt_prod_eq_det`, `grassmannInt_diag_gaussian`, `grassmannInt_diag_prod`:
  exact diagonal and general $n \times n$ Berezin Gaussian determinant theorems.
- `pfaffianAction`, `grassmannInt_pfaffian`, `grassmannInt_pfaffian_sq_eq_det`,
  `doubling_jacobian_inv_det`, `pfaffian_doubling_split`:
  exact Berezin Pfaffian Gaussian integral for alternating $2m \times 2m$ matrices and complex
  doubling identity.

## Source correspondence
- Section 5 (`chapter:5`, lines 2989–3136, 3704–3737) of `arXiv:2504.09661v1`.

## Formalization notes
Section 5 compiled-source discrepancies are documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_09661

open Real Complex
open scoped Matrix

/-! ### 1. Grassmann Algebra, Berezin Integration & Jacobian Rules -/

/-- The complex Grassmann (exterior) algebra on `N` generators, realized as the canonical
`CliffordAlgebra` at the zero quadratic form on `Fin N → ℂ`. -/
abbrev GrassmannAlg (N : ℕ) : Type :=
  CliffordAlgebra (0 : QuadraticForm ℂ (Fin N → ℂ))

/-- The `i`-th canonical Grassmann generator $\eta_i \in \Lambda(\mathbb{C}^N)$. -/
@[expose] noncomputable def grassmannGen {N : ℕ} (i : Fin N) : GrassmannAlg N :=
  CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) (Pi.single i 1)

/-- Definitional formula for `grassmannGen`. -/
theorem grassmannGen_def {N : ℕ} (i : Fin N) :
    grassmannGen i = CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) (Pi.single i 1) := by
  rfl

/-- The canonical Berezin top-degree integral $\int d\eta_1 \cdots d\eta_N : \Lambda(\mathbb{C}^N)
\to \mathbb{C}$ built on `CliffordAlgebra.berezinIntegral` with the standard basis of `Fin N → ℂ`.
-/
@[expose] noncomputable def grassmannInt (N : ℕ) : GrassmannAlg N →ₗ[ℂ] ℂ :=
  CliffordAlgebra.berezinIntegral (0 : QuadraticForm ℂ (Fin N → ℂ)) (Pi.basisFun ℂ (Fin N))

/-- Definitional formula for `grassmannInt`. -/
theorem grassmannInt_def (N : ℕ) :
    grassmannInt N =
      CliffordAlgebra.berezinIntegral (0 : QuadraticForm ℂ (Fin N → ℂ))
        (Pi.basisFun ℂ (Fin N)) := by
  rfl

/-- Pointwise evaluation formula for `grassmannInt`. -/
theorem grassmannInt_apply (N : ℕ) (x : GrassmannAlg N) :
    grassmannInt N x =
      CliffordAlgebra.berezinIntegral (0 : QuadraticForm ℂ (Fin N → ℂ))
        (Pi.basisFun ℂ (Fin N)) x := by
  rfl

/-- The truncated Grassmann exponential $\exp_m(a) = \sum_{k=0}^m \frac{1}{k!} a^k$, which is exact
for every nilpotent element with $a^{m+1} = 0$ (in particular every even quadratic action on $2m$
generators). -/
noncomputable def grassmannExp {N : ℕ} (m : ℕ) (a : GrassmannAlg N) : GrassmannAlg N :=
  ∑ k ∈ Finset.range (m + 1), ((Nat.factorial k : ℂ)⁻¹) • a ^ k

/-- Definitional formula for `grassmannExp`. -/
theorem grassmannExp_def {N : ℕ} (m : ℕ) (a : GrassmannAlg N) :
    grassmannExp m a = ∑ k ∈ Finset.range (m + 1), ((Nat.factorial k : ℂ)⁻¹) • a ^ k := by
  rfl

/-- Degree-0 Grassmann exponential equals `1`. -/
@[simp]
theorem grassmannExp_zero {N : ℕ} (a : GrassmannAlg N) : grassmannExp 0 a = 1 := by
  simp [grassmannExp_def]

/-- Degree-1 Grassmann exponential equals `1 + a`. -/
@[simp]
theorem grassmannExp_one {N : ℕ} (a : GrassmannAlg N) : grassmannExp 1 a = 1 + a := by
  simp [grassmannExp_def, Finset.sum_range_succ]

/-- Degree-2 Grassmann exponential equals `1 + a + (1 / 2) • a ^ 2`. -/
theorem grassmannExp_two {N : ℕ} (a : GrassmannAlg N) :
    grassmannExp 2 a = 1 + a + (2 : ℂ)⁻¹ • a ^ 2 := by
  simp [grassmannExp_def, Finset.sum_range_succ, Nat.factorial]

/-- First generator $x_i = \eta_{2i}$ in the interleaved $2n$-generator pairing. -/
@[expose] noncomputable def grassmannX {n : ℕ} (i : Fin n) : GrassmannAlg (2 * n) :=
  grassmannGen ⟨2 * i.val, by omega⟩

/-- Second generator $y_i = \eta_{2i+1}$ in the interleaved $2n$-generator pairing. -/
@[expose] noncomputable def grassmannY {n : ℕ} (i : Fin n) : GrassmannAlg (2 * n) :=
  grassmannGen ⟨2 * i.val + 1, by omega⟩

/-- Definitional formula for `grassmannX`. -/
theorem grassmannX_def {n : ℕ} (i : Fin n) :
    grassmannX i = grassmannGen ⟨2 * i.val, by omega⟩ := by
  rfl

/-- Definitional formula for `grassmannY`. -/
theorem grassmannY_def {n : ℕ} (i : Fin n) :
    grassmannY i = grassmannGen ⟨2 * i.val + 1, by omega⟩ := by
  rfl

/-- Every vector image in `GrassmannAlg N` squares to zero. -/
theorem grassmann_ι_sq {N : ℕ} (v : Fin N → ℂ) :
    CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) v *
      CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) v = 0 := by
  simp [CliffordAlgebra.ι_sq_scalar]

/-- Any two vector images in `GrassmannAlg N` anticommute. -/
theorem grassmann_ι_anticomm {N : ℕ} (u v : Fin N → ℂ) :
    CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u *
      CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) v =
    -(CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) v *
      CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := (0 : QuadraticForm ℂ (Fin N → ℂ))) u v
  simp only [QuadraticMap.polar, zero_apply, sub_self, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Every Grassmann generator squares to zero: $\eta_i^2 = 0$ (eq. 3001). -/
@[simp]
theorem grassmannGen_sq {N : ℕ} (i : Fin N) : grassmannGen i * grassmannGen i = 0 :=
  grassmann_ι_sq (Pi.single i 1)

/-- Grassmann generators anticommute: $\eta_i \eta_j = -\eta_j \eta_i$. -/
theorem grassmannGen_anticomm {N : ℕ} (i j : Fin N) :
    grassmannGen i * grassmannGen j = -(grassmannGen j * grassmannGen i) :=
  grassmann_ι_anticomm (Pi.single i 1) (Pi.single j 1)

private lemma grassmann_pair_commute_ι {N : ℕ} (u v w : Fin N → ℂ) :
    Commute
      (CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u *
        CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) v)
      (CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) w) := by
  change (CliffordAlgebra.ι 0 u * CliffordAlgebra.ι 0 v) * CliffordAlgebra.ι 0 w =
    CliffordAlgebra.ι 0 w * (CliffordAlgebra.ι 0 u * CliffordAlgebra.ι 0 v)
  rw [mul_assoc, grassmann_ι_anticomm v w, mul_neg, ← mul_assoc, grassmann_ι_anticomm u w,
    neg_mul, neg_neg, mul_assoc]

private lemma grassmann_pair_commute {N : ℕ} (u v : Fin N → ℂ) (z : GrassmannAlg N) :
    Commute
      (CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u *
        CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) v) z := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => exact (Algebra.commutes r _).symm
  | add x y hx hy => exact hx.add_right hy
  | ι_mul x w hx => exact (grassmann_pair_commute_ι u v w).mul_right hx

/-- Every even Grassmann element lies in the center of `GrassmannAlg N`. -/
theorem grassmann_even_commute {N : ℕ} {a : GrassmannAlg N}
    (ha : a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Fin N → ℂ)) 0)
    (z : GrassmannAlg N) : Commute a z := by
  induction a, ha using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    obtain ⟨r, rfl⟩ := CliffordAlgebra.exists_algebraMap_of_mem_range_ι_pow_zero hv
    exact Algebra.commutes r z
  | add x y _ _ hx hy => exact hx.add_left hy
  | ι_mul_ι_mul u v x _ hx => exact (grassmann_pair_commute u v z).mul_left hx

/-- Every product of two Grassmann generators commutes with every element of `GrassmannAlg N`
(eq. 3291). -/
theorem even_grassmann_comm {N : ℕ} (i j : Fin N) (z : GrassmannAlg N) :
    Commute (grassmannGen i * grassmannGen j) z :=
  grassmann_pair_commute (Pi.single i 1) (Pi.single j 1) z

/-- Single-generator Berezin integral $\int d\eta\,\eta = 1$ (eq. 3026). -/
@[simp]
theorem grassmannInt_fin_one_gen : grassmannInt 1 (grassmannGen 0) = 1 :=
  (CliffordAlgebra.berezinIntegral_fin_one_witness (0 : QuadraticForm ℂ (Fin 1 → ℂ))).1

/-- Single-generator Berezin integral $\int d\eta\,1 = 0$ (eq. 3026). -/
@[simp]
theorem grassmannInt_fin_one_one : grassmannInt 1 1 = 0 :=
  (CliffordAlgebra.berezinIntegral_fin_one_witness (0 : QuadraticForm ℂ (Fin 1 → ℂ))).2.1

/-- Two-generator Berezin integral $\int d\eta_1 d\eta_2\,\eta_1\eta_2 = 1$ (eq. 3034). -/
@[simp]
theorem grassmannInt_fin_two_pair : grassmannInt 2 (grassmannGen 0 * grassmannGen 1) = 1 :=
  (CliffordAlgebra.berezinIntegral_fin_two_swap (0 : QuadraticForm ℂ (Fin 2 → ℂ))).1

/-- Swapped two-generator Berezin integral $\int d\eta_1 d\eta_2\,\eta_2\eta_1 = -1$ (eq. 3037). -/
@[simp]
theorem grassmannInt_fin_two_swap : grassmannInt 2 (grassmannGen 1 * grassmannGen 0) = -1 :=
  (CliffordAlgebra.berezinIntegral_fin_two_swap (0 : QuadraticForm ℂ (Fin 2 → ℂ))).2

/-- Two-generator Berezin Gaussian integral $\int d\eta_1 d\eta_2\,e^{\lambda \eta_1 \eta_2} =
\lambda$ (eq. 3040). -/
theorem grassmannInt_fin_two_exp (lam : ℂ) :
    grassmannInt 2 (grassmannExp 1 (lam • (grassmannGen 0 * grassmannGen 1))) = lam := by
  have h1 : grassmannInt 2 1 = 0 :=
    CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration _ _ (by omega : 0 < 2)
      (CliffordAlgebra.algebraMap_mem_filtration _ 1 0)
  simp [h1]

/-- Swapped two-generator Berezin Gaussian integral $\int d\eta_1 d\eta_2\,e^{\lambda \eta_2 \eta_1}
= -\lambda$ (eq. 3037 at $\lambda = 1$). -/
theorem grassmannInt_fin_two_exp_swap (lam : ℂ) :
    grassmannInt 2 (grassmannExp 1 (lam • (grassmannGen 1 * grassmannGen 0))) = -lam := by
  have h1 : grassmannInt 2 1 = 0 :=
    CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration _ _ (by omega : 0 < 2)
      (CliffordAlgebra.algebraMap_mem_filtration _ 1 0)
  simp [h1]

/-- One-variable quadratic Berezin Gaussian integral vanishes identically:
$\int d\eta\,e^{-a \eta^2} = 0$ (eq. 3073). -/
theorem grassmannInt_fin_one_exp_sq (a : ℂ) :
    grassmannInt 1 (grassmannExp 1 ((-a) • (grassmannGen 0 * grassmannGen 0))) = 0 := by
  simp

/-- Functorial algebra homomorphism on `GrassmannAlg` induced by any linear map
`f : (Fin N → ℂ) →ₗ[ℂ] (Fin M → ℂ)`. -/
noncomputable def grassmannMap {N M : ℕ} (f : (Fin N → ℂ) →ₗ[ℂ] (Fin M → ℂ)) :
    GrassmannAlg N →ₐ[ℂ] GrassmannAlg M :=
  CliffordAlgebra.map ⟨f, fun _ ↦ rfl⟩

/-- Action of `grassmannMap` on a vector image `ι 0 v`. -/
@[simp]
theorem grassmannMap_ι {N M : ℕ} (f : (Fin N → ℂ) →ₗ[ℂ] (Fin M → ℂ)) (v : Fin N → ℂ) :
    grassmannMap f (CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) v) =
      CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin M → ℂ)) (f v) :=
  CliffordAlgebra.map_apply_ι _ v

/-- Action of `grassmannMap` on a canonical generator `grassmannGen i`. -/
@[simp]
theorem grassmannMap_gen {N M : ℕ} (f : (Fin N → ℂ) →ₗ[ℂ] (Fin M → ℂ)) (i : Fin N) :
    grassmannMap f (grassmannGen i) =
      CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin M → ℂ)) (f (Pi.single i 1)) :=
  grassmannMap_ι f (Pi.single i 1)

/-- Linear change-of-variables Jacobian rule for Berezin integration:
$\int d\boldsymbol{x}\,g(f(\boldsymbol{x})) = \det(f) \int d\boldsymbol{x}\,g(\boldsymbol{x})$
for every linear endomorphism `f` (eqs. 3054, 3059). -/
theorem grassmannInt_grassmannMap {N : ℕ} (f : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (x : GrassmannAlg N) :
    grassmannInt N (grassmannMap f x) = LinearMap.det f * grassmannInt N x := by
  let b := Pi.basisFun ℂ (Fin N)
  let Q : QuadraticForm ℂ (Fin N → ℂ) := 0
  have hker : CliffordAlgebra.filtration Q N ≤
      LinearMap.ker (grassmannInt N ∘ₗ (grassmannMap f).toLinearMap -
        LinearMap.det f • grassmannInt N) := by
    refine (CliffordAlgebra.filtration_le_iff Q).mpr fun l hl ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]
    have hmap : grassmannMap f (l.map (CliffordAlgebra.ι Q)).prod =
        ((l.map f).map (CliffordAlgebra.ι Q)).prod := by
      rw [map_list_prod, List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun v _ ↦ grassmannMap_ι f v
    rcases lt_or_eq_of_le hl with hlt | heq
    · have h1 : grassmannInt N (grassmannMap f (l.map (CliffordAlgebra.ι Q)).prod) = 0 := by
        rw [hmap]
        exact CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration Q b hlt
          (CliffordAlgebra.prod_map_ι_mem_filtration Q (by simp))
      have h2 : grassmannInt N (l.map (CliffordAlgebra.ι Q)).prod = 0 :=
        CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration Q b hlt
          (CliffordAlgebra.prod_map_ι_mem_filtration Q le_rfl)
      rw [h1, h2, mul_zero]
    · let v : Fin N → (Fin N → ℂ) := fun i ↦ l.get (Fin.cast heq.symm i)
      have hlv : l = List.ofFn v :=
        List.ext_getElem (by simp [heq]) fun i _ _ ↦ by simp [v]
      rw [hmap, hlv, List.map_ofFn, List.map_ofFn, List.map_ofFn]
      change CliffordAlgebra.berezinIntegral Q b
          (List.ofFn (CliffordAlgebra.ι Q ∘ (f ∘ v))).prod =
        LinearMap.det f *
          CliffordAlgebra.berezinIntegral Q b (List.ofFn (CliffordAlgebra.ι Q ∘ v)).prod
      rw [CliffordAlgebra.berezinIntegral_ofFn_ι, CliffordAlgebra.berezinIntegral_ofFn_ι,
        b.det_apply, b.det_apply]
      have hmat : b.toMatrix (f ∘ v) = LinearMap.toMatrix b b f * b.toMatrix v := by
        ext i j
        rw [Matrix.mul_apply, b.toMatrix_apply, Function.comp_apply]
        have hvj : v j = ∑ k : Fin N, v j k • b k := by
          simpa [b, Pi.basisFun_repr] using (b.sum_repr (v j)).symm
        simp only [b, Pi.basisFun_repr, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
        conv_lhs => rw [hvj, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hmat, Matrix.det_mul, LinearMap.det_toMatrix]
  have htop : CliffordAlgebra.filtration Q N = ⊤ := by
    simpa using CliffordAlgebra.filtration_eq_top_of_card_basis Q b
  rw [htop, top_le_iff, LinearMap.ker_eq_top] at hker
  exact sub_eq_zero.mp (LinearMap.congr_fun hker x)

/-- Basis-change Jacobian scaling for Berezin integration via `CliffordAlgebra.berezinIntegral`
(eq. 3059). -/
theorem grassmannInt_basis_change {N : ℕ} (b' : Module.Basis (Fin N) ℂ (Fin N → ℂ))
    (x : GrassmannAlg N) :
    grassmannInt N x =
      (Pi.basisFun ℂ (Fin N)).det b' *
        CliffordAlgebra.berezinIntegral (0 : QuadraticForm ℂ (Fin N → ℂ)) b' x :=
  CliffordAlgebra.berezinIntegral_basis_change_apply _ (Pi.basisFun ℂ (Fin N)) b' x

private lemma pow_add_of_commute_sq_zero {R : Type*} [Ring R] {a b : R}
    (hcomm : Commute a b) (ha : a * a = 0) :
    ∀ k : ℕ, (a + b) ^ k = b ^ k + if k = 0 then 0 else (k : R) * (a * b ^ (k - 1))
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_add_of_commute_sq_zero hcomm ha k]
    rcases k with _ | k
    · simp [add_comm]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have h1 : b ^ (k + 1) * a = a * b ^ (k + 1) := (hcomm.pow_right (k + 1)).symm
      have h2 : a * b ^ k * a = 0 := by
        rw [mul_assoc, (hcomm.pow_right k).symm, ← mul_assoc, ha, zero_mul]
      have h3 : ((k + 1 : ℕ) : R) * (a * b ^ k) * a = 0 := by
        rw [mul_assoc, h2, mul_zero]
      calc (b ^ (k + 1) + ((k + 1 : ℕ) : R) * (a * b ^ k)) * (a + b)
          = b ^ (k + 1) * a + b ^ (k + 1) * b +
              ((k + 1 : ℕ) : R) * (a * b ^ k) * a +
              ((k + 1 : ℕ) : R) * (a * b ^ k) * b := by
            rw [add_mul, mul_add, mul_add]; abel
        _ = b ^ (k + 2) + (a * b ^ (k + 1) + ((k + 1 : ℕ) : R) * (a * b ^ (k + 1))) := by
              rw [h1, h3, ← pow_succ, mul_assoc, mul_assoc, ← pow_succ]; abel
        _ = b ^ (k + 2) + ((k + 2 : ℕ) : R) * (a * b ^ (k + 1)) := by
              congr 1
              rw [Nat.cast_succ (k + 1), add_mul, one_mul, add_comm]

private lemma sum_pow_eq_zero_of_commute_sq_zero {N : ℕ} :
    ∀ (n : ℕ) (z : Fin n → GrassmannAlg N),
      (∀ i j, Commute (z i) (z j)) → (∀ i, z i * z i = 0) →
      ∀ k : ℕ, n < k → (∑ i : Fin n, z i) ^ k = 0
  | 0, _, _, _, k, hk => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact zero_pow (by omega)
  | n + 1, z, hcomm, hsq, k, hk => by
    rw [Fin.sum_univ_succ]
    have hcomm0 : Commute (z 0) (∑ i : Fin n, z i.succ) :=
      Commute.sum_right _ _ _ fun i _ ↦ hcomm 0 i.succ
    rw [pow_add_of_commute_sq_zero hcomm0 (hsq 0) k]
    have hne : k ≠ 0 := by omega
    rw [ite_eq_right hne]
    have h1 : (∑ i : Fin n, z i.succ) ^ k = 0 :=
      sum_pow_eq_zero_of_commute_sq_zero n (fun i ↦ z i.succ)
        (fun i j ↦ hcomm i.succ j.succ) (fun i ↦ hsq i.succ) k (by omega)
    have h2 : (∑ i : Fin n, z i.succ) ^ (k - 1) = 0 :=
      sum_pow_eq_zero_of_commute_sq_zero n (fun i ↦ z i.succ)
        (fun i j ↦ hcomm i.succ j.succ) (fun i ↦ hsq i.succ) (k - 1) (by omega)
    rw [h1, h2, mul_zero, mul_zero, add_zero]

/-- For pairwise commuting square-zero Grassmann elements $z_0, \dots, z_{n-1}$ with $n \le m$,
$\exp_m(\sum_i z_i) = \prod_i (1 + z_i)$. -/
theorem grassmannExp_sum_eq_prod {N : ℕ} :
    ∀ (n m : ℕ) (_ : n ≤ m) (z : Fin n → GrassmannAlg N),
      (∀ i j, Commute (z i) (z j)) → (∀ i, z i * z i = 0) →
      grassmannExp m (∑ i : Fin n, z i) = (List.ofFn (fun i : Fin n ↦ 1 + z i)).prod
  | 0, m, _, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, List.ofFn_zero, List.prod_nil,
      grassmannExp_def]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [zero_pow hk]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h
  | n + 1, m, hnm, z, hcomm, hsq => by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    have hm' : n ≤ m' := by omega
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons]
    let a := z 0
    let b := ∑ i : Fin n, z i.succ
    have hcomm0 : Commute a b := Commute.sum_right _ _ _ fun i _ ↦ hcomm 0 i.succ
    have hbm : b ^ (m' + 1) = 0 :=
      sum_pow_eq_zero_of_commute_sq_zero n (fun i ↦ z i.succ)
        (fun i j ↦ hcomm i.succ j.succ) (fun i ↦ hsq i.succ) (m' + 1) (by omega)
    have hexp_eq : grassmannExp (m' + 1) b = grassmannExp m' b := by
      simp only [grassmannExp_def, Finset.sum_range_succ, hbm, smul_zero, add_zero]
    have hstep : grassmannExp (m' + 1) (a + b) = (1 + a) * grassmannExp m' b := by
      rw [grassmannExp_def]
      have hterm : ∀ k ∈ Finset.range (m' + 2),
          ((Nat.factorial k : ℂ)⁻¹) • (a + b) ^ k =
          ((Nat.factorial k : ℂ)⁻¹) • b ^ k +
            if k = 0 then 0 else ((Nat.factorial k : ℂ)⁻¹) •
              ((k : GrassmannAlg N) * (a * b ^ (k - 1))) := by
        intro k _
        rw [pow_add_of_commute_sq_zero hcomm0 (hsq 0) k, smul_add]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hleft : ∑ k ∈ Finset.range (m' + 2), ((Nat.factorial k : ℂ)⁻¹) • b ^ k =
          grassmannExp m' b := by
        rw [← grassmannExp_def, hexp_eq]
      have hright :
          ∑ k ∈ Finset.range (m' + 2),
            (if k = 0 then (0 : GrassmannAlg N)
              else ((Nat.factorial k : ℂ)⁻¹) • ((k : GrassmannAlg N) * (a * b ^ (k - 1)))) =
          a * grassmannExp m' b := by
        rw [Finset.sum_range_succ', ite_eq_left rfl, add_zero, grassmannExp_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, Nat.factorial_succ]
        have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hcast : ((k + 1 : ℕ) : GrassmannAlg N) = ((k + 1 : ℕ) : ℂ) • (1 : GrassmannAlg N) := by
          rw [← Algebra.algebraMap_eq_smul_one, map_natCast]
        rw [hcast, smul_mul_assoc, one_mul, smul_smul, mul_smul_comm]
        congr 1
        push_cast
        field_simp [hk]
      rw [hleft, hright, one_add_mul]
    rw [hstep, grassmannExp_sum_eq_prod n m' hm' (fun i ↦ z i.succ)
      (fun i j ↦ hcomm i.succ j.succ) (fun i ↦ hsq i.succ)]

private lemma list_prod_add_sub_mem_filtration {N : ℕ} :
    ∀ (l : List (GrassmannAlg N × GrassmannAlg N)),
      (∀ p ∈ l, p.1 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 2 ∧
        p.2 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 1) →
      (l.map fun p ↦ p.1 + p.2).prod - (l.map Prod.fst).prod ∈
        CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) (2 * l.length - 1)
  | [], _ => by
    simp only [List.map_nil, List.prod_nil, sub_self]
    exact Submodule.zero_mem _
  | (a, r) :: t, hl => by
    have har := hl (a, r) (List.mem_cons_self ..)
    have ht : ∀ p ∈ t, p.1 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 2 ∧
        p.2 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 1 :=
      fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)
    have hP'_mem : (t.map fun p ↦ p.1 + p.2).prod ∈
        CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) (2 * t.length) := by
      clear hl har
      induction t with
      | nil =>
        have h1 := CliffordAlgebra.algebraMap_mem_filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 1 0
        rw [map_one] at h1
        exact h1
      | cons p s ih =>
        have hp := ht p (List.mem_cons_self ..)
        have hs : ∀ q ∈ s, q.1 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 2 ∧
            q.2 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 1 :=
          fun q hq ↦ ht q (List.mem_cons_of_mem _ hq)
        have hp12 : p.1 + p.2 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 2 :=
          Submodule.add_mem _ hp.1 (CliffordAlgebra.filtration_mono _ (by omega) hp.2)
        have hmul := CliffordAlgebra.mul_mem_filtration (0 : QuadraticForm ℂ _) hp12 (ih hs)
        simpa [List.length_cons, Nat.mul_add, Nat.add_comm] using hmul
    have hdiff_t := list_prod_add_sub_mem_filtration t ht
    have hdecomp :
        ((a + r) * (t.map fun p ↦ p.1 + p.2).prod) - (a * (t.map Prod.fst).prod) =
        a * ((t.map fun p ↦ p.1 + p.2).prod - (t.map Prod.fst).prod) +
          r * (t.map fun p ↦ p.1 + p.2).prod := by
      rw [add_mul, mul_sub]; abel
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [hdecomp]
    refine Submodule.add_mem _ ?_ ?_
    · rcases t with _ | ⟨p, s⟩
      · simp only [List.map_nil, List.prod_nil, sub_self, mul_zero]
        exact Submodule.zero_mem _
      · have hmul := CliffordAlgebra.mul_mem_filtration (0 : QuadraticForm ℂ _) har.1 hdiff_t
        exact CliffordAlgebra.filtration_mono _ (by simp [List.length_cons]; omega) hmul
    · have hmul := CliffordAlgebra.mul_mem_filtration (0 : QuadraticForm ℂ _) har.2 hP'_mem
      exact CliffordAlgebra.filtration_mono _ (by omega) hmul

private lemma list_ofFn_pair_prod_eq_basis (n : ℕ) :
    (List.ofFn (fun i : Fin n ↦ grassmannX i * grassmannY i)).prod =
      (List.ofFn (CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin (2 * n) → ℂ)) ∘
        Pi.basisFun ℂ (Fin (2 * n)))).prod := by
  have hgen : ∀ (k : ℕ) (hk : 2 * k ≤ 2 * n),
      (List.ofFn (fun i : Fin k ↦
          grassmannGen (N := 2 * n) ⟨2 * i.val, by omega⟩ *
            grassmannGen (N := 2 * n) ⟨2 * i.val + 1, by omega⟩)).prod =
        (List.ofFn (fun j : Fin (2 * k) ↦
          grassmannGen (N := 2 * n) ⟨j.val, by omega⟩)).prod := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hcast : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (f : Fin m₁ → GrassmannAlg (2 * n)),
          (List.ofFn f).prod = (List.ofFn (fun j : Fin m₂ ↦ f (Fin.cast h.symm j))).prod := by
        intro m₁ m₂ h f; subst h; rfl
      rw [hcast (2 * (k + 1)) ((2 * k + 1) + 1) h2k, List.ofFn_succ', List.prod_concat,
        List.ofFn_succ', List.prod_concat, mul_assoc]
      rfl
  have h := hgen n le_rfl
  refine h.trans ?_
  congr 1; apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp [grassmannGen_def, Pi.basisFun_apply]

/-- Berezin integral of the unit interleaved Gaussian $\exp_n(\sum_i x_i y_i)$ equals `1`. -/
theorem grassmannInt_unit_gaussian (n : ℕ) :
    grassmannInt (2 * n) (grassmannExp n (∑ i : Fin n, grassmannX i * grassmannY i)) = 1 := by
  have hcomm : ∀ i j : Fin n, Commute (grassmannX i * grassmannY i) (grassmannX j * grassmannY j) :=
    fun i j ↦ even_grassmann_comm _ _ _
  have hsq : ∀ i : Fin n, (grassmannX i * grassmannY i) * (grassmannX i * grassmannY i) = 0 := by
    intro i
    calc (grassmannX i * grassmannY i) * (grassmannX i * grassmannY i)
        = grassmannX i * ((grassmannY i * grassmannX i) * grassmannY i) := by simp [mul_assoc]
      _ = grassmannX i * ((-(grassmannX i * grassmannY i)) * grassmannY i) := by
          rw [grassmannX_def, grassmannY_def, grassmannGen_anticomm]
      _ = -(grassmannX i * grassmannX i * (grassmannY i * grassmannY i)) := by
          simp only [neg_mul, mul_neg, mul_assoc]
      _ = 0 := by simp [grassmannX_def]
  rw [grassmannExp_sum_eq_prod n n le_rfl _ hcomm hsq]
  rcases n with _ | n
  · simp only [Nat.mul_zero, List.ofFn_zero, List.prod_nil]
    have h0 : (1 : GrassmannAlg 0) =
        (List.ofFn (CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin 0 → ℂ)) ∘
          Pi.basisFun ℂ (Fin 0))).prod := by simp
    rw [h0, grassmannInt_apply, CliffordAlgebra.berezinIntegral_ofFn_basis]
  · let l : List (GrassmannAlg (2 * (n + 1)) × GrassmannAlg (2 * (n + 1))) :=
      List.ofFn fun i : Fin (n + 1) ↦ (grassmannX i * grassmannY i, 1)
    have hl : ∀ p ∈ l, p.1 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ _) 2 ∧
        p.2 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ _) 1 := by
      intro p hp
      rw [List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      exact ⟨CliffordAlgebra.ι_mul_ι_mem_filtration_two _ _ _,
        CliffordAlgebra.algebraMap_mem_filtration _ 1 1⟩
    have hdiff := list_prod_add_sub_mem_filtration l hl
    have hzero : grassmannInt (2 * (n + 1))
        ((l.map fun p ↦ p.1 + p.2).prod - (l.map Prod.fst).prod) = 0 := by
      refine CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration _ _ ?_ hdiff
      simp only [l, List.length_ofFn]; omega
    rw [map_sub, sub_eq_zero] at hzero
    have hL : (l.map fun p ↦ p.1 + p.2).prod =
        (List.ofFn fun i : Fin (n + 1) ↦ 1 + grassmannX i * grassmannY i).prod := by
      simp [l, List.map_ofFn, Function.comp_def, add_comm]
    have hR : (l.map Prod.fst).prod =
        (List.ofFn fun i : Fin (n + 1) ↦ grassmannX i * grassmannY i).prod := by
      simp [l, List.map_ofFn, Function.comp_def]
    rw [← hL, hzero, hR, list_ofFn_pair_prod_eq_basis, grassmannInt_apply,
      CliffordAlgebra.berezinIntegral_ofFn_basis]

private noncomputable def gaussianLinearMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (Fin (2 * n) → ℂ) →ₗ[ℂ] (Fin (2 * n) → ℂ) where
  toFun v k :=
    if (k : ℕ) % 2 = 0 then v k
    else ∑ i : Fin n, A i ⟨(k : ℕ) / 2, by omega⟩ * v ⟨2 * i.val + 1, by omega⟩
  map_add' u v := by
    funext k
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rfl
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma gaussianLinearMap_single_even {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    gaussianLinearMap A (Pi.single (⟨2 * i.val, by omega⟩ : Fin (2 * n)) (1 : ℂ)) =
      Pi.single (⟨2 * i.val, by omega⟩ : Fin (2 * n)) (1 : ℂ) := by
  funext k
  change (if (k : ℕ) % 2 = 0 then
      Pi.single (M := fun _ : Fin (2 * n) ↦ ℂ) (⟨2 * i.val, by omega⟩ : Fin (2 * n)) (1 : ℂ) k
    else ∑ r : Fin n, A r ⟨(k : ℕ) / 2, by omega⟩ *
      Pi.single (M := fun _ : Fin (2 * n) ↦ ℂ) (⟨2 * i.val, by omega⟩ : Fin (2 * n)) (1 : ℂ)
        ⟨2 * r.val + 1, by omega⟩) = _
  split_ifs with hk
  · rfl
  · have hL : ∀ r : Fin n,
        Pi.single (M := fun _ : Fin (2 * n) ↦ ℂ) (⟨2 * i.val, by omega⟩ : Fin (2 * n)) (1 : ℂ)
          ⟨2 * r.val + 1, by omega⟩ = 0 := by
      intro r
      exact Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega) _
    have hR : Pi.single (M := fun _ : Fin (2 * n) ↦ ℂ) (⟨2 * i.val, by omega⟩ : Fin (2 * n))
        (1 : ℂ) k = 0 :=
      Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega) _
    simp [hL, hR]

private lemma gaussianLinearMap_single_odd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    gaussianLinearMap A (Pi.single (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) (1 : ℂ)) =
      ∑ j : Fin n, A i j • Pi.single (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)) (1 : ℂ) := by
  funext k
  change (if (k : ℕ) % 2 = 0 then
      Pi.single (M := fun _ : Fin (2 * n) ↦ ℂ) (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) (1 : ℂ) k
    else ∑ r : Fin n, A r ⟨(k : ℕ) / 2, by omega⟩ *
      Pi.single (M := fun _ : Fin (2 * n) ↦ ℂ) (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) (1 : ℂ)
        ⟨2 * r.val + 1, by omega⟩) =
    (∑ j : Fin n, A i j • Pi.single (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n)) (1 : ℂ)) k
  rw [Finset.sum_apply]
  split_ifs with hk
  · have hL : Pi.single (M := fun _ : Fin (2 * n) ↦ ℂ)
        (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) (1 : ℂ) k = 0 :=
      Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega) _
    rw [hL]
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [Pi.smul_apply,
      Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega), smul_zero]
  · rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, mul_one]
      let j₀ : Fin n := ⟨(k : ℕ) / 2, by omega⟩
      symm
      rw [Finset.sum_eq_single j₀]
      · have hkj : k = ⟨2 * j₀.val + 1, by omega⟩ := Fin.ext (by dsimp [j₀]; omega)
        rw [Pi.smul_apply, hkj, Pi.single_eq_same, smul_eq_mul, mul_one]
        congr 1; apply Fin.ext; dsimp [j₀]; omega
      · intro j _ hj
        have hne : k ≠ ⟨2 * j.val + 1, by omega⟩ := by
          intro h; apply hj; apply Fin.ext; have := congrArg Fin.val h; dsimp [j₀] at *; omega
        rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · intro r _ hr
      have hne : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * i.val + 1, by omega⟩ := by
        intro h; apply hr; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

private def evenOddEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr i => ⟨2 * i.val + 1, by omega⟩
  invFun k :=
    if (k : ℕ) % 2 = 0 then Sum.inl ⟨(k : ℕ) / 2, by omega⟩
    else Sum.inr ⟨(k : ℕ) / 2, by omega⟩
  left_inv x := by
    rcases x with i | i
    · simp only [Nat.mul_mod_right, ↓reduceIte]; congr 1; apply Fin.ext; dsimp; omega
    · have hmod : ¬((2 * i.val + 1) % 2 = 0) := by omega
      simp only [hmod, ↓reduceIte]; congr 1; apply Fin.ext; dsimp; omega
  right_inv k := by
    dsimp only
    split_ifs with hk <;> apply Fin.ext <;> dsimp <;> omega

private lemma det_gaussianLinearMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.det (gaussianLinearMap A) = A.det := by
  let b := Pi.basisFun ℂ (Fin (2 * n))
  rw [← LinearMap.det_toMatrix b, ← Matrix.det_reindex_self (evenOddEquiv n).symm]
  have hblk : Matrix.reindex (evenOddEquiv n).symm (evenOddEquiv n).symm
      (LinearMap.toMatrix b b (gaussianLinearMap A)) = Matrix.fromBlocks 1 0 0 Aᵀ := by
    ext x y
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      LinearMap.toMatrix_apply, b, Pi.basisFun_apply, Pi.basisFun_repr]
    rcases x with r | r <;> rcases y with c | c
    · simp only [evenOddEquiv, Equiv.coe_fn_mk, gaussianLinearMap_single_even,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · rw [ite_eq_right hrc]
        exact Pi.single_eq_of_ne (by
          intro h; apply hrc; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega) _
    · simp only [evenOddEquiv, Equiv.coe_fn_mk, gaussianLinearMap_single_odd,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Finset.sum_apply]
      apply Finset.sum_eq_zero; intro j _
      rw [Pi.smul_apply,
        Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega), smul_zero]
    · simp only [evenOddEquiv, Equiv.coe_fn_mk, gaussianLinearMap_single_even,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega) _
    · simp only [evenOddEquiv, Equiv.coe_fn_mk, gaussianLinearMap_single_odd,
        Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply, Finset.sum_apply]
      rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hj
        rw [Pi.smul_apply,
          Pi.single_eq_of_ne (by
            intro h; apply hj; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega),
          smul_zero]
      · intro h; exact absurd (Finset.mem_univ r) h
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_transpose]

/-- **General Berezin Gaussian Integral = Determinant** (eqs. 3086, 3727–3736): for every
$n \times n$ complex matrix $A$,
$$\int dx_1 dy_1 \cdots dx_n dy_n \exp\!\left(\sum_{i,j} A_{ij} x_i y_j\right) = \det A.$$ -/
theorem grassmannInt_gaussian_eq_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    grassmannInt (2 * n)
        (grassmannExp n (∑ i : Fin n, ∑ j : Fin n, A i j • (grassmannX i * grassmannY j))) =
      A.det := by
  have hmap : grassmannMap (gaussianLinearMap A)
      (grassmannExp n (∑ i : Fin n, grassmannX i * grassmannY i)) =
      grassmannExp n (∑ i : Fin n, ∑ j : Fin n, A i j • (grassmannX i * grassmannY j)) := by
    simp only [grassmannExp_def, map_sum, map_smul, map_pow, map_mul]
    congr 1; funext k; congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [grassmannX_def, grassmannY_def, grassmannMap_gen, grassmannMap_gen,
      gaussianLinearMap_single_even, gaussianLinearMap_single_odd, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, mul_smul_comm]
    rfl
  rw [← hmap, grassmannInt_grassmannMap, det_gaussianLinearMap, grassmannInt_unit_gaussian,
    mul_one]

/-- Product-form Berezin Gaussian determinant theorem (eqs. 3727–3736):
$$\int dx_1 dy_1 \cdots dx_n dy_n \prod_{i=1}^n \left(1 + x_i \sum_j A_{ij} y_j\right) = \det A.$$
-/
theorem grassmannInt_prod_eq_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    grassmannInt (2 * n)
        (List.ofFn (fun i : Fin n ↦ 1 + grassmannX i * ∑ j : Fin n, A i j • grassmannY j)).prod =
      A.det := by
  let z : Fin n → GrassmannAlg (2 * n) := fun i ↦ grassmannX i * ∑ j : Fin n, A i j • grassmannY j
  have hz_sum : (∑ i : Fin n, z i) =
      ∑ i : Fin n, ∑ j : Fin n, A i j • (grassmannX i * grassmannY j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [z]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm]
  have hcomm : ∀ i j : Fin n, Commute (z i) (z j) := by
    intro i j
    have hev : z i ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Fin (2 * n) → ℂ)) 0 := by
      dsimp only [z]
      rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      rw [mul_smul_comm]
      refine Submodule.smul_mem _ _ ?_
      have h11 : (1 + 1 : ZMod 2) = 0 := rfl
      rw [← h11, grassmannX_def, grassmannY_def, grassmannGen_def, grassmannGen_def]
      exact SetLike.mul_mem_graded
        (CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm ℂ (Fin (2 * n) → ℂ))
          (Pi.single (⟨2 * i.val, by omega⟩ : Fin (2 * n)) (1 : ℂ)))
        (CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm ℂ (Fin (2 * n) → ℂ))
          (Pi.single (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)) (1 : ℂ)))
    exact grassmann_even_commute hev (z j)
  have hsq : ∀ i : Fin n, z i * z i = 0 := by
    intro i
    let w : Fin (2 * n) → ℂ := ∑ j : Fin n, A i j • Pi.single ⟨2 * j.val + 1, by omega⟩ 1
    have hzi : z i = grassmannX i * CliffordAlgebra.ι (0 : QuadraticForm ℂ _) w := by
      simp [z, w, map_sum, map_smul, grassmannY_def, grassmannGen_def]
    rw [hzi]
    calc (grassmannX i * CliffordAlgebra.ι 0 w) * (grassmannX i * CliffordAlgebra.ι 0 w)
        = grassmannX i * ((CliffordAlgebra.ι 0 w * grassmannX i) * CliffordAlgebra.ι 0 w) := by
          simp [mul_assoc]
      _ = grassmannX i * ((-(grassmannX i * CliffordAlgebra.ι 0 w)) * CliffordAlgebra.ι 0 w) := by
          rw [grassmannX_def, grassmannGen_def, grassmann_ι_anticomm]
      _ = -(grassmannX i * grassmannX i * (CliffordAlgebra.ι 0 w * CliffordAlgebra.ι 0 w)) := by
          simp only [neg_mul, mul_neg, mul_assoc]
      _ = 0 := by simp [grassmannX_def]
  rw [← grassmannExp_sum_eq_prod n n le_rfl z hcomm hsq, hz_sum, grassmannInt_gaussian_eq_det]

/-- Diagonal Berezin Gaussian integral (eq. 3707):
$$\int dx_1 dy_1 \cdots dx_n dy_n \exp\!\left(\sum_{i=1}^n \lambda_i x_i y_i\right) =
\prod_{i=1}^n \lambda_i.$$ -/
theorem grassmannInt_diag_gaussian (n : ℕ) (lam : Fin n → ℂ) :
    grassmannInt (2 * n)
        (grassmannExp n (∑ i : Fin n, lam i • (grassmannX i * grassmannY i))) =
      ∏ i : Fin n, lam i := by
  have h := grassmannInt_gaussian_eq_det (Matrix.diagonal lam)
  rw [Matrix.det_diagonal] at h
  convert h using 3
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq]
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Diagonal product-form Berezin Gaussian integral (eq. 3707):
$$\int dx_1 dy_1 \cdots dx_n dy_n \prod_{i=1}^n (1 + \lambda_i x_i y_i) = \prod_{i=1}^n \lambda_i.$$
-/
theorem grassmannInt_diag_prod (n : ℕ) (lam : Fin n → ℂ) :
    grassmannInt (2 * n)
        (List.ofFn (fun i : Fin n ↦ 1 + lam i • (grassmannX i * grassmannY i))).prod =
      ∏ i : Fin n, lam i := by
  have h := grassmannInt_prod_eq_det (Matrix.diagonal lam)
  rw [Matrix.det_diagonal] at h
  convert h using 3
  congr 1; funext i; congr 1
  rw [Finset.sum_eq_single i]
  · simp [Matrix.diagonal_apply_eq]
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-! #### Pfaffian Berezin Gaussian Integral & Complex Doubling -/

/-- The quadratic Grassmann Pfaffian action
$Q_A = \frac{1}{2} \sum_{i,j} A_{ij} \eta_i \eta_j$ for a $2m \times 2m$ matrix $A$ (eq. 3121). -/
noncomputable def pfaffianAction {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    GrassmannAlg (2 * m) :=
  (1 / 2 : ℂ) • ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
    A i j • (grassmannGen i * grassmannGen j)

/-- Definitional formula for `pfaffianAction`. -/
theorem pfaffianAction_def {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    pfaffianAction A =
      (1 / 2 : ℂ) • ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        A i j • (grassmannGen i * grassmannGen j) := by
  rfl

private lemma pfaffianAction_mem_filtration_two {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    pfaffianAction A ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin (2 * m) → ℂ)) 2 := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_)
  exact Submodule.smul_mem _ _ (CliffordAlgebra.ι_mul_ι_mem_filtration_two _ _ _)

private noncomputable def dropZeroLinear (m : ℕ) :
    (Fin (2 * m + 1) → ℂ) →ₗ[ℂ] (Fin (2 * (m + 1)) → ℂ) where
  toFun v k := if hk : k.val = 0 then 0 else v ⟨k.val - 1, by omega⟩
  map_add' u v := by
    funext k
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

private lemma dropZeroLinear_single (m : ℕ) (i : Fin (2 * m + 1)) :
    dropZeroLinear m (Pi.single i (1 : ℂ)) =
      Pi.single (Fin.cast (by omega) i.succ : Fin (2 * (m + 1))) (1 : ℂ) := by
  funext k
  change (if hk : k.val = 0 then (0 : ℂ)
      else Pi.single (M := fun _ : Fin (2 * m + 1) ↦ ℂ) i (1 : ℂ) ⟨k.val - 1, by omega⟩) =
    Pi.single (M := fun _ : Fin (2 * (m + 1)) ↦ ℂ)
      (Fin.cast (by omega) i.succ : Fin (2 * (m + 1))) (1 : ℂ) k
  split_ifs with hk
  · symm; exact Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp [hk] at this) _
  · by_cases hik : k = Fin.cast (by omega) i.succ
    · subst hik; simp
    · have hne : (⟨k.val - 1, by omega⟩ : Fin (2 * m + 1)) ≠ i := by
        intro h; apply hik; apply Fin.ext
        have h1 := congrArg Fin.val h
        simp only [Fin.val_cast, Fin.val_succ]
        simp only at h1
        omega
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hik]

private lemma grassmannInt_map_dropZero {m : ℕ} (y : GrassmannAlg (2 * m + 1)) :
    grassmannInt (2 * (m + 1)) (grassmannMap (dropZeroLinear m) y) = 0 := by
  let Q₁ : QuadraticForm ℂ (Fin (2 * m + 1) → ℂ) := 0
  let Q₂ : QuadraticForm ℂ (Fin (2 * (m + 1)) → ℂ) := 0
  have hy : y ∈ CliffordAlgebra.filtration Q₁ (2 * m + 1) := by
    have htop : CliffordAlgebra.filtration Q₁ (2 * m + 1) = ⊤ := by
      simpa using CliffordAlgebra.filtration_eq_top_of_card_basis Q₁
        (Pi.basisFun ℂ (Fin (2 * m + 1)))
    rw [htop]
    trivial
  let fiso : Q₁ →qᵢ Q₂ := ⟨dropZeroLinear m, fun _ ↦ rfl⟩
  have hmap : grassmannMap (dropZeroLinear m) y ∈ CliffordAlgebra.filtration Q₂ (2 * m + 1) :=
    CliffordAlgebra.map_mem_filtration Q₁ fiso hy
  exact CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration Q₂ _ (by omega) hmap

private noncomputable def embedSubLinear {m : ℕ} (k : Fin (2 * m + 1)) :
    (Fin (2 * m) → ℂ) →ₗ[ℂ] (Fin (2 * (m + 1)) → ℂ) where
  toFun v r := ∑ j : Fin (2 * m), v j *
    Pi.single (M := fun _ : Fin (2 * (m + 1)) ↦ ℂ)
      (Fin.cast (by omega) (k.succAbove j).succ) (1 : ℂ) r
  map_add' u v := by
    funext r
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    funext r
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

private lemma embedSubLinear_single {m : ℕ} (k : Fin (2 * m + 1)) (j : Fin (2 * m)) :
    embedSubLinear k (Pi.single j (1 : ℂ)) =
      Pi.single (Fin.cast (by omega) (k.succAbove j).succ : Fin (2 * (m + 1))) (1 : ℂ) := by
  funext r
  change (∑ i : Fin (2 * m), Pi.single (M := fun _ : Fin (2 * m) ↦ ℂ) j (1 : ℂ) i *
    Pi.single (M := fun _ : Fin (2 * (m + 1)) ↦ ℂ)
      (Fin.cast (by omega) (k.succAbove i).succ) (1 : ℂ) r) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; rw [Pi.single_eq_of_ne hij, zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private def succCastEmb (m : ℕ) : Fin (2 * m + 1) ↪ Fin (2 * (m + 1)) where
  toFun i := Fin.cast (by omega) i.succ
  inj' a b h := Fin.succ_injective _ (Fin.cast_injective _ h)

private def liftCyclePerm {m : ℕ} (k : Fin (2 * m + 1)) : Equiv.Perm (Fin (2 * (m + 1))) :=
  Equiv.Perm.viaFintypeEmbedding (Fin.cycleRange k)⁻¹ (succCastEmb m)

private lemma liftCyclePerm_zero {m : ℕ} (k : Fin (2 * m + 1)) :
    liftCyclePerm k 0 = 0 := by
  apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
  rintro ⟨i, hi⟩
  have := congrArg Fin.val hi
  simp [succCastEmb] at this

private lemma liftCyclePerm_one {m : ℕ} (k : Fin (2 * m + 1)) :
    liftCyclePerm k ⟨1, by omega⟩ = Fin.cast (by omega) k.succ := by
  have h1 : (⟨1, by omega⟩ : Fin (2 * (m + 1))) = succCastEmb m 0 := by
    apply Fin.ext
    simp [succCastEmb, Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))]
  rw [h1, liftCyclePerm, Equiv.Perm.viaFintypeEmbedding_apply_image]
  change Fin.cast (by omega) ((Fin.cycleRange k)⁻¹ 0).succ = Fin.cast (by omega) k.succ
  congr 1; congr 1
  exact (Equiv.symm_apply_eq (Fin.cycleRange k)).mpr (Fin.cycleRange_self k).symm

private lemma liftCyclePerm_add_two {m : ℕ} (k : Fin (2 * m + 1)) (j : Fin (2 * m)) :
    liftCyclePerm k ⟨j.val + 2, by omega⟩ = Fin.cast (by omega) (k.succAbove j).succ := by
  have hj : (⟨j.val + 2, by omega⟩ : Fin (2 * (m + 1))) = succCastEmb m j.succ := by
    apply Fin.ext; simp [succCastEmb]
  rw [hj, liftCyclePerm, Equiv.Perm.viaFintypeEmbedding_apply_image]
  change Fin.cast (by omega) ((Fin.cycleRange k)⁻¹ j.succ).succ =
    Fin.cast (by omega) (k.succAbove j).succ
  congr 1; congr 1
  apply (Equiv.symm_apply_eq (Fin.cycleRange k)).mpr
  rw [Fin.cycleRange_apply]
  by_cases hlt : j.castSucc < k
  · have hsa : k.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt k j hlt
    rw [hsa, ite_eq_left hlt]
    apply Fin.ext
    have hlt' : j.val < k.val := hlt
    have hlt2 : j.val + 1 < 2 * m + 1 := by omega
    have h1lt : 1 < 2 * m + 1 := by omega
    simp only [Fin.val_succ, Fin.val_add, Fin.val_castSucc, Fin.val_one',
      Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hlt2]
  · have hge : k ≤ j.castSucc := not_lt.mp hlt
    have hsa : k.succAbove j = j.succ := Fin.succAbove_of_le_castSucc k j hge
    have hgt : k < j.succ := lt_of_le_of_lt hge (Fin.castSucc_lt_succ (i := j))
    rw [hsa, ite_eq_right (not_lt.mpr hgt.le), ite_eq_right hgt.ne']

private lemma sign_liftCyclePerm {m : ℕ} (k : Fin (2 * m + 1)) :
    Equiv.Perm.sign (liftCyclePerm k) = (-1 : ℤˣ) ^ (k : ℕ) := by
  rw [liftCyclePerm, Equiv.Perm.viaFintypeEmbedding_sign, map_inv, Int.units_inv_eq_self,
    Fin.sign_cycleRange]

private lemma grassmannInt_mul_embedSub {m : ℕ} (k : Fin (2 * m + 1)) (y : GrassmannAlg (2 * m)) :
    grassmannInt (2 * (m + 1))
        (grassmannGen 0 * grassmannGen (Fin.cast (by omega) k.succ) *
          grassmannMap (embedSubLinear k) y) =
      (-1 : ℂ) ^ (k : ℕ) * grassmannInt (2 * m) y := by
  let b := Pi.basisFun ℂ (Fin (2 * m))
  let b' := Pi.basisFun ℂ (Fin (2 * (m + 1)))
  let Q : QuadraticForm ℂ (Fin (2 * m) → ℂ) := 0
  let Q' : QuadraticForm ℂ (Fin (2 * (m + 1)) → ℂ) := 0
  let L : GrassmannAlg (2 * m) →ₗ[ℂ] ℂ :=
    grassmannInt (2 * (m + 1)) ∘ₗ
      LinearMap.mulLeft ℂ (grassmannGen 0 * grassmannGen (Fin.cast (by omega) k.succ)) ∘ₗ
      (grassmannMap (embedSubLinear k)).toLinearMap
  have hker : CliffordAlgebra.filtration Q (2 * m) ≤
      LinearMap.ker (L - (-1 : ℂ) ^ (k : ℕ) • grassmannInt (2 * m)) := by
    refine (CliffordAlgebra.filtration_le_iff Q).mpr fun l hl ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]
    rcases lt_or_eq_of_le hl with hlt | heq
    · let fiso : Q →qᵢ Q' := ⟨embedSubLinear k, fun _ ↦ rfl⟩
      have h1 : grassmannGen 0 * grassmannGen (Fin.cast (by omega) k.succ) *
          grassmannMap (embedSubLinear k) (l.map (CliffordAlgebra.ι Q)).prod ∈
          CliffordAlgebra.filtration Q' (2 + l.length) :=
        CliffordAlgebra.mul_mem_filtration Q'
          (CliffordAlgebra.ι_mul_ι_mem_filtration_two Q' _ _)
          (CliffordAlgebra.map_mem_filtration Q fiso
            (CliffordAlgebra.prod_map_ι_mem_filtration Q le_rfl))
      have hL0 : L (l.map (CliffordAlgebra.ι Q)).prod = 0 :=
        CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration Q' b' (by omega) h1
      have hR0 : grassmannInt (2 * m) (l.map (CliffordAlgebra.ι Q)).prod = 0 :=
        CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration Q b hlt
          (CliffordAlgebra.prod_map_ι_mem_filtration Q le_rfl)
      rw [hL0, hR0, mul_zero]
    · let v : Fin (2 * m) → (Fin (2 * m) → ℂ) := fun i ↦ l.get (Fin.cast heq.symm i)
      have hlv : l = List.ofFn v :=
        List.ext_getElem (by simp [heq]) fun i _ _ ↦ by simp [v]
      rw [hlv, List.map_ofFn]
      let w : Fin (2 * (m + 1)) → (Fin (2 * (m + 1)) → ℂ) := fun r ↦
        if hr0 : r.val = 0 then Pi.single 0 1
        else if hr1 : r.val = 1 then Pi.single (Fin.cast (by omega) k.succ) 1
        else embedSubLinear k (v ⟨r.val - 2, by omega⟩)
      have hprod_w :
          grassmannGen 0 * grassmannGen (Fin.cast (by omega) k.succ) *
            grassmannMap (embedSubLinear k) (List.ofFn (CliffordAlgebra.ι Q ∘ v)).prod =
          (List.ofFn (CliffordAlgebra.ι Q' ∘ w)).prod := by
        have hmap : grassmannMap (embedSubLinear k) (List.ofFn (CliffordAlgebra.ι Q ∘ v)).prod =
            (List.ofFn (CliffordAlgebra.ι Q' ∘ (embedSubLinear k ∘ v))).prod := by
          rw [map_list_prod, List.map_ofFn]
          congr 1; apply List.ext_getElem (by simp)
          intro i hi₁ hi₂
          simp only [List.length_ofFn] at hi₁
          simp only [List.getElem_ofFn, Function.comp_apply]
          exact grassmannMap_ι (embedSubLinear k) (v ⟨i, hi₁⟩)
        rw [hmap]
        have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (f : Fin n₁ → GrassmannAlg (2 * (m + 1))),
            (List.ofFn f).prod = (List.ofFn (fun j : Fin n₂ ↦ f (Fin.cast h.symm j))).prod := by
          intro n₁ n₂ h f; subst h; rfl
        rw [hcast (2 * (m + 1)) (2 * m + 1 + 1) (by omega), List.ofFn_succ, List.prod_cons,
          List.ofFn_succ, List.prod_cons, ← mul_assoc]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
        · simp [w, grassmannGen_def, Q']
        · simp [w, grassmannGen_def, Q', Nat.mod_eq_of_lt (by omega : 1 < 2 * (m + 1))]
        · rfl
      change grassmannInt (2 * (m + 1))
          (grassmannGen 0 * grassmannGen (Fin.cast (by omega) k.succ) *
            grassmannMap (embedSubLinear k) (List.ofFn (CliffordAlgebra.ι Q ∘ v)).prod) = _
      rw [hprod_w, grassmannInt_apply, grassmannInt_apply,
        CliffordAlgebra.berezinIntegral_ofFn_ι, CliffordAlgebra.berezinIntegral_ofFn_ι,
        b'.det_apply, b.det_apply]
      let P := b'.toMatrix w
      let σ := liftCyclePerm k
      have hperm : P.det = (Equiv.Perm.sign σ : ℂ) * (P.submatrix σ id).det := by
        have h := Matrix.det_permute σ P
        have hinv : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
        calc P.det = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (((Equiv.Perm.sign σ : ℤ) : ℂ) * P.det) := by
              rw [← mul_assoc, hinv, one_mul]
          _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * (P.submatrix σ id).det := by rw [← h]
      rw [hperm, sign_liftCyclePerm]
      have hsignC : ((((-1 : ℤˣ) ^ (k : ℕ) : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ (k : ℕ) := by
        push_cast; rfl
      rw [hsignC]
      congr 1
      let e : Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1)) :=
        finSumFinEquiv.trans (finCongr (by omega))
      rw [← Matrix.det_reindex_self e.symm]
      have hσ0 : σ (e (Sum.inl 0)) = 0 := by
        have h0 : e (Sum.inl 0) = 0 := Fin.ext (by simp [e])
        rw [h0]; exact liftCyclePerm_zero k
      have hσ1 : σ (e (Sum.inl 1)) = Fin.cast (by omega) k.succ := by
        have h1 : e (Sum.inl 1) = ⟨1, by omega⟩ := Fin.ext (by simp [e])
        rw [h1]; exact liftCyclePerm_one k
      have hσr : ∀ r : Fin (2 * m),
          σ (e (Sum.inr r)) = Fin.cast (by omega) (k.succAbove r).succ := by
        intro r
        have hr : e (Sum.inr r) = ⟨r.val + 2, by omega⟩ := Fin.ext (by simp [e])
        rw [hr]; exact liftCyclePerm_add_two k r
      have hw0 : w (e (Sum.inl 0)) = Pi.single 0 1 := by
        have h0 : (e (Sum.inl 0)).val = 0 := by simp [e]
        simp only [w, h0, ↓reduceDIte]
      have hw1 : w (e (Sum.inl 1)) = Pi.single (Fin.cast (by omega) k.succ) 1 := by
        have h1 : (e (Sum.inl 1)).val = 1 := by simp [e]
        dsimp only [w]
        split_ifs <;> first | omega | rfl
      have hwc : ∀ c : Fin (2 * m), w (e (Sum.inr c)) = embedSubLinear k (v c) := by
        intro c
        have hc : (e (Sum.inr c)).val = c.val + 2 := by simp [e]
        have hne0 : ¬((e (Sum.inr c)).val = 0) := by omega
        have hne1 : ¬((e (Sum.inr c)).val = 1) := by omega
        simp only [w, hne0, hne1, ↓reduceDIte]
        congr 2; apply Fin.ext; simp [hc]
      have hblk : Matrix.reindex e.symm e.symm (P.submatrix σ id) =
          Matrix.fromBlocks 1 0 0 (b.toMatrix v) := by
        ext x y
        simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, id_eq,
          P, b', b, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
        rcases x with r | r <;> rcases y with c | c
        · fin_cases r <;> fin_cases c
          · simp [hσ0, hw0]
          · simp only [Fin.zero_eta, Fin.mk_one, hσ0, hw1, Matrix.fromBlocks_apply₁₁,
              Matrix.one_apply, Fin.zero_ne_one, ↓reduceIte]
            exact Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this) _
          · simp only [Fin.mk_one, Fin.zero_eta, hσ1, hw0, Matrix.fromBlocks_apply₁₁,
              Matrix.one_apply, Ne.symm Fin.zero_ne_one, ↓reduceIte]
            exact Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this) _
          · simp [hσ1, hw1]
        · fin_cases r
          · simp only [Fin.zero_eta, hσ0, hwc, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
            change ∑ j : Fin (2 * m), v c j *
              Pi.single (M := fun _ : Fin (2 * (m + 1)) ↦ ℂ)
                (Fin.cast (by omega) (k.succAbove j).succ) (1 : ℂ) 0 = 0
            apply Finset.sum_eq_zero; intro j _
            rw [Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this), mul_zero]
          · simp only [Fin.mk_one, hσ1, hwc, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
            change ∑ j : Fin (2 * m), v c j *
              Pi.single (M := fun _ : Fin (2 * (m + 1)) ↦ ℂ)
                (Fin.cast (by omega) (k.succAbove j).succ) (1 : ℂ)
                (Fin.cast (by omega) k.succ) = 0
            apply Finset.sum_eq_zero; intro j _
            have hne : (Fin.cast (by omega) k.succ : Fin (2 * (m + 1))) ≠
                Fin.cast (by omega) (k.succAbove j).succ := fun h ↦
              Fin.succAbove_ne k j (Fin.succ_injective _ (Fin.cast_injective _ h)).symm
            rw [Pi.single_eq_of_ne hne, mul_zero]
        · fin_cases c
          · simp only [Fin.zero_eta, hσr, hw0, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
            exact Pi.single_eq_of_ne (by intro h; have := congrArg Fin.val h; simp at this) _
          · simp only [Fin.mk_one, hσr, hw1, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
            exact Pi.single_eq_of_ne (fun h ↦
              Fin.succAbove_ne k r (Fin.succ_injective _ (Fin.cast_injective _ h))) _
        · simp only [hσr, hwc, Matrix.fromBlocks_apply₂₂]
          change ∑ j : Fin (2 * m), v c j *
            Pi.single (M := fun _ : Fin (2 * (m + 1)) ↦ ℂ)
              (Fin.cast (by omega) (k.succAbove j).succ) (1 : ℂ)
              (Fin.cast (by omega) (k.succAbove r).succ) = v c r
          rw [Finset.sum_eq_single r]
          · simp
          · intro j _ hjr
            have hne : (Fin.cast (by omega) (k.succAbove r).succ : Fin (2 * (m + 1))) ≠
                Fin.cast (by omega) (k.succAbove j).succ := fun h ↦
              hjr (k.succAbove_right_injective
                (Fin.succ_injective _ (Fin.cast_injective _ h))).symm
            rw [Pi.single_eq_of_ne hne, mul_zero]
          · intro hr; exact absurd (Finset.mem_univ r) hr
      rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have htop : CliffordAlgebra.filtration Q (2 * m) = ⊤ := by
    simpa using CliffordAlgebra.filtration_eq_top_of_card_basis Q b
  rw [htop, top_le_iff, LinearMap.ker_eq_top] at hker
  exact sub_eq_zero.mp (LinearMap.congr_fun hker y)

private lemma grassmannInt_pfaffianAction_exp_eq_top {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    grassmannInt (2 * m) (grassmannExp m (pfaffianAction A)) =
      ((Nat.factorial m : ℂ)⁻¹) * grassmannInt (2 * m) (pfaffianAction A ^ m) := by
  rw [grassmannExp_def, map_sum, Finset.sum_eq_single m]
  · rw [map_smul, smul_eq_mul]
  · intro k hk hne
    have hlt : k < m := by have := Finset.mem_range.mp hk; omega
    rw [map_smul, smul_eq_mul, grassmannInt_apply]
    have hmem : pfaffianAction A ^ k ∈
        CliffordAlgebra.filtration (0 : QuadraticForm ℂ _) (2 * k) := by
      clear hlt hne hk
      induction k with
      | zero =>
        have h1 := CliffordAlgebra.algebraMap_mem_filtration
          (0 : QuadraticForm ℂ (Fin (2 * m) → ℂ)) 1 0
        rw [map_one] at h1
        rw [pow_zero, Nat.mul_zero]
        exact h1
      | succ k ih =>
        rw [pow_succ]
        have hmul := CliffordAlgebra.mul_mem_filtration (0 : QuadraticForm ℂ _) ih
          (pfaffianAction_mem_filtration_two A)
        simpa [Nat.mul_add] using hmul
    rw [CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration _ _ (by omega : 2 * k < 2 * m)
      hmem, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h

/-- **Pfaffian Berezin Gaussian Integral** (eqs. 3095–3122): for every $2m \times 2m$ alternating
complex matrix $A$,
$$\int d\eta_1 \cdots d\eta_{2m} \exp\!\left(\frac{1}{2} \sum_{i,j} A_{ij} \eta_i \eta_j\right)
  = \mathrm{Pf}(A).$$ -/
theorem grassmannInt_pfaffian :
    ∀ {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hA : A.IsAlternating),
      grassmannInt (2 * m) (grassmannExp m (pfaffianAction A)) = hA.pfaffian
  | 0, A, hA => by
    rw [Matrix.IsAlternating.pfaffian_zero, grassmannExp_zero]
    have h0 : (1 : GrassmannAlg 0) =
        (List.ofFn (CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin 0 → ℂ)) ∘
          Pi.basisFun ℂ (Fin 0))).prod := by simp
    rw [h0, grassmannInt_apply, CliffordAlgebra.berezinIntegral_ofFn_basis]
  | m + 1, A, hA => by
    let R : GrassmannAlg (2 * (m + 1)) :=
      ∑ k : Fin (2 * m + 1), A 0 (Fin.cast (by omega) k.succ) •
        (grassmannGen 0 * grassmannGen (Fin.cast (by omega) k.succ))
    let S₀ : GrassmannAlg (2 * m + 1) :=
      (1 / 2 : ℂ) • ∑ i : Fin (2 * m + 1), ∑ j : Fin (2 * m + 1),
        A (Fin.cast (by omega) i.succ) (Fin.cast (by omega) j.succ) •
          (grassmannGen i * grassmannGen j)
    let S : GrassmannAlg (2 * (m + 1)) := grassmannMap (dropZeroLinear m) S₀
    have hS_eq : S = (1 / 2 : ℂ) • ∑ i : Fin (2 * m + 1), ∑ j : Fin (2 * m + 1),
        A (Fin.cast (by omega) i.succ) (Fin.cast (by omega) j.succ) •
          (grassmannGen (Fin.cast (by omega) i.succ) *
            grassmannGen (Fin.cast (by omega) j.succ)) := by
      simp only [S, S₀, map_smul, map_sum, map_mul, grassmannMap_gen, dropZeroLinear_single]
      rfl
    have hQ_eq : pfaffianAction A = R + S := by
      rw [pfaffianAction_def]
      have hcast_sum : ∀ (f : Fin (2 * (m + 1)) → GrassmannAlg (2 * (m + 1))),
          ∑ i : Fin (2 * (m + 1)), f i =
            f 0 + ∑ k : Fin (2 * m + 1), f (Fin.cast (by omega) k.succ) := by
        intro f
        let e : Fin (2 * m + 2) ≃ Fin (2 * (m + 1)) := finCongr (by omega)
        rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
        rfl
      rw [hcast_sum]
      simp_rw [hcast_sum]
      rw [Finset.sum_add_distrib, hA.diag_eq_zero 0, zero_smul, zero_add]
      have hsym : (∑ k : Fin (2 * m + 1),
          A (Fin.cast (by omega) k.succ) 0 •
            (grassmannGen (Fin.cast (by omega) k.succ) * grassmannGen 0)) = R := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hA.apply_symm 0 _, grassmannGen_anticomm _ 0, smul_neg, neg_smul, neg_neg]
      rw [hsym, ← add_assoc, smul_add, ← two_smul ℂ R, smul_smul, ← hS_eq]
      norm_num
    have hR_comm : Commute R S := by
      refine Commute.sum_left _ _ _ fun k _ ↦ ?_
      exact (even_grassmann_comm _ _ _).smul_left _
    have hR_sq : R * R = 0 := by
      let w : Fin (2 * (m + 1)) → ℂ :=
        ∑ k : Fin (2 * m + 1), A 0 (Fin.cast (by omega) k.succ) •
          Pi.single (Fin.cast (by omega) k.succ) 1
      have hRw : R = grassmannGen 0 * CliffordAlgebra.ι (0 : QuadraticForm ℂ _) w := by
        simp [R, w, map_sum, map_smul, Finset.mul_sum, grassmannGen_def]
      rw [hRw]
      calc (grassmannGen 0 * CliffordAlgebra.ι 0 w) * (grassmannGen 0 * CliffordAlgebra.ι 0 w)
          = grassmannGen 0 *
              ((CliffordAlgebra.ι 0 w * grassmannGen 0) * CliffordAlgebra.ι 0 w) := by
            simp [mul_assoc]
        _ = grassmannGen 0 * ((-(grassmannGen 0 * CliffordAlgebra.ι 0 w)) *
              CliffordAlgebra.ι 0 w) := by
            rw [grassmannGen_def, grassmann_ι_anticomm]
        _ = -(grassmannGen 0 * grassmannGen 0 *
              (CliffordAlgebra.ι 0 w * CliffordAlgebra.ι 0 w)) := by
            simp only [neg_mul, mul_neg, mul_assoc]
        _ = 0 := by simp
    rw [grassmannInt_pfaffianAction_exp_eq_top, hQ_eq,
      pow_add_of_commute_sq_zero hR_comm hR_sq (m + 1),
      ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, map_add]
    have hS_pow : S ^ (m + 1) = grassmannMap (dropZeroLinear m) (S₀ ^ (m + 1)) := by
      rw [map_pow]
    rw [hS_pow, grassmannInt_map_dropZero, zero_add]
    have hcast : ((m + 1 : ℕ) : GrassmannAlg (2 * (m + 1))) =
        ((m + 1 : ℕ) : ℂ) • (1 : GrassmannAlg (2 * (m + 1))) := by
      rw [← Algebra.algebraMap_eq_smul_one, map_natCast]
    rw [hcast, smul_mul_assoc, one_mul, map_smul, smul_eq_mul, ← mul_assoc,
      Nat.factorial_succ]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [show (((m + 1) * Nat.factorial m : ℕ) : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ) =
      ((Nat.factorial m : ℂ)⁻¹) by push_cast; field_simp [hm1]]
    rw [Matrix.IsAlternating.pfaffian_succ, Finset.sum_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul]
    let f_k : Fin (2 * m) → Fin (2 * (m + 1)) := fun j ↦ Fin.cast (by omega) (k.succAbove j).succ
    let Ak : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := A.submatrix f_k f_k
    let Sk : GrassmannAlg (2 * (m + 1)) := grassmannMap (embedSubLinear k) (pfaffianAction Ak)
    have hSk_eq : Sk = (1 / 2 : ℂ) • ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
        A (f_k i) (f_k j) • (grassmannGen (f_k i) * grassmannGen (f_k j)) := by
      simp only [Sk, pfaffianAction_def, Ak, Matrix.submatrix_apply, map_smul, map_sum, map_mul,
        grassmannMap_gen, embedSubLinear_single]
      rfl
    have hgen_mul_S : grassmannGen (Fin.cast (by omega) k.succ) * S =
        grassmannGen (Fin.cast (by omega) k.succ) * Sk := by
      rw [hS_eq, hSk_eq, mul_smul_comm, mul_smul_comm]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, Fin.sum_univ_succAbove _ k]
      have hrowk :
          grassmannGen (N := 2 * (m + 1)) (Fin.cast (by omega) k.succ) *
            ∑ j : Fin (2 * m + 1),
              A (Fin.cast (by omega) k.succ) (Fin.cast (by omega) j.succ) •
                (grassmannGen (Fin.cast (by omega) k.succ) *
                  grassmannGen (Fin.cast (by omega) j.succ)) = 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_eq_zero; intro j _
        rw [mul_smul_comm, ← mul_assoc, grassmannGen_sq, zero_mul, smul_zero]
      rw [hrowk, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.sum_univ_succAbove _ k]
      rw [mul_add (grassmannGen (N := 2 * (m + 1)) (Fin.cast (by omega) k.succ))]
      have hcolk :
          grassmannGen (N := 2 * (m + 1)) (Fin.cast (by omega) k.succ) *
            (A (f_k i) (Fin.cast (by omega) k.succ) •
              (grassmannGen (f_k i) * grassmannGen (Fin.cast (by omega) k.succ))) = 0 := by
        rw [mul_smul_comm, grassmannGen_anticomm (f_k i) _, mul_neg, ← mul_assoc,
          grassmannGen_sq, zero_mul, neg_zero, smul_zero]
      rw [hcolk, zero_add]
    have hSk_comm : Commute Sk (grassmannGen (Fin.cast (by omega) k.succ)) := by
      rw [hSk_eq]
      refine Commute.smul_left (Commute.sum_left _ _ _ fun i _ ↦
        Commute.sum_left _ _ _ fun j _ ↦ ?_) _
      exact (even_grassmann_comm (f_k i) (f_k j) _).smul_left _
    have hpow_S : ∀ r : ℕ, grassmannGen (Fin.cast (by omega) k.succ) * S ^ r =
        grassmannGen (Fin.cast (by omega) k.succ) * Sk ^ r := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        calc grassmannGen (Fin.cast (by omega) k.succ) * S ^ (r + 1)
            = (grassmannGen (Fin.cast (by omega) k.succ) * S ^ r) * S := by
                rw [pow_succ, mul_assoc]
          _ = (grassmannGen (Fin.cast (by omega) k.succ) * Sk ^ r) * S := by rw [ih]
          _ = Sk ^ r * (grassmannGen (Fin.cast (by omega) k.succ) * S) := by
                rw [(hSk_comm.pow_left r).symm.eq, mul_assoc]
          _ = Sk ^ r * (grassmannGen (Fin.cast (by omega) k.succ) * Sk) := by rw [hgen_mul_S]
          _ = (grassmannGen (Fin.cast (by omega) k.succ) * Sk ^ r) * Sk := by
                rw [← mul_assoc, (hSk_comm.pow_left r).eq]
          _ = grassmannGen (Fin.cast (by omega) k.succ) * Sk ^ (r + 1) := by
                rw [mul_assoc, ← pow_succ]
    have hmul_pow :
        grassmannGen 0 * grassmannGen (Fin.cast (by omega) k.succ) * S ^ m =
          grassmannGen 0 * grassmannGen (Fin.cast (by omega) k.succ) *
            grassmannMap (embedSubLinear k) (pfaffianAction Ak ^ m) := by
      rw [mul_assoc, hpow_S m, ← mul_assoc, map_pow]
    rw [hmul_pow, grassmannInt_mul_embedSub k (pfaffianAction Ak ^ m)]
    have hih := grassmannInt_pfaffian (hA.submatrix f_k)
    calc ((Nat.factorial m : ℂ)⁻¹) *
            (A 0 (Fin.cast (by omega) k.succ) *
              ((-1 : ℂ) ^ (k : ℕ) * grassmannInt (2 * m) (pfaffianAction Ak ^ m)))
        = (-1 : ℂ) ^ (k : ℕ) * A 0 (Fin.cast (by omega) k.succ) *
            (((Nat.factorial m : ℂ)⁻¹) * grassmannInt (2 * m) (pfaffianAction Ak ^ m)) := by ring
      _ = (-1 : ℂ) ^ (k : ℕ) * A 0 (Fin.cast (by omega) k.succ) * (hA.submatrix f_k).pfaffian := by
            rw [← grassmannInt_pfaffianAction_exp_eq_top, hih]

/-- Squaring the Pfaffian Berezin Gaussian integral recovers the determinant (eq. 3121, via
`Matrix.IsAlternating.pfaffian_sq_eq_det`). -/
theorem grassmannInt_pfaffian_sq_eq_det {m : ℕ} {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hA : A.IsAlternating) :
    (grassmannInt (2 * m) (grassmannExp m (pfaffianAction A))) ^ 2 = A.det := by
  rw [grassmannInt_pfaffian hA, hA.pfaffian_sq_eq_det]

/-- Jacobian determinant of the complex doubling substitution $x = \frac{1}{\sqrt{2}}(z^{(1)} + i
z^{(2)})$, $y = \frac{1}{\sqrt{2}}(z^{(1)} - i z^{(2)})$ (eq. 3107): $\det U = -i$ and
$(\det U)^{-1} = i$. -/
theorem doubling_jacobian_inv_det :
    let s : ℂ := (Real.sqrt 2 : ℂ)⁻¹
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![s, Complex.I * s; s, -Complex.I * s]
    U.det = -Complex.I ∧ U.det⁻¹ = Complex.I := by
  dsimp only
  have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hdet : (!![(Real.sqrt 2 : ℂ)⁻¹, Complex.I * (Real.sqrt 2 : ℂ)⁻¹;
      (Real.sqrt 2 : ℂ)⁻¹, -Complex.I * (Real.sqrt 2 : ℂ)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ).det =
      -Complex.I := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← sq, hsq]
    calc (Real.sqrt 2 : ℂ)⁻¹ * (-Complex.I * (Real.sqrt 2 : ℂ)⁻¹) -
            Complex.I * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹
        = -2 * Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
      _ = -Complex.I := by rw [hinv]; ring
  refine ⟨hdet, ?_⟩
  rw [hdet, inv_neg, Complex.inv_I, neg_neg]

/-- Exact complex doubling identity for any alternating matrix $A$ (eqs. 3095–3114): under
$x_i = \frac{1}{\sqrt{2}}(z^{(1)}_i + i z^{(2)}_i)$ and
$y_i = \frac{1}{\sqrt{2}}(z^{(1)}_i - i z^{(2)}_i)$, the cross terms cancel identically:
$$\sum_{i,j} A_{ij} x_i y_j = \frac{1}{2} \sum_{i,j} A_{ij}
  \bigl(z^{(1)}_i z^{(1)}_j + z^{(2)}_i z^{(2)}_j\bigr).$$ -/
theorem pfaffian_doubling_split {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsAlternating) :
    let x : Fin n → GrassmannAlg (2 * n) := fun i ↦
      (Real.sqrt 2 : ℂ)⁻¹ • (grassmannX i + Complex.I • grassmannY i)
    let y : Fin n → GrassmannAlg (2 * n) := fun i ↦
      (Real.sqrt 2 : ℂ)⁻¹ • (grassmannX i - Complex.I • grassmannY i)
    (∑ i : Fin n, ∑ j : Fin n, A i j • (x i * y j)) =
      (1 / 2 : ℂ) • ∑ i : Fin n, ∑ j : Fin n,
        A i j • (grassmannX i * grassmannX j + grassmannY i * grassmannY j) := by
  dsimp only
  have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← sq, hsq, one_div]
  have hexpand : ∀ i j : Fin n,
      A i j • (((Real.sqrt 2 : ℂ)⁻¹ • (grassmannX i + Complex.I • grassmannY i)) *
        ((Real.sqrt 2 : ℂ)⁻¹ • (grassmannX j - Complex.I • grassmannY j))) =
      (1 / 2 : ℂ) • A i j • (grassmannX i * grassmannX j + grassmannY i * grassmannY j) +
      (1 / 2 : ℂ) • A i j • ((-Complex.I) • (grassmannX i * grassmannY j) +
        Complex.I • (grassmannY i * grassmannX j)) := by
    intro i j
    rw [smul_mul_smul_comm, hinv, smul_comm (A i j) (1 / 2 : ℂ), ← smul_add, ← smul_add]
    congr 1; congr 1
    rw [add_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, smul_mul_smul_comm,
      Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, neg_smul]
    abel
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.smul_sum]
  suffices hcross :
      (∑ i : Fin n, ∑ j : Fin n,
        A i j • ((-Complex.I) • (grassmannX i * grassmannY j) +
          Complex.I • (grassmannY i * grassmannX j))) = 0 by
    rw [hcross, smul_zero, add_zero]
  simp_rw [smul_add, Finset.sum_add_distrib]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, A i j • (Complex.I • (grassmannY i * grassmannX j))) =
      -(∑ i : Fin n, ∑ j : Fin n, A i j • ((-Complex.I) • (grassmannX i * grassmannY j))) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA.apply_symm i j, grassmannY_def, grassmannX_def, grassmannGen_anticomm,
      smul_neg, smul_neg, neg_smul, neg_neg, neg_smul, smul_neg, neg_neg]
  rw [hswap, add_neg_cancel]

end Papers.arxiv_2504_09661
