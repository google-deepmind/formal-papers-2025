module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "A note on modular
   properties of non-principal and non-coprincipal admissible $C^{(1)}_2$-modules of integer
   level", arXiv:2512.10556, https://arxiv.org/abs/2512.10556. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.Modular.Gamma0TwoGenerators
public import PaperLib.NumberTheory.ModularForms.KacTheta.Transform
public import Papers.arxiv_2512_10556.AdmissibleNumerator

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Modular Transformations and $\Gamma_0(2)$-Invariance of Admissible $C_2^{(1)}$ Characters

This module formalizes Section 3.2 and the first main theorem from the Introduction of
Minoru Wakimoto (`arXiv:2512.10556`):
1. A general finite-dimensional $\Gamma_0(2)$-invariance criterion for weight-$0$ Kac slash
   actions (`kacSlash_zero_gamma0Two_invariant_of_span`).
2. Proposition 3.1(2): $ST^2S$-, $T$-, and $(-I)$-transformations of the covariant admissible
   $C_2^{(1)}$ Weyl numerator `c2WeylNumerator` at weight $\ell = 2$.
3. Proposition 3.2(2): $S$-, $T$-, $ST^2S$-, and $(-I)$-transformations of the $C_2^{(1)}$
   Weyl denominator `c2WeylDenominator` at weight $\ell = 2$.
4. Proposition 3.3(2)–(3): $ST^2S$-, $T$-, and $(-I)$-transformations of the covariant admissible
   character `c2AdmissibleChar` at weight $\ell = 0$.
5. Full $\Gamma_0(2)$-invariance and finite-dimensionality of the span `c2AdmissibleCharSpan K`
   of admissible $C_2^{(1)}$-module characters at integer level $K \ge -1$.

All theorems in this file are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2512_10556

open Complex Real
open UpperHalfPlane hiding I
open ModularForm hiding eta
open scoped ModularForm MatrixGroups

/-! ### 1. General Finite-Dimensional $\Gamma_0(2)$-Invariance Criterion -/

private def kacSlashLinear {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ℓ : ℂ) (Q : V → ℂ) (A : SL(2, ℤ)) :
    (ℍ → V → ℂ → ℂ) →ₗ[ℂ] (ℍ → V → ℂ → ℂ) where
  toFun := kacSlash ℓ Q A
  map_add' := kacSlash_add ℓ Q A
  map_smul' := fun c F ↦ by simpa using kacSlash_smul ℓ Q A c F

private lemma kacSlash_zero_inv_mem_of_finiteDimensional
    {V : Type*} [AddCommGroup V] [Module ℂ V] {Q : V → ℂ}
    (hQ : ∀ (c : ℂ) (v : V), Q (c • v) = c ^ 2 * Q v)
    (W : Submodule ℂ (ℍ → V → ℂ → ℂ)) [FiniteDimensional ℂ W]
    (A : SL(2, ℤ)) (hA : ∀ F ∈ W, kacSlash 0 Q A F ∈ W) :
    ∀ F ∈ W, kacSlash 0 Q A⁻¹ F ∈ W := by
  let f : W →ₗ[ℂ] W := (kacSlashLinear 0 Q A).restrict (fun F hF ↦ hA F hF)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hval : kacSlash 0 Q A x.1 = kacSlash 0 Q A y.1 := congrArg Subtype.val hxy
    apply Subtype.ext
    calc
      x.1 = kacSlash 0 Q 1 x.1 := (kacSlash_one 0 Q x.1).symm
      _ = kacSlash 0 Q (A * A⁻¹) x.1 := by rw [mul_inv_cancel]
      _ = kacSlash 0 Q A⁻¹ (kacSlash 0 Q A x.1) := kacSlash_zero_mul hQ A A⁻¹ x.1
      _ = kacSlash 0 Q A⁻¹ (kacSlash 0 Q A y.1) := by rw [hval]
      _ = kacSlash 0 Q (A * A⁻¹) y.1 := (kacSlash_zero_mul hQ A A⁻¹ y.1).symm
      _ = kacSlash 0 Q 1 y.1 := by rw [mul_inv_cancel]
      _ = y.1 := kacSlash_one 0 Q y.1
  have hf_surj : Function.Surjective f := LinearMap.surjective_of_injective hf_inj
  intro F hF
  obtain ⟨⟨G, hG⟩, hFG⟩ := hf_surj ⟨F, hF⟩
  have hval : kacSlash 0 Q A G = F := congrArg Subtype.val hFG
  have hinv : kacSlash 0 Q A⁻¹ F = G := by
    rw [← hval, ← kacSlash_zero_mul hQ A A⁻¹ G, mul_inv_cancel, kacSlash_one]
  rwa [hinv]

private lemma kacSlash_mem_span_of_generators
    {V : Type*} [AddCommGroup V] [Module ℂ V] {Q : V → ℂ} {ι : Type*}
    (gen : ι → ℍ → V → ℂ → ℂ) (ℓ : ℂ) (A : SL(2, ℤ))
    (hgen : ∀ i, kacSlash ℓ Q A (gen i) ∈ Submodule.span ℂ (Set.range gen)) :
    ∀ F ∈ Submodule.span ℂ (Set.range gen),
      kacSlash ℓ Q A F ∈ Submodule.span ℂ (Set.range gen) := by
  set W := Submodule.span ℂ (Set.range gen)
  have hle : W.map (kacSlashLinear ℓ Q A) ≤ W := by
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hgen i
  intro F hF
  exact hle ⟨F, hF, rfl⟩

/-- If a finite family of functions generates a $\mathbb{C}$-subspace preserved by the weight-$0$
Kac slash actions of `ModularGroup.T` and `ModularGroup.ST2S`, then the spanned subspace is
invariant under the entire congruence subgroup $\Gamma_0(2)$. -/
theorem kacSlash_zero_gamma0Two_invariant_of_span
    {V : Type*} [AddCommGroup V] [Module ℂ V] {Q : V → ℂ}
    (hQ : ∀ (c : ℂ) (v : V), Q (c • v) = c ^ 2 * Q v)
    {ι : Type*} [Finite ι] (gen : ι → ℍ → V → ℂ → ℂ)
    (hT : ∀ i, kacSlash 0 Q ModularGroup.T (gen i) ∈ Submodule.span ℂ (Set.range gen))
    (hST2S : ∀ i, kacSlash 0 Q ModularGroup.ST2S (gen i) ∈ Submodule.span ℂ (Set.range gen))
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 2)
    {F : ℍ → V → ℂ → ℂ} (hF : F ∈ Submodule.span ℂ (Set.range gen)) :
    kacSlash 0 Q γ F ∈ Submodule.span ℂ (Set.range gen) := by
  set W := Submodule.span ℂ (Set.range gen)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range gen)
  have hT_all : ∀ G ∈ W, kacSlash 0 Q ModularGroup.T G ∈ W :=
    kacSlash_mem_span_of_generators gen 0 ModularGroup.T hT
  have hST2S_all : ∀ G ∈ W, kacSlash 0 Q ModularGroup.ST2S G ∈ W :=
    kacSlash_mem_span_of_generators gen 0 ModularGroup.ST2S hST2S
  have hmain : ∀ G ∈ W, kacSlash 0 Q γ G ∈ W := by
    refine ModularGroup.gamma0Two_induction
      (p := fun A ↦ ∀ G ∈ W, kacSlash 0 Q A G ∈ W) hγ ?_ hT_all ?_ hST2S_all ?_ ?_
    · intro G hG; rwa [kacSlash_one]
    · exact kacSlash_zero_inv_mem_of_finiteDimensional hQ W ModularGroup.T hT_all
    · exact kacSlash_zero_inv_mem_of_finiteDimensional hQ W ModularGroup.ST2S hST2S_all
    · intro x y _ _ ihx ihy G hG
      rw [kacSlash_zero_mul hQ x y G]
      exact ihy _ (ihx G hG)
  exact hmain F hF

/-! ### 2. Modular Transformations of the Weyl Numerator (Proposition 3.1(2)) -/

private lemma two_mul_toNat_cast_C {K : ℤ} (hK : -1 ≤ K) :
    ((2 * (K + 3).toNat : ℕ) : ℂ) = 2 * ((K : ℂ) + 3) := by
  have h1 : ((K + 3).toNat : ℤ) = K + 3 := Int.toNat_of_nonneg (by omega)
  have h2 : ((K + 3).toNat : ℂ) = (K : ℂ) + 3 := by exact_mod_cast h1
  push_cast; rw [h2]

private lemma K_add_three_ne_zero_C {K : ℤ} (hK : -1 ≤ K) : ((K : ℂ) + 3) ≠ 0 := by
  exact_mod_cast (by omega : (K + 3 : ℤ) ≠ 0)

private lemma neg_one_SL_one_zero : ((-1 : SL(2, ℤ)) 1 0 : ℂ) = 0 := by
  have h : (-1 : SL(2, ℤ)) 1 0 = 0 := by
    change (-(1 : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = 0
    simp
  exact_mod_cast h

private lemma denom_neg_one_SL (τ : ℍ) : denom (-1 : SL(2, ℤ)) τ = -1 := by
  have h10 : (-1 : SL(2, ℤ)) 1 0 = 0 := by
    change (-(1 : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = 0; simp
  have h11 : (-1 : SL(2, ℤ)) 1 1 = -1 := by
    change (-(1 : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 = -1; simp
  rw [ModularGroup.denom_apply]
  change (((-1 : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((-1 : SL(2, ℤ)) 1 1 : ℤ) : ℂ) = -1
  simp [h10, h11]

private lemma neg_one_SL_smul (τ : ℍ) : (-1 : SL(2, ℤ)) • τ = τ := by
  apply UpperHalfPlane.ext
  have hdet : 0 < (((-1 : SL(2, ℤ)) : GL (Fin 2) ℝ).det : ℝ) := by simp
  rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos hdet, UpperHalfPlane.num,
    UpperHalfPlane.denom]
  simp

private lemma cexp_neg_two_div_two_log_neg_one :
    cexp (-(2 / 2 : ℂ) * Complex.log (-1 : ℂ)) = -1 := by
  rw [div_self (by norm_num : (2 : ℂ) ≠ 0), neg_one_mul, Complex.log_neg_one, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

private lemma cexp_neg_one_log_eq_sq (w : ℂ) :
    cexp (-(2 / 2 : ℂ) * Complex.log w) =
      cexp (-(1 / 2 : ℂ) * Complex.log w) * cexp (-(1 / 2 : ℂ) * Complex.log w) := by
  rw [← Complex.exp_add]; congr 1; ring

private lemma cexp_neg_one_log_eq_pow_four_div_sq (w : ℂ) :
    cexp (-(2 / 2 : ℂ) * Complex.log w) =
      cexp (-(1 / 2 : ℂ) * Complex.log w) ^ 4 / cexp (-(1 / 2 : ℂ) * Complex.log w) ^ 2 := by
  have hne : cexp (-(1 / 2 : ℂ) * Complex.log w) ≠ 0 := Complex.exp_ne_zero _
  rw [cexp_neg_one_log_eq_sq]
  field_simp [hne]

/-- Proposition 3.1(2)(i) (`paper:prop:2025-1105a`): $ST^2S$-transformation of the covariant
admissible Weyl numerator `c2WeylNumerator` at weight $\ell = 2$ and $Q(z) = z_0^2 + z_1^2$. -/
theorem c2WeylNumerator_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    kacSlash 2 c2QuadForm ModularGroup.ST2S (c2WeylNumerator K n₁ n₂) τ z t =
      (kacGaussSum (2 * (K + 3).toNat) ^ 2 / (4 * ((K : ℂ) + 3) ^ 2)) *
        cexp (-π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (8 * ((K : ℂ) + 3))) *
        ∑ k₁ ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter
            (fun k : ℕ ↦ (k : ℤ) % 2 = (n₁ : ℤ) % 2),
          ∑ k₂ ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter
              (fun k : ℕ ↦ (k : ℤ) % 2 = (n₂ : ℤ) % 2),
            cexp (-π * I * ((k₁ : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (8 * ((K : ℂ) + 3))) *
              Complex.sin (π * (n₁ : ℂ) * (k₁ : ℂ) / (4 * ((K : ℂ) + 3))) *
              Complex.sin (π * (n₂ : ℂ) * (k₂ : ℂ) / (4 * ((K : ℂ) + 3))) *
              c2WeylNumerator K k₁ k₂ τ z t := by
  set m : ℕ := 2 * (K + 3).toNat
  have hm : 0 < m := by omega
  have heven : Even m := ⟨(K + 3).toNat, by simp [m]; ring⟩
  have hmC : (m : ℂ) = 2 * ((K : ℂ) + 3) := two_mul_toNat_cast_C hK
  have hK3 : ((K : ℂ) + 3) ≠ 0 := K_add_three_ne_zero_C hK
  set d := denom ModularGroup.ST2S τ
  have hd : d ≠ 0 := denom_ne_zero ModularGroup.ST2S τ
  set L := cexp (-(1 / 2 : ℂ) * Complex.log d)
  rw [kacSlash_apply, ModularGroup.ST2S_one_zero, c2WeylNumerator_eq_kacTheta hK]
  simp only [Pi.smul_apply, smul_eq_mul, c2QuadForm_apply, Int.cast_ofNat]
  have hstep1 :
      cexp (-(2 / 2 : ℂ) * Complex.log d) *
          (cexp (2 * π * I * ((K : ℂ) + 3) * (t - 2 * (z 0 ^ 2 + z 1 ^ 2) / (2 * d))) *
            (kacTheta (n₁ : ℤ) m (ModularGroup.ST2S • τ) (d⁻¹ * z 0) -
              kacTheta (-(n₁ : ℤ)) m (ModularGroup.ST2S • τ) (d⁻¹ * z 0)) *
            (kacTheta (n₂ : ℤ) m (ModularGroup.ST2S • τ) (d⁻¹ * z 1) -
              kacTheta (-(n₂ : ℤ)) m (ModularGroup.ST2S • τ) (d⁻¹ * z 1))) =
        cexp (2 * π * I * ((K : ℂ) + 3) * (t - 2 * (z 0 ^ 2 + z 1 ^ 2) / (2 * d))) *
          (L * (kacTheta (n₁ : ℤ) m (ModularGroup.ST2S • τ) (d⁻¹ * z 0) -
            kacTheta (-(n₁ : ℤ)) m (ModularGroup.ST2S • τ) (d⁻¹ * z 0))) *
          (L * (kacTheta (n₂ : ℤ) m (ModularGroup.ST2S • τ) (d⁻¹ * z 1) -
            kacTheta (-(n₂ : ℤ)) m (ModularGroup.ST2S • τ) (d⁻¹ * z 1))) := by
    rw [cexp_neg_one_log_eq_sq]; simp only [L]; ring
  rw [hstep1, kacTheta_sub_neg_ST2S_sin hm heven (n₁ : ℤ) τ (z 0),
    kacTheta_sub_neg_ST2S_sin hm heven (n₂ : ℤ) τ (z 1)]
  have hexp_t :
      cexp (2 * π * I * ((K : ℂ) + 3) * (t - 2 * (z 0 ^ 2 + z 1 ^ 2) / (2 * d))) *
          cexp (π * I * (m : ℂ) * z 0 ^ 2 / d) *
          cexp (π * I * (m : ℂ) * z 1 ^ 2 / d) =
        cexp (2 * π * I * ((K : ℂ) + 3) * t) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    rw [hmC]; field_simp [hd]; ring
  have hconst :
      (-kacGaussSum m / (m : ℂ)) * (-kacGaussSum m / (m : ℂ)) =
        kacGaussSum m ^ 2 / (4 * ((K : ℂ) + 3) ^ 2) := by
    rw [hmC]; field_simp [hK3]; ring
  have hprod_sum :
      (∑ k₁ ∈ (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (n₁ : ℤ) % 2),
        cexp (-π * I * (((n₁ : ℤ) : ℂ) ^ 2 + (k₁ : ℂ) ^ 2) / (4 * (m : ℂ))) *
          Complex.sin (π * ((n₁ : ℤ) : ℂ) * (k₁ : ℂ) / (2 * (m : ℂ))) *
          (kacTheta (k₁ : ℤ) m τ (z 0) - kacTheta (-(k₁ : ℤ)) m τ (z 0))) *
      (∑ k₂ ∈ (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (n₂ : ℤ) % 2),
        cexp (-π * I * (((n₂ : ℤ) : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (4 * (m : ℂ))) *
          Complex.sin (π * ((n₂ : ℤ) : ℂ) * (k₂ : ℂ) / (2 * (m : ℂ))) *
          (kacTheta (k₂ : ℤ) m τ (z 1) - kacTheta (-(k₂ : ℤ)) m τ (z 1))) =
      cexp (-π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (8 * ((K : ℂ) + 3))) *
        ∑ k₁ ∈ (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (n₁ : ℤ) % 2),
          ∑ k₂ ∈ (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (n₂ : ℤ) % 2),
            cexp (-π * I * ((k₁ : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (8 * ((K : ℂ) + 3))) *
              Complex.sin (π * (n₁ : ℂ) * (k₁ : ℂ) / (4 * ((K : ℂ) + 3))) *
              Complex.sin (π * (n₂ : ℂ) * (k₂ : ℂ) / (4 * ((K : ℂ) + 3))) *
              ((kacTheta (k₁ : ℤ) m τ (z 0) - kacTheta (-(k₁ : ℤ)) m τ (z 0)) *
                (kacTheta (k₂ : ℤ) m τ (z 1) - kacTheta (-(k₂ : ℤ)) m τ (z 1))) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hexp_nk :
        cexp (-π * I * (((n₁ : ℤ) : ℂ) ^ 2 + (k₁ : ℂ) ^ 2) / (4 * (m : ℂ))) *
            cexp (-π * I * (((n₂ : ℤ) : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (4 * (m : ℂ))) =
          cexp (-π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (8 * ((K : ℂ) + 3))) *
            cexp (-π * I * ((k₁ : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (8 * ((K : ℂ) + 3))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      rw [hmC, Int.cast_natCast, Int.cast_natCast]; field_simp [hK3]; ring
    have hsin₁ : π * ((n₁ : ℤ) : ℂ) * (k₁ : ℂ) / (2 * (m : ℂ)) =
        π * (n₁ : ℂ) * (k₁ : ℂ) / (4 * ((K : ℂ) + 3)) := by
      rw [hmC, Int.cast_natCast]; field_simp [hK3]; ring
    have hsin₂ : π * ((n₂ : ℤ) : ℂ) * (k₂ : ℂ) / (2 * (m : ℂ)) =
        π * (n₂ : ℂ) * (k₂ : ℂ) / (4 * ((K : ℂ) + 3)) := by
      rw [hmC, Int.cast_natCast]; field_simp [hK3]; ring
    rw [hsin₁, hsin₂]
    calc
      cexp (-π * I * (((n₁ : ℤ) : ℂ) ^ 2 + (k₁ : ℂ) ^ 2) / (4 * (m : ℂ))) *
          Complex.sin (π * (n₁ : ℂ) * (k₁ : ℂ) / (4 * ((K : ℂ) + 3))) *
          (kacTheta (k₁ : ℤ) m τ (z 0) - kacTheta (-(k₁ : ℤ)) m τ (z 0)) *
        (cexp (-π * I * (((n₂ : ℤ) : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (4 * (m : ℂ))) *
          Complex.sin (π * (n₂ : ℂ) * (k₂ : ℂ) / (4 * ((K : ℂ) + 3))) *
          (kacTheta (k₂ : ℤ) m τ (z 1) - kacTheta (-(k₂ : ℤ)) m τ (z 1)))
        = (cexp (-π * I * (((n₁ : ℤ) : ℂ) ^ 2 + (k₁ : ℂ) ^ 2) / (4 * (m : ℂ))) *
            cexp (-π * I * (((n₂ : ℤ) : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (4 * (m : ℂ)))) *
          Complex.sin (π * (n₁ : ℂ) * (k₁ : ℂ) / (4 * ((K : ℂ) + 3))) *
          Complex.sin (π * (n₂ : ℂ) * (k₂ : ℂ) / (4 * ((K : ℂ) + 3))) *
          ((kacTheta (k₁ : ℤ) m τ (z 0) - kacTheta (-(k₁ : ℤ)) m τ (z 0)) *
            (kacTheta (k₂ : ℤ) m τ (z 1) - kacTheta (-(k₂ : ℤ)) m τ (z 1))) := by ring
      _ = _ := by rw [hexp_nk]; ring
  calc
    cexp (2 * π * I * ((K : ℂ) + 3) * (t - 2 * (z 0 ^ 2 + z 1 ^ 2) / (2 * d))) *
        (cexp (π * I * (m : ℂ) * z 0 ^ 2 / d) * (-kacGaussSum m / (m : ℂ)) *
          ∑ k₁ ∈ (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (n₁ : ℤ) % 2),
            cexp (-π * I * (((n₁ : ℤ) : ℂ) ^ 2 + (k₁ : ℂ) ^ 2) / (4 * (m : ℂ))) *
              Complex.sin (π * ((n₁ : ℤ) : ℂ) * (k₁ : ℂ) / (2 * (m : ℂ))) *
              (kacTheta (k₁ : ℤ) m τ (z 0) - kacTheta (-(k₁ : ℤ)) m τ (z 0))) *
        (cexp (π * I * (m : ℂ) * z 1 ^ 2 / d) * (-kacGaussSum m / (m : ℂ)) *
          ∑ k₂ ∈ (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (n₂ : ℤ) % 2),
            cexp (-π * I * (((n₂ : ℤ) : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (4 * (m : ℂ))) *
              Complex.sin (π * ((n₂ : ℤ) : ℂ) * (k₂ : ℂ) / (2 * (m : ℂ))) *
              (kacTheta (k₂ : ℤ) m τ (z 1) - kacTheta (-(k₂ : ℤ)) m τ (z 1)))
      = (cexp (2 * π * I * ((K : ℂ) + 3) * (t - 2 * (z 0 ^ 2 + z 1 ^ 2) / (2 * d))) *
          cexp (π * I * (m : ℂ) * z 0 ^ 2 / d) * cexp (π * I * (m : ℂ) * z 1 ^ 2 / d)) *
        ((-kacGaussSum m / (m : ℂ)) * (-kacGaussSum m / (m : ℂ))) *
        ((∑ k₁ ∈ (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (n₁ : ℤ) % 2),
            cexp (-π * I * (((n₁ : ℤ) : ℂ) ^ 2 + (k₁ : ℂ) ^ 2) / (4 * (m : ℂ))) *
              Complex.sin (π * ((n₁ : ℤ) : ℂ) * (k₁ : ℂ) / (2 * (m : ℂ))) *
              (kacTheta (k₁ : ℤ) m τ (z 0) - kacTheta (-(k₁ : ℤ)) m τ (z 0))) *
          (∑ k₂ ∈ (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (n₂ : ℤ) % 2),
            cexp (-π * I * (((n₂ : ℤ) : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (4 * (m : ℂ))) *
              Complex.sin (π * ((n₂ : ℤ) : ℂ) * (k₂ : ℂ) / (2 * (m : ℂ))) *
              (kacTheta (k₂ : ℤ) m τ (z 1) - kacTheta (-(k₂ : ℤ)) m τ (z 1)))) := by ring
    _ = (kacGaussSum m ^ 2 / (4 * ((K : ℂ) + 3) ^ 2)) *
        cexp (-π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (8 * ((K : ℂ) + 3))) *
        (cexp (2 * π * I * ((K : ℂ) + 3) * t) *
          ∑ k₁ ∈ (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (n₁ : ℤ) % 2),
            ∑ k₂ ∈ (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (n₂ : ℤ) % 2),
              cexp (-π * I * ((k₁ : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (8 * ((K : ℂ) + 3))) *
                Complex.sin (π * (n₁ : ℂ) * (k₁ : ℂ) / (4 * ((K : ℂ) + 3))) *
                Complex.sin (π * (n₂ : ℂ) * (k₂ : ℂ) / (4 * ((K : ℂ) + 3))) *
                ((kacTheta (k₁ : ℤ) m τ (z 0) - kacTheta (-(k₁ : ℤ)) m τ (z 0)) *
                  (kacTheta (k₂ : ℤ) m τ (z 1) - kacTheta (-(k₂ : ℤ)) m τ (z 1)))) := by
      rw [hexp_t, hconst, hprod_sum]; ring
    _ = _ := by
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [c2WeylNumerator_eq_kacTheta hK]; ring

/-- Proposition 3.1(2)(ii) (`paper:prop:2025-1105a`): $T$-transformation of `c2WeylNumerator` at
weight $\ell = 2$ and $Q(z) = z_0^2 + z_1^2$. -/
theorem c2WeylNumerator_kacSlash_T {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    kacSlash 2 c2QuadForm ModularGroup.T (c2WeylNumerator K n₁ n₂) τ z t =
      cexp (π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (4 * ((K : ℂ) + 3))) *
        c2WeylNumerator K n₁ n₂ τ z t := by
  set m : ℕ := 2 * (K + 3).toNat
  have hm : 0 < m := by omega
  have hmC : (m : ℂ) = 2 * ((K : ℂ) + 3) := two_mul_toNat_cast_C hK
  have hK3 : ((K : ℂ) + 3) ≠ 0 := K_add_three_ne_zero_C hK
  rw [kacSlash_T, c2WeylNumerator_eq_kacTheta hK, c2WeylNumerator_eq_kacTheta hK,
    kacTheta_T hm (n₁ : ℤ), kacTheta_T hm (-(n₁ : ℤ)),
    kacTheta_T hm (n₂ : ℤ), kacTheta_T hm (-(n₂ : ℤ))]
  simp only [Int.cast_neg, Int.cast_natCast, neg_sq]
  have hexp :
      cexp (π * I * (n₁ : ℂ) ^ 2 / (2 * (m : ℂ))) *
          cexp (π * I * (n₂ : ℂ) ^ 2 / (2 * (m : ℂ))) =
        cexp (π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (4 * ((K : ℂ) + 3))) := by
    rw [← Complex.exp_add]; congr 1; rw [hmC]; field_simp [hK3]; ring
  calc
    cexp (2 * π * I * ((K : ℂ) + 3) * t) *
        (cexp (π * I * (n₁ : ℂ) ^ 2 / (2 * (m : ℂ))) * kacTheta (n₁ : ℤ) m τ (z 0) -
          cexp (π * I * (n₁ : ℂ) ^ 2 / (2 * (m : ℂ))) * kacTheta (-(n₁ : ℤ)) m τ (z 0)) *
        (cexp (π * I * (n₂ : ℂ) ^ 2 / (2 * (m : ℂ))) * kacTheta (n₂ : ℤ) m τ (z 1) -
          cexp (π * I * (n₂ : ℂ) ^ 2 / (2 * (m : ℂ))) * kacTheta (-(n₂ : ℤ)) m τ (z 1))
      = (cexp (π * I * (n₁ : ℂ) ^ 2 / (2 * (m : ℂ))) *
          cexp (π * I * (n₂ : ℂ) ^ 2 / (2 * (m : ℂ)))) *
        (cexp (2 * π * I * ((K : ℂ) + 3) * t) *
          (kacTheta (n₁ : ℤ) m τ (z 0) - kacTheta (-(n₁ : ℤ)) m τ (z 0)) *
          (kacTheta (n₂ : ℤ) m τ (z 1) - kacTheta (-(n₂ : ℤ)) m τ (z 1))) := by ring
    _ = _ := by rw [hexp]

/-- Action of $-I \in \mathrm{SL}_2(\mathbb{Z})$ on `c2WeylNumerator` at weight $\ell = 2$. -/
theorem c2WeylNumerator_kacSlash_neg_one (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    kacSlash 2 c2QuadForm (-1 : SL(2, ℤ)) (c2WeylNumerator K n₁ n₂) τ z t =
      -c2WeylNumerator K n₁ n₂ τ z t := by
  rw [kacSlash_apply, denom_neg_one_SL, neg_one_SL_smul, neg_one_SL_one_zero,
    cexp_neg_two_div_two_log_neg_one]
  simp only [inv_neg, inv_one, neg_one_smul, zero_mul, zero_div, sub_zero, neg_one_mul]
  congr 1
  rw [c2WeylNumerator_eq_altSum_c2WeylTransSum, c2WeylNumerator_eq_altSum_c2WeylTransSum]
  have h1 : (-z : Fin 2 → ℂ) = ![-z 0, -z 1] := by
    funext i; fin_cases i <;> rfl
  have h2 : ![-(-z : Fin 2 → ℂ) 0, (-z : Fin 2 → ℂ) 1] = ![z 0, -z 1] := by
    funext i; fin_cases i <;> simp
  have h3 : ![(-z : Fin 2 → ℂ) 0, -(-z : Fin 2 → ℂ) 1] = ![-z 0, z 1] := by
    funext i; fin_cases i <;> simp
  have h4 : ![-(-z : Fin 2 → ℂ) 0, -(-z : Fin 2 → ℂ) 1] = z := by
    funext i; fin_cases i <;> simp
  rw [h2, h3, h4, h1]; ring

/-! ### 3. Modular Transformations of the Weyl Denominator (Proposition 3.2(2)) -/

/-- Proposition 3.2(2)(i) (`prop:2025-727a`): $S$-transformation of `c2WeylDenominator` at weight
$\ell = 2$ and $Q(z) = z_0^2 + z_1^2$. -/
theorem c2WeylDenominator_kacSlash_S (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    kacSlash 2 c2QuadForm ModularGroup.S c2WeylDenominator τ z t =
      -I * c2WeylDenominator τ z t := by
  set L := cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ))
  have hL : L ≠ 0 := Complex.exp_ne_zero _
  have hη : ModularForm.eta (τ : ℂ) ≠ 0 := eta_ne_zero τ.im_pos
  have hηS : ModularForm.eta (ModularGroup.S • τ : ℍ) ≠ 0 := eta_ne_zero (ModularGroup.S • τ).im_pos
  rw [kacSlash_S, c2WeylDenominator_eq_mumfordTheta, c2WeylDenominator_eq_mumfordTheta]
  simp only [Pi.smul_apply, smul_eq_mul, c2QuadForm_apply]
  have hz10 : (τ : ℂ)⁻¹ * z 1 - (τ : ℂ)⁻¹ * z 0 = (τ : ℂ)⁻¹ * (z 1 - z 0) := by ring
  have hz01 : (τ : ℂ)⁻¹ * z 0 + (τ : ℂ)⁻¹ * z 1 = (τ : ℂ)⁻¹ * (z 0 + z 1) := by ring
  rw [hz10, hz01]
  have hfactor :
      cexp (-(2 / 2 : ℂ) * Complex.log (τ : ℂ)) *
          (cexp (6 * π * I * (t - (z 0 ^ 2 + z 1 ^ 2) / (2 * (τ : ℂ)))) /
              ModularForm.eta (ModularGroup.S • τ : ℍ) ^ 2 *
            mumfordTheta 1 1 (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * z 0) *
            mumfordTheta 1 1 (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * z 1) *
            mumfordTheta 1 1 (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * (z 1 - z 0)) *
            mumfordTheta 1 1 (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * (z 0 + z 1))) =
        cexp (6 * π * I * (t - (z 0 ^ 2 + z 1 ^ 2) / (2 * (τ : ℂ)))) /
            (L * ModularForm.eta (ModularGroup.S • τ : ℍ)) ^ 2 *
          (L * mumfordTheta 1 1 (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * z 0)) *
          (L * mumfordTheta 1 1 (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * z 1)) *
          (L * mumfordTheta 1 1 (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * (z 1 - z 0))) *
          (L * mumfordTheta 1 1 (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * (z 0 + z 1))) := by
    rw [cexp_neg_one_log_eq_pow_four_div_sq]; simp only [L]; field_simp [hL, hηS]
  rw [hfactor, eta_S τ,
    mumfordTheta_S (Or.inr rfl) (Or.inr rfl) τ (z 0),
    mumfordTheta_S (Or.inr rfl) (Or.inr rfl) τ (z 1),
    mumfordTheta_S (Or.inr rfl) (Or.inr rfl) τ (z 1 - z 0),
    mumfordTheta_S (Or.inr rfl) (Or.inr rfl) τ (z 0 + z 1)]
  have hexp_t :
      cexp (6 * π * I * (t - (z 0 ^ 2 + z 1 ^ 2) / (2 * (τ : ℂ)))) *
          cexp (π * I * z 0 ^ 2 / (τ : ℂ)) *
          cexp (π * I * z 1 ^ 2 / (τ : ℂ)) *
          cexp (π * I * (z 1 - z 0) ^ 2 / (τ : ℂ)) *
          cexp (π * I * (z 0 + z 1) ^ 2 / (τ : ℂ)) =
        cexp (6 * π * I * t) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; field_simp [τ.ne_zero]; ring
  have hphase :
      (cexp (-π * I / 4) ^ 4 * (-I : ℂ) ^ 4) / cexp (-π * I / 4) ^ 2 = -I := by
    have hI4 : (-I : ℂ) ^ 4 = 1 := by ring_nf; simp
    have hsq : cexp (-π * I / 4) ^ 2 = -I := by
      rw [sq, ← Complex.exp_add, show -π * I / 4 + -π * I / 4 = -(π / 2 * I) by ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
      field_simp [Complex.I_ne_zero]; simp [Complex.I_sq]
    have h4 : cexp (-π * I / 4) ^ 4 = cexp (-π * I / 4) ^ 2 * cexp (-π * I / 4) ^ 2 := by ring
    rw [hI4, mul_one, h4, hsq]; field_simp [Complex.I_ne_zero]
  have hcexp_ne : cexp (-π * I / 4) ≠ 0 := Complex.exp_ne_zero _
  calc
    cexp (6 * π * I * (t - (z 0 ^ 2 + z 1 ^ 2) / (2 * (τ : ℂ)))) /
        (cexp (-π * I / 4) * ModularForm.eta (τ : ℂ)) ^ 2 *
        (cexp (π * I * z 0 ^ 2 / (τ : ℂ)) * cexp (-π * I / 4) * (-I) ^ ((1 : ℤ) * 1) *
          mumfordTheta 1 1 τ (z 0)) *
        (cexp (π * I * z 1 ^ 2 / (τ : ℂ)) * cexp (-π * I / 4) * (-I) ^ ((1 : ℤ) * 1) *
          mumfordTheta 1 1 τ (z 1)) *
        (cexp (π * I * (z 1 - z 0) ^ 2 / (τ : ℂ)) * cexp (-π * I / 4) * (-I) ^ ((1 : ℤ) * 1) *
          mumfordTheta 1 1 τ (z 1 - z 0)) *
        (cexp (π * I * (z 0 + z 1) ^ 2 / (τ : ℂ)) * cexp (-π * I / 4) * (-I) ^ ((1 : ℤ) * 1) *
          mumfordTheta 1 1 τ (z 0 + z 1))
      = ((cexp (-π * I / 4) ^ 4 * (-I : ℂ) ^ 4) / cexp (-π * I / 4) ^ 2) *
          ((cexp (6 * π * I * (t - (z 0 ^ 2 + z 1 ^ 2) / (2 * (τ : ℂ)))) *
            cexp (π * I * z 0 ^ 2 / (τ : ℂ)) * cexp (π * I * z 1 ^ 2 / (τ : ℂ)) *
            cexp (π * I * (z 1 - z 0) ^ 2 / (τ : ℂ)) * cexp (π * I * (z 0 + z 1) ^ 2 / (τ : ℂ))) /
            ModularForm.eta (τ : ℂ) ^ 2 *
          mumfordTheta 1 1 τ (z 0) * mumfordTheta 1 1 τ (z 1) *
          mumfordTheta 1 1 τ (z 1 - z 0) * mumfordTheta 1 1 τ (z 0 + z 1)) := by
        simp only [one_mul, zpow_one]; field_simp [hcexp_ne, hη]
    _ = _ := by rw [hphase, hexp_t]

/-- Proposition 3.2(2)(ii) (`prop:2025-727a`): $T$-transformation of `c2WeylDenominator` at weight
$\ell = 2$ and $Q(z) = z_0^2 + z_1^2$. -/
theorem c2WeylDenominator_kacSlash_T (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    kacSlash 2 c2QuadForm ModularGroup.T c2WeylDenominator τ z t =
      cexp (5 * π * I / 6) * c2WeylDenominator τ z t := by
  have hη : ModularForm.eta (τ : ℂ) ≠ 0 := eta_ne_zero τ.im_pos
  have hcexp_ne : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  rw [kacSlash_T, c2WeylDenominator_eq_mumfordTheta, c2WeylDenominator_eq_mumfordTheta,
    eta_T τ,
    mumfordTheta_T (Or.inr rfl) 1 τ (z 0),
    mumfordTheta_T (Or.inr rfl) 1 τ (z 1),
    mumfordTheta_T (Or.inr rfl) 1 τ (z 1 - z 0),
    mumfordTheta_T (Or.inr rfl) 1 τ (z 0 + z 1)]
  simp only [one_ne_zero, ↓reduceIte]
  have hphase : cexp (π * I / 4) ^ 4 / cexp (π * I / 12) ^ 2 = cexp (5 * π * I / 6) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_sub]; congr 1; ring
  calc
    cexp (6 * π * I * t) / (cexp (π * I / 12) * ModularForm.eta (τ : ℂ)) ^ 2 *
        (cexp (π * I / 4) * mumfordTheta 1 1 τ (z 0)) *
        (cexp (π * I / 4) * mumfordTheta 1 1 τ (z 1)) *
        (cexp (π * I / 4) * mumfordTheta 1 1 τ (z 1 - z 0)) *
        (cexp (π * I / 4) * mumfordTheta 1 1 τ (z 0 + z 1))
      = (cexp (π * I / 4) ^ 4 / cexp (π * I / 12) ^ 2) *
          (cexp (6 * π * I * t) / ModularForm.eta (τ : ℂ) ^ 2 *
            mumfordTheta 1 1 τ (z 0) * mumfordTheta 1 1 τ (z 1) *
            mumfordTheta 1 1 τ (z 1 - z 0) * mumfordTheta 1 1 τ (z 0 + z 1)) := by
        field_simp [hcexp_ne, hη]
    _ = _ := by rw [hphase]

/-- Proposition 3.2(2)(iii) (`prop:2025-727a`): $ST^2S$-transformation of `c2WeylDenominator` at
weight $\ell = 2$ and $Q(z) = z_0^2 + z_1^2$. -/
theorem c2WeylDenominator_kacSlash_ST2S (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    kacSlash 2 c2QuadForm ModularGroup.ST2S c2WeylDenominator τ z t =
      cexp (2 * π * I / 3) * c2WeylDenominator τ z t := by
  set d := denom ModularGroup.ST2S τ
  have hd : d ≠ 0 := denom_ne_zero ModularGroup.ST2S τ
  set L := cexp (-(1 / 2 : ℂ) * Complex.log d)
  have hL : L ≠ 0 := Complex.exp_ne_zero _
  have hη : ModularForm.eta (τ : ℂ) ≠ 0 := eta_ne_zero τ.im_pos
  have hηS : ModularForm.eta (ModularGroup.ST2S • τ : ℍ) ≠ 0 :=
    eta_ne_zero (ModularGroup.ST2S • τ).im_pos
  rw [kacSlash_apply, ModularGroup.ST2S_one_zero, c2WeylDenominator_eq_mumfordTheta,
    c2WeylDenominator_eq_mumfordTheta]
  simp only [Pi.smul_apply, smul_eq_mul, c2QuadForm_apply, Int.cast_ofNat]
  have hz10 : d⁻¹ * z 1 - d⁻¹ * z 0 = d⁻¹ * (z 1 - z 0) := by ring
  have hz01 : d⁻¹ * z 0 + d⁻¹ * z 1 = d⁻¹ * (z 0 + z 1) := by ring
  rw [hz10, hz01]
  have hfactor :
      cexp (-(2 / 2 : ℂ) * Complex.log d) *
          (cexp (6 * π * I * (t - 2 * (z 0 ^ 2 + z 1 ^ 2) / (2 * d))) /
              ModularForm.eta (ModularGroup.ST2S • τ : ℍ) ^ 2 *
            mumfordTheta 1 1 (ModularGroup.ST2S • τ) (d⁻¹ * z 0) *
            mumfordTheta 1 1 (ModularGroup.ST2S • τ) (d⁻¹ * z 1) *
            mumfordTheta 1 1 (ModularGroup.ST2S • τ) (d⁻¹ * (z 1 - z 0)) *
            mumfordTheta 1 1 (ModularGroup.ST2S • τ) (d⁻¹ * (z 0 + z 1))) =
        cexp (6 * π * I * (t - 2 * (z 0 ^ 2 + z 1 ^ 2) / (2 * d))) /
            (L * ModularForm.eta (ModularGroup.ST2S • τ : ℍ)) ^ 2 *
          (L * mumfordTheta 1 1 (ModularGroup.ST2S • τ) (d⁻¹ * z 0)) *
          (L * mumfordTheta 1 1 (ModularGroup.ST2S • τ) (d⁻¹ * z 1)) *
          (L * mumfordTheta 1 1 (ModularGroup.ST2S • τ) (d⁻¹ * (z 1 - z 0))) *
          (L * mumfordTheta 1 1 (ModularGroup.ST2S • τ) (d⁻¹ * (z 0 + z 1))) := by
    rw [cexp_neg_one_log_eq_pow_four_div_sq]; simp only [L]; field_simp [hL, hηS]
  rw [hfactor, eta_ST2S τ,
    mumfordTheta_ST2S (Or.inr rfl) (Or.inr rfl) τ (z 0),
    mumfordTheta_ST2S (Or.inr rfl) (Or.inr rfl) τ (z 1),
    mumfordTheta_ST2S (Or.inr rfl) (Or.inr rfl) τ (z 1 - z 0),
    mumfordTheta_ST2S (Or.inr rfl) (Or.inr rfl) τ (z 0 + z 1)]
  have hsign : -(I ^ ((1 : ℤ) + 1)) * (-1 : ℂ) ^ ((1 : ℤ) * 1) = -1 := by
    rw [show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) * 1 = 1 by rfl, zpow_two, zpow_one,
      Complex.I_mul_I]; ring
  rw [hsign]
  have hexp_t :
      cexp (6 * π * I * (t - 2 * (z 0 ^ 2 + z 1 ^ 2) / (2 * d))) *
          cexp (2 * π * I * z 0 ^ 2 / d) *
          cexp (2 * π * I * z 1 ^ 2 / d) *
          cexp (2 * π * I * (z 1 - z 0) ^ 2 / d) *
          cexp (2 * π * I * (z 0 + z 1) ^ 2 / d) =
        cexp (6 * π * I * t) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; field_simp [hd]; ring
  have hphase : (1 : ℂ) / cexp (-π * I / 3) ^ 2 = cexp (2 * π * I / 3) := by
    rw [← Complex.exp_nat_mul, one_div, ← Complex.exp_neg]; congr 1; ring
  have hcexp_ne : cexp (-π * I / 3) ≠ 0 := Complex.exp_ne_zero _
  calc
    cexp (6 * π * I * (t - 2 * (z 0 ^ 2 + z 1 ^ 2) / (2 * d))) /
        (cexp (-π * I / 3) * ModularForm.eta (τ : ℂ)) ^ 2 *
        (cexp (2 * π * I * z 0 ^ 2 / d) * (-1) * mumfordTheta 1 1 τ (z 0)) *
        (cexp (2 * π * I * z 1 ^ 2 / d) * (-1) * mumfordTheta 1 1 τ (z 1)) *
        (cexp (2 * π * I * (z 1 - z 0) ^ 2 / d) * (-1) * mumfordTheta 1 1 τ (z 1 - z 0)) *
        (cexp (2 * π * I * (z 0 + z 1) ^ 2 / d) * (-1) * mumfordTheta 1 1 τ (z 0 + z 1))
      = ((1 : ℂ) / cexp (-π * I / 3) ^ 2) *
          ((cexp (6 * π * I * (t - 2 * (z 0 ^ 2 + z 1 ^ 2) / (2 * d))) *
            cexp (2 * π * I * z 0 ^ 2 / d) * cexp (2 * π * I * z 1 ^ 2 / d) *
            cexp (2 * π * I * (z 1 - z 0) ^ 2 / d) * cexp (2 * π * I * (z 0 + z 1) ^ 2 / d)) /
            ModularForm.eta (τ : ℂ) ^ 2 *
          mumfordTheta 1 1 τ (z 0) * mumfordTheta 1 1 τ (z 1) *
          mumfordTheta 1 1 τ (z 1 - z 0) * mumfordTheta 1 1 τ (z 0 + z 1)) := by
        field_simp [hcexp_ne, hη]
    _ = _ := by rw [hphase, hexp_t]

/-- Action of $-I \in \mathrm{SL}_2(\mathbb{Z})$ on `c2WeylDenominator` at weight $\ell = 2$. -/
theorem c2WeylDenominator_kacSlash_neg_one (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    kacSlash 2 c2QuadForm (-1 : SL(2, ℤ)) c2WeylDenominator τ z t =
      -c2WeylDenominator τ z t := by
  rw [kacSlash_apply, denom_neg_one_SL, neg_one_SL_smul, neg_one_SL_one_zero,
    cexp_neg_two_div_two_log_neg_one]
  simp only [inv_neg, inv_one, neg_one_smul, zero_mul, zero_div, sub_zero, neg_one_mul]
  congr 1
  rw [c2WeylDenominator_eq_mumfordTheta, c2WeylDenominator_eq_mumfordTheta]
  simp only [Pi.neg_apply, show -z 1 - -z 0 = -(z 1 - z 0) by ring,
    show -z 0 + -z 1 = -(z 0 + z 1) by ring, mumfordTheta_neg_z]
  simp

/-! ### 4. Modular Transformations of the Admissible Character (Proposition 3.3(2)–(3)) -/

private lemma c2AdmissibleChar_kacSlash_zero (K : ℤ) (n₁ n₂ : ℕ) (A : SL(2, ℤ))
    (τ : ℍ) (z : Fin 2 → ℂ) (t : ℂ) :
    kacSlash 0 c2QuadForm A (c2AdmissibleChar K n₁ n₂) τ z t =
      kacSlash 2 c2QuadForm A (c2WeylNumerator K n₁ n₂) τ z t /
        kacSlash 2 c2QuadForm A c2WeylDenominator τ z t := by
  have hdiv := kacSlash_div 2 2 c2QuadForm A (c2WeylNumerator K n₁ n₂) c2WeylDenominator
  rw [sub_self] at hdiv
  have hfun : c2AdmissibleChar K n₁ n₂ = c2WeylNumerator K n₁ n₂ / c2WeylDenominator := by
    ext τ' z' t'; exact c2AdmissibleChar_apply K n₁ n₂ τ' z' t'
  rw [hfun, hdiv]; rfl

/-- Proposition 3.3(2) (`paper:prop:2025-1105d`): $ST^2S$-transformation of the covariant
admissible character `c2AdmissibleChar` at weight $\ell = 0$ and $Q(z) = z_0^2 + z_1^2$. -/
theorem c2AdmissibleChar_kacSlash_ST2S {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    kacSlash 0 c2QuadForm ModularGroup.ST2S (c2AdmissibleChar K n₁ n₂) τ z t =
      -(kacGaussSum (2 * (K + 3).toNat) ^ 2 / (4 * ((K : ℂ) + 3) ^ 2)) *
        cexp (π * I / 3) *
        cexp (-π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (8 * ((K : ℂ) + 3))) *
        ∑ k₁ ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter
            (fun k : ℕ ↦ (k : ℤ) % 2 = (n₁ : ℤ) % 2),
          ∑ k₂ ∈ (Finset.Ioo 0 (2 * (K + 3).toNat)).filter
              (fun k : ℕ ↦ (k : ℤ) % 2 = (n₂ : ℤ) % 2),
            cexp (-π * I * ((k₁ : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (8 * ((K : ℂ) + 3))) *
              Complex.sin (π * (n₁ : ℂ) * (k₁ : ℂ) / (4 * ((K : ℂ) + 3))) *
              Complex.sin (π * (n₂ : ℂ) * (k₂ : ℂ) / (4 * ((K : ℂ) + 3))) *
              c2AdmissibleChar K k₁ k₂ τ z t := by
  rw [c2AdmissibleChar_kacSlash_zero, c2WeylNumerator_kacSlash_ST2S hK,
    c2WeylDenominator_kacSlash_ST2S, mul_div_mul_comm]
  have hphase : (1 : ℂ) / cexp (2 * π * I / 3) = -cexp (π * I / 3) := by
    rw [one_div, ← Complex.exp_neg,
      show -(2 * π * I / 3) = -(π * I) + π * I / 3 by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  have hpref :
      (kacGaussSum (2 * (K + 3).toNat) ^ 2 / (4 * ((K : ℂ) + 3) ^ 2)) *
          cexp (-π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (8 * ((K : ℂ) + 3))) /
          cexp (2 * π * I / 3) =
        -(kacGaussSum (2 * (K + 3).toNat) ^ 2 / (4 * ((K : ℂ) + 3) ^ 2)) *
          cexp (π * I / 3) *
          cexp (-π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (8 * ((K : ℂ) + 3))) := by
    rw [div_eq_mul_one_div, hphase]; ring
  rw [hpref]; congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [mul_div_assoc, c2AdmissibleChar_apply]

/-- Proposition 3.3(3) (`paper:prop:2025-1105d`): $T$-transformation of the covariant
admissible character `c2AdmissibleChar` at weight $\ell = 0$ and $Q(z) = z_0^2 + z_1^2$. -/
theorem c2AdmissibleChar_kacSlash_T {K : ℤ} (hK : -1 ≤ K) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    kacSlash 0 c2QuadForm ModularGroup.T (c2AdmissibleChar K n₁ n₂) τ z t =
      -cexp (π * I / 6) *
        cexp (π * I * ((n₁ : ℂ) ^ 2 + (n₂ : ℂ) ^ 2) / (4 * ((K : ℂ) + 3))) *
        c2AdmissibleChar K n₁ n₂ τ z t := by
  rw [c2AdmissibleChar_kacSlash_zero, c2WeylNumerator_kacSlash_T hK,
    c2WeylDenominator_kacSlash_T, mul_div_mul_comm, ← c2AdmissibleChar_apply]
  congr 1
  have hphase : (1 : ℂ) / cexp (5 * π * I / 6) = -cexp (π * I / 6) := by
    rw [one_div, ← Complex.exp_neg,
      show -(5 * π * I / 6) = -(π * I) + π * I / 6 by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  rw [div_eq_mul_one_div, hphase]; ring

/-- Invariance of `c2AdmissibleChar` under $-I \in \mathrm{SL}_2(\mathbb{Z})$ at weight
$\ell = 0$. -/
theorem c2AdmissibleChar_kacSlash_neg_one (K : ℤ) (n₁ n₂ : ℕ) (τ : ℍ)
    (z : Fin 2 → ℂ) (t : ℂ) :
    kacSlash 0 c2QuadForm (-1 : SL(2, ℤ)) (c2AdmissibleChar K n₁ n₂) τ z t =
      c2AdmissibleChar K n₁ n₂ τ z t := by
  rw [c2AdmissibleChar_kacSlash_zero, c2WeylNumerator_kacSlash_neg_one,
    c2WeylDenominator_kacSlash_neg_one, neg_div_neg_eq, c2AdmissibleChar_apply]

/-! ### 5. Main Theorem 1: $\Gamma_0(2)$-Invariance of the Admissible Character Space -/

/-- The finite index set of pairs `(n₁, n₂)` parametrizing the admissible $C_2^{(1)}$-weights
in $P_K^+(S_{(1)}^\vee)$ at integer level $K$. -/
abbrev AdmissibleIndex (K : ℤ) : Type :=
  {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ p.1 < 2 * (K + 3).toNat ∧
    p.2 < 2 * (K + 3).toNat ∧ p.1 % 2 ≠ p.2 % 2}

/-- Finiteness of `AdmissibleIndex K`, witnessed by injection into
`Fin (2 * (K + 3).toNat) × Fin (2 * (K + 3).toNat)`. -/
local instance instFiniteAdmissibleIndex (K : ℤ) : Finite (AdmissibleIndex K) := by
  let f : AdmissibleIndex K → Fin (2 * (K + 3).toNat) × Fin (2 * (K + 3).toNat) :=
    fun p ↦ (⟨p.1.1, p.2.2.2.1⟩, ⟨p.1.2, p.2.2.2.2.1⟩)
  refine Finite.of_injective f ?_
  intro p q h
  have h1 : p.1.1 = q.1.1 := congrArg (fun x ↦ x.1.val) h
  have h2 : p.1.2 = q.1.2 := congrArg (fun x ↦ x.2.val) h
  exact Subtype.ext (Prod.ext h1 h2)

/-- The $\mathbb{C}$-linear span of the admissible $C_2^{(1)}$-module characters at integer
level $K$, indexed by $P_K^+(S_{(1)}^\vee)$. -/
def c2AdmissibleCharSpan (K : ℤ) : Submodule ℂ (ℍ → (Fin 2 → ℂ) → ℂ → ℂ) :=
  Submodule.span ℂ {F | ∃ n₁ n₂ : ℕ,
    admissibleWeight (K : ℚ) n₁ n₂ ∈ admissibleWeightSet 1 (K : ℚ) ∧
      F = c2AdmissibleChar K n₁ n₂}

theorem c2AdmissibleCharSpan_def (K : ℤ) :
    c2AdmissibleCharSpan K =
      Submodule.span ℂ {F | ∃ n₁ n₂ : ℕ,
        admissibleWeight (K : ℚ) n₁ n₂ ∈ admissibleWeightSet 1 (K : ℚ) ∧
          F = c2AdmissibleChar K n₁ n₂} := by rfl

/-- Any character `c2AdmissibleChar K n₁ n₂` with `admissibleWeight (K : ℚ) n₁ n₂` in
`admissibleWeightSet 1 (K : ℚ)` belongs to `c2AdmissibleCharSpan K`. -/
theorem c2AdmissibleChar_mem_span {K : ℤ} {n₁ n₂ : ℕ}
    (h : admissibleWeight (K : ℚ) n₁ n₂ ∈ admissibleWeightSet 1 (K : ℚ)) :
    c2AdmissibleChar K n₁ n₂ ∈ c2AdmissibleCharSpan K :=
  Submodule.subset_span ⟨n₁, n₂, h, rfl⟩

private lemma c2AdmissibleCharSpan_eq_range {K : ℤ} (hK : -1 ≤ K) :
    c2AdmissibleCharSpan K =
      Submodule.span ℂ
        (Set.range (fun p : AdmissibleIndex K ↦ c2AdmissibleChar K p.1.1 p.1.2)) := by
  rw [c2AdmissibleCharSpan_def]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨n₁, n₂, hmem, rfl⟩
    rw [mem_admissibleWeightSet_one_iff hK] at hmem
    obtain ⟨m₁, m₂, hm₁, hm₂, hlt₁, hlt₂, hpar, heq⟩ := hmem
    obtain ⟨rfl, rfl⟩ := admissibleWeight_injective (K : ℚ) heq
    exact ⟨⟨(n₁, n₂), hm₁, hm₂, hlt₁, hlt₂, hpar⟩, rfl⟩
  · rintro ⟨⟨⟨n₁, n₂⟩, hn₁, hn₂, hlt₁, hlt₂, hpar⟩, rfl⟩
    refine ⟨n₁, n₂, ?_, rfl⟩
    rw [mem_admissibleWeightSet_one_iff hK]
    exact ⟨n₁, n₂, hn₁, hn₂, hlt₁, hlt₂, hpar, rfl⟩

/-- Finite-dimensionality of `c2AdmissibleCharSpan K` for integer level $K \ge -1$. -/
theorem finiteDimensional_c2AdmissibleCharSpan {K : ℤ} (hK : -1 ≤ K) :
    FiniteDimensional ℂ (c2AdmissibleCharSpan K) := by
  rw [c2AdmissibleCharSpan_eq_range hK]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Main Theorem 1 (Introduction): For integer level $K \ge -1$, the finite-dimensional space
`c2AdmissibleCharSpan K` of admissible $C_2^{(1)}$-module characters is invariant under the full
congruence subgroup $\Gamma_0(2)$ via the weight-$0$ Kac slash action with quadratic form
$Q(z) = z_0^2 + z_1^2$. -/
theorem c2AdmissibleCharSpan_gamma0Two_invariant {K : ℤ} (hK : -1 ≤ K)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 2)
    {F : ℍ → (Fin 2 → ℂ) → ℂ → ℂ} (hF : F ∈ c2AdmissibleCharSpan K) :
    kacSlash 0 c2QuadForm γ F ∈ c2AdmissibleCharSpan K := by
  rw [c2AdmissibleCharSpan_eq_range hK] at hF ⊢
  let gen : AdmissibleIndex K → ℍ → (Fin 2 → ℂ) → ℂ → ℂ :=
    fun p ↦ c2AdmissibleChar K p.1.1 p.1.2
  refine kacSlash_zero_gamma0Two_invariant_of_span c2QuadForm_smul gen ?_ ?_ hγ hF
  · intro p
    have hEq : kacSlash 0 c2QuadForm ModularGroup.T (gen p) =
        (-cexp (π * I / 6) *
          cexp (π * I * ((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2) / (4 * ((K : ℂ) + 3)))) • gen p := by
      ext τ z t
      simpa [gen, Pi.smul_apply, smul_eq_mul] using
        c2AdmissibleChar_kacSlash_T hK p.1.1 p.1.2 τ z t
    rw [hEq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · intro p
    set m : ℕ := 2 * (K + 3).toNat
    set S₁ := (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (p.1.1 : ℤ) % 2)
    set S₂ := (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (p.1.2 : ℤ) % 2)
    have hEq : kacSlash 0 c2QuadForm ModularGroup.ST2S (gen p) =
        (-(kacGaussSum m ^ 2 / (4 * ((K : ℂ) + 3) ^ 2)) *
          cexp (π * I / 3) *
          cexp (-π * I * ((p.1.1 : ℂ) ^ 2 + (p.1.2 : ℂ) ^ 2) / (8 * ((K : ℂ) + 3)))) •
          ∑ k₁ ∈ S₁, ∑ k₂ ∈ S₂,
            (cexp (-π * I * ((k₁ : ℂ) ^ 2 + (k₂ : ℂ) ^ 2) / (8 * ((K : ℂ) + 3))) *
              Complex.sin (π * (p.1.1 : ℂ) * (k₁ : ℂ) / (4 * ((K : ℂ) + 3))) *
              Complex.sin (π * (p.1.2 : ℂ) * (k₂ : ℂ) / (4 * ((K : ℂ) + 3)))) •
              c2AdmissibleChar K k₁ k₂ := by
      ext τ z t
      simpa [gen, S₁, S₂, m, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using
        c2AdmissibleChar_kacSlash_ST2S hK p.1.1 p.1.2 τ z t
    rw [hEq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k₁ hk₁ ↦
      Submodule.sum_mem _ fun k₂ hk₂ ↦ Submodule.smul_mem _ _ ?_)
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Ioo] at hk₁ hk₂
    have hpar : k₁ % 2 ≠ k₂ % 2 := by
      have hp := p.2.2.2.2.2
      omega
    exact Submodule.subset_span ⟨⟨(k₁, k₂), hk₁.1.1, hk₂.1.1, hk₁.1.2, hk₂.1.2, hpar⟩, rfl⟩

end Papers.arxiv_2512_10556

end
