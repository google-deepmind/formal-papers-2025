module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23946.BilinearOperator
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# Hilbert Wrappers $\tilde{H}^2((-1, 1))$, $\tilde{H}^1((-1, 1))$, and Compact Embedding

Formalizes the paper-local Hilbert wrappers `H2ZeroHilbert` and `H1ZeroHilbert`, their isometric
and topological equivalences to `H2ZeroSlab` and `H1ZeroSlab`, the compact dense-range embedding
`embeddingH2ToH1`, and infinite-dimensionality of `H1ZeroHilbert k`.

## Main declarations

* `Papers.arxiv_2512_23946.H2ZeroHilbert`, `Papers.arxiv_2512_23946.H1ZeroHilbert`:
  paper-local Hilbert wrappers on `H2ZeroSlab` and `H1ZeroSlab`.
* `Papers.arxiv_2512_23946.embeddingH2ToH1`,
  `Papers.arxiv_2512_23946.isCompactOperator_embeddingH2ToH1`,
  `Papers.arxiv_2512_23946.denseRange_embeddingH2ToH1`: compact dense-range embedding
  $\tilde{H}^2((-1, 1)) \hookrightarrow \tilde{H}^1((-1, 1))$.
* `Papers.arxiv_2512_23946.not_finiteDimensional_H1ZeroHilbert`: infinite-dimensionality
  of `H1ZeroHilbert k` via orthogonal sine modes.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23946

open Filter MeasureTheory Set Topology
open scoped Distributions InnerProductSpace Interval

/-! ### Private integration and trace helpers on `[-1, 1]` -/

private lemma int_slab_eq_ii {f : ℝ → ℝ} :
    (∫ x, f x ∂slabMeasure1D) = ∫ x in (-1 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le neg_one_lt_one_slab.le, integral_Ioc_eq_integral_Ioo]

private lemma ii_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[slabMeasure1D] g) :
    ∫ x in (-1 : ℝ)..1, f x = ∫ x in (-1 : ℝ)..1, g x := by
  rw [← int_slab_eq_ii, ← int_slab_eq_ii]; exact integral_congr_ae h

private lemma l2_inner_eq_ii (u v : L2Slab1D) {f g : ℝ → ℝ}
    (hf : f =ᵐ[slabMeasure1D] (u : ℝ → ℝ)) (hg : g =ᵐ[slabMeasure1D] (v : ℝ → ℝ)) :
    ⟪u, v⟫_ℝ = ∫ x in (-1 : ℝ)..1, f x * g x := by
  rw [MeasureTheory.L2.inner_def, int_slab_eq_ii]; refine ii_congr_ae ?_
  filter_upwards [hf, hg] with x hxf hxg
  rw [RCLike.inner_apply, conj_trivial, hxf, hxg, mul_comm]

private lemma ii_mul {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun x ↦ f x * g x) volume (-1) 1 :=
  (hf.mul hg).intervalIntegrable_of_Icc neg_one_lt_one_slab.le

private lemma ii_lp_mul (u v : L2Slab1D) :
    IntervalIntegrable (fun x ↦ (u : ℝ → ℝ) x * (v : ℝ → ℝ) x) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_one_slab.le).mpr
    (((Lp.memLp u).mul (Lp.memLp v)).integrable le_rfl)

private lemma memLp_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    MemLp f 2 slabMeasure1D :=
  (memLp_two_iff_integrable_sq ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo)).mpr ((hf.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)

private lemma toH1_coe_eq (u : H2ZeroSlab) : u.toH1.1 = TauCeti.Wkp.lowerOrder 1 u.1 := by
  rw [← TauCeti.Wkp.firstOrder_one u.1]
  refine TauCeti.W1p.intervalRepresentativeL_injective neg_one_lt_one_slab ?_
  rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL neg_one_lt_one_slab
      (TauCeti.Wkp.firstOrder 1 u.1), H1ZeroSlab.val_ae_eq_value u.toH1,
    H2ZeroSlab.val_ae_eq_value u] with x hx1 hx2 hx3
  rw [H2ZeroSlab.val_def] at hx3; rw [TauCeti.Wkp.value_firstOrder 1 u.1] at hx1
  exact (hx2.symm.trans hx3).trans hx1

/-! ### Local Hilbert space wrappers for $\tilde{H}^2((-1, 1))$ and $\tilde{H}^1((-1, 1))$ -/

/-- Paper-local Hilbert space wrapper on `H2ZeroSlab` equipped with the $H^2((-1, 1))$ inner
product induced by `H2ZeroSlab.norm_sq_eq_integral`. -/
structure H2ZeroHilbert where
  /-- Underlying element of `H2ZeroSlab`. -/
  toSlab : H2ZeroSlab

namespace H2ZeroHilbert
/-- Extensionality for `H2ZeroHilbert`. -/
@[ext] theorem ext {u v : H2ZeroHilbert} (h : u.toSlab = v.toSlab) : u = v := by
  cases u; cases v; subst h; rfl
/-- Injectivity of `H2ZeroHilbert.toSlab`. -/
theorem toSlab_injective : Function.Injective toSlab := fun _ _ ↦ ext
instance instZero : Zero H2ZeroHilbert := ⟨⟨0⟩⟩
instance instAdd : Add H2ZeroHilbert := ⟨fun u v ↦ ⟨u.toSlab + v.toSlab⟩⟩
instance instNeg : Neg H2ZeroHilbert := ⟨fun u ↦ ⟨-u.toSlab⟩⟩
instance instSub : Sub H2ZeroHilbert := ⟨fun u v ↦ ⟨u.toSlab - v.toSlab⟩⟩
instance instSMulNat : SMul ℕ H2ZeroHilbert := ⟨fun n u ↦ ⟨n • u.toSlab⟩⟩
instance instSMulInt : SMul ℤ H2ZeroHilbert := ⟨fun z u ↦ ⟨z • u.toSlab⟩⟩
instance instSMulReal : SMul ℝ H2ZeroHilbert := ⟨fun c u ↦ ⟨c • u.toSlab⟩⟩
instance instAddCommGroup : AddCommGroup H2ZeroHilbert :=
  toSlab_injective.addCommGroup toSlab rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleReal : Module ℝ H2ZeroHilbert :=
  toSlab_injective.module ℝ ⟨⟨toSlab, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
@[simp] theorem toSlab_zero : (0 : H2ZeroHilbert).toSlab = 0 := by rfl
@[simp] theorem toSlab_add (u v : H2ZeroHilbert) : (u + v).toSlab = u.toSlab + v.toSlab := by rfl
@[simp] theorem toSlab_neg (u : H2ZeroHilbert) : (-u).toSlab = -u.toSlab := by rfl
@[simp] theorem toSlab_sub (u v : H2ZeroHilbert) : (u - v).toSlab = u.toSlab - v.toSlab := by rfl
@[simp] theorem toSlab_smul (c : ℝ) (u : H2ZeroHilbert) : (c • u).toSlab = c • u.toSlab := by rfl
private abbrev valL2 (u : H2ZeroHilbert) : L2Slab1D := TauCeti.Wkp.value 2 u.toSlab.1

/-- Inner product core on `H2ZeroHilbert` matching `‖(u.toSlab : Wkp ... 2 2)‖ ^ 2`. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ H2ZeroHilbert where
  inner u v := ⟪valL2 u, valL2 v⟫_ℝ + ⟪H1ZeroSlab.derivLp u.toSlab.toH1,
    H1ZeroSlab.derivLp v.toSlab.toH1⟫_ℝ + ⟪u.toSlab.deriv2Lp, v.toSlab.deriv2Lp⟫_ℝ
  conj_inner_symm u v := by simp only [starRingEnd_apply, star_trivial, real_inner_comm]
  re_inner_nonneg _ := by
    simpa only [RCLike.re_to_real] using add_nonneg
      (add_nonneg real_inner_self_nonneg real_inner_self_nonneg) real_inner_self_nonneg
  add_left u v w := by
    rw [show valL2 (u + v) = valL2 u + valL2 v from TauCeti.Wkp.value_add 2 u.toSlab.1 v.toSlab.1,
      (by simp_rw [← H2ZeroSlab.toH1CLM_apply]; exact map_add _ _ _ :
        (u + v).toSlab.toH1 = u.toSlab.toH1 + v.toSlab.toH1), H1ZeroSlab.derivLp_add, toSlab_add,
      H2ZeroSlab.deriv2Lp_add, inner_add_left, inner_add_left, inner_add_left]; ring
  smul_left u v r := by
    rw [show valL2 (r • u) = r • valL2 u from TauCeti.Wkp.value_smul 2 r u.toSlab.1,
      (by simp_rw [← H2ZeroSlab.toH1CLM_apply]; exact map_smul _ _ _ :
        (r • u).toSlab.toH1 = r • u.toSlab.toH1), H1ZeroSlab.derivLp_smul, toSlab_smul,
      H2ZeroSlab.deriv2Lp_smul, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]; ring
  definite u hu := ext <| H2ZeroSlab.deriv2Lp_eq_zero_iff.mp <| (inner_self_eq_zero (𝕜 := ℝ)).mp
    <| by change _ = (0 : ℝ) at hu; linarith [real_inner_self_nonneg (x := valL2 u),
      real_inner_self_nonneg (x := H1ZeroSlab.derivLp u.toSlab.toH1),
      real_inner_self_nonneg (x := u.toSlab.deriv2Lp)]

instance instNormedAddCommGroup : NormedAddCommGroup H2ZeroHilbert :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ H2ZeroHilbert _ _ _ innerCore
instance instInnerProductSpace : InnerProductSpace ℝ H2ZeroHilbert :=
  @InnerProductSpace.ofCore ℝ H2ZeroHilbert _ _ _ innerCore.toCore

/-- Explicit inner product formula on `H2ZeroHilbert`. -/
theorem inner_def (u v : H2ZeroHilbert) :
    ⟪u, v⟫_ℝ = (∫ x in (-1 : ℝ)..1, u.toSlab.val x * v.toSlab.val x) +
      (∫ x in (-1 : ℝ)..1, u.toSlab.deriv x * v.toSlab.deriv x) +
      (∫ x in (-1 : ℝ)..1, (u.toSlab.deriv2Lp : ℝ → ℝ) x * (v.toSlab.deriv2Lp : ℝ → ℝ) x) :=
  (l2_inner_eq_ii _ _ u.toSlab.val_ae_eq_value v.toSlab.val_ae_eq_value ▸
    l2_inner_eq_ii _ _ u.toSlab.deriv_ae_eq_derivLp v.toSlab.deriv_ae_eq_derivLp ▸
    l2_inner_eq_ii _ _ (.rfl : _ =ᵐ[slabMeasure1D] _) .rfl ▸ rfl)

/-- The Hilbert norm on `H2ZeroHilbert` coincides exactly with the `H2ZeroSlab` norm. -/
theorem norm_toSlab (u : H2ZeroHilbert) : ‖u‖ = ‖u.toSlab‖ :=
  (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg u.toSlab)).mp <| by
    rw [← real_inner_self_eq_norm_sq, inner_def,
      show ‖u.toSlab‖ ^ 2 = ‖(u.toSlab : TauCeti.Wkp volume unitIntervalOpens 2 2)‖ ^ 2 by rfl,
      H2ZeroSlab.norm_sq_eq_integral]; simp only [sq]

/-- Linear isometry equivalence between `H2ZeroHilbert` and `H2ZeroSlab`. -/
def equivSlab : H2ZeroHilbert ≃ₗᵢ[ℝ] H2ZeroSlab where
  toFun := toSlab; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' u := (norm_toSlab u).symm
theorem equivSlab_apply (u : H2ZeroHilbert) : equivSlab u = u.toSlab := by rfl
instance instCompleteSpace : CompleteSpace H2ZeroHilbert :=
  equivSlab.toIsometryEquiv.completeSpace_iff.mpr inferInstance
end H2ZeroHilbert

/-- Paper-local Hilbert space wrapper on `H1ZeroSlab` equipped with the $k$-weighted Dirichlet
inner product $\int_{-1}^1 (u' v' + k^2 u v)\,dx$. -/
structure H1ZeroHilbert (k : ℝ) where
  /-- Underlying element of `H1ZeroSlab`. -/
  toSlab : H1ZeroSlab

namespace H1ZeroHilbert
/-- Extensionality for `H1ZeroHilbert k`. -/
@[ext] theorem ext {k : ℝ} {u v : H1ZeroHilbert k} (h : u.toSlab = v.toSlab) : u = v := by
  cases u; cases v; subst h; rfl
/-- Injectivity of `H1ZeroHilbert.toSlab`. -/
theorem toSlab_injective (k : ℝ) : Function.Injective (toSlab (k := k)) := fun _ _ ↦ ext
instance instZero (k : ℝ) : Zero (H1ZeroHilbert k) := ⟨⟨0⟩⟩
instance instAdd (k : ℝ) : Add (H1ZeroHilbert k) := ⟨fun u v ↦ ⟨u.toSlab + v.toSlab⟩⟩
instance instNeg (k : ℝ) : Neg (H1ZeroHilbert k) := ⟨fun u ↦ ⟨-u.toSlab⟩⟩
instance instSub (k : ℝ) : Sub (H1ZeroHilbert k) := ⟨fun u v ↦ ⟨u.toSlab - v.toSlab⟩⟩
instance instSMulNat (k : ℝ) : SMul ℕ (H1ZeroHilbert k) := ⟨fun n u ↦ ⟨n • u.toSlab⟩⟩
instance instSMulInt (k : ℝ) : SMul ℤ (H1ZeroHilbert k) := ⟨fun z u ↦ ⟨z • u.toSlab⟩⟩
instance instSMulReal (k : ℝ) : SMul ℝ (H1ZeroHilbert k) := ⟨fun c u ↦ ⟨c • u.toSlab⟩⟩
instance instAddCommGroup (k : ℝ) : AddCommGroup (H1ZeroHilbert k) :=
  (toSlab_injective k).addCommGroup toSlab rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleReal (k : ℝ) : Module ℝ (H1ZeroHilbert k) :=
  (toSlab_injective k).module ℝ ⟨⟨toSlab, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
@[simp] theorem toSlab_zero (k : ℝ) : (0 : H1ZeroHilbert k).toSlab = 0 := by rfl
@[simp] theorem toSlab_add (k : ℝ) (u v : H1ZeroHilbert k) :
    (u + v).toSlab = u.toSlab + v.toSlab := by rfl
@[simp] theorem toSlab_neg (k : ℝ) (u : H1ZeroHilbert k) : (-u).toSlab = -u.toSlab := by rfl
@[simp] theorem toSlab_sub (k : ℝ) (u v : H1ZeroHilbert k) :
    (u - v).toSlab = u.toSlab - v.toSlab := by rfl
@[simp] theorem toSlab_smul (k : ℝ) (c : ℝ) (u : H1ZeroHilbert k) :
    (c • u).toSlab = c • u.toSlab := by rfl
private abbrev valL2 {k : ℝ} (u : H1ZeroHilbert k) : L2Slab1D := TauCeti.W1p.value u.toSlab.1

/-- Inner product core on `H1ZeroHilbert k` corresponding to `dirichletForm k`. -/
@[instance_reducible]
def innerCore (k : ℝ) : InnerProductSpace.Core ℝ (H1ZeroHilbert k) where
  inner u v :=
    ⟪H1ZeroSlab.derivLp u.toSlab, H1ZeroSlab.derivLp v.toSlab⟫_ℝ + k ^ 2 * ⟪valL2 u, valL2 v⟫_ℝ
  conj_inner_symm u v := by simp only [starRingEnd_apply, star_trivial, real_inner_comm]
  re_inner_nonneg _ := by
    simpa only [RCLike.re_to_real] using
      add_nonneg real_inner_self_nonneg (mul_nonneg (sq_nonneg k) real_inner_self_nonneg)
  add_left u v w := by
    rw [toSlab_add, H1ZeroSlab.derivLp_add,
      (by dsimp [valL2]; simp_rw [← TauCeti.W1p.valueL_apply]; exact map_add _ _ _ :
        valL2 (u + v) = valL2 u + valL2 v), inner_add_left, inner_add_left]; ring
  smul_left u v r := by
    rw [toSlab_smul, H1ZeroSlab.derivLp_smul,
      (by dsimp [valL2]; simp_rw [← TauCeti.W1p.valueL_apply]; exact map_smul _ _ _ :
        valL2 (r • u) = r • valL2 u), inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]; ring
  definite u hu := ext <| H1ZeroSlab.derivLp_eq_zero_iff.mp <| (inner_self_eq_zero (𝕜 := ℝ)).mp
    <| by change _ = (0 : ℝ) at hu; linarith [real_inner_self_nonneg (x := H1ZeroSlab.derivLp
      u.toSlab), mul_nonneg (sq_nonneg k) (real_inner_self_nonneg (x := valL2 u))]

instance instNormedAddCommGroup (k : ℝ) : NormedAddCommGroup (H1ZeroHilbert k) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (H1ZeroHilbert k) _ _ _ (innerCore k)
instance instInnerProductSpace (k : ℝ) : InnerProductSpace ℝ (H1ZeroHilbert k) :=
  @InnerProductSpace.ofCore ℝ (H1ZeroHilbert k) _ _ _ (innerCore k).toCore

/-- Explicit integral formula for the inner product on `H1ZeroHilbert k`. -/
theorem inner_def {k : ℝ} (u v : H1ZeroHilbert k) :
    ⟪u, v⟫_ℝ = ∫ x in (-1 : ℝ)..1,
      ((H1ZeroSlab.derivLp u.toSlab : ℝ → ℝ) x * (H1ZeroSlab.derivLp v.toSlab : ℝ → ℝ) x +
        k ^ 2 * u.toSlab.val x * v.toSlab.val x) := by
  change ⟪H1ZeroSlab.derivLp u.toSlab, H1ZeroSlab.derivLp v.toSlab⟫_ℝ +
    k ^ 2 * ⟪valL2 u, valL2 v⟫_ℝ = _
  rw [l2_inner_eq_ii _ _ .rfl .rfl,
    l2_inner_eq_ii _ _ u.toSlab.val_ae_eq_value v.toSlab.val_ae_eq_value,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (ii_lp_mul _ _)
      ((ii_mul u.toSlab.continuousOn_val v.toSlab.continuousOn_val).const_mul (k ^ 2))]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Continuous linear equivalence between `H1ZeroHilbert k` and `H1ZeroSlab`. -/
def equivSlab (k : ℝ) : H1ZeroHilbert k ≃L[ℝ] H1ZeroSlab :=
  let toL : H1ZeroHilbert k →ₗ[ℝ] H1ZeroSlab := ⟨⟨toSlab, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let invL : H1ZeroSlab →ₗ[ℝ] H1ZeroHilbert k := ⟨⟨mk, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hnq (u : H1ZeroHilbert k) :
      ‖u‖ ^ 2 = ‖H1ZeroSlab.derivLp u.toSlab‖ ^ 2 + k ^ 2 * ‖valL2 u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq (H1ZeroSlab.derivLp u.toSlab),
      ← real_inner_self_eq_norm_sq (valL2 u)]; rfl
  have hns (v : H1ZeroSlab) :
      ‖v‖ ^ 2 = ‖TauCeti.W1p.value v.1‖ ^ 2 + ‖H1ZeroSlab.derivLp v‖ ^ 2 :=
    (TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v.1).trans
      (by rw [H1ZeroSlab.derivLp_def])
  { toLinearMap := toL, invFun := invL, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    continuous_toFun := (toL.mkContinuous (Real.sqrt 3) fun u ↦ le_of_sq_le_sq (by
      have hp := H1ZeroSlab.integral_sq_le_two_mul_integral_deriv_sq u.toSlab; simp_rw [sq] at hp
      rw [← l2_inner_eq_ii _ _ u.toSlab.val_ae_eq_value u.toSlab.val_ae_eq_value,
        ← l2_inner_eq_ii _ _ .rfl .rfl, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at hp
      rw [mul_pow, Real.sq_sqrt (by norm_num), hnq]; change ‖u.toSlab‖ ^ 2 ≤ _; rw [hns]
      dsimp [valL2] at *; nlinarith [sq_nonneg k, sq_nonneg ‖TauCeti.W1p.value u.toSlab.1‖])
      (by positivity)).continuous,
    continuous_invFun := (invL.mkContinuous (Real.sqrt (1 + k ^ 2)) fun v ↦ le_of_sq_le_sq (by
      rw [mul_pow, Real.sq_sqrt (by positivity), hns]
      change ‖(⟨v⟩ : H1ZeroHilbert k)‖ ^ 2 ≤ _; rw [hnq]; dsimp [valL2]
      nlinarith [sq_nonneg k, sq_nonneg ‖TauCeti.W1p.value v.1‖,
        sq_nonneg ‖H1ZeroSlab.derivLp v‖]) (by positivity)).continuous }

@[simp] theorem toSlab_equivSlab_symm (k : ℝ) (v : H1ZeroSlab) :
    ((equivSlab k).symm v).toSlab = v := by rfl
instance instCompleteSpace (k : ℝ) : CompleteSpace (H1ZeroHilbert k) :=
  ((equivSlab k).toEquiv.toUniformEquivOfIsUniformInducing
    (equivSlab k).isUniformEmbedding.isUniformInducing).completeSpace_iff.mpr inferInstance
end H1ZeroHilbert

/-! ### Compactness, dense range, and infinite-dimensionality of `embeddingH2ToH1` -/

/-- Canonical compact dense-range embedding
$\tilde{H}^2((-1, 1)) \hookrightarrow \tilde{H}^1((-1, 1))$ between the Hilbert wrappers. -/
def embeddingH2ToH1 (k : ℝ) : H2ZeroHilbert →L[ℝ] H1ZeroHilbert k :=
  ((H1ZeroHilbert.equivSlab k).symm.toContinuousLinearMap).comp
    (H2ZeroSlab.toH1CLM.comp H2ZeroHilbert.equivSlab.toLinearIsometry.toContinuousLinearMap)

@[simp] theorem embeddingH2ToH1_apply (k : ℝ) (u : H2ZeroHilbert) :
    (embeddingH2ToH1 k u).toSlab = u.toSlab.toH1 := by
  change ((H1ZeroHilbert.equivSlab k).symm (H2ZeroSlab.toH1CLM u.toSlab)).toSlab = u.toSlab.toH1
  rw [H1ZeroHilbert.toSlab_equivSlab_symm, H2ZeroSlab.toH1CLM_apply]

/-- The inner product of embedded elements in `H1ZeroHilbert k` equals `dirichletForm k`. -/
theorem inner_embeddingH2ToH1 (k : ℝ) (u v : H2ZeroHilbert) :
    ⟪embeddingH2ToH1 k u, embeddingH2ToH1 k v⟫_ℝ = dirichletForm k u.toSlab v.toSlab := by
  rw [H1ZeroHilbert.inner_def, dirichletForm_def]; simp only [embeddingH2ToH1_apply]
  refine ii_congr_ae ?_
  filter_upwards [u.toSlab.deriv_ae_eq_derivLp, v.toSlab.deriv_ae_eq_derivLp] with x hxu hxv
  rw [hxu, hxv, H2ZeroSlab.val_def, H2ZeroSlab.val_def]

/-- Compactness of `embeddingH2ToH1 k` via Rellich–Kondrachov on $(-1, 1)$. -/
theorem isCompactOperator_embeddingH2ToH1 (k : ℝ) : IsCompactOperator (embeddingH2ToH1 k) := by
  let L := TauCeti.W1p.intervalLiftL (p := 2) (-1 : ℝ) 1
  let T := TauCeti.W1p.intervalTraceL (p := 2) neg_one_lt_one_slab
  let P₀ := (ContinuousLinearMap.id ℝ (TauCeti.W1p volume unitIntervalOpens 2) -
    L.comp T).codRestrict T.ker fun w ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; change T (w - L (T w)) = 0
    rw [map_sub, TauCeti.W1p.intervalTraceL_intervalLiftL neg_one_lt_one_slab, sub_self]
  let E₁ := ((H1ZeroHilbert.equivSlab k).symm.toContinuousLinearMap).comp
    (P₀.comp (TauCeti.Wkp.firstOrderL 0))
  let E₂ := H2ZeroSlab.toWkpCLM.comp
    H2ZeroHilbert.equivSlab.toLinearIsometry.toContinuousLinearMap
  have hcomp : embeddingH2ToH1 k = E₁.comp ((TauCeti.Wkp.lowerOrderL (mu := volume)
      (Omega := unitIntervalOpens) (p := 2) 1).comp E₂) := ContinuousLinearMap.ext fun u ↦
    H1ZeroHilbert.ext <| by
      have hP₀ : P₀ u.toSlab.toH1.1 = u.toSlab.toH1 := Subtype.ext <| by
        change u.toSlab.toH1.1 - L (T u.toSlab.toH1.1) = u.toSlab.toH1.1
        simp [show T u.toSlab.toH1.1 = 0 from u.toSlab.toH1.2]
      change (embeddingH2ToH1 k u).toSlab = ((H1ZeroHilbert.equivSlab k).symm
        (P₀ (TauCeti.Wkp.firstOrderL 0 (TauCeti.Wkp.lowerOrderL 1 (E₂ u))))).toSlab
      rw [embeddingH2ToH1_apply, show E₂ u = u.toSlab.1 from H2ZeroSlab.toWkpCLM_apply u.toSlab,
        TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.firstOrder_zero,
        ← toH1_coe_eq, hP₀, H1ZeroHilbert.toSlab_equivSlab_symm]
  exact hcomp ▸ ((TauCeti.Wkp.isCompactOperator_lowerOrderL_interval (p := 2)
    (by simp) neg_one_lt_one_slab 1).comp_clm E₂).clm_comp E₁

/-- Dense range of `embeddingH2ToH1 k : H2ZeroHilbert →L[ℝ] H1ZeroHilbert k`. -/
theorem denseRange_embeddingH2ToH1 (k : ℝ) : DenseRange (embeddingH2ToH1 k) := by
  let J := embeddingH2ToH1 k
  change Dense (LinearMap.range (J : H2ZeroHilbert →ₗ[ℝ] H1ZeroHilbert k) :
    Set (H1ZeroHilbert k))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]; intro h hh
  have horth (w : H2ZeroSlab) : ⟪J ⟨w⟩, h⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans <| (Submodule.mem_orthogonal' _ h).mp hh (J ⟨w⟩) ⟨⟨w⟩, rfl⟩
  have hloc1 : LocallyIntegrableOn (H1ZeroSlab.derivLp h.toSlab : ℝ → ℝ)
      (unitIntervalOpens : Set ℝ) volume := IntegrableOn.locallyIntegrableOn
    ((Lp.memLp (H1ZeroSlab.derivLp h.toSlab)).integrable one_le_two)
  have hloc2 : LocallyIntegrableOn (fun x ↦ k ^ 2 * h.toSlab.val x) (unitIntervalOpens : Set ℝ)
      volume := (((continuousOn_const.mul h.toSlab.continuousOn_val).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self).locallyIntegrableOn
  have hweak2 : TauCeti.HasWeakLineDerivOn volume unitIntervalOpens
      (H1ZeroSlab.derivLp h.toSlab : ℝ → ℝ) (fun x ↦ k ^ 2 * h.toSlab.val x) 1 := by
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hloc1, hloc2, fun φ ↦ ?_⟩
    have hbd {x : ℝ} (hx : x ∉ unitIntervalOpens) : (φ : ℝ → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport (hx <| φ.tsupport_subset ·)
    let w := H2ZeroSlab.ofContDiff2 (φ.contDiff.of_le (by simp)) (hbd (by simp)) (hbd (by simp))
    have h0 := horth w
    rw [H1ZeroHilbert.inner_def, embeddingH2ToH1_apply, ← int_slab_eq_ii] at h0
    have hint : (∫ x in (unitIntervalOpens : Set ℝ),
          lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (H1ZeroSlab.derivLp h.toSlab : ℝ → ℝ) x) +
        (∫ x in (unitIntervalOpens : Set ℝ), (φ : ℝ → ℝ) x • (k ^ 2 * h.toSlab.val x)) = 0 := by
      rw [← integral_add (TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hloc1
          φ 1).integrableOn (φ.integrable_smul hloc2).integrableOn]
      refine Eq.trans (integral_congr_ae ?_) h0
      filter_upwards [w.deriv_ae_eq_derivLp, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      have hd : HasLineDerivAt ℝ (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) x) x 1 := by
        simpa using
          (φ.contDiff.differentiable (by simp) x).hasDerivAt.hasFDerivAt.hasLineDerivAt 1
      rw [← hx, H2ZeroSlab.deriv_ofContDiff2 _ _ _ (Ioo_subset_Icc_self hxI), hd.lineDeriv,
        ← H2ZeroSlab.val_def, H2ZeroSlab.val_ofContDiff2 _ _ _ (Ioo_subset_Icc_self hxI)]
      simp only [smul_eq_mul]; ring
    rw [TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (Ω := unitIntervalOpens),
      TauCeti.setIntegral_smul_eq_integral_smul] at hint; linarith
  have hweak1 : TauCeti.HasWeakLineDerivOn volume unitIntervalOpens
      h.toSlab.val (H1ZeroSlab.derivLp h.toSlab : ℝ → ℝ) 1 :=
    (((TauCeti.W1p.hasWeakFDerivOn h.toSlab.1).hasWeakLineDerivOn (1 : ℝ)).congr_ae
      h.toSlab.val_ae_eq_value.symm).congr_ae_deriv (.of_forall fun _ ↦ by
        simp [H1ZeroSlab.derivLp_def])
  obtain ⟨w, hw0, _⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_Icc h.toSlab.continuousOn_val) (Lp.memLp _)
    (memLp_Icc (continuousOn_const.mul h.toSlab.continuousOn_val)) hweak1 hweak2
  have hw_val : TauCeti.Wkp.firstOrder 1 w = h.toSlab.1 := TauCeti.W1p.ext_value <|
    (TauCeti.Wkp.value_firstOrder 1 w).symm ▸ Lp.ext (hw0.trans h.toSlab.val_ae_eq_value)
  let u₀ : H2ZeroSlab :=
    ⟨w, by change h2TraceCLM w = 0; rw [h2TraceCLM_apply, hw_val]; exact h.toSlab.2⟩
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp ((congrArg (fun x ↦ ⟪x, h⟫_ℝ) (H1ZeroHilbert.ext <|
    (embeddingH2ToH1_apply k ⟨u₀⟩).trans <| Subtype.ext <| (toH1_coe_eq u₀).trans
      ((TauCeti.Wkp.firstOrder_one w).symm.trans hw_val))).symm.trans (horth u₀))

private lemma integral_cos_int_mul_pi_add_one (r : ℤ) (hr : r ≠ 0) :
    ∫ y in (-1 : ℝ)..1, Real.cos ((r : ℝ) * Real.pi * (y + 1)) = 0 := by
  have hd : ∀ y ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin ((r : ℝ) * Real.pi * (t + 1)) / ((r : ℝ) * Real.pi))
        (Real.cos ((r : ℝ) * Real.pi * (y + 1))) y := fun y _ ↦
    ((((((hasDerivAt_id y).add_const 1).const_mul _).congr_deriv (by simp)).sin).div_const
      _).congr_deriv (mul_div_cancel_right₀ _
        (mul_ne_zero (Int.cast_ne_zero.mpr hr) Real.pi_ne_zero))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable (-1) 1),
    show (r : ℝ) * Real.pi * (1 + 1) = ((2 * r : ℤ) : ℝ) * Real.pi by push_cast; ring,
    show (r : ℝ) * Real.pi * (-1 + 1) = 0 by ring, Real.sin_int_mul_pi, Real.sin_zero]; ring

/-- Infinite-dimensionality of `H1ZeroHilbert k` proved via orthogonal sine modes. -/
theorem not_finiteDimensional_H1ZeroHilbert (k : ℝ) :
    ¬ FiniteDimensional ℝ (H1ZeroHilbert k) := by
  intro hfd; let ω (m : ℕ) : ℝ := ((m : ℝ) + 1) * Real.pi
  let fn (m : ℕ) (y : ℝ) : ℝ := Real.sin (ω m * (y + 1))
  let w (m : ℕ) := H2ZeroSlab.ofContDiff2 (by dsimp [fn]; fun_prop : ContDiff ℝ 2 (fn m))
    (by simp [fn]) (by dsimp [fn, ω]; rw [show ((m : ℝ) + 1) * Real.pi * (1 + 1) =
      ↑(2 * (m + 1)) * Real.pi by push_cast; ring]; exact Real.sin_nat_mul_pi _)
  let e (m : ℕ) : H1ZeroHilbert k := embeddingH2ToH1 k ⟨w m⟩
  have he_ne (m : ℕ) : e m ≠ 0 := fun h0 ↦ by
    have h1 : (1 : ℝ) ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast (by omega : 1 ≤ 2 * (m + 1))
    have hx : (1 / (2 * ((m : ℝ) + 1)) - 1) ∈ Icc (-1 : ℝ) 1 := ⟨by
      linarith [div_pos one_pos (by linarith : (0 : ℝ) < 2 * ((m : ℝ) + 1))], by
      linarith [(div_le_one (by linarith)).mpr h1]⟩
    have hw_ne : w m ≠ 0 := fun hw0 ↦ by
      have hv := congrArg (fun u : H2ZeroSlab ↦ u.val (1 / (2 * ((m : ℝ) + 1)) - 1)) hw0
      rw [H2ZeroSlab.val_ofContDiff2 _ _ _ hx, H2ZeroSlab.val_zero] at hv
      simp only [fn, show ω m * ((1 / (2 * ((m : ℝ) + 1)) - 1) + 1) = Real.pi / 2 by
        dsimp [ω]; field_simp; ring, Real.sin_pi_div_two] at hv; norm_num at hv
    have hpos : 0 < ⟪e m, e m⟫_ℝ := (inner_embeddingH2ToH1 k ⟨w m⟩ ⟨w m⟩).symm ▸
      dirichletForm_pos_of_ne_zero k hw_ne
    simp [h0] at hpos
  have he_orth : Pairwise fun m n ↦ ⟪e m, e n⟫_ℝ = 0 := fun m n hmn ↦ by
    change ⟪embeddingH2ToH1 k ⟨w m⟩, embeddingH2ToH1 k ⟨w n⟩⟫_ℝ = 0
    rw [inner_embeddingH2ToH1, dirichletForm_def]
    have hcos : ∀ y ∈ uIcc (-1 : ℝ) 1,
        (w m).deriv y * (w n).deriv y + k ^ 2 * (w m).val y * (w n).val y =
          ((ω m * ω n + k ^ 2) / 2) * Real.cos (((m : ℤ) - n : ℤ) * Real.pi * (y + 1)) +
          ((ω m * ω n - k ^ 2) / 2) *
            Real.cos (((m + n + 2 : ℤ) : ℝ) * Real.pi * (y + 1)) := fun y hy ↦ by
      rw [uIcc_of_le neg_one_lt_one_slab.le] at hy
      have hder (j : ℕ) : (w j).deriv y = ω j * Real.cos (ω j * (y + 1)) := by
        rw [H2ZeroSlab.deriv_ofContDiff2 _ _ _ hy]
        exact ((((hasDerivAt_id' y).add_const 1).const_mul (ω j)).sin.congr_deriv
          (by simp; ring)).deriv
      rw [hder m, hder n, H2ZeroSlab.val_ofContDiff2 _ _ _ hy,
        H2ZeroSlab.val_ofContDiff2 _ _ _ hy]; dsimp [fn]
      rw [← show ω m * (y + 1) - ω n * (y + 1) = ((m : ℤ) - n : ℤ) * Real.pi * (y + 1) by
          dsimp [ω]; push_cast; ring,
        ← show ω m * (y + 1) + ω n * (y + 1) = ((m + n + 2 : ℤ) : ℝ) * Real.pi * (y + 1) by
          dsimp [ω]; push_cast; ring, Real.cos_sub, Real.cos_add]; ring
    rw [intervalIntegral.integral_congr hcos, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_cos_int_mul_pi_add_one _ (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hmn)),
      integral_cos_int_mul_pi_add_one _ (by omega)]; ring
  have hfnorm : Orthonormal ℝ (fun m ↦ ‖e m‖⁻¹ • e m) := orthonormal_iff_ite.2 fun m n ↦ by
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte, inner_smul_left, inner_smul_right, conj_trivial,
        real_inner_self_eq_norm_sq]; field_simp [norm_ne_zero_iff.mpr (he_ne m)]
    · simp [hmn, inner_smul_left, inner_smul_right, he_orth hmn]
  have hc := (hfnorm.linearIndependent.comp (Fin.val :
    Fin (Module.finrank ℝ (H1ZeroHilbert k) + 1) → ℕ) Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hc; omega

end Papers.arxiv_2512_23946
