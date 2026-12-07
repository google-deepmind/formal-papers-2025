module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Tanmoy Paul, "A study on
   $\mr{F}$-simultaneous approximative $\tau$-compactness property in Banach spaces",
   arXiv:2501.03347, https://arxiv.org/abs/2501.03347, DOI:
   https://doi.org/10.1134/S1234567826010015. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2501_03347.Characterizations
public import Papers.arxiv_2501_03347.RotundityLEmbedded
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Concrete Banach-Space Instantiations and Classical Producer Theorems

This module provides concrete non-reflexive Banach-space witnesses and classical producer theorems
for the hypotheses and examples in Das and Paul (`arXiv:2501.03347`):

1. **Concrete Example 2.1 (`VeselyRenormedC0`)**: constructs an explicit equivalent renorming
   $Y'$ of $c_0(\mathbb{N}, \mathbb{R})$ (`VeselyRenormedC0`), proves completeness and
   non-reflexivity of $Y'$, constructs a 3-point set $F_0 = \{a_0, a_1, a_2\} \subseteq Y'$ and
   sum functional $f_0 \in \mathscr{F}_{cm}(F_0)$ with $\mathrm{rad}_{Y'}^{f_0}(F_0) = 3$ and
   $\mathrm{Cent}_{Y'}^{f_0}(F_0) = \emptyset$ (following Veselý 1997, Theorem 2.4), and
   instantiates Example 2.1 (`not_hasTauFSACP_veselyRenormedC0_l1ProdSlice`) unconditionally.
2. **$L$-embedded Banach spaces (`IsLEmbedded`)**: proves that reflexive spaces are $L$-embedded
   (`isLEmbedded_of_surjective_inclusionInDoubleDual`), that $L$-embeddedness is preserved under
   linear isometric equivalence (`isLEmbedded_of_linearIsometryEquiv`), and that both
   $\ell^1(\iota)$ (`isLEmbedded_lp_one`) and $L^1(\mathbb{N}, \mathrm{count}; \mathbb{R})$
   (`isLEmbedded_Lp_one_count_nat`) are $L$-embedded, yielding concrete infinite-dimensional
   non-reflexive instantiations of Theorem 3.8 (`hasTauFSACP_weak_lp_one_evenSubspace`) and
   Corollary 3.9 (`hasTauFSACP_weak_lpMeas_one_dyadicPairs`).
3. **The Namioka–Phelps property (`HasNamiokaPhelps`)**: proves `HasNamiokaPhelps` for
   finite-dimensional spaces (`hasNamiokaPhelps_of_finiteDimensional`), reflexive spaces with
   Kadec–Klee dual (`hasNamiokaPhelps_of_surjective_inclusionInDoubleDual`), and the non-reflexive
   separable space $c_0(\mathbb{N}, \mathbb{R})$ (`hasNamiokaPhelps_zeroAtInfty_nat`), yielding a
   concrete infinite-dimensional instantiation of Theorem 2.9
   (`hasTauFSACP_norm_strongDual_zeroAtInfty_nat`).
-/

public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2501_03347

/-! ### Section 1: Concrete Example 2.1 on Renormed $c_0(\mathbb{N}, \mathbb{R})$ -/

section VeselyExample21

/-- Auxiliary polyhedral norm on $\mathbb{R}^3$ used to couple the first two coordinates of
$c_0(\mathbb{N}, \mathbb{R})$ with the dyadic tail functional in Veselý-type 3-point centerless
renormings:
$N_3(p, q, r) = \frac{1}{3}(|-2p + q + r| + |p - 2q + r| + |p + q + r|)$. -/
@[expose] noncomputable def veselyN3 (p q r : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (|-2 * p + q + r| + |p - 2 * q + r| + |p + q + r|)

/-- Evaluation `veselyN3 0 0 0 = 0`. -/
theorem veselyN3_zero : veselyN3 0 0 0 = 0 := by
  unfold veselyN3; norm_num

/-- Subadditivity of `veselyN3` on `ℝ³`. -/
theorem veselyN3_add_le (p₁ q₁ r₁ p₂ q₂ r₂ : ℝ) :
    veselyN3 (p₁ + p₂) (q₁ + q₂) (r₁ + r₂) ≤ veselyN3 p₁ q₁ r₁ + veselyN3 p₂ q₂ r₂ := by
  unfold veselyN3
  have h1 : |-2 * (p₁ + p₂) + (q₁ + q₂) + (r₁ + r₂)| ≤
      |-2 * p₁ + q₁ + r₁| + |-2 * p₂ + q₂ + r₂| := by
    rw [show -2 * (p₁ + p₂) + (q₁ + q₂) + (r₁ + r₂) =
      (-2 * p₁ + q₁ + r₁) + (-2 * p₂ + q₂ + r₂) by ring]
    exact abs_add_le (-2 * p₁ + q₁ + r₁) (-2 * p₂ + q₂ + r₂)
  have h2 : |(p₁ + p₂) - 2 * (q₁ + q₂) + (r₁ + r₂)| ≤
      |p₁ - 2 * q₁ + r₁| + |p₂ - 2 * q₂ + r₂| := by
    rw [show (p₁ + p₂) - 2 * (q₁ + q₂) + (r₁ + r₂) =
      (p₁ - 2 * q₁ + r₁) + (p₂ - 2 * q₂ + r₂) by ring]
    exact abs_add_le (p₁ - 2 * q₁ + r₁) (p₂ - 2 * q₂ + r₂)
  have h3 : |(p₁ + p₂) + (q₁ + q₂) + (r₁ + r₂)| ≤
      |p₁ + q₁ + r₁| + |p₂ + q₂ + r₂| := by
    rw [show (p₁ + p₂) + (q₁ + q₂) + (r₁ + r₂) =
      (p₁ + q₁ + r₁) + (p₂ + q₂ + r₂) by ring]
    exact abs_add_le (p₁ + q₁ + r₁) (p₂ + q₂ + r₂)
  linarith

/-- Absolute homogeneity of `veselyN3` on `ℝ³`. -/
theorem veselyN3_smul (c p q r : ℝ) :
    veselyN3 (c * p) (c * q) (c * r) = |c| * veselyN3 p q r := by
  unfold veselyN3
  have h1 : |-2 * (c * p) + c * q + c * r| = |c| * |-2 * p + q + r| := by
    rw [show -2 * (c * p) + c * q + c * r = c * (-2 * p + q + r) by ring, abs_mul]
  have h2 : |c * p - 2 * (c * q) + c * r| = |c| * |p - 2 * q + r| := by
    rw [show c * p - 2 * (c * q) + c * r = c * (p - 2 * q + r) by ring, abs_mul]
  have h3 : |c * p + c * q + c * r| = |c| * |p + q + r| := by
    rw [show c * p + c * q + c * r = c * (p + q + r) by ring, abs_mul]
  rw [h1, h2, h3]; ring

private lemma abs_fst_le_veselyN3 (p q r : ℝ) : |p| ≤ veselyN3 p q r := by
  unfold veselyN3
  have h : |3 * p| ≤ |p + q + r| + |-2 * p + q + r| := by
    rw [show 3 * p = (p + q + r) - (-2 * p + q + r) by ring]
    exact abs_sub (p + q + r) (-2 * p + q + r)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h
  linarith [abs_nonneg (p - 2 * q + r)]

private lemma abs_snd_le_veselyN3 (p q r : ℝ) : |q| ≤ veselyN3 p q r := by
  unfold veselyN3
  have h : |3 * q| ≤ |p + q + r| + |p - 2 * q + r| := by
    rw [show 3 * q = (p + q + r) - (p - 2 * q + r) by ring]
    exact abs_sub (p + q + r) (p - 2 * q + r)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h
  linarith [abs_nonneg (-2 * p + q + r)]

private lemma veselyN3_le_four_mul {p q r M : ℝ} (hp : |p| ≤ M) (hq : |q| ≤ M) (hr : |r| ≤ M) :
    veselyN3 p q r ≤ 4 * M := by
  have hM : 0 ≤ M := (abs_nonneg p).trans hp
  unfold veselyN3
  have h1 : |-2 * p + q + r| ≤ 2 * |p| + |q| + |r| := by
    calc |-2 * p + q + r| ≤ |-2 * p + q| + |r| := abs_add_le _ _
      _ ≤ |-2 * p| + |q| + |r| := by linarith [abs_add_le (-2 * p) q]
      _ = 2 * |p| + |q| + |r| := by rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]; ring
  have h2 : |p - 2 * q + r| ≤ |p| + 2 * |q| + |r| := by
    calc |p - 2 * q + r| ≤ |p + (-2 * q)| + |r| := by
          rw [show p - 2 * q = p + (-2 * q) by ring]; exact abs_add_le (p + -2 * q) r
      _ ≤ |p| + |-2 * q| + |r| := by linarith [abs_add_le p (-2 * q)]
      _ = |p| + 2 * |q| + |r| := by rw [abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]; ring
  have h3 : |p + q + r| ≤ |p| + |q| + |r| :=
    (abs_add_le (p + q) r).trans (by linarith [abs_add_le p q])
  linarith

private lemma four_sub_le_sum_veselyN3 (x y z : ℝ) :
    4 - z ≤ veselyN3 (x - 1) y z + veselyN3 x (y - 1) z + veselyN3 (x + 1) (y + 1) z := by
  unfold veselyN3
  have a1 := le_abs_self (-2 * (x - 1) + y + z)
  have a2 := neg_le_abs ((x - 1) - 2 * y + z)
  have a3 := neg_le_abs ((x - 1) + y + z)
  have b1 := neg_le_abs (-2 * x + (y - 1) + z)
  have b2 := le_abs_self (x - 2 * (y - 1) + z)
  have b3 := neg_le_abs (x + (y - 1) + z)
  have c1 := neg_le_abs (-2 * (x + 1) + (y + 1) + z)
  have c2 := neg_le_abs ((x + 1) - 2 * (y + 1) + z)
  have c3 := le_abs_self ((x + 1) + (y + 1) + z)
  linarith

private lemma sum_range_dyadic_weight (m : ℕ) :
    ∑ k ∈ Finset.range m, ((2 : ℝ)⁻¹ ^ (k + 1)) = 1 - (2 : ℝ)⁻¹ ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma hasSum_dyadic_weight : HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) 1 := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity) 1).mpr ?_
  simp_rw [sum_range_dyadic_weight]
  simpa using tendsto_const_nhds.sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1))

/-- Dyadic tail functional $\tau(u) = \sum_{k=0}^\infty 2^{-(k+1)} u(k+2)$ on
$c_0(\mathbb{N}, \mathbb{R})$. -/
@[expose] noncomputable def veselyTailSum (u : C₀(ℕ, ℝ)) : ℝ :=
  ∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 1)) * u (k + 2)

private lemma summable_veselyTail (u : C₀(ℕ, ℝ)) :
    Summable (fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ (k + 1)) * u (k + 2)) :=
  Summable.of_norm_bounded (hasSum_dyadic_weight.summable.mul_right ‖u‖) fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm (k + 2)) (by positivity)

/-- Evaluation `veselyTailSum 0 = 0`. -/
theorem veselyTailSum_zero : veselyTailSum 0 = 0 := by
  simp [veselyTailSum]

/-- Additivity of `veselyTailSum` on `C₀(ℕ, ℝ)`. -/
theorem veselyTailSum_add (u v : C₀(ℕ, ℝ)) :
    veselyTailSum (u + v) = veselyTailSum u + veselyTailSum v := by
  simp only [veselyTailSum, FunLike.coe_add, Pi.add_apply, mul_add]
  exact (summable_veselyTail u).tsum_add (summable_veselyTail v)

/-- Scalar homogeneity of `veselyTailSum` on `C₀(ℕ, ℝ)`. -/
theorem veselyTailSum_smul (c : ℝ) (u : C₀(ℕ, ℝ)) :
    veselyTailSum (c • u) = c * veselyTailSum u := by
  simp only [veselyTailSum, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have h : (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * (c * u (k + 2))) =
      fun k : ℕ ↦ c * ((2 : ℝ)⁻¹ ^ (k + 1) * u (k + 2)) := funext fun _ ↦ by ring
  rw [h, tsum_mul_left]

private lemma abs_veselyTailSum_le (u : C₀(ℕ, ℝ)) : |veselyTailSum u| ≤ ‖u‖ := by
  have h1 : |veselyTailSum u| ≤ ∑' k : ℕ, |((2 : ℝ)⁻¹ ^ (k + 1)) * u (k + 2)| := by
    rw [veselyTailSum]
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (summable_veselyTail u).norm
  refine h1.trans ?_
  have h2 : ∑' k : ℕ, |((2 : ℝ)⁻¹ ^ (k + 1)) * u (k + 2)| ≤
      ∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 1)) * ‖u‖ :=
    (summable_veselyTail u).abs.tsum_le_tsum
      (fun k ↦ by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm (k + 2)) (by positivity))
      (hasSum_dyadic_weight.summable.mul_right ‖u‖)
  exact h2.trans_eq (by rw [tsum_mul_right, hasSum_dyadic_weight.tsum_eq, one_mul])

private lemma veselyTailSum_lt_one_of_le_one {u : C₀(ℕ, ℝ)}
    (hu1 : ∀ k : ℕ, |u (k + 2)| ≤ 1) : veselyTailSum u < 1 := by
  have hcof : ∀ᶠ n : ℕ in cofinite, |u n| < (1 / 2 : ℝ) := by
    have h0 : Tendsto (fun n : ℕ ↦ |u n|) cofinite (𝓝 0) := by
      simpa using u.tendsto_cofinite.abs
    exact h0.eventually (Iio_mem_nhds (by norm_num))
  have hexK : ∃ K : ℕ, |u (K + 2)| < (1 / 2 : ℝ) := by
    by_contra! hall
    have hfin : {n : ℕ | ¬ |u n| < (1 / 2 : ℝ)}.Finite := Filter.eventually_cofinite.mp hcof
    have hinf : (Set.range fun k : ℕ ↦ k + 2).Infinite :=
      Set.infinite_range_of_injective fun a b h ↦ by omega
    exact hinf (hfin.subset (by rintro _ ⟨k, rfl⟩; exact not_lt.mpr (hall k)))
  obtain ⟨K, hK⟩ := hexK
  let g : ℕ → ℝ := fun k ↦
    (2 : ℝ)⁻¹ ^ (k + 1) - if k = K then (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (K + 1) else 0
  have hg_sum : HasSum g (1 - (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (K + 1)) :=
    hasSum_dyadic_weight.sub (hasSum_ite_eq K ((1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (K + 1)))
  have hle : veselyTailSum u ≤ 1 - (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (K + 1) := by
    rw [← hg_sum.tsum_eq]
    refine (summable_veselyTail u).tsum_le_tsum (fun k ↦ ?_) hg_sum.summable
    dsimp [g]
    by_cases hk : k = K
    · subst hk
      simp only [↓reduceIte]
      have hw : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
      have hu_le : u (k + 2) ≤ 1 / 2 := (le_abs_self _).trans hK.le
      nlinarith
    · simp only [hk, ↓reduceIte, sub_zero]
      have hw : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
      have hu_le : u (k + 2) ≤ 1 := (le_abs_self _).trans (hu1 k)
      nlinarith
  have hwK : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (K + 1) := by positivity
  linarith

/-- Shift $u \mapsto (k \mapsto u(k+2))$ on $c_0(\mathbb{N}, \mathbb{R})$. -/
noncomputable def veselyTailShift (u : C₀(ℕ, ℝ)) : C₀(ℕ, ℝ) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun k : ℕ ↦ u (k + 2))
    (u.tendsto_cofinite.comp (Function.Injective.tendsto_cofinite fun _ _ h ↦ by omega))

/-- Coordinate evaluation formula for `veselyTailShift`. -/
@[simp]
theorem veselyTailShift_apply (u : C₀(ℕ, ℝ)) (k : ℕ) :
    veselyTailShift u k = u (k + 2) :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) k

/-- Evaluation `veselyTailShift 0 = 0`. -/
theorem veselyTailShift_zero : veselyTailShift 0 = 0 := by
  ext k; simp [veselyTailShift_apply]

/-- Additivity of `veselyTailShift` on `C₀(ℕ, ℝ)`. -/
theorem veselyTailShift_add (u v : C₀(ℕ, ℝ)) :
    veselyTailShift (u + v) = veselyTailShift u + veselyTailShift v := by
  ext k; simp [veselyTailShift_apply]

/-- Scalar homogeneity of `veselyTailShift` on `C₀(ℕ, ℝ)`. -/
theorem veselyTailShift_smul (c : ℝ) (u : C₀(ℕ, ℝ)) :
    veselyTailShift (c • u) = c • veselyTailShift u := by
  ext k; simp [veselyTailShift_apply]

private lemma norm_veselyTailShift_le (u : C₀(ℕ, ℝ)) : ‖veselyTailShift u‖ ≤ ‖u‖ :=
  (ZeroAtInftyContinuousMap.norm_le (norm_nonneg u)).mpr fun k ↦ by
    rw [veselyTailShift_apply]
    exact u.norm_coe_le_norm (k + 2)

/-- Equivalent renorming of $c_0(\mathbb{N}, \mathbb{R})$ furnishing an unconditional non-reflexive
Banach-space witness $Y'$ for Example 2.1 (`arXiv:2501.03347`, Section 2; Veselý 1997,
Theorem 2.4). -/
@[ext]
structure VeselyRenormedC0 where
  /-- Construct an element of `VeselyRenormedC0` from its underlying sequence in `C₀(ℕ, ℝ)`. -/
  ofC0 ::
  /-- Underlying sequence in `C₀(ℕ, ℝ)`. -/
  toC0 : C₀(ℕ, ℝ)

namespace VeselyRenormedC0

instance : AddCommGroup VeselyRenormedC0 where
  zero := ⟨0⟩
  add u v := ⟨u.toC0 + v.toC0⟩
  neg u := ⟨-u.toC0⟩
  sub u v := ⟨u.toC0 - v.toC0⟩
  nsmul n u := ⟨n • u.toC0⟩
  zsmul n u := ⟨n • u.toC0⟩
  add_assoc _ _ _ := VeselyRenormedC0.ext (add_assoc _ _ _)
  zero_add _ := VeselyRenormedC0.ext (zero_add _)
  add_zero _ := VeselyRenormedC0.ext (add_zero _)
  nsmul_zero _ := VeselyRenormedC0.ext (zero_nsmul _)
  nsmul_succ n u := VeselyRenormedC0.ext (succ_nsmul u.toC0 n)
  zsmul_zero' _ := VeselyRenormedC0.ext (zero_zsmul _)
  zsmul_succ' n u := VeselyRenormedC0.ext (SubNegMonoid.zsmul_succ' n u.toC0)
  zsmul_neg' n u := VeselyRenormedC0.ext (SubNegMonoid.zsmul_neg' n u.toC0)
  neg_add_cancel _ := VeselyRenormedC0.ext (neg_add_cancel _)
  add_comm _ _ := VeselyRenormedC0.ext (add_comm _ _)
  sub_eq_add_neg _ _ := VeselyRenormedC0.ext (sub_eq_add_neg _ _)

instance : Module ℝ VeselyRenormedC0 where
  smul c u := ⟨c • u.toC0⟩
  one_smul _ := VeselyRenormedC0.ext (one_smul ℝ _)
  mul_smul _ _ _ := VeselyRenormedC0.ext (mul_smul _ _ _)
  smul_zero _ := VeselyRenormedC0.ext (smul_zero _)
  smul_add _ _ _ := VeselyRenormedC0.ext (smul_add _ _ _)
  add_smul _ _ _ := VeselyRenormedC0.ext (add_smul _ _ _)
  zero_smul _ := VeselyRenormedC0.ext (zero_smul ℝ _)

/-- Underlying zero sequence of `0 : VeselyRenormedC0`. -/
@[simp] theorem toC0_zero : (0 : VeselyRenormedC0).toC0 = 0 := rfl
/-- Underlying sum sequence in `VeselyRenormedC0`. -/
@[simp] theorem toC0_add (u v : VeselyRenormedC0) : (u + v).toC0 = u.toC0 + v.toC0 := rfl
/-- Underlying negated sequence in `VeselyRenormedC0`. -/
@[simp] theorem toC0_neg (u : VeselyRenormedC0) : (-u).toC0 = -u.toC0 := rfl
/-- Underlying difference sequence in `VeselyRenormedC0`. -/
@[simp] theorem toC0_sub (u v : VeselyRenormedC0) : (u - v).toC0 = u.toC0 - v.toC0 := rfl
/-- Underlying scalar multiple sequence in `VeselyRenormedC0`. -/
@[simp] theorem toC0_smul (c : ℝ) (u : VeselyRenormedC0) : (c • u).toC0 = c • u.toC0 := rfl

/-- Underlying scalar norm expression on `VeselyRenormedC0` prior to `NormedAddCommGroup`
registration. -/
@[expose] noncomputable def rawNorm (v : VeselyRenormedC0) : ℝ :=
  max (veselyN3 (v.toC0 0) (v.toC0 1) (veselyTailSum v.toC0)) ‖veselyTailShift v.toC0‖

private lemma rawNorm_nonneg (v : VeselyRenormedC0) : 0 ≤ rawNorm v :=
  le_trans (norm_nonneg _) (le_max_right _ _)

/-- Evaluation `rawNorm 0 = 0` on `VeselyRenormedC0`. -/
theorem rawNorm_zero : rawNorm 0 = 0 := by
  simp [rawNorm, veselyN3_zero, veselyTailSum_zero, veselyTailShift_zero]

/-- Absolute homogeneity of `rawNorm` on `VeselyRenormedC0`. -/
theorem rawNorm_smul (c : ℝ) (v : VeselyRenormedC0) : rawNorm (c • v) = |c| * rawNorm v := by
  simp only [rawNorm, toC0_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    veselyTailSum_smul, veselyN3_smul, veselyTailShift_smul, norm_smul, Real.norm_eq_abs,
    ← mul_max_of_nonneg _ _ (abs_nonneg c)]

/-- Symmetry `rawNorm (-u) = rawNorm u` on `VeselyRenormedC0`. -/
theorem rawNorm_neg (u : VeselyRenormedC0) : rawNorm (-u) = rawNorm u := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using rawNorm_smul (-1) u

/-- Triangle inequality for `rawNorm` on `VeselyRenormedC0`. -/
theorem rawNorm_add_le (u v : VeselyRenormedC0) : rawNorm (u + v) ≤ rawNorm u + rawNorm v := by
  simp only [rawNorm, toC0_add, FunLike.coe_add, Pi.add_apply,
    veselyTailSum_add, veselyTailShift_add]
  refine max_le ?_ ?_
  · exact (veselyN3_add_le _ _ _ _ _ _).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Lower bound `‖v.toC0‖ ≤ rawNorm v`. -/
theorem norm_toC0_le_rawNorm (v : VeselyRenormedC0) : ‖v.toC0‖ ≤ rawNorm v := by
  refine (ZeroAtInftyContinuousMap.norm_le (rawNorm_nonneg v)).mpr fun n ↦ ?_
  rw [Real.norm_eq_abs]
  rcases n with _ | _ | k
  · exact (abs_fst_le_veselyN3 _ _ _).trans (le_max_left _ _)
  · exact (abs_snd_le_veselyN3 _ _ _).trans (le_max_left _ _)
  · have hk := (veselyTailShift v.toC0).norm_coe_le_norm k
    rw [veselyTailShift_apply, Real.norm_eq_abs] at hk
    exact hk.trans (le_max_right _ _)

noncomputable instance : NormedAddCommGroup VeselyRenormedC0 where
  norm := rawNorm
  dist u v := rawNorm (u - v)
  dist_self u := by rw [sub_self]; exact rawNorm_zero
  dist_comm u v := by rw [← neg_sub v u, rawNorm_neg]
  dist_triangle u v w := by
    simpa only [sub_add_sub_cancel] using rawNorm_add_le (u - v) (v - w)
  dist_eq u v := by
    change rawNorm (u - v) = rawNorm (-u + v)
    rw [show -u + v = -(u - v) by abel, rawNorm_neg]
  eq_of_dist_eq_zero {u v} huv :=
    sub_eq_zero.mp (VeselyRenormedC0.ext
      (norm_le_zero_iff.mp ((norm_toC0_le_rawNorm (u - v)).trans_eq huv)))

/-- Defining norm formula on `VeselyRenormedC0`. -/
theorem norm_def (v : VeselyRenormedC0) :
    ‖v‖ = max (veselyN3 (v.toC0 0) (v.toC0 1) (veselyTailSum v.toC0)) ‖veselyTailShift v.toC0‖ :=
  rfl

/-- Lower norm-equivalence bound `‖v.toC0‖ ≤ ‖v‖` relating `VeselyRenormedC0` and `C₀(ℕ, ℝ)`. -/
theorem norm_toC0_le (v : VeselyRenormedC0) : ‖v.toC0‖ ≤ ‖v‖ :=
  norm_toC0_le_rawNorm v

/-- Upper norm-equivalence bound `‖v‖ ≤ 4 * ‖v.toC0‖` relating `VeselyRenormedC0` and `C₀(ℕ, ℝ)`. -/
theorem norm_le_four_mul_norm_toC0 (v : VeselyRenormedC0) : ‖v‖ ≤ 4 * ‖v.toC0‖ := by
  rw [norm_def]
  refine max_le ?_ ?_
  · exact veselyN3_le_four_mul (v.toC0.norm_coe_le_norm 0) (v.toC0.norm_coe_le_norm 1)
      (abs_veselyTailSum_le v.toC0)
  · linarith [norm_veselyTailShift_le v.toC0, norm_nonneg v.toC0]

noncomputable instance : NormedSpace ℝ VeselyRenormedC0 where
  norm_smul_le c v := (rawNorm_smul c v).le

/-- Continuous linear map `VeselyRenormedC0 →L[ℝ] C₀(ℕ, ℝ)` forgetting the renorming. -/
@[expose] noncomputable def toC0CLM : VeselyRenormedC0 →L[ℝ] C₀(ℕ, ℝ) :=
  LinearMap.mkContinuous
    { toFun := toC0, map_add' := toC0_add, map_smul' := toC0_smul }
    1 fun v ↦ by rw [one_mul]; exact norm_toC0_le v

/-- Continuous linear map `C₀(ℕ, ℝ) →L[ℝ] VeselyRenormedC0` equipping a sequence with the Veselý
renorming. -/
@[expose] noncomputable def ofC0CLM : C₀(ℕ, ℝ) →L[ℝ] VeselyRenormedC0 :=
  LinearMap.mkContinuous
    { toFun := ofC0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    4 fun u ↦ norm_le_four_mul_norm_toC0 ⟨u⟩

instance : CompleteSpace VeselyRenormedC0 := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  have hcoord_le (m k j : ℕ) : |(u m).toC0 j - (u k).toC0 j| ≤ ‖u m - u k‖ := by
    have hj := (u m - u k).toC0.norm_coe_le_norm j
    simp only [toC0_sub, FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at hj
    exact hj.trans (norm_toC0_le (u m - u k))
  have hu_coord (j : ℕ) : CauchySeq (fun m ↦ (u m).toC0 j) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [Real.dist_eq]
    exact (hcoord_le m k j).trans_lt (by simpa only [dist_eq_norm] using hN m hm k hk)
  let wFn : ℕ → ℝ := fun j ↦ (cauchySeq_tendsto_of_complete (hu_coord j)).choose
  have hw_lim (j : ℕ) : Tendsto (fun m ↦ (u m).toC0 j) atTop (𝓝 (wFn j)) :=
    (cauchySeq_tendsto_of_complete (hu_coord j)).choose_spec
  have hbound_of_N {δ : ℝ} {N : ℕ}
      (hN : ∀ m ≥ N, ∀ k ≥ N, dist (u m) (u k) < δ) (n : ℕ) (hn : N ≤ n) (j : ℕ) :
      |(u n).toC0 j - wFn j| ≤ δ := by
    have hlim_sub : Tendsto (fun m ↦ |(u n).toC0 j - (u (m + N)).toC0 j|) atTop
        (𝓝 |(u n).toC0 j - wFn j|) :=
      (tendsto_const_nhds.sub ((hw_lim j).comp (tendsto_add_atTop_nat N))).abs
    refine le_of_tendsto' hlim_sub fun m ↦ (hcoord_le n (m + N) j).trans ?_
    simpa only [dist_eq_norm] using (hN n hn (m + N) (Nat.le_add_left N m)).le
  have hw_cof : Tendsto wFn cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    have hcof : ∀ᶠ j in cofinite, |(u N).toC0 j| < ε / 2 := by
      have h0 : Tendsto (fun j ↦ |(u N).toC0 j|) cofinite (𝓝 0) := by
        simpa using (u N).toC0.tendsto_cofinite.abs
      exact h0.eventually (Iio_mem_nhds (half_pos hε))
    refine hcof.mono fun j hj ↦ ?_
    rw [Real.dist_eq, sub_zero]
    have h1 := hbound_of_N hN N le_rfl j
    rw [abs_sub_comm] at h1
    calc |wFn j| = |(wFn j - (u N).toC0 j) + (u N).toC0 j| := by ring_nf
      _ ≤ |wFn j - (u N).toC0 j| + |(u N).toC0 j| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 hj
      _ = ε := add_halves ε
  let w : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.mkOfDiscrete wFn hw_cof
  have hw_apply (j : ℕ) : w j = wFn j :=
    congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete wFn hw_cof) j
  refine ⟨⟨w⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu (ε / 8) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hc0_le : ‖(u n - ⟨w⟩).toC0‖ ≤ ε / 8 := by
    refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun j ↦ ?_
    simp only [toC0_sub, FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, hw_apply]
    exact hbound_of_N hN n hn j
  linarith [norm_le_four_mul_norm_toC0 (u n - ⟨w⟩)]

end VeselyRenormedC0

/-- First point $a_0 = e_0$ of the centerless 3-point configuration in `VeselyRenormedC0`. -/
@[expose] noncomputable def veselyPt0 : VeselyRenormedC0 :=
  ⟨ZeroAtInftyContinuousMap.single 0 1⟩

/-- Second point $a_1 = e_1$ of the centerless 3-point configuration in `VeselyRenormedC0`. -/
@[expose] noncomputable def veselyPt1 : VeselyRenormedC0 :=
  ⟨ZeroAtInftyContinuousMap.single 1 1⟩

/-- Third point $a_2 = -e_0 - e_1$ of the centerless 3-point configuration in
`VeselyRenormedC0`. -/
@[expose] noncomputable def veselyPt2 : VeselyRenormedC0 :=
  ⟨-ZeroAtInftyContinuousMap.single 0 1 - ZeroAtInftyContinuousMap.single 1 1⟩

/-- The finite 3-point subset $F_0 = \{a_0, a_1, a_2\} \subseteq \mathrm{VeselyRenormedC0}$. -/
@[expose] noncomputable def veselyThreePointSet : Set VeselyRenormedC0 :=
  {veselyPt0, veselyPt1, veselyPt2}

/-- Membership in `veselyThreePointSet`. -/
theorem mem_veselyThreePointSet_iff {v : VeselyRenormedC0} :
    v ∈ veselyThreePointSet ↔ v = veselyPt0 ∨ v = veselyPt1 ∨ v = veselyPt2 := Iff.rfl

/-- `veselyPt0`, `veselyPt1`, and `veselyPt2` are pairwise distinct. -/
theorem veselyPt_pairwise_ne :
    veselyPt0 ≠ veselyPt1 ∧ veselyPt0 ≠ veselyPt2 ∧ veselyPt1 ≠ veselyPt2 := by
  have c0 : veselyPt0.toC0 0 = 1 := by
    simp [veselyPt0, ZeroAtInftyContinuousMap.single_apply]
  have c1 : veselyPt1.toC0 0 = 0 := by
    simp [veselyPt1, ZeroAtInftyContinuousMap.single_apply]
  have c2 : veselyPt2.toC0 0 = -1 := by
    simp [veselyPt2, ZeroAtInftyContinuousMap.single_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    linarith [congrArg (fun x : VeselyRenormedC0 ↦ x.toC0 0) h]

/-- `veselyThreePointSet` is nonempty. -/
theorem nonempty_veselyThreePointSet : veselyThreePointSet.Nonempty :=
  ⟨veselyPt0, mem_veselyThreePointSet_iff.mpr (Or.inl rfl)⟩

/-- `veselyThreePointSet` is finite. -/
theorem finite_veselyThreePointSet : veselyThreePointSet.Finite := by simp [veselyThreePointSet]

/-- Sum objective $f_0(\varphi) = \varphi(a_0) + \varphi(a_1) + \varphi(a_2)$ on
$\ell_\infty^+(F_0)$. -/
@[expose] noncomputable def veselySumFn (φ : BoundedNonnegFn veselyThreePointSet) : ℝ :=
  φ ⟨veselyPt0, by simp [veselyThreePointSet]⟩ +
    φ ⟨veselyPt1, by simp [veselyThreePointSet]⟩ +
    φ ⟨veselyPt2, by simp [veselyThreePointSet]⟩

/-- `veselySumFn` belongs to $\mathscr{F}_{cm}(F_0)$. -/
theorem veselySumFn_mem_familyCm : veselySumFn ∈ familyCm veselyThreePointSet := by
  refine ⟨fun φ ↦ ?_, fun φ₁ φ₂ a b ha hb _ ↦ ?_, fun φ₁ φ₂ hle ↦ ?_⟩
  · unfold veselySumFn
    linarith [φ.nonneg ⟨veselyPt0, by simp [veselyThreePointSet]⟩,
      φ.nonneg ⟨veselyPt1, by simp [veselyThreePointSet]⟩,
      φ.nonneg ⟨veselyPt2, by simp [veselyThreePointSet]⟩]
  · unfold veselySumFn; simp only [BoundedNonnegFn.linComb_apply]; linarith
  · unfold veselySumFn
    linarith [hle ⟨veselyPt0, by simp [veselyThreePointSet]⟩,
      hle ⟨veselyPt1, by simp [veselyThreePointSet]⟩,
      hle ⟨veselyPt2, by simp [veselyThreePointSet]⟩]

private lemma veselyPt_tail_zero :
    (∀ k : ℕ, veselyPt0.toC0 (k + 2) = 0) ∧
    (∀ k : ℕ, veselyPt1.toC0 (k + 2) = 0) ∧
    (∀ k : ℕ, veselyPt2.toC0 (k + 2) = 0) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
    simp [veselyPt0, veselyPt1, veselyPt2, ZeroAtInftyContinuousMap.single_apply]

/-- Every point of `VeselyRenormedC0` has total distance strictly greater than `3` to
`veselyPt0`, `veselyPt1`, and `veselyPt2`. -/
theorem three_lt_sum_veselyPt (v : VeselyRenormedC0) :
    3 < ‖v - veselyPt0‖ + ‖v - veselyPt1‖ + ‖v - veselyPt2‖ := by
  obtain ⟨ht0, ht1, ht2⟩ := veselyPt_tail_zero
  by_cases hex : ∃ k : ℕ, 1 < |v.toC0 (k + 2)|
  · obtain ⟨k, hk⟩ := hex
    have hge (p : VeselyRenormedC0) (hp : p.toC0 (k + 2) = 0) :
        |v.toC0 (k + 2)| ≤ ‖v - p‖ := by
      calc |v.toC0 (k + 2)| = |(veselyTailShift (v - p).toC0) k| := by
            simp [veselyTailShift_apply, hp]
        _ ≤ ‖veselyTailShift (v - p).toC0‖ := (veselyTailShift (v - p).toC0).norm_coe_le_norm k
        _ ≤ ‖v - p‖ := by rw [VeselyRenormedC0.norm_def]; exact le_max_right _ _
    linarith [hge veselyPt0 (ht0 k), hge veselyPt1 (ht1 k), hge veselyPt2 (ht2 k)]
  · push Not at hex
    have hz_lt : veselyTailSum v.toC0 < 1 := veselyTailSum_lt_one_of_le_one hex
    have hts (p : VeselyRenormedC0) (hp : ∀ k : ℕ, p.toC0 (k + 2) = 0) :
        veselyTailSum (v - p).toC0 = veselyTailSum v.toC0 := by simp [veselyTailSum, hp]
    have h0 : veselyN3 (v.toC0 0 - 1) (v.toC0 1) (veselyTailSum v.toC0) ≤ ‖v - veselyPt0‖ := by
      have hc0 : (v - veselyPt0).toC0 0 = v.toC0 0 - 1 := by
        simp [veselyPt0, ZeroAtInftyContinuousMap.single_apply]
      have hc1 : (v - veselyPt0).toC0 1 = v.toC0 1 := by
        simp [veselyPt0, ZeroAtInftyContinuousMap.single_apply]
      simpa only [VeselyRenormedC0.norm_def, hc0, hc1, hts veselyPt0 ht0] using
        le_max_left (veselyN3 _ _ _) ‖veselyTailShift (v - veselyPt0).toC0‖
    have h1 : veselyN3 (v.toC0 0) (v.toC0 1 - 1) (veselyTailSum v.toC0) ≤ ‖v - veselyPt1‖ := by
      have hc0 : (v - veselyPt1).toC0 0 = v.toC0 0 := by
        simp [veselyPt1, ZeroAtInftyContinuousMap.single_apply]
      have hc1 : (v - veselyPt1).toC0 1 = v.toC0 1 - 1 := by
        simp [veselyPt1, ZeroAtInftyContinuousMap.single_apply]
      simpa only [VeselyRenormedC0.norm_def, hc0, hc1, hts veselyPt1 ht1] using
        le_max_left (veselyN3 _ _ _) ‖veselyTailShift (v - veselyPt1).toC0‖
    have h2 : veselyN3 (v.toC0 0 + 1) (v.toC0 1 + 1) (veselyTailSum v.toC0) ≤
        ‖v - veselyPt2‖ := by
      have hc0 : (v - veselyPt2).toC0 0 = v.toC0 0 + 1 := by
        simp [veselyPt2, ZeroAtInftyContinuousMap.single_apply]
      have hc1 : (v - veselyPt2).toC0 1 = v.toC0 1 + 1 := by
        simp [veselyPt2, ZeroAtInftyContinuousMap.single_apply]
      simpa only [VeselyRenormedC0.norm_def, hc0, hc1, hts veselyPt2 ht2] using
        le_max_left (veselyN3 _ _ _) ‖veselyTailShift (v - veselyPt2).toC0‖
    linarith [four_sub_le_sum_veselyN3 (v.toC0 0) (v.toC0 1) (veselyTailSum v.toC0)]

private lemma three_lt_genRadius_veselySumFn (v : VeselyRenormedC0) :
    3 < genRadius veselySumFn v finite_veselyThreePointSet.isBounded :=
  three_lt_sum_veselyPt v

private noncomputable def veselyMinimizerSeq (m : ℕ) : VeselyRenormedC0 :=
  ⟨ZeroAtInftyContinuousMap.mkOfDiscrete
    (fun n : ℕ ↦ if 2 ≤ n ∧ n < m + 2 then (1 : ℝ) else 0) <|
      tendsto_const_nhds.congr' <|
        Filter.eventually_cofinite.mpr <|
          (Finset.finite_toSet (Finset.range (m + 2))).subset fun n hn ↦ by
            simp only [mem_ofPred_eq] at hn
            have hlt : n < m + 2 := by
              by_contra hge
              have hnot : ¬ (2 ≤ n ∧ n < m + 2) := by omega
              exact hn (by simp [hnot])
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr hlt)⟩

@[simp]
private lemma veselyMinimizerSeq_apply (m n : ℕ) :
    (veselyMinimizerSeq m).toC0 n = if 2 ≤ n ∧ n < m + 2 then 1 else 0 :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) n

private lemma veselyMinimizerSeq_dist_eq (m : ℕ) :
    ‖veselyMinimizerSeq m - veselyPt0‖ = 1 + (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ m ∧
    ‖veselyMinimizerSeq m - veselyPt1‖ = 1 + (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ m ∧
    ‖veselyMinimizerSeq m - veselyPt2‖ = 1 + (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ m := by
  obtain ⟨ht0, ht1, ht2⟩ := veselyPt_tail_zero
  set t : ℝ := (2 : ℝ)⁻¹ ^ m
  have ht_pos : 0 < t := by positivity
  have ht_le1 : t ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have htail_val : veselyTailSum (veselyMinimizerSeq m).toC0 = 1 - t := by
    have hhas : HasSum
        (fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ (k + 1)) * (veselyMinimizerSeq m).toC0 (k + 2))
        (∑ k ∈ Finset.range m, ((2 : ℝ)⁻¹ ^ (k + 1)) *
          (veselyMinimizerSeq m).toC0 (k + 2)) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        rw [veselyMinimizerSeq_apply]
        have hnot : ¬ (2 ≤ k + 2 ∧ k + 2 < m + 2) := by
          have := Finset.mem_range.not.mp hk; omega
        simp only [hnot, ↓reduceIte, mul_zero]
    rw [veselyTailSum, hhas.tsum_eq]
    have hcongr : (∑ k ∈ Finset.range m,
        ((2 : ℝ)⁻¹ ^ (k + 1)) * (veselyMinimizerSeq m).toC0 (k + 2)) =
          ∑ k ∈ Finset.range m, ((2 : ℝ)⁻¹ ^ (k + 1)) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [veselyMinimizerSeq_apply]
        have hcond : 2 ≤ k + 2 ∧ k + 2 < m + 2 := by
          have := Finset.mem_range.mp hk; omega
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte, mul_one]
    rw [hcongr, sum_range_dyadic_weight]
  have hshift_le (p : VeselyRenormedC0) (hp : ∀ k : ℕ, p.toC0 (k + 2) = 0) :
      ‖veselyTailShift (veselyMinimizerSeq m - p).toC0‖ ≤ 1 + (1 / 3 : ℝ) * t := by
    refine ((ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun k ↦ ?_).trans (by linarith)
    rw [veselyTailShift_apply, VeselyRenormedC0.toC0_sub, FunLike.coe_sub, Pi.sub_apply,
      hp k, sub_zero, veselyMinimizerSeq_apply, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hts (p : VeselyRenormedC0) (hp : ∀ k : ℕ, p.toC0 (k + 2) = 0) :
      veselyTailSum (veselyMinimizerSeq m - p).toC0 = 1 - t := by
    simp [veselyTailSum, hp, ← htail_val]
  have hN0 : ‖veselyMinimizerSeq m - veselyPt0‖ = 1 + (1 / 3 : ℝ) * t := by
    rw [VeselyRenormedC0.norm_def]
    have hc0 : (veselyMinimizerSeq m - veselyPt0).toC0 0 = -1 := by
      simp [veselyPt0, ZeroAtInftyContinuousMap.single_apply]
    have hc1 : (veselyMinimizerSeq m - veselyPt0).toC0 1 = 0 := by
      simp [veselyPt0, ZeroAtInftyContinuousMap.single_apply]
    have hN : veselyN3 (-1) 0 (1 - t) = 1 + (1 / 3 : ℝ) * t := by
      unfold veselyN3
      rw [show (-2 : ℝ) * -1 + 0 + (1 - t) = 3 - t by ring,
        show (-1 : ℝ) - 2 * 0 + (1 - t) = -t by ring,
        show (-1 : ℝ) + 0 + (1 - t) = -t by ring,
        abs_neg, abs_of_pos ht_pos, abs_of_pos (by linarith : 0 < 3 - t)]
      ring
    rw [hc0, hc1, hts veselyPt0 ht0, hN, max_eq_left (hshift_le veselyPt0 ht0)]
  have hN1 : ‖veselyMinimizerSeq m - veselyPt1‖ = 1 + (1 / 3 : ℝ) * t := by
    rw [VeselyRenormedC0.norm_def]
    have hc0 : (veselyMinimizerSeq m - veselyPt1).toC0 0 = 0 := by
      simp [veselyPt1, ZeroAtInftyContinuousMap.single_apply]
    have hc1 : (veselyMinimizerSeq m - veselyPt1).toC0 1 = -1 := by
      simp [veselyPt1, ZeroAtInftyContinuousMap.single_apply]
    have hN : veselyN3 0 (-1) (1 - t) = 1 + (1 / 3 : ℝ) * t := by
      unfold veselyN3
      rw [show (-2 : ℝ) * 0 + -1 + (1 - t) = -t by ring,
        show (0 : ℝ) - 2 * -1 + (1 - t) = 3 - t by ring,
        show (0 : ℝ) + -1 + (1 - t) = -t by ring,
        abs_neg, abs_of_pos ht_pos, abs_of_pos (by linarith : 0 < 3 - t)]
      ring
    rw [hc0, hc1, hts veselyPt1 ht1, hN, max_eq_left (hshift_le veselyPt1 ht1)]
  have hN2 : ‖veselyMinimizerSeq m - veselyPt2‖ = 1 + (1 / 3 : ℝ) * t := by
    rw [VeselyRenormedC0.norm_def]
    have hc0 : (veselyMinimizerSeq m - veselyPt2).toC0 0 = 1 := by
      simp [veselyMinimizerSeq_apply, veselyPt2, ZeroAtInftyContinuousMap.single_apply]
    have hc1 : (veselyMinimizerSeq m - veselyPt2).toC0 1 = 1 := by
      simp [veselyMinimizerSeq_apply, veselyPt2, ZeroAtInftyContinuousMap.single_apply]
    have hN : veselyN3 1 1 (1 - t) = 1 + (1 / 3 : ℝ) * t := by
      unfold veselyN3
      rw [show (-2 : ℝ) * 1 + 1 + (1 - t) = -t by ring,
        show (1 : ℝ) - 2 * 1 + (1 - t) = -t by ring,
        show (1 : ℝ) + 1 + (1 - t) = 3 - t by ring,
        abs_neg, abs_of_pos ht_pos, abs_of_pos (by linarith : 0 < 3 - t)]
      ring
    rw [hc0, hc1, hts veselyPt2 ht2, hN, max_eq_left (hshift_le veselyPt2 ht2)]
  exact ⟨hN0, hN1, hN2⟩

/-- For every `ε > 0`, there exists `v : VeselyRenormedC0` whose distance to each of
`veselyPt0`, `veselyPt1`, and `veselyPt2` is strictly less than `1 + ε`. -/
theorem exists_veselyThreePointSet_dist_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ v : VeselyRenormedC0,
      ‖v - veselyPt0‖ < 1 + ε ∧ ‖v - veselyPt1‖ < 1 + ε ∧ ‖v - veselyPt2‖ < 1 + ε := by
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 3 : ℝ) * (2 : ℝ)⁻¹ ^ m) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1))
  obtain ⟨m, hm⟩ := (hpow.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨h0, h1, h2⟩ := veselyMinimizerSeq_dist_eq m
  exact ⟨veselyMinimizerSeq m, by linarith, by linarith, by linarith⟩

/-- The global generalized $f_0$-radius of `veselyThreePointSet` in `VeselyRenormedC0` is `3`. -/
theorem restrictedRad_veselyThreePointSet_eq_three :
    restrictedRad univ veselySumFn finite_veselyThreePointSet.isBounded = 3 := by
  have hge : 3 ≤ restrictedRad univ veselySumFn finite_veselyThreePointSet.isBounded := by
    refine le_csInf ⟨_, mem_image_of_mem _ (mem_univ (0 : VeselyRenormedC0))⟩ ?_
    rintro _ ⟨v, _, rfl⟩; exact (three_lt_genRadius_veselySumFn v).le
  have hle_m (m : ℕ) :
      restrictedRad univ veselySumFn finite_veselyThreePointSet.isBounded ≤ 3 + (2 : ℝ)⁻¹ ^ m := by
    refine (restrictedRad_le_genRadius veselySumFn_mem_familyCm.1
      finite_veselyThreePointSet.isBounded (mem_univ (veselyMinimizerSeq m))).trans_eq ?_
    change ‖veselyMinimizerSeq m - veselyPt0‖ + ‖veselyMinimizerSeq m - veselyPt1‖ +
      ‖veselyMinimizerSeq m - veselyPt2‖ = 3 + (2 : ℝ)⁻¹ ^ m
    obtain ⟨hN0, hN1, hN2⟩ := veselyMinimizerSeq_dist_eq m; rw [hN0, hN1, hN2]; ring
  have htend : Tendsto (fun m : ℕ ↦ 3 + (2 : ℝ)⁻¹ ^ m) atTop (𝓝 3) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2 : ℝ)⁻¹ < 1))
  exact le_antisymm (ge_of_tendsto' htend hle_m) hge

/-- In `VeselyRenormedC0`, the 3-point set `veselyThreePointSet` has empty global $f_0$-center set
(`Veselý 1997, Theorem 2.4`). -/
theorem restrictedCent_veselyThreePointSet_eq_empty :
    restrictedCent univ veselySumFn finite_veselyThreePointSet.isBounded = ∅ := by
  ext v
  simp only [mem_restrictedCent_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
  rw [restrictedRad_veselyThreePointSet_eq_three]
  exact (three_lt_genRadius_veselySumFn v).ne'

/-- $c_0(\mathbb{N}, \mathbb{R})$ is not reflexive: its canonical bidual inclusion is not
surjective. -/
theorem not_surjective_inclusionInDoubleDual_zeroAtInfty_nat :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ C₀(ℕ, ℝ)) := by
  intro hsurj
  let D := ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ
  let Λ : StrongDual ℝ (StrongDual ℝ C₀(ℕ, ℝ)) :=
    (lp.tsumCLM (α := ℕ) (𝕜 := ℝ) (E := ℝ)).comp
      D.symm.toLinearIsometry.toContinuousLinearMap
  obtain ⟨u, hu⟩ := hsurj Λ
  have huk (k : ℕ) : u k = 1 := by
    have h1 := congrArg (fun Ψ : StrongDual ℝ (StrongDual ℝ C₀(ℕ, ℝ)) ↦
      Ψ (ZeroAtInftyContinuousMap.evalCLM ℝ k)) hu
    change ZeroAtInftyContinuousMap.evalCLM ℝ k u =
      lp.tsumCLM (α := ℕ) (𝕜 := ℝ) (E := ℝ)
        (D.symm (ZeroAtInftyContinuousMap.evalCLM ℝ k)) at h1
    rw [ZeroAtInftyContinuousMap.evalCLM_apply,
      ZeroAtInftyContinuousMap.dualEquiv_symm_evalCLM, lp.tsumCLM_apply] at h1
    have heq : (fun i : ℕ ↦ (lp.single (E := fun _ : ℕ ↦ ℝ) 1 k (1 : ℝ)) i) =
        fun i : ℕ ↦ if i = k then 1 else 0 := by
      ext i
      rw [lp.single_apply, Pi.single_apply]
    rw [heq, tsum_ite_eq] at h1
    exact h1
  have hcof : ∀ᶠ k : ℕ in cofinite, |u k| < (1 / 2 : ℝ) := by
    have h0 : Tendsto (fun k : ℕ ↦ |u k|) cofinite (𝓝 0) := by
      simpa using u.tendsto_cofinite.abs
    exact h0.eventually (Iio_mem_nhds (by norm_num))
  have hfin : {k : ℕ | ¬ |u k| < (1 / 2 : ℝ)}.Finite := Filter.eventually_cofinite.mp hcof
  exact Set.infinite_univ (hfin.subset fun k _ ↦ by
    simp only [mem_ofPred_eq, huk k]
    norm_num)

/-- `VeselyRenormedC0` is a non-reflexive Banach space. -/
theorem not_surjective_inclusionInDoubleDual_veselyRenormedC0 :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ VeselyRenormedC0) := by
  intro hsurj
  apply not_surjective_inclusionInDoubleDual_zeroAtInfty_nat
  intro Λ
  let E_dual : StrongDual ℝ VeselyRenormedC0 →L[ℝ] StrongDual ℝ C₀(ℕ, ℝ) :=
    ContinuousLinearMap.precomp ℝ VeselyRenormedC0.ofC0CLM
  obtain ⟨v, hv⟩ := hsurj (Λ.comp E_dual)
  refine ⟨VeselyRenormedC0.toC0CLM v, ContinuousLinearMap.ext fun φ ↦ ?_⟩
  have hv_app := congrArg (fun Ψ : StrongDual ℝ (StrongDual ℝ VeselyRenormedC0) ↦
    Ψ (φ.comp VeselyRenormedC0.toC0CLM)) hv
  change φ (VeselyRenormedC0.toC0CLM v) =
    Λ (E_dual (φ.comp VeselyRenormedC0.toC0CLM)) at hv_app
  have hcomp : E_dual (φ.comp VeselyRenormedC0.toC0CLM) = φ := by
    ext u
    rfl
  rw [hcomp] at hv_app
  exact hv_app

/-- **Concrete unconditional Example 2.1**: on the explicit non-reflexive Banach
space $X = \mathrm{VeselyRenormedC0} \oplus_{\ell_1} \mathbb{R}$, the $L$-summand
$V = \mathrm{VeselyRenormedC0} \times \{0\}$ is approximatively $\tau$-compact for both norm and
weak topologies, yet admits a nonempty finite subset $F \subseteq V$ and $f \in \mathscr{F}_{cm}(F)$
with $\mathrm{Cent}_V^f(F) = \emptyset$, so $(X, V, \mathcal{F}(X))$ fails
$\tau$-$\mathscr{F}_{cm}$-SACP for both norm and weak topologies. -/
theorem not_hasTauFSACP_veselyRenormedC0_l1ProdSlice (mode : TopologyMode) :
    let X := WithLp 1 (VeselyRenormedC0 × ℝ)
    let V : Set X := {p : X | (WithLp.equiv 1 (VeselyRenormedC0 × ℝ) p).2 = 0}
    IsApproxTauCompact mode V ∧
      (∃ (F : Set X) (hF : IsBounded F) (f : BoundedNonnegFn F → ℝ),
        F ∈ NonemptyFiniteSets X ∧ F ⊆ V ∧ f ∈ familyCm F ∧ restrictedCent V f hF = ∅) ∧
      ¬ HasTauFSACP mode V (NonemptyFiniteSets X) familyCm :=
  ⟨isApproxTauCompact_l1ProdSlice mode,
    not_hasTauFSACP_l1ProdSlice_of_empty_restrictedCent nonempty_veselyThreePointSet
      finite_veselyThreePointSet veselySumFn_mem_familyCm
      restrictedCent_veselyThreePointSet_eq_empty mode⟩

end VeselyExample21

/-! ### Section 2: Classical Producer Theorems & Concrete Instantiations for `IsLEmbedded` -/

section IsLEmbeddedProducers

/-- Every reflexive real normed space is $L$-embedded (`range ι_X = ⊤` is an $L$-summand). -/
theorem isLEmbedded_of_surjective_inclusionInDoubleDual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    IsLEmbedded X := by
  obtain ⟨P, hP_proj, hP_top⟩ := Submodule.isLSummand_iff.mp
    (Submodule.isLSummand_top : (⊤ : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X))).IsLSummand)
  exact Submodule.isLSummand_iff.mpr
    ⟨P, hP_proj, hP_top.trans (LinearMap.range_eq_top.mpr hrefl).symm⟩

/-- $L$-embeddedness is invariant under linear isometric equivalence of real normed spaces. -/
theorem isLEmbedded_of_linearIsometryEquiv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃ₗᵢ[ℝ] Y) (hX : IsLEmbedded X) :
    IsLEmbedded Y := by
  obtain ⟨P, hP_proj, hP_range⟩ := Submodule.isLSummand_iff.mp hX
  let eDual : StrongDual ℝ Y ≃ₗᵢ[ℝ] StrongDual ℝ X :=
    LinearIsometryEquiv.ofBounds
      { toFun := fun g ↦ g.comp e.toLinearIsometry.toContinuousLinearMap
        invFun := fun f ↦ f.comp e.symm.toLinearIsometry.toContinuousLinearMap
        left_inv := fun g ↦ ContinuousLinearMap.ext fun y ↦ by simp
        right_inv := fun f ↦ ContinuousLinearMap.ext fun x ↦ by simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (fun g ↦ (g.opNorm_comp_le _).trans
        (mul_le_of_le_one_right (norm_nonneg g) (LinearIsometry.norm_toContinuousLinearMap_le _)))
      (fun f ↦ (f.opNorm_comp_le _).trans
        (mul_le_of_le_one_right (norm_nonneg f) (LinearIsometry.norm_toContinuousLinearMap_le _)))
  let eDD : StrongDual ℝ (StrongDual ℝ X) ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
    LinearIsometryEquiv.ofBounds
      { toFun := fun Λ ↦ Λ.comp eDual.toLinearIsometry.toContinuousLinearMap
        invFun := fun Ψ ↦ Ψ.comp eDual.symm.toLinearIsometry.toContinuousLinearMap
        left_inv := fun Λ ↦ ContinuousLinearMap.ext fun f ↦ by simp [eDual]
        right_inv := fun Ψ ↦ ContinuousLinearMap.ext fun g ↦ by simp [eDual]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (fun Λ ↦ (Λ.opNorm_comp_le _).trans
        (mul_le_of_le_one_right (norm_nonneg Λ) (LinearIsometry.norm_toContinuousLinearMap_le _)))
      (fun Ψ ↦ (Ψ.opNorm_comp_le _).trans
        (mul_le_of_le_one_right (norm_nonneg Ψ) (LinearIsometry.norm_toContinuousLinearMap_le _)))
  have heDD_incl (x : X) :
      eDD (NormedSpace.inclusionInDoubleDual ℝ X x) =
        NormedSpace.inclusionInDoubleDual ℝ Y (e x) :=
    ContinuousLinearMap.ext fun g ↦ rfl
  let Q : StrongDual ℝ (StrongDual ℝ Y) →L[ℝ] StrongDual ℝ (StrongDual ℝ Y) :=
    eDD.toLinearIsometry.toContinuousLinearMap.comp
      (P.comp eDD.symm.toLinearIsometry.toContinuousLinearMap)
  have hQ_apply (Ψ : StrongDual ℝ (StrongDual ℝ Y)) : Q Ψ = eDD (P (eDD.symm Ψ)) := rfl
  refine Submodule.isLSummand_iff.mpr
    ⟨Q, NormedSpace.isLProjection_iff.mpr ⟨ContinuousLinearMap.ext fun Ψ ↦ ?_, fun Ψ ↦ ?_⟩, ?_⟩
  · change eDD (P (eDD.symm (eDD (P (eDD.symm Ψ))))) = eDD (P (eDD.symm Ψ))
    rw [eDD.symm_apply_apply]
    exact congrArg eDD (DFunLike.congr_fun hP_proj.mul_self (eDD.symm Ψ))
  · have h1Q : (1 - Q) Ψ = eDD ((1 - P) (eDD.symm Ψ)) := by
      change Ψ - eDD (P (eDD.symm Ψ)) = eDD (eDD.symm Ψ - P (eDD.symm Ψ))
      rw [map_sub, eDD.apply_symm_apply]
    change ‖Ψ‖ = ‖Q Ψ‖ + ‖(1 - Q) Ψ‖
    have hPnorm : ‖eDD.symm Ψ‖ = ‖P (eDD.symm Ψ)‖ + ‖(1 - P) (eDD.symm Ψ)‖ := by
      simpa only [ContinuousLinearMap.smul_def] using hP_proj.norm_eq (eDD.symm Ψ)
    rw [hQ_apply, h1Q, eDD.norm_map, eDD.norm_map, ← hPnorm, eDD.symm.norm_map]
  · ext Ψ
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨Φ, rfl⟩
      obtain ⟨x, hx⟩ : P (eDD.symm Φ) ∈
          LinearMap.range (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap :=
        hP_range ▸ ⟨eDD.symm Φ, rfl⟩
      simp only [ContinuousLinearMap.coe_coe] at hx
      refine ⟨e x, ?_⟩
      rw [hQ_apply, ← hx, heDD_incl]
    · rintro ⟨y, rfl⟩
      refine ⟨NormedSpace.inclusionInDoubleDual ℝ Y y, ?_⟩
      have hsymm : eDD.symm (NormedSpace.inclusionInDoubleDual ℝ Y y) =
          NormedSpace.inclusionInDoubleDual ℝ X (e.symm y) := by
        apply eDD.injective
        rw [eDD.apply_symm_apply, heDD_incl, e.apply_symm_apply]
      have hPincl : P (NormedSpace.inclusionInDoubleDual ℝ X (e.symm y)) =
          NormedSpace.inclusionInDoubleDual ℝ X (e.symm y) := by
        obtain ⟨Ξ, hΞ⟩ : NormedSpace.inclusionInDoubleDual ℝ X (e.symm y) ∈
            LinearMap.range P.toLinearMap := hP_range ▸ ⟨e.symm y, rfl⟩
        rw [← hΞ]; exact DFunLike.congr_fun hP_proj.mul_self Ξ
      rw [hQ_apply, hsymm, hPincl, heDD_incl, e.apply_symm_apply]

/-- **Classical $L$-embeddedness of $\ell^1(\iota)$ (Harmand–Werner–Werner 1993, Example IV.1.1)**:
for every index type `ι`, the space `lp (fun _ : ι ↦ ℝ) 1` is $L$-embedded in its bidual. -/
theorem isLEmbedded_lp_one {ι : Type*} : IsLEmbedded (lp (fun _ : ι ↦ ℝ) 1) := by
  classical
  let E := lp (fun _ : ι ↦ ℝ) 1
  let D := lp.dualEquiv ℝ ι ∞ 1 ENNReal.one_ne_top
  let coordDual (i : ι) : StrongDual ℝ E := D (lp.single (E := fun _ : ι ↦ ℝ) ∞ i 1)
  have hcoordDual_apply (i : ι) (x : E) : coordDual i x = x i := by
    dsimp [coordDual, D]
    rw [lp.dualEquiv_apply]
    have heq : (fun j : ι ↦ lp.single (E := fun _ : ι ↦ ℝ) ∞ i (1 : ℝ) j * x j) =
        fun j : ι ↦ if j = i then x i else 0 := by
      ext j
      rw [lp.single_apply, Pi.single_apply]
      split_ifs with hji
      · subst hji; ring
      · ring
    rw [heq, tsum_ite_eq]
  have hsum_lp_infty_apply (s : Finset ι) (f : ι → lp (fun _ : ι ↦ ℝ) ∞) (j : ι) :
      (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a F ha ih =>
      rw [Finset.sum_insert ha]
      change f a j + (∑ i ∈ F, f i) j = _
      rw [ih, Finset.sum_insert ha]
  let signVec (Λ : StrongDual ℝ (StrongDual ℝ E)) (s : Finset ι) : lp (fun _ : ι ↦ ℝ) ∞ :=
    ⟨fun i ↦ if i ∈ s then (if 0 ≤ Λ (coordDual i) then 1 else -1) else 0,
      memℓp_infty ⟨1, by
        rintro _ ⟨i, rfl⟩
        dsimp only
        split_ifs <;> norm_num⟩⟩
  have hsignVec_norm (Λ : StrongDual ℝ (StrongDual ℝ E)) (s : Finset ι) :
      ‖signVec Λ s‖ ≤ 1 := by
    refine lp.norm_le_of_forall_le zero_le_one fun i ↦ ?_
    change |if i ∈ s then (if 0 ≤ Λ (coordDual i) then (1 : ℝ) else -1) else 0| ≤ 1
    split_ifs <;> norm_num
  have hsignVec_eq_sum (Λ : StrongDual ℝ (StrongDual ℝ E)) (s : Finset ι) :
      signVec Λ s = ∑ i ∈ s,
        (if 0 ≤ Λ (coordDual i) then (1 : ℝ) else -1) •
          lp.single (E := fun _ : ι ↦ ℝ) ∞ i (1 : ℝ) := by
    ext j
    rw [hsum_lp_infty_apply]
    change (if j ∈ s then (if 0 ≤ Λ (coordDual j) then (1 : ℝ) else -1) else 0) = _
    by_cases hj : j ∈ s
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j
        (fun i _ hij ↦ by
          rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_eq_of_ne hij.symm,
            smul_zero])
        (fun hnot ↦ absurd hj hnot),
        lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · simp only [hj, ↓reduceIte]
      refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
      have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
      rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_eq_of_ne hij, smul_zero]
  have hsum_abs_le (Λ : StrongDual ℝ (StrongDual ℝ E)) (s : Finset ι) :
      ∑ i ∈ s, |Λ (coordDual i)| ≤ ‖Λ‖ := by
    have hval : Λ (D (signVec Λ s)) = ∑ i ∈ s, |Λ (coordDual i)| := by
      rw [hsignVec_eq_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearIsometryEquiv.map_smul, map_smul, smul_eq_mul]
      change (if 0 ≤ Λ (coordDual i) then (1 : ℝ) else -1) * Λ (coordDual i) = |Λ (coordDual i)|
      split_ifs with hpos
      · rw [one_mul, abs_of_nonneg hpos]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hpos)]
    calc ∑ i ∈ s, |Λ (coordDual i)| = Λ (D (signVec Λ s)) := hval.symm
      _ ≤ |Λ (D (signVec Λ s))| := le_abs_self _
      _ ≤ ‖Λ‖ * ‖D (signVec Λ s)‖ := Λ.le_opNorm _
      _ = ‖Λ‖ * ‖signVec Λ s‖ := by rw [D.norm_map]
      _ ≤ ‖Λ‖ := mul_le_of_le_one_right (norm_nonneg Λ) (hsignVec_norm Λ s)
  have hmem1 (Λ : StrongDual ℝ (StrongDual ℝ E)) :
      Memℓp (fun i ↦ Λ (coordDual i)) 1 := by
    refine memℓp_gen ?_
    simpa using summable_of_sum_le (fun _ ↦ abs_nonneg _) (hsum_abs_le Λ)
  let R_fun (Λ : StrongDual ℝ (StrongDual ℝ E)) : E := ⟨fun i ↦ Λ (coordDual i), hmem1 Λ⟩
  have hR_norm (Λ : StrongDual ℝ (StrongDual ℝ E)) : ‖R_fun Λ‖ ≤ ‖Λ‖ := by
    refine lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg Λ) fun s ↦ ?_
    simpa [R_fun] using hsum_abs_le Λ s
  let R : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] E :=
    LinearMap.mkContinuous
      { toFun := R_fun
        map_add' := fun _ _ ↦ by ext i; rfl
        map_smul' := fun _ _ ↦ by ext i; rfl }
      1 fun Λ ↦ by rw [one_mul]; exact hR_norm Λ
  let ιE := NormedSpace.inclusionInDoubleDual ℝ E
  let P : StrongDual ℝ (StrongDual ℝ E) →L[ℝ] StrongDual ℝ (StrongDual ℝ E) := ιE.comp R
  have hR_incl (x : E) : R (ιE x) = x := by
    ext i
    exact hcoordDual_apply i x
  have hP_incl (x : E) : P (ιE x) = ιE x := by
    change ιE (R (ιE x)) = ιE x
    rw [hR_incl]
  have hP_coord (Λ : StrongDual ℝ (StrongDual ℝ E)) (i : ι) :
      (P Λ) (coordDual i) = Λ (coordDual i) :=
    hcoordDual_apply i (R Λ)
  refine Submodule.isLSummand_iff.mpr
    ⟨P, NormedSpace.isLProjection_iff.mpr ⟨ContinuousLinearMap.ext fun Λ ↦ ?_, fun Λ ↦ ?_⟩, ?_⟩
  · exact hP_incl (R Λ)
  · refine le_antisymm ?_ (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    · calc ‖Λ‖ = ‖P Λ + (1 - P) Λ‖ := by congr 1; simp
        _ ≤ ‖P Λ‖ + ‖(1 - P) Λ‖ := norm_add_le _ _
    · change ‖P Λ‖ + ‖(1 - P) Λ‖ ≤ ‖Λ‖ + ε
      have hε3 : 0 < ε / 3 := by positivity
      have hP_norm_eq : ‖P Λ‖ = ‖R Λ‖ :=
        (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map (R Λ)
      obtain ⟨s, hs⟩ : ∃ s : Finset ι, ‖R Λ‖ - ε / 3 < ∑ i ∈ s, ‖(R Λ) i‖ := by
        obtain ⟨s, hs⟩ := ((lp.hasSum_norm_one (R Λ)).eventually
          (Ioi_mem_nhds (sub_lt_self ‖R Λ‖ hε3))).exists
        exact ⟨s, hs⟩
      have hex_g : ∃ g : StrongDual ℝ E, ‖g‖ ≤ 1 ∧ ‖(1 - P) Λ‖ - ε / 3 ≤ ((1 - P) Λ) g := by
        by_contra! hall
        have hle : ‖(1 - P) Λ‖ ≤ max (‖(1 - P) Λ‖ - ε / 3) 0 :=
          ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun φ ↦ by
            by_cases hφ0 : φ = 0
            · simp [hφ0]
            · have hφ_pos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
              let ψ : StrongDual ℝ E := ‖φ‖⁻¹ • φ
              have hψ1 : ‖ψ‖ ≤ 1 := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ_pos.le),
                  inv_mul_cancel₀ hφ_pos.ne']
              have h1 := (hall ψ hψ1).le.trans (le_max_left _ (0 : ℝ))
              have h2 := (hall (-ψ) (by simpa using hψ1)).le.trans (le_max_left _ (0 : ℝ))
              simp only [map_neg] at h2
              have habs : |((1 - P) Λ) ψ| ≤ max (‖(1 - P) Λ‖ - ε / 3) 0 :=
                abs_le.mpr ⟨by linarith, h1⟩
              calc ‖((1 - P) Λ) φ‖ = ‖((1 - P) Λ) (‖φ‖ • ψ)‖ := by
                    rw [show ‖φ‖ • ψ = φ by
                      dsimp [ψ]; rw [smul_smul, mul_inv_cancel₀ hφ_pos.ne', one_smul]]
                _ = |((1 - P) Λ) ψ| * ‖φ‖ := by
                    rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul,
                      abs_of_pos hφ_pos, mul_comm]
                _ ≤ max (‖(1 - P) Λ‖ - ε / 3) 0 * ‖φ‖ :=
                    mul_le_mul_of_nonneg_right habs hφ_pos.le
        rcases le_total 0 (‖(1 - P) Λ‖ - ε / 3) with hpos | hneg
        · rw [max_eq_left hpos] at hle
          linarith
        · rw [max_eq_right hneg] at hle
          have h0 : ‖(1 - P) Λ‖ = 0 := le_antisymm hle (norm_nonneg _)
          have hbad := hall 0 (by simp)
          rw [map_zero] at hbad
          linarith [h0]
      obtain ⟨g, hg1, hg_val⟩ := hex_g
      let b : lp (fun _ : ι ↦ ℝ) ∞ := D.symm g
      have hb1 : ‖b‖ ≤ 1 := (D.symm.norm_map g).trans_le hg1
      let b_on : lp (fun _ : ι ↦ ℝ) ∞ :=
        ∑ i ∈ s, b i • lp.single (E := fun _ : ι ↦ ℝ) ∞ i (1 : ℝ)
      let b_off : lp (fun _ : ι ↦ ℝ) ∞ := b - b_on
      have hb_on_apply (j : ι) : b_on j = if j ∈ s then b j else 0 := by
        rw [show b_on j = (∑ i ∈ s,
          b i • lp.single (E := fun _ : ι ↦ ℝ) ∞ i (1 : ℝ)) j from rfl, hsum_lp_infty_apply]
        by_cases hj : j ∈ s
        · simp only [hj, ↓reduceIte]
          rw [Finset.sum_eq_single j
            (fun i _ hij ↦ by
              rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_eq_of_ne hij.symm,
                smul_zero])
            (fun hnot ↦ absurd hj hnot),
            lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        · simp only [hj, ↓reduceIte]
          exact Finset.sum_eq_zero fun i hi ↦ by
            have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
            rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_eq_of_ne hij, smul_zero]
      have hb_off_apply (j : ι) : b_off j = if j ∈ s then 0 else b j := by
        change b j - b_on j = _
        rw [hb_on_apply]
        split_ifs <;> ring
      have hcomb_norm : ‖signVec Λ s + b_off‖ ≤ 1 := by
        refine lp.norm_le_of_forall_le zero_le_one fun j ↦ ?_
        change |signVec Λ s j + b_off j| ≤ 1
        rw [hb_off_apply]
        by_cases hj : j ∈ s
        · change |(if j ∈ s then (if 0 ≤ Λ (coordDual j) then (1 : ℝ) else -1) else 0) +
            (if j ∈ s then 0 else b j)| ≤ 1
          simp only [hj, ↓reduceIte, add_zero]
          split_ifs <;> norm_num
        · change |(if j ∈ s then (if 0 ≤ Λ (coordDual j) then (1 : ℝ) else -1) else 0) +
            (if j ∈ s then 0 else b j)| ≤ 1
          simp only [hj, ↓reduceIte, zero_add]
          exact (lp.norm_apply_le_norm (by simp) b j).trans hb1
      have h1P_bon : ((1 - P) Λ) (D b_on) = 0 := by
        dsimp [b_on]
        rw [map_sum, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [LinearIsometryEquiv.map_smul, map_smul, smul_eq_mul]
        change b i * (Λ (coordDual i) - (P Λ) (coordDual i)) = 0
        rw [hP_coord, sub_self, mul_zero]
      have h1P_boff : ((1 - P) Λ) (D b_off) = ((1 - P) Λ) g := by
        dsimp [b_off]
        rw [map_sub, map_sub, h1P_bon, sub_zero, D.apply_symm_apply]
      have hP_boff_abs : |(P Λ) (D b_off)| ≤ ‖R Λ‖ - ∑ i ∈ s, ‖(R Λ) i‖ := by
        have hval : (P Λ) (D b_off) = ∑' j, b_off j * (R Λ) j :=
          lp.dualEquiv_apply ENNReal.one_ne_top b_off (R Λ)
        rw [hval]
        have hdom_hasSum :
            HasSum (fun j : ι ↦ ‖(R Λ) j‖ - if j ∈ s then ‖(R Λ) j‖ else 0)
              (‖R Λ‖ - ∑ i ∈ s, ‖(R Λ) i‖) := by
          have hs_has : HasSum (fun j : ι ↦ if j ∈ s then ‖(R Λ) j‖ else 0)
              (∑ i ∈ s, ‖(R Λ) i‖) := by
            simpa [Finset.sum_ite_mem, Finset.inter_self] using
              hasSum_sum_of_ne_finset_zero (s := s)
                (f := fun j : ι ↦ if j ∈ s then ‖(R Λ) j‖ else 0)
                (fun j hj ↦ by simp [hj])
          exact (lp.hasSum_norm_one (R Λ)).sub hs_has
        have hterm_le (j : ι) :
            ‖b_off j * (R Λ) j‖ ≤ ‖(R Λ) j‖ - if j ∈ s then ‖(R Λ) j‖ else 0 := by
          rw [hb_off_apply]
          by_cases hj : j ∈ s
          · simp [hj]
          · simp only [hj, ↓reduceIte, sub_zero, Real.norm_eq_abs, abs_mul]
            have hbj : |b j| ≤ 1 := (lp.norm_apply_le_norm (by simp) b j).trans hb1
            exact mul_le_of_le_one_left (abs_nonneg _) hbj
        have hsumm : Summable (fun j : ι ↦ b_off j * (R Λ) j) :=
          Summable.of_norm_bounded hdom_hasSum.summable hterm_le
        calc |∑' j, b_off j * (R Λ) j|
            ≤ ∑' j, ‖b_off j * (R Λ) j‖ := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm.norm
          _ ≤ ‖R Λ‖ - ∑ i ∈ s, ‖(R Λ) i‖ := by
              rw [← hdom_hasSum.tsum_eq]
              exact hsumm.norm.tsum_le_tsum hterm_le hdom_hasSum.summable
      have hsign_val : Λ (D (signVec Λ s)) = ∑ i ∈ s, ‖(R Λ) i‖ := by
        rw [hsignVec_eq_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LinearIsometryEquiv.map_smul, map_smul, smul_eq_mul]
        change (if 0 ≤ Λ (coordDual i) then (1 : ℝ) else -1) * Λ (coordDual i) =
          |Λ (coordDual i)|
        split_ifs with hpos
        · rw [one_mul, abs_of_nonneg hpos]
        · rw [neg_one_mul, abs_of_neg (not_le.mp hpos)]
      have hΛ_comb_le : Λ (D (signVec Λ s + b_off)) ≤ ‖Λ‖ := by
        calc Λ (D (signVec Λ s + b_off)) ≤ |Λ (D (signVec Λ s + b_off))| := le_abs_self _
          _ ≤ ‖Λ‖ * ‖D (signVec Λ s + b_off)‖ := Λ.le_opNorm _
          _ = ‖Λ‖ * ‖signVec Λ s + b_off‖ := by rw [D.norm_map]
          _ ≤ ‖Λ‖ := mul_le_of_le_one_right (norm_nonneg Λ) hcomb_norm
      have hsplit_boff : Λ (D b_off) = (P Λ) (D b_off) + ((1 - P) Λ) (D b_off) := by
        change Λ (D b_off) = (P Λ) (D b_off) + (Λ (D b_off) - (P Λ) (D b_off))
        ring
      rw [map_add, map_add, hsign_val, hsplit_boff, h1P_boff] at hΛ_comb_le
      have hP_boff_ge : -(‖R Λ‖ - ∑ i ∈ s, ‖(R Λ) i‖) ≤ (P Λ) (D b_off) :=
        neg_le_of_abs_le hP_boff_abs
      linarith [hP_norm_eq]
  · ext Ψ
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨Φ, hΦ⟩ ↦ ⟨R Φ, hΦ⟩, fun ⟨x, hx⟩ ↦ ⟨ιE x, hx ▸ hP_incl x⟩⟩

private lemma memLp_lp_one (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    MemLp (⇑a) 1 (Measure.count : Measure ℕ) :=
  memLp_one_iff_integrable.mpr
    ⟨(continuous_of_discreteTopology : Continuous (⇑a)).aestronglyMeasurable,
      hasFiniteIntegral_count_iff.mpr (lp.hasSum_norm_one a).summable⟩

/-- Explicit linear isometric equivalence between sequence `ℓ¹(ℕ)` and counting-measure
`L¹(ℕ, Measure.count; ℝ)`. -/
noncomputable def lpOneEquivLpOneCount :
    lp (fun _ : ℕ ↦ ℝ) 1 ≃ₗᵢ[ℝ] MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℕ) :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun a ↦ (memLp_lp_one a).toLp (⇑a)
      map_add' := fun a b ↦ by
        rw [Lp.ext_iff]; filter_upwards [(memLp_lp_one (a + b)).coeFn_toLp,
          Lp.coeFn_add ((memLp_lp_one a).toLp (⇑a)) ((memLp_lp_one b).toLp (⇑b)),
          (memLp_lp_one a).coeFn_toLp, (memLp_lp_one b).coeFn_toLp] with n hab hadd ha hb
        rw [hab, hadd, Pi.add_apply, ha, hb]; rfl
      map_smul' := fun c a ↦ by
        rw [RingHom.id_apply, Lp.ext_iff]; filter_upwards [(memLp_lp_one (c • a)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_lp_one a).toLp (⇑a)), (memLp_lp_one a).coeFn_toLp] with
            n hca hsm ha
        rw [hca, hsm, Pi.smul_apply, ha]; rfl
      norm_map' := fun a ↦ by
        change ‖(memLp_lp_one a).toLp (⇑a)‖ = ‖a‖; rw [Lp.norm_def]
        rw [eLpNorm_congr_ae (memLp_lp_one a).coeFn_toLp,
          eLpNorm_one_eq_lintegral_eNorm (memLp_lp_one a).aestronglyMeasurable, lintegral_count,
          (lp.hasSum_enorm_one a).tsum_eq, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm] }
    fun f ↦ by
      let hf := memLp_one_iff_integrable.mp (Lp.memLp f)
      have hm : Memℓp (⇑f) 1 := memℓp_gen (by simpa using hasFiniteIntegral_count_iff.mp hf.2)
      refine ⟨⟨⇑f, hm⟩, ?_⟩; rw [Lp.ext_iff]; exact (memLp_lp_one ⟨⇑f, hm⟩).coeFn_toLp

theorem lpOneEquivLpOneCount_apply_ae (a : lp (fun _ : ℕ ↦ ℝ) 1) :
    (lpOneEquivLpOneCount a : ℕ → ℝ) =ᵐ[Measure.count] a := by
  have heq : lpOneEquivLpOneCount a = (memLp_lp_one a).toLp (⇑a) := by rfl
  rw [heq]; exact (memLp_lp_one a).coeFn_toLp

/-- `L¹(ℕ, Measure.count; ℝ)` is $L$-embedded in its bidual. -/
theorem isLEmbedded_Lp_one_count_nat :
    IsLEmbedded (MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℕ)) :=
  isLEmbedded_of_linearIsometryEquiv lpOneEquivLpOneCount isLEmbedded_lp_one

/-- Norm-one coordinate projection onto even indices on `lp (fun _ : ℕ ↦ ℝ) 1`. -/
noncomputable def evenCoordProjLpOne :
    lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ if Even n then x n else 0, by
        refine memℓp_gen ?_
        have hdom := (lp.hasSum_norm_one x).summable
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (by simpa using hdom)
        dsimp only; split_ifs <;> simp⟩
      map_add' := fun x y ↦ by
        ext n; change (if Even n then x n + y n else 0) =
          (if Even n then x n else 0) + (if Even n then y n else 0)
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext n; change (if Even n then c * x n else 0) = c * (if Even n then x n else 0)
        split_ifs <;> ring }
    1 fun x ↦ by
      rw [one_mul]; refine lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg x) fun s ↦ ?_
      simp only [ENNReal.toReal_one, Real.rpow_one]
      refine (Finset.sum_le_sum fun n _ ↦ ?_).trans
        (by simpa using lp.sum_rpow_le_norm_rpow (by simp) x s)
      change |if Even n then x n else 0| ≤ ‖x n‖; split_ifs <;> simp

theorem evenCoordProjLpOne_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    evenCoordProjLpOne x n = if Even n then x n else 0 := by rfl

/-- **Concrete infinite-dimensional non-reflexive instantiation of Theorem 3.8**:
the even-coordinate subspace of $\ell^1(\mathbb{N})$ is $L$-embedded in $\ell^1(\mathbb{N})$, so
$(\ell^1(\mathbb{N}), Y_{\mathrm{even}}, \mathcal{F}(\ell^1(\mathbb{N})))$ has
weak-$\mathscr{F}_{cwmc}$-SACP. -/
theorem hasTauFSACP_weak_lp_one_evenSubspace :
    HasTauFSACP .weak
      (LinearMap.range evenCoordProjLpOne.toLinearMap : Set (lp (fun _ : ℕ ↦ ℝ) 1))
      (NonemptyFiniteSets (lp (fun _ : ℕ ↦ ℝ) 1)) familyCwmc := by
  have hidem : evenCoordProjLpOne * evenCoordProjLpOne = evenCoordProjLpOne := by
    ext x n
    change (if Even n then (if Even n then x n else 0) else 0) = if Even n then x n else 0
    split_ifs <;> rfl
  have hnorm : ‖evenCoordProjLpOne‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact hasTauFSACP_weak_of_isLEmbedded isLEmbedded_lp_one
    (LinearMap.range evenCoordProjLpOne.toLinearMap)
    (isLEmbedded_lp_one.of_norm_le_one_proj evenCoordProjLpOne hidem hnorm)

/-- Dyadic-pair sub-$\sigma$-algebra on `ℕ` pulled back along `n ↦ n / 2`, identifying each pair
`{2 * k, 2 * k + 1}`. -/
abbrev dyadicPairMeasurableSpace : MeasurableSpace ℕ :=
  MeasurableSpace.comap (fun n : ℕ ↦ n / 2) (inferInstance : MeasurableSpace ℕ)

private lemma dyadicPairMeasurableSpace_le :
    dyadicPairMeasurableSpace ≤ (inferInstance : MeasurableSpace ℕ) :=
  fun _ _ ↦ trivial

private lemma sigmaFinite_trim_count_dyadicPairs :
    @SigmaFinite ℕ dyadicPairMeasurableSpace
      ((Measure.count : Measure ℕ).trim dyadicPairMeasurableSpace_le) := by
  let S (n : ℕ) : Set ℕ := (fun m : ℕ ↦ m / 2) ⁻¹' (Finset.range n : Set ℕ)
  have hS_meas (n : ℕ) : @MeasurableSet ℕ dyadicPairMeasurableSpace (S n) :=
    ⟨(Finset.range n : Set ℕ), trivial, rfl⟩
  have hS_eq (n : ℕ) : S n = (Finset.range (2 * n) : Set ℕ) := by
    ext m
    simp only [S, mem_preimage, Finset.mem_coe, Finset.mem_range]
    omega
  refine @SigmaFinite.mk ℕ dyadicPairMeasurableSpace _ ⟨{
    set := S
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [trim_measurableSet_eq dyadicPairMeasurableSpace_le (hS_meas n), hS_eq n]
      simp
    spanning := Set.eq_univ_iff_forall.mpr fun m ↦
      mem_iUnion.mpr ⟨m + 1, by
        rw [hS_eq]
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))⟩ }⟩

/-- **Concrete infinite-dimensional non-reflexive instantiation of Corollary 3.9**: on
$(\mathbb{N}, \mathrm{count})$ with the proper dyadic-pair sub-$\sigma$-algebra $\Sigma'$,
$(L^1(\mathbb{N}), L^1(\Sigma'), \mathcal{F}(L^1(\mathbb{N})))$ has
weak-$\mathscr{F}_{cwmc}$-SACP. -/
theorem hasTauFSACP_weak_lpMeas_one_dyadicPairs :
    HasTauFSACP .weak
      (MeasureTheory.lpMeas ℝ ℝ dyadicPairMeasurableSpace 1 (Measure.count : Measure ℕ) :
        Set (MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℕ)))
      (NonemptyFiniteSets (MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℕ))) familyCwmc := by
  have : @SigmaFinite ℕ dyadicPairMeasurableSpace
      ((Measure.count : Measure ℕ).trim dyadicPairMeasurableSpace_le) :=
    sigmaFinite_trim_count_dyadicPairs
  exact hasTauFSACP_weak_lpMeas_one (Measure.count : Measure ℕ) dyadicPairMeasurableSpace_le ℝ
    isLEmbedded_Lp_one_count_nat

end IsLEmbeddedProducers

/-! ### Section 3: Classical Producer Theorems & Concrete Instantiations for `HasNamiokaPhelps` -/

section HasNamiokaPhelpsProducers

private lemma tendsto_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {g : ι → E}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a F ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a F)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Every finite-dimensional real normed space has the Namioka–Phelps property (since weak-$*$
convergence on $X^*$ implies norm convergence on all of $X^*$). -/
theorem hasNamiokaPhelps_of_finiteDimensional {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] : HasNamiokaPhelps X := by
  intro f fn _ _ hwstar
  let b := Module.finBasis ℝ X
  let cCLM (i : Fin (Module.finrank ℝ X)) : StrongDual ℝ X :=
    LinearMap.toContinuousLinearMap (b.coord i)
  have hrep (g : StrongDual ℝ X) : g = ∑ i, g (b i) • cCLM i := by
    ext x
    have hx := b.sum_repr x
    conv_lhs => rw [← hx, map_sum]
    simp only [sum_apply, smul_apply, cCLM,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, map_smul, smul_eq_mul,
      mul_comm]
  have hcoord (i : Fin (Module.finrank ℝ X)) :
      Tendsto (fun n ↦ fn n (b i)) atTop (𝓝 (f (b i))) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ X) (b i)).tendsto
      (StrongDual.toWeakDual f)).comp hwstar
  have hsum : Tendsto (fun n ↦ ∑ i, fn n (b i) • cCLM i) atTop
      (𝓝 (∑ i, f (b i) • cCLM i)) :=
    tendsto_sum_finset Finset.univ fun i _ ↦ (hcoord i).smul_const (cCLM i)
  simpa only [← hrep] using hsum

/-- Every reflexive real normed space whose strong dual has the Kadec–Klee property satisfies the
Namioka–Phelps property (Namioka–Phelps 1975). -/
theorem hasNamiokaPhelps_of_surjective_inclusionInDoubleDual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    [NormedSpace.HasKadecKlee ℝ (StrongDual ℝ X)] : HasNamiokaPhelps X := by
  intro f fn hf hfn hwstar
  refine NormedSpace.HasKadecKlee.tendsto_of_tendsto_weak_of_tendsto_norm (𝕜 := ℝ) ?_ ?_
  · rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro Λ
    obtain ⟨x, rfl⟩ := hrefl Λ
    exact ((WeakBilin.eval_continuous (topDualPairing ℝ X) x).tendsto
      (StrongDual.toWeakDual f)).comp hwstar
  · simp [hfn, hf]

/-- **Classical non-reflexive Namioka–Phelps space**: $c_0(\mathbb{N}, \mathbb{R})$ has the
Namioka–Phelps property because its dual is isometrically $\ell^1(\mathbb{N})$, where pointwise
coordinate convergence together with norm-1 convergence forces $\ell^1$-norm convergence. -/
theorem hasNamiokaPhelps_zeroAtInfty_nat : HasNamiokaPhelps C₀(ℕ, ℝ) := by
  intro f fn hf hfn hwstar
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  let e (k : ℕ) : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.single k 1
  have hnorm_tsum (g : StrongDual ℝ C₀(ℕ, ℝ)) : ‖g‖ = ∑' k : ℕ, ‖g (e k)‖ :=
    ZeroAtInftyContinuousMap.norm_eq_tsum_norm_apply_single_one g
  have hsumm (g : StrongDual ℝ C₀(ℕ, ℝ)) : Summable (fun k : ℕ ↦ ‖g (e k)‖) :=
    ZeroAtInftyContinuousMap.summable_norm_apply_single_one g
  have hpart : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ‖f (e k)‖) atTop (𝓝 1) := by
    rw [← hf, hnorm_tsum f]
    exact (hsumm f).hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpart (ε / 3) hε3)
  have htail_f : 1 - ∑ k ∈ Finset.range N, ‖f (e k)‖ < ε / 3 := by
    have hdist := hN N le_rfl
    have hnn : 0 ≤ ∑' k : ℕ, ‖f (e (k + N))‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    have hge0 : 0 ≤ 1 - ∑ k ∈ Finset.range N, ‖f (e k)‖ := by
      have h := (hsumm f).sum_add_tsum_nat_add N
      rw [← hnorm_tsum f, hf] at h
      linarith
    rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg hge0] at hdist
  have hcoord (k : ℕ) : Tendsto (fun n ↦ fn n (e k)) atTop (𝓝 (f (e k))) :=
    ((WeakBilin.eval_continuous (topDualPairing ℝ C₀(ℕ, ℝ)) (e k)).tendsto
      (StrongDual.toWeakDual f)).comp hwstar
  have hhead_diff : Tendsto (fun n ↦ ∑ k ∈ Finset.range N, ‖(fn n - f) (e k)‖) atTop (𝓝 0) := by
    simpa using tendsto_sum_finset (Finset.range N) (g := fun _ ↦ (0 : ℝ)) fun k _ ↦ by
      simpa [sub_self] using ((hcoord k).sub (tendsto_const_nhds (x := f (e k)))).norm
  have hhead_fn : Tendsto (fun n ↦ 1 - ∑ k ∈ Finset.range N, ‖fn n (e k)‖) atTop
      (𝓝 (1 - ∑ k ∈ Finset.range N, ‖f (e k)‖)) :=
    tendsto_const_nhds.sub (tendsto_sum_finset (Finset.range N) fun k _ ↦ (hcoord k).norm)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hhead_diff.eventually (Iio_mem_nhds hε3))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hhead_fn.eventually (Iio_mem_nhds htail_f))
  refine ⟨max M₁ M₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hn1 : ∑ k ∈ Finset.range N, ‖(fn n - f) (e k)‖ < ε / 3 :=
    hM₁ n ((le_max_left _ _).trans hn)
  have hn2 : 1 - ∑ k ∈ Finset.range N, ‖fn n (e k)‖ < ε / 3 :=
    hM₂ n ((le_max_right _ _).trans hn)
  have hsplit_diff : ‖fn n - f‖ =
      (∑ k ∈ Finset.range N, ‖(fn n - f) (e k)‖) +
        ∑' k : ℕ, ‖(fn n - f) (e (k + N))‖ := by
    rw [hnorm_tsum (fn n - f), ← (hsumm (fn n - f)).sum_add_tsum_nat_add N]
  have htail_fn_eq : ∑' k : ℕ, ‖fn n (e (k + N))‖ = 1 - ∑ k ∈ Finset.range N, ‖fn n (e k)‖ := by
    have h := (hsumm (fn n)).sum_add_tsum_nat_add N
    rw [← hnorm_tsum (fn n), hfn n] at h
    linarith
  have htail_f_eq : ∑' k : ℕ, ‖f (e (k + N))‖ = 1 - ∑ k ∈ Finset.range N, ‖f (e k)‖ := by
    have h := (hsumm f).sum_add_tsum_nat_add N
    rw [← hnorm_tsum f, hf] at h
    linarith
  have htail_le : ∑' k : ℕ, ‖(fn n - f) (e (k + N))‖ ≤
      (∑' k : ℕ, ‖fn n (e (k + N))‖) + ∑' k : ℕ, ‖f (e (k + N))‖ := by
    have hs1 : Summable (fun k : ℕ ↦ ‖fn n (e (k + N))‖) :=
      (summable_nat_add_iff N).mpr (hsumm (fn n))
    have hs2 : Summable (fun k : ℕ ↦ ‖f (e (k + N))‖) :=
      (summable_nat_add_iff N).mpr (hsumm f)
    rw [← hs1.tsum_add hs2]
    exact ((summable_nat_add_iff N).mpr (hsumm (fn n - f))).tsum_le_tsum
      (fun k ↦ norm_sub_le (fn n (e (k + N))) (f (e (k + N)))) (hs1.add hs2)
  linarith

/-- $c_0(\mathbb{N}, \mathbb{R})$ is separable. -/
private lemma separableSpace_zeroAtInfty_nat : TopologicalSpace.SeparableSpace C₀(ℕ, ℝ) := by
  let qC0 (v : ℕ →₀ ℚ) : C₀(ℕ, ℝ) :=
    v.sum fun i q ↦ (q : ℝ) • ZeroAtInftyContinuousMap.single i (1 : ℝ)
  refine ⟨⟨Set.range qC0, countable_range qC0, fun u ↦ ?_⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hcof : ∀ᶠ n : ℕ in cofinite, |u n| < ε / 2 := by
    have h0 : Tendsto (fun n : ℕ ↦ |u n|) cofinite (𝓝 0) := by
      simpa using u.tendsto_cofinite.abs
    exact h0.eventually (Iio_mem_nhds hε2)
  have hfin : {n : ℕ | ¬ |u n| < ε / 2}.Finite := Filter.eventually_cofinite.mp hcof
  let N : ℕ := hfin.toFinset.sup id + 1
  have htail (n : ℕ) (hn : N ≤ n) : |u n| < ε / 2 := by
    by_contra hnot
    have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hnot
    have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  choose qf hqf using fun k : ℕ ↦ Metric.mem_closure_range_iff.mp
    ((Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).closure_eq.symm ▸ mem_univ (u k))
    (ε / 2) hε2
  let v : ℕ →₀ ℚ := ∑ k ∈ Finset.range N, Finsupp.single k (qf k)
  refine ⟨qC0 v, mem_range_self v, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hv_eq : qC0 v =
      ∑ k ∈ Finset.range N, (qf k : ℝ) • ZeroAtInftyContinuousMap.single k (1 : ℝ) := by
    dsimp [qC0, v]
    have hmap : ∀ a b : ℕ →₀ ℚ,
        (a + b).sum (fun i q ↦ (q : ℝ) • ZeroAtInftyContinuousMap.single i (1 : ℝ)) =
          a.sum (fun i q ↦ (q : ℝ) • ZeroAtInftyContinuousMap.single i (1 : ℝ)) +
            b.sum (fun i q ↦ (q : ℝ) • ZeroAtInftyContinuousMap.single i (1 : ℝ)) := fun a b ↦
      Finsupp.sum_add_index' (fun _ ↦ by simp)
        (fun _ q₁ q₂ ↦ by push_cast; exact add_smul _ _ _)
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, hmap, ih, Finsupp.sum_single_index (by simp),
        Finset.sum_range_succ]
  have hsum_c0_apply (s : Finset ℕ) (g : ℕ → C₀(ℕ, ℝ)) (n : ℕ) :
      (∑ k ∈ s, g k) n = ∑ k ∈ s, g k n := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a F ha ih =>
      rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
  have hle : ‖qC0 v - u‖ ≤ ε / 2 := by
    refine (ZeroAtInftyContinuousMap.norm_le hε2.le).mpr fun n ↦ ?_
    rw [FunLike.coe_sub, Pi.sub_apply, hv_eq]
    have hsum_n : (∑ k ∈ Finset.range N,
        (qf k : ℝ) • ZeroAtInftyContinuousMap.single k (1 : ℝ)) n =
          if n < N then (qf n : ℝ) else 0 := by
      rw [hsum_c0_apply]
      by_cases hn : n < N
      · simp only [hn, ↓reduceIte]
        rw [Finset.sum_eq_single n
          (fun k _ hkn ↦ by
            rw [FunLike.coe_smul, Pi.smul_apply, ZeroAtInftyContinuousMap.single_apply]
            simp [hkn.symm])
          (fun hnot ↦ absurd (Finset.mem_range.mpr hn) hnot),
          FunLike.coe_smul, Pi.smul_apply, ZeroAtInftyContinuousMap.single_apply]
        simp
      · simp only [hn, ↓reduceIte]
        exact Finset.sum_eq_zero fun k hk ↦ by
          have hnk : n ≠ k := by have := Finset.mem_range.mp hk; omega
          rw [FunLike.coe_smul, Pi.smul_apply, ZeroAtInftyContinuousMap.single_apply]
          simp [hnk]
    rw [hsum_n]
    by_cases hn : n < N
    · simp only [hn, ↓reduceIte, Real.norm_eq_abs]
      have hdist : |u n - (qf n : ℝ)| < ε / 2 := by simpa only [Real.dist_eq] using hqf n
      rw [abs_sub_comm]
      exact hdist.le
    · simp only [hn, ↓reduceIte, zero_sub, Real.norm_eq_abs, abs_neg]
      exact (htail n (not_lt.mp hn)).le
  linarith

/-- Proper infinite-dimensional weak-$*$ closed subspace of `StrongDual ℝ C₀(ℕ, ℝ)` consisting of
continuous linear functionals vanishing on all odd coordinate vectors. -/
@[expose] noncomputable def oddCoordAnnihilatorZeroAtInfty :
    Submodule ℝ (StrongDual ℝ C₀(ℕ, ℝ)) where
  carrier := {φ : StrongDual ℝ C₀(ℕ, ℝ) |
    ∀ k : ℕ, φ (ZeroAtInftyContinuousMap.single (2 * k + 1) 1) = 0}
  add_mem' ha hb k := by simp [ha k, hb k]
  zero_mem' _ := rfl
  smul_mem' c _ ha k := by simp [ha k]

/-- `oddCoordAnnihilatorZeroAtInfty` is weak-$*$ closed in `StrongDual ℝ C₀(ℕ, ℝ)`. -/
theorem isClosed_wstar_oddCoordAnnihilatorZeroAtInfty :
    IsClosed (StrongDual.toWeakDual ''
      (oddCoordAnnihilatorZeroAtInfty : Set (StrongDual ℝ C₀(ℕ, ℝ)))) := by
  have heq : StrongDual.toWeakDual ''
      (oddCoordAnnihilatorZeroAtInfty : Set (StrongDual ℝ C₀(ℕ, ℝ))) =
        ⋂ k : ℕ, {w : WeakDual ℝ C₀(ℕ, ℝ) |
          w (ZeroAtInftyContinuousMap.single (2 * k + 1) 1) = 0} := by
    ext w
    simp only [mem_image, SetLike.mem_coe, oddCoordAnnihilatorZeroAtInfty, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, mem_ofPred_eq, mem_iInter]
    refine ⟨?_, fun hw ↦ ⟨WeakDual.toStrongDual w, hw, WeakDual.toWeakDual_toStrongDual w⟩⟩
    rintro ⟨φ, hφ, rfl⟩ k
    exact hφ k
  rw [heq]
  exact isClosed_iInter fun k ↦
    isClosed_eq (WeakBilin.eval_continuous (topDualPairing ℝ C₀(ℕ, ℝ)) _) continuous_const

/-- **Concrete infinite-dimensional non-reflexive instantiation of Theorem 2.9**: on the dual of
$c_0(\mathbb{N}, \mathbb{R})$ and its weak-$*$ closed subspace `oddCoordAnnihilatorZeroAtInfty`,
the triplet $(c_0(\mathbb{N})^*, Y, \mathcal{F}(c_0(\mathbb{N})^*))$ has
norm-$\mathscr{F}_{cwmc}$-SACP. -/
theorem hasTauFSACP_norm_strongDual_zeroAtInfty_nat :
    HasTauFSACP .norm
      (oddCoordAnnihilatorZeroAtInfty : Set (StrongDual ℝ C₀(ℕ, ℝ)))
      (NonemptyFiniteSets (StrongDual ℝ C₀(ℕ, ℝ))) familyCwmc := by
  have : TopologicalSpace.SeparableSpace C₀(ℕ, ℝ) := separableSpace_zeroAtInfty_nat
  exact hasTauFSACP_norm_strongDual_of_separable_of_hasNamiokaPhelps
    hasNamiokaPhelps_zeroAtInfty_nat isClosed_wstar_oddCoordAnnihilatorZeroAtInfty

end HasNamiokaPhelpsProducers

end Papers.arxiv_2501_03347
