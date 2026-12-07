module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "A Nehari
   manifold method for nonvariational problems", arXiv:2512.05055,
   https://arxiv.org/abs/2512.05055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2512_05055.NonlinearAlternative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Section 3.2: Hammerstein Integral Operator, Harnack Cone, and Two-Critical-Point Cubic Energy

Formalizes the Hammerstein operator $T$, Harnack cone $K \subseteq C([0, 1], \mathbb{R})$,
functional $\mathcal{F}$, moments $\alpha_u(m)$, and two-critical-point cubic radial energy
$g(t) = -b_2 t^3 / 3 + b_1 t^2 / 2 - b_0 t$ from Section 3.2 of Radu Precup and Andrei Stan,
*A Nehari manifold method for nonvariational problems* (`arXiv:2512.05055v2`), under standard Lean
axioms.

## Main declarations

- `greenKernel`, `hammersteinQuad`: Green's kernel $k(t, s)$ on $[0, 1]$ and quadratic $f(x)$.
- `hammersteinOp`, `hammersteinCone`: Hammerstein operator (completely continuous via
  `ArzelaAscoli.isCompact_of_equicontinuous`) and Harnack cone $K$.
- `hammersteinPotential`, `kernelMoment`: functional $\mathcal{F}$ and moments $\alpha_u(m)$.
- `cubicProfile`, `cubicMinRoot`, `cubicMaxRoot`: cubic energy profile and its critical points.

## Source correspondence

- `sn-article.tex`, lines 1380–1416, 1556–1567: `greenKernel`, `hammersteinQuad`, `hammersteinOp`,
  `hammersteinCone`, complete continuity, cone invariance, and `one_eighth_le_norm_hammersteinOp`.
- `sn-article.tex`, lines 1404–1457, 1569–1577: `hammersteinPotential`, `kernelMoment`, ray
  property, and moment estimates `\eqref{estimari}`.
- `sn-article.tex`, lines 1458–1554: `cubicProfile`, `cubicMinRoot`, `cubicMaxRoot`,
  `discriminant_cubicProfile_gt`, critical points, local minimum, and unique global maximum.

## Formalization notes

- Line 1450 of `arXiv:2512.05055v2` writes $\int_{1/4}^{3/4} \int_{1/4}^{3/4} k(t, s)\,ds\,dt =
  \frac{1}{32}$; the exact value is $\frac{1}{24} > \frac{1}{32}$
  (`integral_integral_greenKernel_Icc_quarter`), so $\alpha_v(k) \ge \frac{1}{32} \cdot 4^{-(k+1)}$
  still holds.
- Lines 1560–1561 of `arXiv:2512.05055v2` write $a_0 \max_{t \in [0, 1]} \frac{t(1 - t)}{2} =
  \frac{a_0}{4}$; the exact maximum at $t = \frac{1}{2}$ is $\frac{a_0}{8} = \frac{1}{8} > 0$
  (`one_eighth_le_norm_hammersteinOp`), which still establishes condition (h2). -/

public section

namespace Papers.arxiv_2512_05055

open Filter MeasureTheory Set Topology

private lemma integral_quad (c₂ c₁ c₀ a b : ℝ) : (∫ x in a..b, c₂ * x ^ 2 + c₁ * x + c₀) =
    (c₂ * (b ^ 3 / 3) + c₁ * (b ^ 2 / 2) + c₀ * b) -
      (c₂ * (a ^ 3 / 3) + c₁ * (a ^ 2 / 2) + c₀ * a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ ((((hasDerivAt_pow 3 x).div_const 3).const_mul c₂).add
      (((hasDerivAt_pow 2 x).div_const 2).const_mul c₁) |>.add
        ((hasDerivAt_id x).const_mul c₀)).congr_deriv (by ring))
    ((by fun_prop : Continuous fun x ↦ c₂ * x ^ 2 + c₁ * x + c₀).intervalIntegrable a b)

/-! ### 1. Dirichlet Green's Kernel and Quadratic Nonlinearity -/

/-- Dirichlet Green's kernel $k(t, s)$ on $[0, 1]$. -/
noncomputable def greenKernel (t s : ℝ) : ℝ := if t ≤ s then t * (1 - s) else s * (1 - t)
/-- Definitional unfolding of `greenKernel`. -/
lemma greenKernel_def (t s : ℝ) :
    greenKernel t s = if t ≤ s then t * (1 - s) else s * (1 - t) := by rfl
private lemma greenKernel_eq_min (t s : ℝ) : greenKernel t s = min t s - t * s := by
  rw [greenKernel_def, min_def]; split_ifs <;> ring
private lemma greenKernel_of_le {t s : ℝ} (h : t ≤ s) : greenKernel t s = t * (1 - s) := by
  rw [greenKernel_def, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
private lemma greenKernel_of_ge {t s : ℝ} (h : s ≤ t) : greenKernel t s = s * (1 - t) := by
  rw [greenKernel_eq_min, min_eq_right h]; ring

/-- Joint continuity of `greenKernel` on $\mathbb{R} \times \mathbb{R}$. -/
lemma continuous_greenKernel : Continuous (fun p : ℝ × ℝ ↦ greenKernel p.1 p.2) := by
  simp_rw [greenKernel_eq_min]; fun_prop
/-- Symmetry $k(t, s) = k(s, t)$ of `greenKernel`. -/
lemma greenKernel_symm (t s : ℝ) : greenKernel t s = greenKernel s t := by
  simp only [greenKernel_eq_min, min_comm, mul_comm]
/-- Nonnegativity of `greenKernel` on $[0, 1] \times [0, 1]$. -/
lemma greenKernel_nonneg {t s : ℝ} (ht : t ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
    0 ≤ greenKernel t s := by rw [greenKernel_def]; split_ifs <;> nlinarith [ht.1, ht.2, hs.1, hs.2]
/-- Upper bound $k(t, s) \le s(1 - s)$ for all $t \in \mathbb{R}$ and $s \in [0, 1]$. -/
lemma greenKernel_le {t s : ℝ} (hs : s ∈ Set.Icc 0 1) : greenKernel t s ≤ s * (1 - s) := by
  rw [greenKernel_def]; split_ifs <;> nlinarith [hs.1, hs.2]
/-- Harnack lower bound $\frac{1}{4} s(1 - s) \le k(t, s)$ for $t \in [1/4, 3/4], s \in [0, 1]$. -/
lemma quarter_mul_le_greenKernel {t s : ℝ} (ht : t ∈ Set.Icc (1 / 4) (3 / 4))
    (hs : s ∈ Set.Icc 0 1) : (1 / 4 : ℝ) * (s * (1 - s)) ≤ greenKernel t s := by
  rw [greenKernel_def]; split_ifs <;> nlinarith [ht.1, ht.2, hs.1, hs.2]
/-- Uniform $1$-Lipschitz bound $|k(t_1, s) - k(t_2, s)| \le |t_1 - t_2|$ on $[0, 1]$. -/
lemma abs_greenKernel_sub_le {t₁ t₂ s : ℝ} (ht₁ : t₁ ∈ Set.Icc 0 1) (ht₂ : t₂ ∈ Set.Icc 0 1)
    (hs : s ∈ Set.Icc 0 1) : |greenKernel t₁ s - greenKernel t₂ s| ≤ |t₁ - t₂| := by
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [abs_sub_comm (greenKernel t₁ s), abs_sub_comm t₁]; exact this ht₂ ht₁ (le_of_not_ge hle)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, abs_le]; simp only [greenKernel_def]
  constructor <;> split_ifs <;> nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2, hs.1, hs.2]

private lemma integral_greenKernel_sub {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    (∫ s in a..b, greenKernel t s) =
      (1 - t) * ((t ^ 2 - a ^ 2) / 2) + t * (b - b ^ 2 / 2 - (t - t ^ 2 / 2)) := by
  have hc : Continuous (fun s ↦ greenKernel t s) :=
    continuous_greenKernel.comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a t)
      (hc.intervalIntegrable t b),
    intervalIntegral.integral_congr fun s hs ↦ greenKernel_of_ge (Set.uIcc_of_le hat ▸ hs).2,
    intervalIntegral.integral_congr fun s hs ↦ greenKernel_of_le (Set.uIcc_of_le htb ▸ hs).1,
    show (fun s ↦ s * (1 - t)) = fun s ↦ 0 * s ^ 2 + (1 - t) * s + 0 by ext s; ring,
    show (fun s ↦ t * (1 - s)) = fun s ↦ 0 * s ^ 2 + (-t) * s + t by ext s; ring,
    integral_quad, integral_quad]; ring

/-- Exact integral $\int_0^1 k(t, s)\,ds = \frac{t(1 - t)}{2}$ for $t \in [0, 1]$. -/
lemma integral_greenKernel {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ s in (0 : ℝ)..1, greenKernel t s) = t * (1 - t) / 2 := by
  rw [integral_greenKernel_sub ht.1 ht.2]; ring
/-- Exact double integral $\int_0^1 \int_0^1 k(t, s)\,ds\,dt = \frac{1}{12}$. -/
lemma integral_integral_greenKernel :
    (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, greenKernel t s) = 1 / 12 := by
  rw [intervalIntegral.integral_congr fun t ht ↦
      integral_greenKernel (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht),
    show (fun t : ℝ ↦ t * (1 - t) / 2) = fun t ↦ (-1 / 2) * t ^ 2 + (1 / 2) * t + 0 by ext t; ring,
    integral_quad]; norm_num
private lemma integral_greenKernel_quarter_inner {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    (∫ s in (1 / 4 : ℝ)..(3 / 4), greenKernel t s) = -1 / 32 + t / 2 - t ^ 2 / 2 := by
  rw [integral_greenKernel_sub ht.1 ht.2]; ring
/-- Exact double integral $\int_{1/4}^{3/4} \int_{1/4}^{3/4} k(t, s)\,ds\,dt = \frac{1}{24}$. -/
lemma integral_integral_greenKernel_Icc_quarter :
    (∫ t in (1 / 4 : ℝ)..(3 / 4), ∫ s in (1 / 4 : ℝ)..(3 / 4), greenKernel t s) = 1 / 24 := by
  rw [intervalIntegral.integral_congr fun t ht ↦ integral_greenKernel_quarter_inner
      (Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) ▸ ht),
    show (fun t : ℝ ↦ -1 / 32 + t / 2 - t ^ 2 / 2) =
      fun t ↦ (-1 / 2) * t ^ 2 + (1 / 2) * t + (-1 / 32) by ext t; ring, integral_quad]; norm_num
/-- Lower bound $\frac{1}{32} \le \int_{1/4}^{3/4} \int_{1/4}^{3/4} k(t, s)\,ds\,dt$. -/
lemma one_div_32_le_integral_integral_greenKernel_Icc_quarter :
    (1 / 32 : ℝ) ≤ ∫ t in (1 / 4 : ℝ)..(3 / 4), ∫ s in (1 / 4 : ℝ)..(3 / 4), greenKernel t s := by
  rw [integral_integral_greenKernel_Icc_quarter]; norm_num

/-- Quadratic nonlinearity $f(x) = \frac{1}{100} x^2 + \frac{1}{400} x + 1$. -/
noncomputable def hammersteinQuad (x : ℝ) : ℝ := (1 / 100 : ℝ) * x ^ 2 + (1 / 400 : ℝ) * x + 1
/-- Pointwise unfolding of `hammersteinQuad`. -/
@[simp, grind =] lemma hammersteinQuad_apply (x : ℝ) :
    hammersteinQuad x = (1 / 100 : ℝ) * x ^ 2 + (1 / 400 : ℝ) * x + 1 := by rfl
/-- Continuity of `hammersteinQuad`. -/
lemma continuous_hammersteinQuad : Continuous hammersteinQuad := by
  rw [funext hammersteinQuad_apply]; fun_prop
/-- Lower bound $1 \le f(x)$ for $x \ge 0$. -/
lemma one_le_hammersteinQuad {x : ℝ} (hx : 0 ≤ x) : 1 ≤ hammersteinQuad x := by
  rw [hammersteinQuad_apply]; nlinarith
/-- Global nonnegativity $0 \le f(x)$ for all $x \in \mathbb{R}$. -/
lemma hammersteinQuad_nonneg (x : ℝ) : 0 ≤ hammersteinQuad x := by
  rw [hammersteinQuad_apply]; nlinarith [sq_nonneg (x + 1 / 8)]

/-! ### 2. Hammerstein Integral Operator and Harnack Cone -/

private lemma greenOp_int (t : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IntervalIntegrable (fun s ↦ greenKernel t s * f (Set.projIcc 0 1 zero_le_one s)) volume 0 1 :=
  ((continuous_greenKernel.comp (continuous_const.prodMk continuous_id)).mul
    (by fun_prop)).intervalIntegrable 0 1
private lemma dist_greenOp_val_le (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (t₁ t₂ : Set.Icc (0 : ℝ) 1) :
    dist (∫ s in (0 : ℝ)..1, greenKernel t₁.1 s * f (Set.projIcc 0 1 zero_le_one s))
      (∫ s in (0 : ℝ)..1, greenKernel t₂.1 s * f (Set.projIcc 0 1 zero_le_one s)) ≤
      ‖f‖ * dist t₁ t₂ := by
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (greenOp_int t₁.1 f) (greenOp_int t₂.1 f)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f‖ * dist t₁ t₂)
    fun s hs ↦ ?_).trans (by simp)
  rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
  have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have hdist : |t₁.1 - t₂.1| = dist t₁ t₂ := rfl; rw [← sub_mul, norm_mul, Real.norm_eq_abs]
  exact (mul_le_mul (hdist ▸ abs_greenKernel_sub_le t₁.2 t₂.2 hs01)
    (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _) dist_nonneg).trans_eq (mul_comm _ _)
private noncomputable def greenOp (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ ∫ s in (0 : ℝ)..1, greenKernel t.1 s * f (Set.projIcc 0 1 zero_le_one s),
    (lipschitzWith_iff_dist_le_mul (K := ⟨‖f‖, norm_nonneg f⟩) |>.mpr
      (dist_greenOp_val_le f)).continuous⟩
private lemma lipschitzWith_greenOp : LipschitzWith 1 greenOp :=
  lipschitzWith_iff_dist_le_mul.mpr fun f g ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      ContinuousMap.norm_le _ (norm_nonneg _)]; intro t
    change ‖(∫ s in (0 : ℝ)..1, greenKernel t.1 s * f (Set.projIcc 0 1 zero_le_one s)) -
      ∫ s in (0 : ℝ)..1, greenKernel t.1 s * g (Set.projIcc 0 1 zero_le_one s)‖ ≤ ‖f - g‖
    rw [← intervalIntegral.integral_sub (greenOp_int t.1 f) (greenOp_int t.1 g)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f - g‖)
      fun s hs ↦ ?_).trans (by simp)
    rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (greenKernel_nonneg t.2 hs01)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((greenKernel_le hs01).trans (by nlinarith [hs01.1, hs01.2]))).trans
      (ContinuousMap.norm_coe_le_norm (f - g) _)
private lemma greenOp_add (f g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    greenOp (f + g) = greenOp f + greenOp g := by
  ext t; simp only [greenOp, ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
  exact intervalIntegral.integral_add (greenOp_int t.1 f) (greenOp_int t.1 g)
private lemma greenOp_smul (c : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    greenOp (c • f) = c • greenOp f := by
  ext t; simp only [greenOp, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
    mul_left_comm _ c]; exact intervalIntegral.integral_const_mul c _

/-- Hammerstein operator $(T u)(t) = \int_0^1 k(t, s) f(u(s))\,ds$ on $C([0, 1], \mathbb{R})$. -/
noncomputable def hammersteinOp (u : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ ∫ s in (0 : ℝ)..1,
    greenKernel t.1 s * hammersteinQuad (u (Set.projIcc 0 1 zero_le_one s)),
    (greenOp ⟨hammersteinQuad ∘ u, continuous_hammersteinQuad.comp u.2⟩).continuous⟩
/-- Pointwise evaluation of `hammersteinOp`. -/
@[simp, grind =] lemma hammersteinOp_apply (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    hammersteinOp u t = ∫ s in (0 : ℝ)..1,
      greenKernel t.1 s * hammersteinQuad (u (Set.projIcc 0 1 zero_le_one s)) := by rfl
private lemma hammersteinOp_eq_greenOp (u : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    hammersteinOp u = greenOp ((1 / 100 : ℝ) • u ^ 2 + (1 / 400 : ℝ) • u + 1) := by
  ext t; simp [hammersteinOp_apply, greenOp, hammersteinQuad_apply]
/-- Continuity of `hammersteinOp` on $C([0, 1], \mathbb{R})$. -/
lemma continuous_hammersteinOp : Continuous hammersteinOp := by
  rw [funext hammersteinOp_eq_greenOp]; exact lipschitzWith_greenOp.continuous.comp (by fun_prop)

/-- Complete continuity of `hammersteinOp` via `ArzelaAscoli.isCompact_of_equicontinuous`. -/
theorem isCompletelyContinuousOn_hammersteinOp :
    IsCompletelyContinuousOn hammersteinOp Set.univ := by
  refine ⟨continuous_hammersteinOp.continuousOn, fun B _ hB ↦ ?_⟩
  obtain ⟨R, hBR⟩ := hB.subset_closedBall (0 : C(Set.Icc (0 : ℝ) 1, ℝ))
  let M : ℝ := (1 / 100 : ℝ) * max R 0 ^ 2 + (1 / 400 : ℝ) * max R 0 + 1
  have hM : 0 ≤ M := by positivity
  let P : Set (Set.Icc (0 : ℝ) 1 → ℝ) :=
    {p | (∀ t, p t ∈ Set.Icc (-M) M) ∧ ∀ t₁ t₂, dist (p t₁) (p t₂) ≤ M * dist t₁ t₂}
  have hP_closed : IsClosed P := by
    rw [show P = (⋂ t, {p : Set.Icc (0 : ℝ) 1 → ℝ | p t ∈ Set.Icc (-M) M}) ∩
        ⋂ t₁, ⋂ t₂, {p | dist (p t₁) (p t₂) ≤ M * dist t₁ t₂} by
      ext p; simp only [mem_inter_iff, mem_iInter]; rfl]
    exact (isClosed_iInter fun t ↦ isClosed_Icc.preimage (continuous_apply t)).inter
      (isClosed_iInter fun t₁ ↦ isClosed_iInter fun t₂ ↦
        isClosed_le ((continuous_apply t₁).dist (continuous_apply t₂)) continuous_const)
  have hP_cpt : IsCompact P := (isCompact_univ_pi fun _ : Set.Icc (0 : ℝ) 1 ↦
    isCompact_Icc (a := -M) (b := M)).of_isClosed_subset hP_closed fun p hp t _ ↦ hp.1 t
  let S : Set C(Set.Icc (0 : ℝ) 1, ℝ) := {g | ⇑g ∈ P}
  have himage : ContinuousMap.toFun '' S = P :=
    Subset.antisymm (image_subset_iff.mpr fun _ hg ↦ hg) fun p hp ↦
      ⟨⟨p, (lipschitzWith_iff_dist_le_mul (K := ⟨M, hM⟩) |>.mpr hp.2).continuous⟩, hp, rfl⟩
  have hlim : Tendsto (fun d : ℝ ↦ M * d) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_id : Continuous fun d : ℝ ↦ d).const_mul M).tendsto (0 : ℝ)
  have hS_cpt : IsCompact S := ArzelaAscoli.isCompact_of_equicontinuous S (himage ▸ hP_cpt)
    (Metric.equicontinuous_of_continuity_modulus (fun d ↦ M * d) hlim _ fun t₁ t₂ g ↦ g.2.2 t₁ t₂)
  refine hS_cpt.of_isClosed_subset isClosed_closure (closure_minimal ?_ hS_cpt.isClosed)
  rintro _ ⟨u, huB, rfl⟩
  let qu : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨hammersteinQuad ∘ u, continuous_hammersteinQuad.comp u.2⟩
  have huR : ‖u‖ ≤ max R 0 :=
    (mem_closedBall_zero_iff.mp (hBR huB)).trans (le_max_left R 0)
  have hqu_le : ‖qu‖ ≤ M := (ContinuousMap.norm_le _ hM).mpr fun x ↦ by
    have hx := ContinuousMap.norm_coe_le_norm u x
    have hsq : u x ^ 2 ≤ max R 0 ^ 2 := sq_le_sq.mpr ((hx.trans huR).trans (le_abs_self _))
    change ‖hammersteinQuad (u x)‖ ≤ M
    rw [Real.norm_of_nonneg (hammersteinQuad_nonneg _), hammersteinQuad_apply]
    dsimp [M]; linarith [abs_le.mp hx]
  refine ⟨fun t ↦ ?_, fun t₁ t₂ ↦ (dist_greenOp_val_le qu t₁ t₂).trans
    (mul_le_mul_of_nonneg_right hqu_le dist_nonneg)⟩
  have hnn : 0 ≤ hammersteinOp u t := intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
    mul_nonneg (greenKernel_nonneg t.2 hs) (hammersteinQuad_nonneg _)
  have hnorm : ‖greenOp qu‖ ≤ ‖qu‖ := by
    simpa [dist_zero_right, show greenOp 0 = 0 by ext; simp [greenOp]] using
      lipschitzWith_greenOp.dist_le_mul qu 0
  exact ⟨by linarith, (le_abs_self _).trans ((ContinuousMap.norm_coe_le_norm (greenOp qu) t).trans
    (hnorm.trans hqu_le))⟩

/-- Harnack cone $K = \{u \in C[0, 1] \mid u \ge 0, \min_{[1/4, 3/4]} u \ge \frac{1}{4}\|u\|\}$. -/
def hammersteinCone : Set C(Set.Icc (0 : ℝ) 1, ℝ) := {u | (∀ t, 0 ≤ u t) ∧
  ∀ t : Set.Icc (0 : ℝ) 1, (1 / 4 : ℝ) ≤ t.1 → t.1 ≤ 3 / 4 → (1 / 4 : ℝ) * ‖u‖ ≤ u t}
/-- Membership characterization for `hammersteinCone`. -/
@[simp, grind =] lemma mem_hammersteinCone_iff {u : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    u ∈ hammersteinCone ↔ (∀ t, 0 ≤ u t) ∧
      ∀ t : Set.Icc (0 : ℝ) 1, (1 / 4 : ℝ) ≤ t.1 → t.1 ≤ 3 / 4 → (1 / 4 : ℝ) * ‖u‖ ≤ u t := by rfl
/-- `hammersteinCone` is a nondegenerate closed convex cone in $C([0, 1], \mathbb{R})$. -/
theorem isNondegenerateCone_hammersteinCone : IsNondegenerateCone hammersteinCone := by
  refine ⟨?_, ?_, ?_, ⟨1, ⟨⟨fun _ ↦ zero_le_one, fun _ _ _ ↦ ?_⟩, ?_⟩⟩⟩
  · rw [show hammersteinCone = (⋂ t, {u : C(Set.Icc (0 : ℝ) 1, ℝ) | 0 ≤ u t}) ∩
        ⋂ (t : Set.Icc (0 : ℝ) 1) (_ : (1 / 4 : ℝ) ≤ t.1) (_ : t.1 ≤ 3 / 4),
          {u | (1 / 4 : ℝ) * ‖u‖ ≤ u t} by ext u; simp]
    exact (isClosed_iInter fun t ↦ isClosed_le continuous_const (continuous_eval_const t)).inter
      (isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_const.mul continuous_norm) (continuous_eval_const t))
  · intro u hu v hv a b ha hb _
    refine ⟨fun t ↦ add_nonneg (mul_nonneg ha (hu.1 t)) (mul_nonneg hb (hv.1 t)), fun t h1 h2 ↦ ?_⟩
    have htri := norm_add_le (a • u) (b • v)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at htri
    have hlow := add_le_add (mul_le_mul_of_nonneg_left (hu.2 t h1 h2) ha)
      (mul_le_mul_of_nonneg_left (hv.2 t h1 h2) hb)
    change (1 / 4 : ℝ) * ‖a • u + b • v‖ ≤ a * u t + b * v t; linarith
  · intro c hc u hu; refine ⟨fun t ↦ mul_nonneg hc (hu.1 t), fun t h1 h2 ↦ ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hc, show (1 / 4 : ℝ) * (c * ‖u‖) = c * ((1 / 4) * ‖u‖) by
      ring]; exact mul_le_mul_of_nonneg_left (hu.2 t h1 h2) hc
  · have hle : ‖(1 : C(Set.Icc (0 : ℝ) 1, ℝ))‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp
    change (1 / 4 : ℝ) * ‖(1 : C(Set.Icc (0 : ℝ) 1, ℝ))‖ ≤ 1; linarith
  · exact fun h0 ↦ by simpa using congr_arg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦
      f ⟨0, left_mem_Icc.mpr zero_le_one⟩) h0
/-- Pointedness of `hammersteinCone`: $u \in K$ and $-u \in K$ imply $u = 0$. -/
lemma hammersteinCone_pointed : ∀ u ∈ hammersteinCone, -u ∈ hammersteinCone → u = 0 :=
  fun u hu hnu ↦ by ext t; exact le_antisymm (neg_nonneg.mp (hnu.1 t)) (hu.1 t)
/-- Cone invariance $T(K) \subseteq K$ of `hammersteinOp` on `hammersteinCone`. -/
theorem mapsTo_hammersteinOp_hammersteinCone :
    MapsTo hammersteinOp hammersteinCone hammersteinCone := by
  intro u _; let qu : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨hammersteinQuad ∘ u, continuous_hammersteinQuad.comp u.2⟩
  have hTu_nn : ∀ t : Set.Icc (0 : ℝ) 1, 0 ≤ hammersteinOp u t := fun t ↦
    intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
      mul_nonneg (greenKernel_nonneg t.2 hs) (hammersteinQuad_nonneg _)
  let I : ℝ := ∫ s in (0 : ℝ)..1, (s * (1 - s)) * qu (Set.projIcc 0 1 zero_le_one s)
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
    mul_nonneg (by nlinarith [hs.1, hs.2]) (hammersteinQuad_nonneg _)
  have hnorm_le : ‖hammersteinOp u‖ ≤ I := (ContinuousMap.norm_le _ hI_nn).mpr fun τ ↦ by
    rw [Real.norm_of_nonneg (hTu_nn τ), hammersteinOp_apply]
    exact intervalIntegral.integral_mono_on zero_le_one (greenOp_int τ.1 qu)
      ((by fun_prop : Continuous fun s ↦ (s * (1 - s)) *
        qu (Set.projIcc 0 1 zero_le_one s)).intervalIntegrable 0 1)
      fun s hs ↦ mul_le_mul_of_nonneg_right (greenKernel_le hs) (hammersteinQuad_nonneg _)
  refine ⟨hTu_nn, fun t ht1 ht2 ↦ ?_⟩; have hq : (1 / 4 : ℝ) * I ≤ hammersteinOp u t := by
    dsimp [I]; rw [← intervalIntegral.integral_const_mul, hammersteinOp_apply]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun s ↦ (1 / 4 : ℝ) * ((s * (1 - s)) *
        qu (Set.projIcc 0 1 zero_le_one s))).intervalIntegrable 0 1) (greenOp_int t.1 qu)
      fun s hs ↦ ?_; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (quarter_mul_le_greenKernel ⟨ht1, ht2⟩ hs)
      (hammersteinQuad_nonneg _)
  linarith
/-- Uniform norm lower bound $\frac{1}{8} \le \|T(u)\|$ for nonnegative $u$ (condition (h2)). -/
theorem one_eighth_le_norm_hammersteinOp {u : C(Set.Icc (0 : ℝ) 1, ℝ)} (hu : ∀ t, 0 ≤ u t) :
    (1 / 8 : ℝ) ≤ ‖hammersteinOp u‖ := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let qu : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨hammersteinQuad ∘ u, continuous_hammersteinQuad.comp u.2⟩
  have ht₀_val : (∫ s in (0 : ℝ)..1, greenKernel t₀.1 s) = 1 / 8 := by
    rw [integral_greenKernel t₀.2]; change (1 / 2 : ℝ) * (1 - 1 / 2) / 2 = 1 / 8; norm_num
  have hle_pt : (1 / 8 : ℝ) ≤ hammersteinOp u t₀ := by
    rw [← ht₀_val, hammersteinOp_apply]; exact intervalIntegral.integral_mono_on zero_le_one
      ((continuous_greenKernel.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      (greenOp_int t₀.1 qu) fun s hs ↦ le_mul_of_one_le_right (greenKernel_nonneg t₀.2 hs)
        (one_le_hammersteinQuad (hu (Set.projIcc 0 1 zero_le_one s)))
  exact hle_pt.trans ((le_abs_self _).trans (ContinuousMap.norm_coe_le_norm (hammersteinOp u) t₀))

/-! ### 3. Auxiliary Functional, Kernel Moments, and Uniform Cone Estimates -/

private noncomputable def int01 (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one t)
private lemma int01_int (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IntervalIntegrable (fun t ↦ f (Set.projIcc 0 1 zero_le_one t)) volume 0 1 :=
  (by fun_prop : Continuous fun t ↦ f (Set.projIcc 0 1 zero_le_one t)).intervalIntegrable 0 1
private lemma int01_add (f g : C(Set.Icc (0 : ℝ) 1, ℝ)) : int01 (f + g) = int01 f + int01 g :=
  intervalIntegral.integral_add (int01_int f) (int01_int g)
private lemma int01_smul (c : ℝ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : int01 (c • f) = c * int01 f :=
  intervalIntegral.integral_const_mul c _
private lemma int01_mono {f g : C(Set.Icc (0 : ℝ) 1, ℝ)} (h : ∀ t, f t ≤ g t) :
    int01 f ≤ int01 g :=
  intervalIntegral.integral_mono_on zero_le_one (int01_int f) (int01_int g) fun _ _ ↦ h _
private lemma integral_Icc_quarter_le_integral_unit {f : ℝ → ℝ}
    (hf : Continuous f) (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) :
    (∫ x in (1 / 4 : ℝ)..(3 / 4), f x) ≤ ∫ x in (0 : ℝ)..1, f x := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 (1 / 4)) (hf.intervalIntegrable (μ := volume) (1 / 4) 1)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) (1 / 4) (3 / 4))
    (hf.intervalIntegrable (μ := volume) (3 / 4) 1)
  have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..(1 / 4), f x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ hnn x ⟨hx.1, by linarith [hx.2]⟩
  have hnn2 : 0 ≤ ∫ x in (3 / 4 : ℝ)..1, f x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ hnn x ⟨by linarith [hx.1], hx.2⟩
  linarith
private lemma half_mul_le_integral_unit {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f)
    (hnn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x) (hc : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), c ≤ f x) :
    (1 / 2 : ℝ) * c ≤ ∫ x in (0 : ℝ)..1, f x := by
  have hm := intervalIntegral.integral_mono_on (a := (1 / 4 : ℝ)) (b := 3 / 4) (by norm_num)
    (continuous_const.intervalIntegrable (μ := volume) _ _)
    (hf.intervalIntegrable (μ := volume) _ _) hc
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  linarith [integral_Icc_quarter_le_integral_unit hf hnn]

/-- Auxiliary functional $\mathcal{F}(u, v, w) = \int_0^1 v w - \int_0^1 u w$ on $C[0, 1]$. -/
noncomputable def hammersteinPotential (u v w : C(Set.Icc (0 : ℝ) 1, ℝ)) : ℝ :=
  (∫ t in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one t) * w (Set.projIcc 0 1 zero_le_one t)) -
    ∫ t in (0 : ℝ)..1, u (Set.projIcc 0 1 zero_le_one t) * w (Set.projIcc 0 1 zero_le_one t)
/-- Definitional unfolding of `hammersteinPotential`. -/
lemma hammersteinPotential_def (u v w : C(Set.Icc (0 : ℝ) 1, ℝ)) : hammersteinPotential u v w =
    (∫ t in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one t) * w (Set.projIcc 0 1 zero_le_one t)) -
      ∫ t in (0 : ℝ)..1,
        u (Set.projIcc 0 1 zero_le_one t) * w (Set.projIcc 0 1 zero_le_one t) := by rfl

/-- Joint continuity of `hammersteinPotential` on $C[0, 1]^3$. -/
theorem continuous_hammersteinPotential :
    Continuous (fun p : C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ) ×
        C(Set.Icc (0 : ℝ) 1, ℝ) ↦ hammersteinPotential p.1 p.2.1 p.2.2) := by
  have hint_lip : LipschitzWith 1 int01 := lipschitzWith_iff_dist_le_mul.mpr fun f g ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, int01, int01,
      ← intervalIntegral.integral_sub (int01_int f) (int01_int g)]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖f - g‖) fun t _ ↦
      ContinuousMap.norm_coe_le_norm (f - g) _).trans (by simp)
  exact (hint_lip.continuous.comp (continuous_snd.fst.mul continuous_snd.snd)).sub
    (hint_lip.continuous.comp (continuous_fst.mul continuous_snd.snd))

/-- Cone $L^2$ coercivity $\frac{1}{32}\|u\|^2 \le \int_0^1 u(s)^2\,ds$ for $u \in K$. -/
lemma one_div_32_mul_norm_sq_le_integral_sq {u : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hu : u ∈ hammersteinCone) :
    (1 / 32 : ℝ) * ‖u‖ ^ 2 ≤ ∫ s in (0 : ℝ)..1, u (Set.projIcc 0 1 zero_le_one s) ^ 2 := by
  refine (by ring : (1 / 32 : ℝ) * ‖u‖ ^ 2 = (1 / 2) * ((1 / 4) * ‖u‖) ^ 2) ▸
    half_mul_le_integral_unit (by fun_prop) (fun _ _ ↦ sq_nonneg _) fun s hs ↦ ?_
  have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hlow : (1 / 4 : ℝ) * ‖u‖ ≤ u (Set.projIcc 0 1 zero_le_one s) := by
    rw [Set.projIcc_of_mem zero_le_one hs01]; exact hu.2 ⟨s, hs01⟩ hs.1 hs.2
  nlinarith [norm_nonneg u]

/-- Ray characterization: for $u \in K \setminus \{0\}$,
$\mathcal{F}(t u, u, \|u\|^{-1} u) = 0 \iff t = 1$. -/
theorem hammersteinPotential_ray_eq_zero_iff {u : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hu : u ∈ hammersteinCone) (hu0 : u ≠ 0) {t : ℝ} :
    hammersteinPotential (t • u) u (‖u‖⁻¹ • u) = 0 ↔ t = 1 := by
  refine ⟨fun hF ↦ ?_, fun h ↦ by subst h; rw [one_smul, hammersteinPotential_def, sub_self]⟩
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0; have hJ_pos : 0 < int01 (u ^ 2) :=
    lt_of_lt_of_le (by positivity) (one_div_32_mul_norm_sq_le_integral_sq hu)
  change int01 (u * (‖u‖⁻¹ • u)) - int01 ((t • u) * (‖u‖⁻¹ • u)) = 0 at hF
  rw [show u * (‖u‖⁻¹ • u) = ‖u‖⁻¹ • u ^ 2 by
      ext x; simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.pow_apply,
        smul_eq_mul]; ring, show (t • u) * (‖u‖⁻¹ • u) = (t * ‖u‖⁻¹) • u ^ 2 by
      ext x; simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.pow_apply,
        smul_eq_mul]; ring, int01_smul, int01_smul] at hF
  have hprod : ‖u‖⁻¹ * (1 - t) * int01 (u ^ 2) = 0 := by linarith
  exact (mul_eq_zero.mp hprod).elim
    (fun h1 ↦ (mul_eq_zero.mp h1).elim (fun h ↦ absurd h (inv_ne_zero hnorm_pos.ne')) fun h ↦ by
      linarith) fun hJ0 ↦ absurd hJ0 hJ_pos.ne'
/-- Ray property (condition (h3)): for $u \in K \setminus \{0\}$ and $t > 0$,
$\mathcal{F}(t u, u, \|u\|^{-1} u) = 0$ implies $t = 1$. -/
theorem hammersteinPotential_ray_eq_one {u : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hu : u ∈ hammersteinCone) (hu0 : u ≠ 0) :
    ∀ t : ℝ, 0 < t → hammersteinPotential (t • u) u (‖u‖⁻¹ • u) = 0 → t = 1 :=
  fun _ _ hF ↦ (hammersteinPotential_ray_eq_zero_iff hu hu0).mp hF

/-- Kernel moment $\alpha_u(m) = \int_0^1 \int_0^1 k(t, s) u(s)^m u(t)\,ds\,dt$. -/
noncomputable def kernelMoment (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (m : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
    greenKernel t s * u (Set.projIcc 0 1 zero_le_one s) ^ m * u (Set.projIcc 0 1 zero_le_one t)
/-- Definitional unfolding of `kernelMoment`. -/
lemma kernelMoment_def (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (m : ℕ) :
    kernelMoment u m = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      greenKernel t s * u (Set.projIcc 0 1 zero_le_one s) ^ m *
        u (Set.projIcc 0 1 zero_le_one t) := by rfl
private lemma kernelMoment_eq_int01 (u : C(Set.Icc (0 : ℝ) 1, ℝ)) (m : ℕ) :
    kernelMoment u m = int01 (greenOp (u ^ m) * u) := intervalIntegral.integral_congr fun t ht ↦ by
  rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
  simp only [ContinuousMap.mul_apply, greenOp, ContinuousMap.coe_mk, ContinuousMap.pow_apply,
    Set.projIcc_of_mem zero_le_one ht]; exact intervalIntegral.integral_mul_const _ _

/-- Exact quadratic expansion of $\mathcal{F}(T(\sigma v), \sigma v, v)$ along any ray. -/
theorem hammersteinPotential_hammersteinOp_smul (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (σ : ℝ) :
    hammersteinPotential (hammersteinOp (σ • v)) (σ • v) v =
      -(1 / 100 : ℝ) * σ ^ 2 * kernelMoment v 2 +
        σ * ((∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) -
          (1 / 400 : ℝ) * kernelMoment v 1) - kernelMoment v 0 := by
  have hT : hammersteinOp (σ • v) =
      greenOp ((1 / 100 * σ ^ 2 : ℝ) • v ^ 2 + (1 / 400 * σ : ℝ) • v ^ 1 + v ^ 0) := by
    rw [hammersteinOp_eq_greenOp]; exact congr_arg greenOp (by
      ext s; simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.pow_apply,
        ContinuousMap.one_apply, smul_eq_mul, pow_zero, pow_one]; ring)
  change int01 ((σ • v) * v) - int01 (hammersteinOp (σ • v) * v) = _
  rw [show (σ • v) * v = σ • v ^ 2 by
      ext s; simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.pow_apply,
        smul_eq_mul]; ring,
    int01_smul, hT, greenOp_add, greenOp_add, greenOp_smul, greenOp_smul, add_mul, add_mul,
    smul_mul_assoc, smul_mul_assoc, int01_add, int01_add, int01_smul, int01_smul,
    ← kernelMoment_eq_int01, ← kernelMoment_eq_int01, ← kernelMoment_eq_int01]; dsimp [int01]; ring

/-- Exact cubic radial energy formula $\int_0^t \mathcal{F}(T(\sigma v), \sigma v, v)\,d\sigma$. -/
theorem integral_hammersteinPotential_hammersteinOp_smul (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : ℝ) :
    (∫ σ in (0 : ℝ)..t, hammersteinPotential (hammersteinOp (σ • v)) (σ • v) v) =
      -(1 / 100 : ℝ) * (t ^ 3 / 3) * kernelMoment v 2 +
        (t ^ 2 / 2) * ((∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) -
          (1 / 400 : ℝ) * kernelMoment v 1) - kernelMoment v 0 * t := by
  rw [show (fun σ ↦ hammersteinPotential (hammersteinOp (σ • v)) (σ • v) v) =
    fun σ ↦ (-(1 / 100 : ℝ) * kernelMoment v 2) * σ ^ 2 +
      ((∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) -
        (1 / 400 : ℝ) * kernelMoment v 1) * σ + (-kernelMoment v 0) by
      ext σ; rw [hammersteinPotential_hammersteinOp_smul]; ring, integral_quad]; ring

/-- Uniform $L^2$ bounds $\frac{1}{32} \le \int_0^1 v(s)^2\,ds \le 1$ on $K_1$. -/
theorem integral_sq_bounds_of_mem_hammersteinCone {v : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hv : v ∈ hammersteinCone) (hnorm : ‖v‖ = 1) :
    (1 / 32 : ℝ) ≤ (∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) ∧
      (∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) ≤ 1 := by
  refine ⟨by simpa [hnorm] using one_div_32_mul_norm_sq_le_integral_sq hv,
    (int01_mono (f := v ^ 2) (g := 1) fun t ↦ ?_).trans_eq (by simp [int01])⟩
  have habs := (ContinuousMap.norm_coe_le_norm v t).trans_eq hnorm
  change v t ^ 2 ≤ 1; nlinarith [abs_le.mp habs]

/-- Uniform moment bounds $\frac{1}{32} \cdot 4^{-(m+1)} \le \alpha_v(m) \le \frac{1}{12}$. -/
theorem kernelMoment_bounds_of_mem_hammersteinCone {v : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hv : v ∈ hammersteinCone) (hnorm : ‖v‖ = 1) (m : ℕ) :
    (1 / 32 : ℝ) * (1 / 4 ^ (m + 1)) ≤ kernelMoment v m ∧ kernelMoment v m ≤ 1 / 12 := by
  have hv_le1 : ∀ t, v t ≤ 1 := fun t ↦
    (le_abs_self _).trans ((ContinuousMap.norm_coe_le_norm v t).trans_eq hnorm)
  have hsub01 : Set.Icc (1 / 4 : ℝ) (3 / 4) ⊆ Set.Icc 0 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hk_cont : ∀ t, Continuous (fun s ↦ greenKernel t s) := fun t ↦
    continuous_greenKernel.comp (continuous_const.prodMk continuous_id)
  let gv : C(Set.Icc (0 : ℝ) 1, ℝ) := greenOp (v ^ m) * v; constructor
  · rw [kernelMoment_eq_int01, int01, show (1 / 32 : ℝ) * (1 / 4 ^ (m + 1)) =
      (1 / 2) * ((1 / 16 : ℝ) * (1 / 4) ^ m * (1 / 4)) by rw [pow_succ, one_div_pow]; ring]
    refine half_mul_le_integral_unit (by fun_prop) (fun _ _ ↦ mul_nonneg
      (intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
        mul_nonneg (greenKernel_nonneg (Set.projIcc _ _ _ _).2 hs) (pow_nonneg (hv.1 _) m))
      (hv.1 _)) fun t ht ↦ ?_; rw [Set.projIcc_of_mem zero_le_one (hsub01 ht)]
    have hvt : (1 / 4 : ℝ) ≤ v ⟨t, hsub01 ht⟩ := by
      simpa [hnorm] using hv.2 ⟨t, hsub01 ht⟩ ht.1 ht.2
    have h16 : (1 / 16 : ℝ) ≤ ∫ s in (1 / 4 : ℝ)..(3 / 4), greenKernel t s := by
      rw [integral_greenKernel_quarter_inner ht]; nlinarith [ht.1, ht.2]
    have hstep : (∫ s in (1 / 4 : ℝ)..(3 / 4), greenKernel t s * (1 / 4 : ℝ) ^ m) ≤
        ∫ s in (1 / 4 : ℝ)..(3 / 4), greenKernel t s * v (Set.projIcc 0 1 zero_le_one s) ^ m := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (((hk_cont t).mul continuous_const).intervalIntegrable (μ := volume) _ _)
        (((hk_cont t).mul (by fun_prop)).intervalIntegrable (μ := volume) _ _) fun s hs ↦ ?_
      have hvs : (1 / 4 : ℝ) ≤ v (Set.projIcc 0 1 zero_le_one s) := by
        rw [Set.projIcc_of_mem zero_le_one (hsub01 hs)]
        simpa [hnorm] using hv.2 ⟨s, hsub01 hs⟩ hs.1 hs.2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hvs m)
        (greenKernel_nonneg (hsub01 ht) (hsub01 hs))
    rw [intervalIntegral.integral_mul_const] at hstep
    have hg_low := (mul_le_mul_of_nonneg_right h16 (by positivity)).trans
      (hstep.trans (integral_Icc_quarter_le_integral_unit ((hk_cont t).mul (by fun_prop))
        fun s hs ↦ mul_nonneg (greenKernel_nonneg (hsub01 ht) hs) (pow_nonneg (hv.1 _) m)))
    exact mul_le_mul hg_low hvt (by norm_num) (le_trans (by positivity) hg_low)
  · rw [kernelMoment_eq_int01, ← integral_integral_greenKernel]
    refine (int01_mono (f := gv) (g := greenOp 1) fun t ↦ ?_).trans_eq
      (intervalIntegral.integral_congr fun t ht ↦ ?_)
    · have hg_le : greenOp (v ^ m) t ≤ greenOp 1 t :=
        intervalIntegral.integral_mono_on zero_le_one (greenOp_int t.1 (v ^ m)) (greenOp_int t.1 1)
          fun s hs ↦ mul_le_mul_of_nonneg_left
            (pow_le_one₀ (hv.1 _) (hv_le1 _)) (greenKernel_nonneg t.2 hs)
      have hg_nn : 0 ≤ greenOp (v ^ m) t := intervalIntegral.integral_nonneg zero_le_one
        fun s hs ↦ mul_nonneg (greenKernel_nonneg t.2 hs) (pow_nonneg (hv.1 _) m)
      exact (mul_le_of_le_one_right hg_nn (hv_le1 t)).trans hg_le
    · rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
      simp [greenOp, Set.projIcc_of_mem zero_le_one ht]

/-- Uniform bounds `\eqref{estimari}` on the cubic, quadratic, and linear radial coefficients. -/
theorem cubic_coeff_bounds_of_mem_hammersteinCone {v : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hv : v ∈ hammersteinCone) (hnorm : ‖v‖ = 1) :
    ((488 / 10 ^ 8 : ℝ) ≤ (1 / 100) * kernelMoment v 2 ∧
        (1 / 100 : ℝ) * kernelMoment v 2 ≤ 834 / 10 ^ 6) ∧ ((3 / 100 : ℝ) ≤
          (∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) -
            (1 / 400) * kernelMoment v 1 ∧
        (∫ s in (0 : ℝ)..1, v (Set.projIcc 0 1 zero_le_one s) ^ 2) -
          (1 / 400) * kernelMoment v 1 ≤ 1) ∧
      ((781 / 10 ^ 5 : ℝ) ≤ kernelMoment v 0 ∧ kernelMoment v 0 ≤ 834 / 10 ^ 4) := by
  have hl2 := integral_sq_bounds_of_mem_hammersteinCone hv hnorm
  have hm2 := kernelMoment_bounds_of_mem_hammersteinCone hv hnorm 2
  have hm1 := kernelMoment_bounds_of_mem_hammersteinCone hv hnorm 1
  have hm0 := kernelMoment_bounds_of_mem_hammersteinCone hv hnorm 0; norm_num at hm2 hm1 hm0 ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### 4. Two-Critical-Point Cubic Radial Energy Profile -/

/-- Model cubic radial energy profile $g(t) = -b_2 \frac{t^3}{3} + b_1 \frac{t^2}{2} - b_0 t$. -/
noncomputable def cubicProfile (b₂ b₁ b₀ t : ℝ) : ℝ := -b₂ * (t ^ 3 / 3) + b₁ * (t ^ 2 / 2) - b₀ * t
/-- Definitional unfolding of `cubicProfile`. -/
lemma cubicProfile_def (b₂ b₁ b₀ t : ℝ) :
    cubicProfile b₂ b₁ b₀ t = -b₂ * (t ^ 3 / 3) + b₁ * (t ^ 2 / 2) - b₀ * t := by rfl
/-- `cubicProfile` vanishes at $t = 0$. -/
@[simp, grind =] lemma cubicProfile_zero (b₂ b₁ b₀ : ℝ) : cubicProfile b₂ b₁ b₀ 0 = 0 := by
  rw [cubicProfile_def]; ring
/-- Smaller positive critical point $t_- = \frac{b_1 - \sqrt{b_1^2 - 4 b_2 b_0}}{2 b_2}$. -/
noncomputable def cubicMinRoot (b₂ b₁ b₀ : ℝ) : ℝ :=
  (b₁ - Real.sqrt (b₁ ^ 2 - 4 * b₂ * b₀)) / (2 * b₂)
/-- Definitional unfolding of `cubicMinRoot`. -/
lemma cubicMinRoot_def (b₂ b₁ b₀ : ℝ) :
    cubicMinRoot b₂ b₁ b₀ = (b₁ - Real.sqrt (b₁ ^ 2 - 4 * b₂ * b₀)) / (2 * b₂) := by rfl
/-- Larger positive critical point $t_+ = \frac{b_1 + \sqrt{b_1^2 - 4 b_2 b_0}}{2 b_2}$. -/
noncomputable def cubicMaxRoot (b₂ b₁ b₀ : ℝ) : ℝ :=
  (b₁ + Real.sqrt (b₁ ^ 2 - 4 * b₂ * b₀)) / (2 * b₂)
/-- Definitional unfolding of `cubicMaxRoot`. -/
lemma cubicMaxRoot_def (b₂ b₁ b₀ : ℝ) :
    cubicMaxRoot b₂ b₁ b₀ = (b₁ + Real.sqrt (b₁ ^ 2 - 4 * b₂ * b₀)) / (2 * b₂) := by rfl
/-- Derivative formula `deriv (cubicProfile b₂ b₁ b₀) t = -b₂ * t ^ 2 + b₁ * t - b₀`. -/
lemma deriv_cubicProfile (b₂ b₁ b₀ t : ℝ) :
    deriv (cubicProfile b₂ b₁ b₀) t = -b₂ * t ^ 2 + b₁ * t - b₀ := HasDerivAt.deriv <| by
  rw [show cubicProfile b₂ b₁ b₀ = fun s ↦ -b₂ * (s ^ 3 / 3) + b₁ * (s ^ 2 / 2) - b₀ * s from rfl]
  exact ((((hasDerivAt_pow 3 t).div_const 3).const_mul (-b₂)).add
    (((hasDerivAt_pow 2 t).div_const 2).const_mul b₁) |>.sub
      ((hasDerivAt_id t).const_mul b₀)).congr_deriv (by ring)
private lemma cubicProfile_of_deriv_eq_zero {b₂ b₁ b₀ r : ℝ}
    (hr : deriv (cubicProfile b₂ b₁ b₀) r = 0) :
    cubicProfile b₂ b₁ b₀ r = (r / 6) * (b₁ * r - 4 * b₀) := by
  rw [deriv_cubicProfile] at hr; rw [cubicProfile_def]; linear_combination (r / 3) * hr

section CubicBox
variable {b₂ b₁ b₀ : ℝ} (hb₂ : b₂ ∈ Set.Icc (488 / 10 ^ 8 : ℝ) (834 / 10 ^ 6))
  (hb₁ : b₁ ∈ Set.Icc (3 / 100 : ℝ) 1) (hb₀ : b₀ ∈ Set.Icc (781 / 10 ^ 5 : ℝ) (834 / 10 ^ 4))
include hb₂ hb₁ hb₀

/-- Uniform discriminant lower bound $4 \times 10^{-4} < b_1^2 - 4 b_2 b_0$ across `\eqref{b}`. -/
theorem discriminant_cubicProfile_gt : (4 / 10 ^ 4 : ℝ) < b₁ ^ 2 - 4 * b₂ * b₀ := by
  nlinarith [hb₂.1, hb₂.2, hb₁.1, hb₁.2, hb₀.1, hb₀.2]
private lemma sqrt_discriminant_bounds : (2 / 100 : ℝ) < Real.sqrt (b₁ ^ 2 - 4 * b₂ * b₀) ∧
    Real.sqrt (b₁ ^ 2 - 4 * b₂ * b₀) < b₁ := by
  have hdisc := discriminant_cubicProfile_gt hb₂ hb₁ hb₀; refine ⟨?_, ?_⟩
  · rw [show (2 / 100 : ℝ) = Real.sqrt ((2 / 100 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  · nth_rw 2 [(Real.sqrt_sq (by linarith [hb₁.1] : 0 ≤ b₁)).symm]
    exact Real.sqrt_lt_sqrt (by linarith) (by nlinarith [hb₂.1, hb₀.1])
/-- Strict positivity and ordering $0 < t_- < t_+$ of `cubicMinRoot` and `cubicMaxRoot`. -/
theorem cubicMinRoot_pos_and_lt_cubicMaxRoot :
    0 < cubicMinRoot b₂ b₁ b₀ ∧ cubicMinRoot b₂ b₁ b₀ < cubicMaxRoot b₂ b₁ b₀ := by
  obtain ⟨hs_gt, hs_lt⟩ := sqrt_discriminant_bounds hb₂ hb₁ hb₀
  rw [cubicMinRoot_def, cubicMaxRoot_def]; exact ⟨div_pos (by linarith) (by linarith [hb₂.1]),
    div_lt_div_of_pos_right (by linarith) (by linarith [hb₂.1])⟩
/-- Uniform bounds $10 < t_+ < 10^7$ on `cubicMaxRoot` across `\eqref{b}`. -/
theorem cubicMaxRoot_bounds : 10 < cubicMaxRoot b₂ b₁ b₀ ∧ cubicMaxRoot b₂ b₁ b₀ < 10 ^ 7 := by
  obtain ⟨hs_gt, hs_lt⟩ := sqrt_discriminant_bounds hb₂ hb₁ hb₀; rw [cubicMaxRoot_def]
  exact ⟨(lt_div_iff₀ (by linarith [hb₂.1])).mpr (by linarith [hb₂.2, hb₁.1]),
    (div_lt_iff₀ (by linarith [hb₂.1])).mpr (by linarith [hb₂.1, hb₁.2])⟩
private lemma deriv_cubicProfile_eq_mul_roots (t : ℝ) : deriv (cubicProfile b₂ b₁ b₀) t =
    -b₂ * (t - cubicMinRoot b₂ b₁ b₀) * (t - cubicMaxRoot b₂ b₁ b₀) := by
  let s := Real.sqrt (b₁ ^ 2 - 4 * b₂ * b₀); have hb₂0 : b₂ ≠ 0 := by linarith [hb₂.1]
  have hsq : s ^ 2 = b₁ ^ 2 - 4 * b₂ * b₀ :=
    Real.sq_sqrt (by linarith [discriminant_cubicProfile_gt hb₂ hb₁ hb₀])
  rw [deriv_cubicProfile, cubicMinRoot_def, cubicMaxRoot_def]
  change -b₂ * t ^ 2 + b₁ * t - b₀ = -b₂ * (t - (b₁ - s) / (2 * b₂)) * (t - (b₁ + s) / (2 * b₂))
  field_simp; rw [show (b₂ * t * 2 - (b₁ - s)) * (b₂ * t * 2 - (b₁ + s)) =
    (2 * b₂ * t - b₁) ^ 2 - s ^ 2 by ring, hsq]; ring
/-- Exact set of positive critical points $\{t > 0 \mid g'(t) = 0\} = \{t_-, t_+\}$. -/
theorem positiveCriticalPoints_cubicProfile :
    {t : ℝ | 0 < t ∧ deriv (cubicProfile b₂ b₁ b₀) t = 0} =
      {cubicMinRoot b₂ b₁ b₀, cubicMaxRoot b₂ b₁ b₀} := by
  obtain ⟨hmin_pos, hlt⟩ := cubicMinRoot_pos_and_lt_cubicMaxRoot hb₂ hb₁ hb₀
  have hb₂_neg : -b₂ ≠ 0 := by linarith [hb₂.1]
  ext t; simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff,
    deriv_cubicProfile_eq_mul_roots hb₂ hb₁ hb₀ t, mul_eq_zero, hb₂_neg, false_or, sub_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.elim (fun e ↦ e ▸ hmin_pos) (fun e ↦ e ▸ hmin_pos.trans hlt), h⟩⟩
/-- Strictly negative critical value $g(t_-) < 0$ at `cubicMinRoot`. -/
theorem cubicProfile_cubicMinRoot_neg : cubicProfile b₂ b₁ b₀ (cubicMinRoot b₂ b₁ b₀) < 0 := by
  obtain ⟨hs_gt, hs_lt⟩ := sqrt_discriminant_bounds hb₂ hb₁ hb₀
  obtain ⟨hmin_pos, -⟩ := cubicMinRoot_pos_and_lt_cubicMaxRoot hb₂ hb₁ hb₀
  let s := Real.sqrt (b₁ ^ 2 - 4 * b₂ * b₀); have hsq : s ^ 2 = b₁ ^ 2 - 4 * b₂ * b₀ :=
    Real.sq_sqrt (by linarith [discriminant_cubicProfile_gt hb₂ hb₁ hb₀])
  have hb₂0 : b₂ ≠ 0 := by linarith [hb₂.1]
  have hdr : deriv (cubicProfile b₂ b₁ b₀) (cubicMinRoot b₂ b₁ b₀) = 0 := by
    rw [deriv_cubicProfile_eq_mul_roots hb₂ hb₁ hb₀]; simp
  have hlin : b₁ * cubicMinRoot b₂ b₁ b₀ - 4 * b₀ = (s * (s - b₁) - 4 * b₂ * b₀) / (2 * b₂) := by
    rw [cubicMinRoot_def]; dsimp [s]; field_simp; nlinarith [hsq, hb₂.1]
  rw [cubicProfile_of_deriv_eq_zero hdr, hlin]; exact mul_neg_of_pos_of_neg (by linarith)
    (div_neg_of_neg_of_pos (by nlinarith [hb₂.1, hb₀.1]) (by linarith [hb₂.1]))
/-- Strictly positive critical value $0 < g(t_+)$ at `cubicMaxRoot`. -/
theorem cubicProfile_cubicMaxRoot_pos : 0 < cubicProfile b₂ b₁ b₀ (cubicMaxRoot b₂ b₁ b₀) := by
  obtain ⟨hs_gt, _⟩ := sqrt_discriminant_bounds hb₂ hb₁ hb₀
  obtain ⟨hmin_pos, hlt⟩ := cubicMinRoot_pos_and_lt_cubicMaxRoot hb₂ hb₁ hb₀
  have hmax_pos : 0 < cubicMaxRoot b₂ b₁ b₀ := hmin_pos.trans hlt
  let s := Real.sqrt (b₁ ^ 2 - 4 * b₂ * b₀); have hb₂0 : b₂ ≠ 0 := by linarith [hb₂.1]
  have hdr : deriv (cubicProfile b₂ b₁ b₀) (cubicMaxRoot b₂ b₁ b₀) = 0 := by
    rw [deriv_cubicProfile_eq_mul_roots hb₂ hb₁ hb₀]; simp
  have hlin : b₁ * cubicMaxRoot b₂ b₁ b₀ - 4 * b₀ = (b₁ ^ 2 + b₁ * s - 8 * b₂ * b₀) / (2 * b₂) := by
    rw [cubicMaxRoot_def]; dsimp [s]; field_simp; ring
  rw [cubicProfile_of_deriv_eq_zero hdr, hlin]; exact mul_pos (by linarith)
    (div_pos (by nlinarith [hb₁.1, hb₂.1, hb₂.2, hb₀.1, hb₀.2]) (by linarith [hb₂.1]))
private lemma cubicProfile_piecewise_mono :
    StrictAntiOn (cubicProfile b₂ b₁ b₀) (Set.Iic (cubicMinRoot b₂ b₁ b₀)) ∧
      StrictMonoOn (cubicProfile b₂ b₁ b₀)
        (Set.Icc (cubicMinRoot b₂ b₁ b₀) (cubicMaxRoot b₂ b₁ b₀)) ∧
      StrictAntiOn (cubicProfile b₂ b₁ b₀) (Set.Ici (cubicMaxRoot b₂ b₁ b₀)) := by
  obtain ⟨_, hlt⟩ := cubicMinRoot_pos_and_lt_cubicMaxRoot hb₂ hb₁ hb₀
  have hcont : Continuous (cubicProfile b₂ b₁ b₀) := by
    rw [show cubicProfile b₂ b₁ b₀ = fun t ↦ -b₂ * (t ^ 3 / 3) + b₁ * (t ^ 2 / 2) - b₀ * t from
      rfl]; fun_prop
  refine ⟨strictAntiOn_of_deriv_neg (convex_Iic _) hcont.continuousOn fun t ht ↦ ?_,
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun t ht ↦ ?_,
    strictAntiOn_of_deriv_neg (convex_Ici _) hcont.continuousOn fun t ht ↦ ?_⟩
  · rw [interior_Iic, mem_Iio] at ht; rw [deriv_cubicProfile_eq_mul_roots hb₂ hb₁ hb₀, mul_assoc]
    exact mul_neg_of_neg_of_pos (by linarith [hb₂.1])
      (mul_pos_of_neg_of_neg (by linarith) (by linarith))
  · rw [interior_Icc, mem_Ioo] at ht; rw [deriv_cubicProfile_eq_mul_roots hb₂ hb₁ hb₀, mul_assoc]
    exact mul_pos_of_neg_of_neg (by linarith [hb₂.1])
      (mul_neg_of_pos_of_neg (by linarith [ht.1]) (by linarith [ht.2]))
  · rw [interior_Ici, mem_Ioi] at ht; rw [deriv_cubicProfile_eq_mul_roots hb₂ hb₁ hb₀, mul_assoc]
    exact mul_neg_of_neg_of_pos (by linarith [hb₂.1]) (mul_pos (by linarith) (by linarith))
/-- `cubicMinRoot` is a local minimum point of `cubicProfile`. -/
theorem isLocalMin_cubicProfile_cubicMinRoot :
    IsLocalMin (cubicProfile b₂ b₁ b₀) (cubicMinRoot b₂ b₁ b₀) := by
  obtain ⟨hmin_pos, hlt⟩ := cubicMinRoot_pos_and_lt_cubicMaxRoot hb₂ hb₁ hb₀
  obtain ⟨hanti1, hmono, _⟩ := cubicProfile_piecewise_mono hb₂ hb₁ hb₀
  refine IsMinOn.isLocalMin (s := Set.Ioo 0 (cubicMaxRoot b₂ b₁ b₀)) (fun t ht ↦ ?_)
    (Ioo_mem_nhds hmin_pos hlt)
  exact (le_total t (cubicMinRoot b₂ b₁ b₀)).elim (fun hle ↦ hanti1.antitoneOn hle le_rfl hle)
    fun hge ↦ hmono.monotoneOn ⟨le_rfl, hlt.le⟩ ⟨hge, ht.2.le⟩ hge
/-- Strict global-maximum inequality $g(t) < g(t_+)$ for every $t \ge 0$ with $t \ne t_+$. -/
theorem cubicProfile_lt_cubicMaxRoot_of_ne {t : ℝ} (ht : 0 ≤ t) (hne : t ≠ cubicMaxRoot b₂ b₁ b₀) :
    cubicProfile b₂ b₁ b₀ t < cubicProfile b₂ b₁ b₀ (cubicMaxRoot b₂ b₁ b₀) := by
  obtain ⟨hmin_pos, hlt⟩ := cubicMinRoot_pos_and_lt_cubicMaxRoot hb₂ hb₁ hb₀
  obtain ⟨hanti1, hmono, hanti2⟩ := cubicProfile_piecewise_mono hb₂ hb₁ hb₀
  rcases lt_or_ge t (cubicMinRoot b₂ b₁ b₀) with h1 | h1
  · have hle0 := hanti1.antitoneOn hmin_pos.le h1.le ht; rw [cubicProfile_zero] at hle0
    exact lt_of_le_of_lt hle0 (cubicProfile_cubicMaxRoot_pos hb₂ hb₁ hb₀)
  · rcases lt_trichotomy t (cubicMaxRoot b₂ b₁ b₀) with h2 | rfl | h2
    · exact hmono ⟨h1, h2.le⟩ ⟨hlt.le, le_rfl⟩ h2
    · exact absurd rfl hne
    · exact hanti2 le_rfl h2.le h2
/-- `cubicMaxRoot` is a global maximum point of `cubicProfile` on $[0, \infty)$. -/
theorem isMaxOn_cubicProfile_Ici :
    IsMaxOn (cubicProfile b₂ b₁ b₀) (Set.Ici 0) (cubicMaxRoot b₂ b₁ b₀) := fun t ht ↦
  (eq_or_ne t (cubicMaxRoot b₂ b₁ b₀)).elim (fun h ↦ h ▸ le_rfl) fun hne ↦
    (cubicProfile_lt_cubicMaxRoot_of_ne hb₂ hb₁ hb₀ ht hne).le
/-- Uniqueness of `cubicMaxRoot` as global maximizer of `cubicProfile` on $[0, \infty)$. -/
theorem isMaxOn_cubicProfile_Ici_iff {t : ℝ} :
    t ∈ Set.Ici (0 : ℝ) ∧ IsMaxOn (cubicProfile b₂ b₁ b₀) (Set.Ici 0) t ↔
      t = cubicMaxRoot b₂ b₁ b₀ := by
  obtain ⟨hmin_pos, hlt⟩ := cubicMinRoot_pos_and_lt_cubicMaxRoot hb₂ hb₁ hb₀
  refine ⟨fun ⟨ht, hmax⟩ ↦ by_contra fun hne ↦ ?_,
    fun h ↦ h ▸ ⟨(hmin_pos.trans hlt).le, isMaxOn_cubicProfile_Ici hb₂ hb₁ hb₀⟩⟩
  linarith [cubicProfile_lt_cubicMaxRoot_of_ne hb₂ hb₁ hb₀ ht hne,
    show cubicProfile b₂ b₁ b₀ (cubicMaxRoot b₂ b₁ b₀) ≤ cubicProfile b₂ b₁ b₀ t from
      hmax (hmin_pos.trans hlt).le]
/-- `cubicMaxRoot` is a global maximum point of `cubicProfile` on $(0, \infty)$. -/
theorem isMaxOn_cubicProfile_Ioi :
    IsMaxOn (cubicProfile b₂ b₁ b₀) (Set.Ioi 0) (cubicMaxRoot b₂ b₁ b₀) :=
  fun _ ht ↦ isMaxOn_cubicProfile_Ici hb₂ hb₁ hb₀ (le_of_lt ht)
/-- Uniqueness of `cubicMaxRoot` as global maximizer of `cubicProfile` on $(0, \infty)$. -/
theorem isMaxOn_cubicProfile_Ioi_iff {t : ℝ} :
    t ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn (cubicProfile b₂ b₁ b₀) (Set.Ioi 0) t ↔
      t = cubicMaxRoot b₂ b₁ b₀ := by
  obtain ⟨hmin_pos, hlt⟩ := cubicMinRoot_pos_and_lt_cubicMaxRoot hb₂ hb₁ hb₀
  refine ⟨fun ⟨ht, hmax⟩ ↦ by_contra fun hne ↦ ?_,
    fun h ↦ h ▸ ⟨hmin_pos.trans hlt, isMaxOn_cubicProfile_Ioi hb₂ hb₁ hb₀⟩⟩
  linarith [cubicProfile_lt_cubicMaxRoot_of_ne hb₂ hb₁ hb₀ ht.le hne,
    show cubicProfile b₂ b₁ b₀ (cubicMaxRoot b₂ b₁ b₀) ≤ cubicProfile b₂ b₁ b₀ t from
      hmax (hmin_pos.trans hlt)]
end CubicBox
end Papers.arxiv_2512_05055
