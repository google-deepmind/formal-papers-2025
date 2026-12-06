module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Hisanori Miyata, "Mass
   conservation and gelation for the Smoluchowski coagulation equation: a generalized moment
   approach", arXiv:2506.08017, https://arxiv.org/abs/2506.08017. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08017.Moments
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Core Definitions for the Smoluchowski Coagulation Equation

Core structures, operators, solution concepts, comparison kernels, and example weights from
Sections 3, 5, and 6 of Kimura and Miyata (`arXiv:2506.08017v2`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_08017

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval ContDiff

section KernelsAndSpaces

/-- A coagulation kernel $K : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ satisfies
`\eqref{Kcond}`: locally integrable, symmetric, and nonnegative on $\overline{\mathbb{R}}_+^2$. -/
structure IsCoagulationKernel (K : ℝ → ℝ → ℝ) : Prop where
  locallyIntegrable : LocallyIntegrableOn (Function.uncurry K) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
  symm : ∀ x ≥ 0, ∀ y ≥ 0, K x y = K y x
  nonneg : ∀ x ≥ 0, ∀ y ≥ 0, 0 ≤ K x y

/-- Weighted measure $(1 + x)\,dx$ on $\mathbb{R}_+ = (0, \infty)$ for $L^1_1(\mathbb{R}_+)$. -/
def weightedMeasure : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (1 + x))

theorem weightedMeasure_def :
    weightedMeasure =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (1 + x)) :=
  rfl

/-- Membership of $f$ in $L^1_1(\mathbb{R}_+) = \{f \in L^1(\mathbb{R}_+) \mid
\int_0^\infty (1 + x)|f(x)|\,dx < \infty\}$. -/
def InL1Weighted (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) ∧
    IntegrableOn (fun x ↦ (1 + x) * |f x|) (Ioi (0 : ℝ))

/-- The $L^1_1(\mathbb{R}_+)$ norm
$\|f\|_{L^1_1(\mathbb{R}_+)} = \int_0^\infty (1 + x)|f(x)|\,dx$. -/
def l1WeightedNorm (f : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), (1 + x) * |f x|

theorem inL1Weighted_def (f : ℝ → ℝ) :
    InL1Weighted f ↔
      AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) ∧
        IntegrableOn (fun x ↦ (1 + x) * |f x|) (Ioi (0 : ℝ)) :=
  Iff.rfl
theorem l1WeightedNorm_def (f : ℝ → ℝ) :
    l1WeightedNorm f = ∫ x in Ioi (0 : ℝ), (1 + x) * |f x| :=
  rfl

end KernelsAndSpaces

section OperatorsAndSolutions

/-- Gain operator $Q_1[u](x, t) = \frac{1}{2} \int_0^x K(x - y, y) u(y, t) u(x - y, t) \, dy$. -/
def gainOp (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..x, K (x - y) y * u y t * u (x - y) t
/-- Loss operator $Q_2[u](x, t) = \int_0^\infty K(x, y) u(x, t) u(y, t) \, dy$. -/
def lossOp (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), K x y * u x t * u y t
/-- Net coagulation operator $Q[u](x, t) = Q_1[u](x, t) - Q_2[u](x, t)$. -/
def coagOp (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  gainOp K u x t - lossOp K u x t

theorem gainOp_def (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    gainOp K u x t = (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..x, K (x - y) y * u y t * u (x - y) t :=
  rfl
theorem lossOp_def (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    lossOp K u x t = ∫ y in Ioi (0 : ℝ), K x y * u x t * u y t :=
  rfl
theorem coagOp_def (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    coagOp K u x t = gainOp K u x t - lossOp K u x t :=
  rfl

/-- **Definition 3.1**: Classical solution to the Smoluchowski coagulation equation on $[0, T]$
with initial data $u_0$ (`(C1)`--`(C4)`). -/
structure IsClassicalSolution (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ℝ → ℝ) : Prop where
  u_cont : ContinuousOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T)
  u_nonneg : ∀ x ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ u x t
  hasDeriv_t : ∃ dt_u : ℝ → ℝ → ℝ,
    ContinuousOn (Function.uncurry dt_u) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T) ∧
    (∀ x ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (u x) (dt_u x t) (Icc (0 : ℝ) T) t) ∧
    (∀ x ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, dt_u x t = coagOp K u x t)
  init_eq : ∀ x ≥ 0, u x 0 = u₀ x
  loss_integrable : ∀ x ≥ 0, ∀ t ∈ Icc (0 : ℝ) T,
    IntegrableOn (fun y ↦ K x y * u y t) (Ioi (0 : ℝ))
  loss_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in Ioi (0 : ℝ), K p.1 y * u y p.2)
    (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T)

/-- Global classical solution on $\overline{\mathbb{R}}_+$. -/
def IsGlobalClassicalSolution (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ T > 0, IsClassicalSolution K u₀ T u

/-- **Definition 3.2**: Weak solution to the Smoluchowski coagulation equation on $[0, T]$
with initial data $u_0$ (`(W1)`--`(W4)`). -/
structure IsWeakSolution (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ℝ → ℝ) : Prop where
  u_meas : AEStronglyMeasurable (Function.uncurry u)
    (volume.restrict (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) T))
  u_locInt_t : ∀ t ∈ Icc (0 : ℝ) T, ∀ r ≥ 0, IntegrableOn (fun x ↦ u x t) (Ioc 0 r)
  u_linfty : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    InL1Weighted (fun x ↦ u x t) ∧ l1WeightedNorm (fun x ↦ u x t) ≤ C
  u_nonneg : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) T), 0 ≤ u p.1 p.2
  gain_integrable : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) T),
    IntervalIntegrable (fun y ↦ K (p.1 - y) y * u y p.2 * u (p.1 - y) p.2) volume 0 p.1
  loss_integrable : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) T),
    IntegrableOn (fun y ↦ K p.1 y * u p.1 p.2 * u y p.2) (Ioi (0 : ℝ))
  gain_locInt : LocallyIntegrableOn (Function.uncurry (gainOp K u)) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T)
  loss_locInt : LocallyIntegrableOn (Function.uncurry (lossOp K u)) (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T)
  weak_eq : ∀ b : ℝ → ℝ, ContinuousOn b (Ici (0 : ℝ)) →
    ∀ r > 0, ∀ t ∈ Icc (0 : ℝ) T,
      truncGenMoment u b r t = (∫ x in (0 : ℝ)..r, b x * u₀ x) +
        ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..r, b x * coagOp K u x s

/-- Global weak solution on $\overline{\mathbb{R}}_+$. -/
def IsGlobalWeakSolution (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ T > 0, IsWeakSolution K u₀ T u

/-- **Escobedo--Lauren\c{c}ot--Mischler--Perthame `(E1)`--`(E4)`** on $\overline{\mathbb{R}}_+$. -/
structure IsELMPWeakSolution (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  u_meas : ∀ T > 0, AEStronglyMeasurable (Function.uncurry u)
    (volume.restrict (Ioi (0 : ℝ) ×ˢ Icc (0 : ℝ) T))
  u_locInt_t : ∀ t ≥ 0, ∀ r ≥ 0, IntegrableOn (fun x ↦ u x t) (Ioc 0 r)
  E1 : ∀ T > 0, ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
    InL1Weighted (fun x ↦ u x t) ∧ l1WeightedNorm (fun x ↦ u x t) ≤ C
  E2 : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)), 0 ≤ u p.1 p.2
  E3_gain_integrable : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)),
    IntervalIntegrable (fun y ↦ K (p.1 - y) y * u y p.2 * u (p.1 - y) p.2) volume 0 p.1
  E3_loss_integrable : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)),
    IntegrableOn (fun y ↦ K p.1 y * u p.1 p.2 * u y p.2) (Ioi (0 : ℝ))
  E3_gain : LocallyIntegrableOn (Function.uncurry (gainOp K u)) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
  E3_loss : LocallyIntegrableOn (Function.uncurry (lossOp K u)) (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
  E4 : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t ≥ 0,
    (∫ x in Ioi (0 : ℝ), φ x * u x t) = (∫ x in Ioi (0 : ℝ), φ x * u₀ x) +
      ∫ s in (0 : ℝ)..t, ∫ x in Ioi (0 : ℝ), φ x * coagOp K u x s

/-- **Mass flux** $J[u](x, t) = \int_0^x \int_{x - y}^\infty y K(y, z) u(y, t) u(z, t)\,dz\,dy$
for $x > 0$ and $0$ for $x \le 0$. -/
def massFlux (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x ≤ 0 then 0 else ∫ y in (0 : ℝ)..x, ∫ z in Ioi (x - y), y * K y z * u y t * u z t

theorem massFlux_def (K : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    massFlux K u x t =
      if x ≤ 0 then 0 else ∫ y in (0 : ℝ)..x, ∫ z in Ioi (x - y), y * K y z * u y t * u z t :=
  rfl

end OperatorsAndSolutions

section ConservationAndGelationDefs

/-- First comparison kernel $K_1^b(x, y) = (b(x) + x + 1)(b(y) + y + 1)$. -/
def K1Kernel (b : ℝ → ℝ) (x y : ℝ) : ℝ := (b x + x + 1) * (b y + y + 1)

/-- Second comparison kernel $K_2^b(x, y) = (b(y) + y + 1)(x + 1) + (b(x) + x + 1)(y + 1)$. -/
def K2Kernel (b : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (b y + y + 1) * (x + 1) + (b x + x + 1) * (y + 1)

/-- Assumption `(A1)`: $\exists C_1 > 0,\; (x + y) K(x, y) \le C_1 K_1^b(x, y)$ ($x, y \ge 0$). -/
def SatisfiesA1 (K : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (C₁ : ℝ) : Prop :=
  0 < C₁ ∧ ∀ x ≥ 0, ∀ y ≥ 0, (x + y) * K x y ≤ C₁ * K1Kernel b x y

/-- Assumption `(A2)`: $\exists C_2 > 0,\; (b(x + y) - b(x) - b(y)) K(x, y) \le C_2 K_2^b(x, y)$. -/
def SatisfiesA2 (K : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (C₂ : ℝ) : Prop :=
  0 < C₂ ∧ ∀ x ≥ 0, ∀ y ≥ 0, (b (x + y) - b x - b y) * K x y ≤ C₂ * K2Kernel b x y

theorem k1Kernel_def (b : ℝ → ℝ) (x y : ℝ) :
    K1Kernel b x y = (b x + x + 1) * (b y + y + 1) := rfl
theorem k2Kernel_def (b : ℝ → ℝ) (x y : ℝ) :
    K2Kernel b x y = (b y + y + 1) * (x + 1) + (b x + x + 1) * (y + 1) := rfl
theorem satisfiesA1_def (K : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (C₁ : ℝ) :
    SatisfiesA1 K b C₁ ↔ 0 < C₁ ∧ ∀ x ≥ 0, ∀ y ≥ 0, (x + y) * K x y ≤ C₁ * K1Kernel b x y :=
  Iff.rfl
theorem satisfiesA2_def (K : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (C₂ : ℝ) :
    SatisfiesA2 K b C₂ ↔
      0 < C₂ ∧ ∀ x ≥ 0, ∀ y ≥ 0, (b (x + y) - b x - b y) * K x y ≤ C₂ * K2Kernel b x y :=
  Iff.rfl

/-- Islam--Kimura--Miyata kernel
$K(x, y) = \frac{b(x) + b(y)}{b(x + y) - b(x) - b(y) + x + y + c}$. -/
def ikmKernel (b : ℝ → ℝ) (c : ℝ) (x y : ℝ) : ℝ :=
  (b x + b y) / (b (x + y) - b x - b y + x + y + c)

theorem ikmKernel_def (b : ℝ → ℝ) (c : ℝ) (x y : ℝ) :
    ikmKernel b c x y = (b x + b y) / (b (x + y) - b x - b y + x + y + c) := rfl

/-- Homogeneous coagulation kernel $K(x, y) = x^\alpha y^\beta + x^\beta y^\alpha$. -/
def homogeneousKernel (α β : ℝ) (x y : ℝ) : ℝ := x ^ α * y ^ β + x ^ β * y ^ α

theorem homogeneousKernel_def (α β x y : ℝ) :
    homogeneousKernel α β x y = x ^ α * y ^ β + x ^ β * y ^ α := rfl

/-- **Assumption `(A3)`**: $\exists \lambda > 0,\ \exists \mu \ge 0$ s.t.
$(b(x + y) - b(x) - b(y)) K(x, y) \le -\lambda x y + \mu (x + y + 1)$ ($x, y \ge 0$). -/
def SatisfiesA3 (K : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (lam mu : ℝ) : Prop :=
  0 < lam ∧ 0 ≤ mu ∧
    ∀ x ≥ 0, ∀ y ≥ 0, (b (x + y) - b x - b y) * K x y ≤ -lam * x * y + mu * (x + y + 1)

theorem satisfiesA3_def (K : ℝ → ℝ → ℝ) (b : ℝ → ℝ) (lam mu : ℝ) :
    SatisfiesA3 K b lam mu ↔
      0 < lam ∧ 0 ≤ mu ∧
        ∀ x ≥ 0, ∀ y ≥ 0, (b (x + y) - b x - b y) * K x y ≤ -lam * x * y + mu * (x + y + 1) :=
  Iff.rfl

/-- Gelation kernel from Proposition 6.3:
$K(x, y) = \max((\lambda x y - \mu (x + y + 1)) / (b(x) + b(y) - b(x + y)), \varepsilon)$. -/
def gelationKernel (b : ℝ → ℝ) (lam mu eps : ℝ) (x y : ℝ) : ℝ :=
  max ((lam * x * y - mu * (x + y + 1)) / (b x + b y - b (x + y))) eps

theorem gelationKernel_def (b : ℝ → ℝ) (lam mu eps : ℝ) (x y : ℝ) :
    gelationKernel b lam mu eps x y =
      max ((lam * x * y - mu * (x + y + 1)) / (b x + b y - b (x + y))) eps :=
  rfl

/-- Power-law weight $b(x) = x^\alpha$ ($0 \le \alpha < 1$, Example 6.4). -/
def rpowWeight (α : ℝ) (x : ℝ) : ℝ := x ^ α
theorem rpowWeight_def (α : ℝ) (x : ℝ) : rpowWeight α x = x ^ α := rfl

/-- Logarithmic weight $b(x) = \frac{x}{\log(x + 2)}$ (Example 6.5). -/
def logWeight (x : ℝ) : ℝ := x / Real.log (x + 2)
theorem logWeight_def (x : ℝ) : logWeight x = x / Real.log (x + 2) := rfl

end ConservationAndGelationDefs

end Papers.arxiv_2506_08017
