module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Garcia, Nicole LoGiudice, Robert
   Parker, Russell Bent, "Transient Stability-Constrained OPF: Neural Network Surrogate Models
   and Pricing Stability", arXiv:2502.01844 (v1), https://arxiv.org/abs/2502.01844v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2502_01844.ProblemFormulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Pricing Structure and Incentive Alignment (`arXiv:2502.01844`, Section III-A & Section III-B)

Formalizes the market-clearing price definitions, KKT optimality conditions, and global profit
maximization incentive alignment result of Garcia, LoGiudice, Parker, and Bent (`arXiv:2502.01844`,
Section III-A and Section III-B):

1. **Coordinate partial derivatives and convex subgradient inequality**:
   `partialG`, `partialR`, `partialZH`, `partialP`, `partialCostG`, `partialCostR`, chain rule
   `deriv_zoneMat_mulVec_update` for zonal reserve aggregation `Z *ᵥ h`, and the first-order
   convex subgradient inequality `convexOn_subgradient_le`.
2. **TSC-OPF KKT conditions**:
   `TscOpfKktMultipliers`, `IsTscOpfKktPoint` (including the Clarke generalized gradient on the
   non-smooth reserve equality `h_j = min h̄_j (ḡ_j - g_j)`), smooth transmission constraint
   bridge `SmoothTransmissionSpec`, `polarAcTransmissionSpec`, `IsSmoothTscOpfKktPoint`, and
   reserve-free KKT conditions `IsReserveFreeTscOpfKktPoint`.
3. **Generator prices (Section III-A Eqs. (6a)–(6c))**:
   `realPowerPrice`, `reactivePowerPrice`, `reservePrice`, and `tscOpfGeneratorPrices`
   (noting that `\hat{\mu}_i^{\star}` in Eq. (6b) denotes the reactive power balance
   multiplier `\mu_i^{\star}`).
4. **Incentive alignment (Proposition 1)**:
   Two-step proof via KKT conditions of the convex-relaxed generator profit maximization problem
   (`IsRelaxedProfitMaxKktPoint`, `tscOpfKkt_implies_relaxedProfitMaxKkt`,
   `relaxedProfitMaxKkt_implies_isRelaxedProfitMaxOptimal`), main theorem
   `prop1_incentiveAlignment`, smooth-transmission corollary
   `IsSmoothTscOpfKktPoint.incentiveAlignment`, and reserve-free specialization
   `prop1_incentiveAlignment_reserveFree`.

## Main declarations

- `Papers.arxiv_2502_01844.partialG`,
  `Papers.arxiv_2502_01844.partialR`,
  `Papers.arxiv_2502_01844.partialZH`,
  `Papers.arxiv_2502_01844.partialP`,
  `Papers.arxiv_2502_01844.partialCostG`,
  `Papers.arxiv_2502_01844.partialCostR`,
  `Papers.arxiv_2502_01844.deriv_zoneMat_mulVec_update`,
  `Papers.arxiv_2502_01844.convexOn_subgradient_le`.
- `Papers.arxiv_2502_01844.TscOpfKktMultipliers`,
  `Papers.arxiv_2502_01844.IsTscOpfKktPoint`,
  `Papers.arxiv_2502_01844.SmoothTransmissionSpec`,
  `Papers.arxiv_2502_01844.polarAcTransmissionSpec`,
  `Papers.arxiv_2502_01844.IsSmoothTscOpfKktPoint`,
  `Papers.arxiv_2502_01844.IsReserveFreeTscOpfKktPoint`.
- `Papers.arxiv_2502_01844.realPowerPrice`,
  `Papers.arxiv_2502_01844.reactivePowerPrice`,
  `Papers.arxiv_2502_01844.reservePrice`,
  `Papers.arxiv_2502_01844.tscOpfGeneratorPrices`.
- `Papers.arxiv_2502_01844.IsRelaxedProfitMaxKktPoint`,
  `Papers.arxiv_2502_01844.tscOpfKkt_implies_relaxedProfitMaxKkt`,
  `Papers.arxiv_2502_01844.relaxedProfitMaxKkt_implies_isRelaxedProfitMaxOptimal`,
  `Papers.arxiv_2502_01844.prop1_incentiveAlignment`,
  `Papers.arxiv_2502_01844.prop1_incentiveAlignment_reserveFree`.

## Source correspondence

- `Main.tex` (`arXiv:2502.01844`):
  - Section III-A: KKT point definition and generator pricing formulas.
  - Section III-B: global profit
    maximization incentive alignment under nonnegative reserve prices (`α ≥ 0`) and reserve-free
    specialization.

## Formalization Notes

- In `Main.tex` Section III-A (Eq. (6b)), the reactive-power price formula writes
  `\hat{\mu}_i^\star`, which does not appear elsewhere in the paper and refers to the reactive-power
  balance dual multiplier `\mu_i^\star` of Eq. (1b) and Definition 1;
  `reactivePowerPrice` accordingly uses `mu (prob.busOf j)`.
- `polarAcTransmissionSpec` extends `PolarAcGrid` with branch thermal apparent-power and
  voltage angle-difference inequalities matching `polarAcTransmissionSet`.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2502_01844

/-! ### 1. Coordinate Partial Derivatives and Convex Subgradient Inequality -/

section PartialDerivatives

variable {n m z ρ : ℕ}

/-- Partial derivative `\nabla_{g_j} f_{rIdx}(g, d, r, l, zh, p)` with respect to generator `j`'s
real-power output `g j`. -/
noncomputable def partialG
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ)
    (g : Fin m → ℝ) (d : Fin n → ℝ) (r : Fin m → ℝ) (l : Fin n → ℝ)
    (zh : Fin z → ℝ) (p : Fin n → ℝ) (rIdx : Fin ρ) (j : Fin m) : ℝ :=
  deriv (fun t ↦ f (Function.update g j t) d r l zh p rIdx) (g j)

/-- Definitional unfolding of `partialG`. -/
theorem partialG_def
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ)
    (g : Fin m → ℝ) (d : Fin n → ℝ) (r : Fin m → ℝ) (l : Fin n → ℝ)
    (zh : Fin z → ℝ) (p : Fin n → ℝ) (rIdx : Fin ρ) (j : Fin m) :
    partialG f g d r l zh p rIdx j =
      deriv (fun t ↦ f (Function.update g j t) d r l zh p rIdx) (g j)  := by rfl

/-- Partial derivative `\nabla_{r_j} f_{rIdx}(g, d, r, l, zh, p)` with respect to generator `j`'s
reactive-power output `r j`. -/
noncomputable def partialR
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ)
    (g : Fin m → ℝ) (d : Fin n → ℝ) (r : Fin m → ℝ) (l : Fin n → ℝ)
    (zh : Fin z → ℝ) (p : Fin n → ℝ) (rIdx : Fin ρ) (j : Fin m) : ℝ :=
  deriv (fun t ↦ f g d (Function.update r j t) l zh p rIdx) (r j)

/-- Definitional unfolding of `partialR`. -/
theorem partialR_def
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ)
    (g : Fin m → ℝ) (d : Fin n → ℝ) (r : Fin m → ℝ) (l : Fin n → ℝ)
    (zh : Fin z → ℝ) (p : Fin n → ℝ) (rIdx : Fin ρ) (j : Fin m) :
    partialR f g d r l zh p rIdx j =
      deriv (fun t ↦ f g d (Function.update r j t) l zh p rIdx) (r j)  := by rfl

/-- Partial derivative `\nabla_{(Z h)_k} f_{rIdx}(g, d, r, l, zh, p)` with respect to zone `k`'s
aggregated reserve `zh k`. -/
noncomputable def partialZH
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ)
    (g : Fin m → ℝ) (d : Fin n → ℝ) (r : Fin m → ℝ) (l : Fin n → ℝ)
    (zh : Fin z → ℝ) (p : Fin n → ℝ) (rIdx : Fin ρ) (k : Fin z) : ℝ :=
  deriv (fun t ↦ f g d r l (Function.update zh k t) p rIdx) (zh k)

/-- Definitional unfolding of `partialZH`. -/
theorem partialZH_def
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ)
    (g : Fin m → ℝ) (d : Fin n → ℝ) (r : Fin m → ℝ) (l : Fin n → ℝ)
    (zh : Fin z → ℝ) (p : Fin n → ℝ) (rIdx : Fin ρ) (k : Fin z) :
    partialZH f g d r l zh p rIdx k =
      deriv (fun t ↦ f g d r l (Function.update zh k t) p rIdx) (zh k)  := by rfl

/-- Partial derivative `\nabla_{p_i} f_{rIdx}(g, d, r, l, zh, p)` with respect to bus `i`'s
net real-power injection `p i`. -/
noncomputable def partialP
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ)
    (g : Fin m → ℝ) (d : Fin n → ℝ) (r : Fin m → ℝ) (l : Fin n → ℝ)
    (zh : Fin z → ℝ) (p : Fin n → ℝ) (rIdx : Fin ρ) (i : Fin n) : ℝ :=
  deriv (fun t ↦ f g d r l zh (Function.update p i t) rIdx) (p i)

/-- Definitional unfolding of `partialP`. -/
theorem partialP_def
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ)
    (g : Fin m → ℝ) (d : Fin n → ℝ) (r : Fin m → ℝ) (l : Fin n → ℝ)
    (zh : Fin z → ℝ) (p : Fin n → ℝ) (rIdx : Fin ρ) (i : Fin n) :
    partialP f g d r l zh p rIdx i =
      deriv (fun t ↦ f g d r l zh (Function.update p i t) rIdx) (p i)  := by rfl

/-- Partial derivative `\partial C_j / \partial g_j` of generator cost `cost(g, r)`. -/
noncomputable def partialCostG (cost : ℝ → ℝ → ℝ) (g r : ℝ) : ℝ :=
  deriv (fun t ↦ cost t r) g

/-- Definitional unfolding of `partialCostG`. -/
theorem partialCostG_def (cost : ℝ → ℝ → ℝ) (g r : ℝ) :
    partialCostG cost g r = deriv (fun t ↦ cost t r) g  := by rfl

/-- Partial derivative `\partial C_j / \partial r_j` of generator cost `cost(g, r)`. -/
noncomputable def partialCostR (cost : ℝ → ℝ → ℝ) (g r : ℝ) : ℝ :=
  deriv (fun t ↦ cost g t) r

/-- Definitional unfolding of `partialCostR`. -/
theorem partialCostR_def (cost : ℝ → ℝ → ℝ) (g r : ℝ) :
    partialCostR cost g r = deriv (fun t ↦ cost g t) r  := by rfl

/-- If `f` is independent of real generation `g`, then `partialG` vanishes identically. -/
theorem partialG_eq_zero_of_indep
    {f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ}
    {g : Fin m → ℝ} {d : Fin n → ℝ} {r : Fin m → ℝ} {l : Fin n → ℝ}
    {zh : Fin z → ℝ} {p : Fin n → ℝ} {rIdx : Fin ρ}
    (hindep : ∀ g₁ g₂, f g₁ d r l zh p rIdx = f g₂ d r l zh p rIdx) (j : Fin m) :
    partialG f g d r l zh p rIdx j = 0 := by
  rw [partialG_def, show (fun t ↦ f (Function.update g j t) d r l zh p rIdx) =
    fun _ ↦ f g d r l zh p rIdx from funext fun t ↦ hindep _ g]
  exact deriv_const (g j) _

/-- If `f` is independent of reactive generation `r`, then `partialR` vanishes identically. -/
theorem partialR_eq_zero_of_indep
    {f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ}
    {g : Fin m → ℝ} {d : Fin n → ℝ} {r : Fin m → ℝ} {l : Fin n → ℝ}
    {zh : Fin z → ℝ} {p : Fin n → ℝ} {rIdx : Fin ρ}
    (hindep : ∀ r₁ r₂, f g d r₁ l zh p rIdx = f g d r₂ l zh p rIdx) (j : Fin m) :
    partialR f g d r l zh p rIdx j = 0 := by
  rw [partialR_def, show (fun t ↦ f g d (Function.update r j t) l zh p rIdx) =
    fun _ ↦ f g d r l zh p rIdx from funext fun t ↦ hindep _ r]
  exact deriv_const (r j) _

/-- If `f` is independent of zonal reserve `zh`, then `partialZH` vanishes identically. -/
theorem partialZH_eq_zero_of_indep
    {f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ}
    {g : Fin m → ℝ} {d : Fin n → ℝ} {r : Fin m → ℝ} {l : Fin n → ℝ}
    {zh : Fin z → ℝ} {p : Fin n → ℝ} {rIdx : Fin ρ}
    (hindep : ∀ zh₁ zh₂, f g d r l zh₁ p rIdx = f g d r l zh₂ p rIdx) (k : Fin z) :
    partialZH f g d r l zh p rIdx k = 0 := by
  rw [partialZH_def, show (fun t ↦ f g d r l (Function.update zh k t) p rIdx) =
    fun _ ↦ f g d r l zh p rIdx from funext fun t ↦ hindep _ zh]
  exact deriv_const (zh k) _

/-- Coordinate partial derivative from a Fréchet derivative on `Fin κ → ℝ`. -/
theorem deriv_update_eq_fderiv_single {κ : ℕ} {F : (Fin κ → ℝ) → ℝ}
    {F' : StrongDual ℝ (Fin κ → ℝ)} {x : Fin κ → ℝ} (hF : HasFDerivAt F F' x) (q : Fin κ) :
    deriv (fun t ↦ F (Function.update x q t)) (x q) = F' (Pi.single q (1 : ℝ)) := by
  let φ : ℝ → Fin κ → ℝ := fun t ↦ Function.update x q t
  have hφ : HasDerivAt φ (Pi.single q (1 : ℝ)) (x q) := by
    rw [hasDerivAt_pi]
    intro i
    by_cases hi : i = q
    · subst hi
      simp only [φ, Function.update_self, Pi.single_eq_same]
      exact hasDerivAt_id (x i)
    · simp only [φ, Function.update_of_ne hi, Pi.single_eq_of_ne hi]
      exact hasDerivAt_const (x q) (x i)
  have hφ0 : x = φ (x q) := (Function.update_eq_self q x).symm
  have hcomp : HasDerivAt (fun t ↦ F (φ t)) (F' (Pi.single q (1 : ℝ))) (x q) :=
    hF.comp_hasDerivAt_of_eq (x q) hφ hφ0
  exact hcomp.deriv

/-- Chain rule for zonal reserve aggregation `Z *ᵥ h`: differentiating `f(..., Z *ᵥ h, ...)` with
respect to generator `j`'s reserve `h j` equals `\nabla_{(Z h)_{zoneOfGen j}} f`. -/
theorem deriv_zoneMat_mulVec_update {Z : Matrix (Fin z) (Fin m) ℝ}
    {zoneOfGen : Fin m → Fin z} (hZ : IsZoneMatrix Z zoneOfGen)
    (f : (Fin m → ℝ) → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ) → (Fin z → ℝ) → (Fin n → ℝ) →
      Fin ρ → ℝ)
    (g : Fin m → ℝ) (d : Fin n → ℝ) (r : Fin m → ℝ) (l : Fin n → ℝ)
    (h : Fin m → ℝ) (p : Fin n → ℝ) (rIdx : Fin ρ)
    (hdiff : DifferentiableAt ℝ (fun zh' ↦ f g d r l zh' p rIdx) (Z *ᵥ h)) (j : Fin m) :
    deriv (fun t ↦ f g d r l (Z *ᵥ Function.update h j t) p rIdx) (h j) =
      partialZH f g d r l (Z *ᵥ h) p rIdx (zoneOfGen j) := by
  classical
  let F : (Fin z → ℝ) → ℝ := fun zh' ↦ f g d r l zh' p rIdx
  let φ : ℝ → Fin z → ℝ := fun t ↦
    Function.update (Z *ᵥ h) (zoneOfGen j) ((Z *ᵥ h) (zoneOfGen j) + (t - h j))
  have hφ : HasDerivAt φ (Pi.single (zoneOfGen j) (1 : ℝ)) (h j) := by
    rw [hasDerivAt_pi]
    intro k
    by_cases hk : k = zoneOfGen j
    · subst hk
      simp only [φ, Function.update_self, Pi.single_eq_same]
      simpa using ((hasDerivAt_id (h j)).sub_const (h j)).const_add ((Z *ᵥ h) (zoneOfGen j))
    · simp only [φ, Function.update_of_ne hk, Pi.single_eq_of_ne hk]
      exact hasDerivAt_const (h j) ((Z *ᵥ h) k)
  have hφ0 : Z *ᵥ h = φ (h j) := by
    simp [φ, Function.update_eq_self]
  have hcomp : HasDerivAt (fun t ↦ F (φ t))
      (fderiv ℝ F (Z *ᵥ h) (Pi.single (zoneOfGen j) (1 : ℝ))) (h j) :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (h j) hφ hφ0
  have heq : (fun t ↦ f g d r l (Z *ᵥ Function.update h j t) p rIdx) = fun t ↦ F (φ t) := by
    ext t
    rw [hZ.mulVec_update h j t]
  rw [heq, hcomp.deriv, partialZH_def]
  exact (deriv_update_eq_fderiv_single hdiff.hasFDerivAt (zoneOfGen j)).symm

/-- First-order convex subgradient inequality on `ℝ × ℝ`: if `C : ℝ → ℝ → ℝ` is jointly convex
and differentiable at `(g₀, r₀)`, then for all `(g, r)`,
`C g₀ r₀ + partialCostG C g₀ r₀ * (g - g₀) + partialCostR C g₀ r₀ * (r - r₀) ≤ C g r`. -/
theorem convexOn_subgradient_le (C : ℝ → ℝ → ℝ)
    (hconv : ConvexOn ℝ Set.univ (fun gr : ℝ × ℝ ↦ C gr.1 gr.2))
    {g₀ r₀ : ℝ}
    (hdiff : DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ C gr.1 gr.2) (g₀, r₀))
    (g r : ℝ) :
    C g₀ r₀ + partialCostG C g₀ r₀ * (g - g₀) + partialCostR C g₀ r₀ * (r - r₀) ≤ C g r := by
  let φ : ℝ × ℝ → ℝ := fun gr ↦ C gr.1 gr.2
  let v : ℝ × ℝ := (g - g₀, r - r₀)
  let ψ : ℝ → ℝ := fun t ↦ φ ((g₀, r₀) + t • v)
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    have hg0 : g₀ = a * g₀ + b * g₀ := by rw [← add_mul, hab, one_mul]
    have hr0 : r₀ = a * r₀ + b * r₀ := by rw [← add_mul, hab, one_mul]
    have hpt : (g₀, r₀) + (a * t₁ + b * t₂) • v =
        a • ((g₀, r₀) + t₁ • v) + b • ((g₀, r₀) + t₂ • v) := by
      ext <;> dsimp [v] <;> linarith
    simp only [ψ, smul_eq_mul, hpt]
    exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hline : HasDerivAt (fun t : ℝ ↦ (g₀, r₀) + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (g₀, r₀)
  have hline0 : (g₀, r₀) = (g₀, r₀) + (0 : ℝ) • v := by simp
  have hψ' : HasDerivAt ψ (fderiv ℝ φ (g₀, r₀) v) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hline0
  have hslope := hψ_conv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hψ'
  rw [slope_def_field, sub_zero, div_one] at hslope
  have hψ0 : ψ 0 = C g₀ r₀ := by simp [ψ, φ]
  have hψ1 : ψ 1 = C g r := by simp [ψ, φ, v]
  have hgline : HasDerivAt (fun t : ℝ ↦ (t, r₀)) ((1 : ℝ), (0 : ℝ)) g₀ :=
    (hasDerivAt_id g₀).prodMk (hasDerivAt_const g₀ r₀)
  have hrline : HasDerivAt (fun t : ℝ ↦ (g₀, t)) ((0 : ℝ), (1 : ℝ)) r₀ :=
    (hasDerivAt_const r₀ g₀).prodMk (hasDerivAt_id r₀)
  have hgderiv : partialCostG C g₀ r₀ = fderiv ℝ φ (g₀, r₀) (1, 0) := by
    rw [partialCostG_def]
    exact (hdiff.hasFDerivAt.comp_hasDerivAt g₀ hgline).deriv
  have hrderiv : partialCostR C g₀ r₀ = fderiv ℝ φ (g₀, r₀) (0, 1) := by
    rw [partialCostR_def]
    exact (hdiff.hasFDerivAt.comp_hasDerivAt r₀ hrline).deriv
  have hv_decomp : v = (g - g₀) • ((1 : ℝ), (0 : ℝ)) + (r - r₀) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [v]
  have hfderiv_v : fderiv ℝ φ (g₀, r₀) v =
      partialCostG C g₀ r₀ * (g - g₀) + partialCostR C g₀ r₀ * (r - r₀) := by
    rw [hv_decomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hgderiv, ← hrderiv]
    ring
  linarith [hslope, hψ0, hψ1, hfderiv_v]

end PartialDerivatives

/-! ### 2. TSC-OPF KKT Conditions -/

/-- Lagrange multipliers and Clarke reserve-branch weights for a TSC-OPF KKT point
(`(g⋆, r⋆, h⋆, p⋆, q⋆; λ⋆, μ⋆, γ⋆)` together with generator private constraint multipliers). -/
@[ext]
structure TscOpfKktMultipliers (n m ρ : ℕ) where
  /-- Nodal real-power balance multipliers `λ ∈ ℝ^n`. -/
  lambda : Fin n → ℝ
  /-- Nodal reactive-power balance multipliers `μ ∈ ℝ^n`. -/
  mu : Fin n → ℝ
  /-- Stability constraint inequality multipliers `γ ∈ ℝ^ρ`. -/
  gamma : Fin ρ → ℝ
  /-- Lower real-generation limit multipliers `\underline{\eta}_{g,j}` for `g_j ≥ \underline{g}_j`.
  -/
  gLower : Fin m → ℝ
  /-- Upper real-generation limit multipliers `\bar{\eta}_{g,j}` for `g_j ≤ \bar{g}_j`. -/
  gUpper : Fin m → ℝ
  /-- Lower reactive-generation limit multipliers `\underline{\eta}_{r,j}` for
  `r_j ≥ \underline{r}_j`. -/
  rLower : Fin m → ℝ
  /-- Upper reactive-generation limit multipliers `\bar{\eta}_{r,j}` for `r_j ≤ \bar{r}_j`. -/
  rUpper : Fin m → ℝ
  /-- Lower reserve nonnegativity multipliers `\underline{\eta}_{h,j}` for `h_j ≥ 0`. -/
  hLower : Fin m → ℝ
  /-- Equality multipliers `\nu_j` for the reserve equation `h_j = min(\bar{h}_j, \bar{g}_j - g_j)`.
  -/
  hEq : Fin m → ℝ
  /-- Clarke generalized gradient weight `θ_j ∈ [0, 1]` on the headroom branch of
  `min(\bar{h}_j, \bar{g}_j - g_j)` (`0` when `h̄_j < ḡ_j - g_j`, `1` when `ḡ_j - g_j < h̄_j`). -/
  clarkeWeight : Fin m → ℝ

/-- Karush–Kuhn–Tucker optimality conditions for the TSC-OPF problem
(Section II-A Eq. (1)) at primal point `(g, r, h, p, q)` and multipliers `mult`. -/
def IsTscOpfKktPoint {n m z ρ : ℕ} (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) (mult : TscOpfKktMultipliers n m ρ) : Prop :=
  prob.IsTscOpfFeasible g r h p q ∧
  (∀ rIdx : Fin ρ, 0 ≤ mult.gamma rIdx) ∧
  (∀ j : Fin m,
    0 ≤ mult.gLower j ∧ 0 ≤ mult.gUpper j ∧
    0 ≤ mult.rLower j ∧ 0 ≤ mult.rUpper j ∧ 0 ≤ mult.hLower j) ∧
  (∀ j : Fin m,
    0 ≤ mult.clarkeWeight j ∧ mult.clarkeWeight j ≤ 1 ∧
    ((prob.units j).hMax < (prob.units j).gMax - g j → mult.clarkeWeight j = 0) ∧
    ((prob.units j).gMax - g j < (prob.units j).hMax → mult.clarkeWeight j = 1)) ∧
  (∀ rIdx : Fin ρ,
    mult.gamma rIdx *
      (prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx -
        prob.threshold rIdx) = 0) ∧
  (∀ j : Fin m,
    mult.gLower j * (g j - (prob.units j).gMin) = 0 ∧
    mult.gUpper j * ((prob.units j).gMax - g j) = 0 ∧
    mult.rLower j * (r j - (prob.units j).rMin) = 0 ∧
    mult.rUpper j * ((prob.units j).rMax - r j) = 0 ∧
    mult.hLower j * h j = 0) ∧
  (∀ j : Fin m,
    partialCostG (prob.units j).cost (g j) (r j) -
      (prob.genBusMatᵀ *ᵥ mult.lambda) j -
      (∑ rIdx : Fin ρ,
        mult.gamma rIdx *
          partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j) -
      mult.gLower j + mult.gUpper j - mult.hEq j * mult.clarkeWeight j = 0) ∧
  (∀ j : Fin m,
    partialCostR (prob.units j).cost (g j) (r j) -
      (prob.genBusMatᵀ *ᵥ mult.mu) j -
      (∑ rIdx : Fin ρ,
        mult.gamma rIdx *
          partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j) -
      mult.rLower j + mult.rUpper j = 0) ∧
  (∀ j : Fin m,
    -(∑ rIdx : Fin ρ,
        mult.gamma rIdx *
          deriv (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
            (prob.zoneMat *ᵥ Function.update h j t) p rIdx) (h j)) -
      mult.hLower j - mult.hEq j = 0) ∧
  (∀ j : Fin m,
    DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j)) ∧
  (∀ (rIdx : Fin ρ) (j : Fin m),
    DifferentiableAt ℝ
      (fun t ↦ prob.stabilityMap (Function.update g j t) prob.pLoad r prob.qLoad
        (prob.zoneMat *ᵥ h) p rIdx) (g j)) ∧
  (∀ (rIdx : Fin ρ) (j : Fin m),
    DifferentiableAt ℝ
      (fun t ↦ prob.stabilityMap g prob.pLoad (Function.update r j t) prob.qLoad
        (prob.zoneMat *ᵥ h) p rIdx) (r j)) ∧
  (∀ (rIdx : Fin ρ) (j : Fin m),
    DifferentiableAt ℝ
      (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
        (prob.zoneMat *ᵥ Function.update h j t) p rIdx) (h j))

/-- Definitional unfolding of `IsTscOpfKktPoint`. -/
theorem isTscOpfKktPoint_def {n m z ρ : ℕ} (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) (mult : TscOpfKktMultipliers n m ρ) :
    IsTscOpfKktPoint prob g r h p q mult =
      (prob.IsTscOpfFeasible g r h p q ∧
       (∀ rIdx : Fin ρ, 0 ≤ mult.gamma rIdx) ∧
       (∀ j : Fin m,
         0 ≤ mult.gLower j ∧ 0 ≤ mult.gUpper j ∧
         0 ≤ mult.rLower j ∧ 0 ≤ mult.rUpper j ∧ 0 ≤ mult.hLower j) ∧
       (∀ j : Fin m,
         0 ≤ mult.clarkeWeight j ∧ mult.clarkeWeight j ≤ 1 ∧
         ((prob.units j).hMax < (prob.units j).gMax - g j → mult.clarkeWeight j = 0) ∧
         ((prob.units j).gMax - g j < (prob.units j).hMax → mult.clarkeWeight j = 1)) ∧
       (∀ rIdx : Fin ρ,
         mult.gamma rIdx *
           (prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx -
             prob.threshold rIdx) = 0) ∧
       (∀ j : Fin m,
         mult.gLower j * (g j - (prob.units j).gMin) = 0 ∧
         mult.gUpper j * ((prob.units j).gMax - g j) = 0 ∧
         mult.rLower j * (r j - (prob.units j).rMin) = 0 ∧
         mult.rUpper j * ((prob.units j).rMax - r j) = 0 ∧
         mult.hLower j * h j = 0) ∧
       (∀ j : Fin m,
         partialCostG (prob.units j).cost (g j) (r j) -
           (prob.genBusMatᵀ *ᵥ mult.lambda) j -
           (∑ rIdx : Fin ρ,
             mult.gamma rIdx *
               partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j) -
           mult.gLower j + mult.gUpper j - mult.hEq j * mult.clarkeWeight j = 0) ∧
       (∀ j : Fin m,
         partialCostR (prob.units j).cost (g j) (r j) -
           (prob.genBusMatᵀ *ᵥ mult.mu) j -
           (∑ rIdx : Fin ρ,
             mult.gamma rIdx *
               partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j) -
           mult.rLower j + mult.rUpper j = 0) ∧
       (∀ j : Fin m,
         -(∑ rIdx : Fin ρ,
             mult.gamma rIdx *
               deriv (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
                 (prob.zoneMat *ᵥ Function.update h j t) p rIdx) (h j)) -
           mult.hLower j - mult.hEq j = 0) ∧
       (∀ j : Fin m,
         DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j)) ∧
       (∀ (rIdx : Fin ρ) (j : Fin m),
         DifferentiableAt ℝ
           (fun t ↦ prob.stabilityMap (Function.update g j t) prob.pLoad r prob.qLoad
             (prob.zoneMat *ᵥ h) p rIdx) (g j)) ∧
       (∀ (rIdx : Fin ρ) (j : Fin m),
         DifferentiableAt ℝ
           (fun t ↦ prob.stabilityMap g prob.pLoad (Function.update r j t) prob.qLoad
             (prob.zoneMat *ᵥ h) p rIdx) (r j)) ∧
       (∀ (rIdx : Fin ρ) (j : Fin m),
         DifferentiableAt ℝ
           (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
             (prob.zoneMat *ᵥ Function.update h j t) p rIdx) (h j)))  := by rfl

/-- Smooth equality/inequality representation of the transmission feasible set
`\mathcal{T} = { (p, q) | ∃ u, eqCon p q u = 0 ∧ ineqCon p q u ≥ 0 }`. -/
@[ext]
structure SmoothTransmissionSpec (n nAux nEq nIneq : ℕ) where
  /-- Transmission equality constraints `eqCon k p q u = 0`. -/
  eqCon : Fin nEq → (Fin n → ℝ) → (Fin n → ℝ) → (Fin nAux → ℝ) → ℝ
  /-- Transmission inequality constraints `0 ≤ ineqCon l p q u`. -/
  ineqCon : Fin nIneq → (Fin n → ℝ) → (Fin n → ℝ) → (Fin nAux → ℝ) → ℝ

namespace SmoothTransmissionSpec

variable {n nAux nEq nIneq : ℕ}

/-- Feasible `(p, q)` projection of a `SmoothTransmissionSpec`. -/
def feasibleSet (spec : SmoothTransmissionSpec n nAux nEq nIneq) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {pq | ∃ u : Fin nAux → ℝ,
    (∀ k : Fin nEq, spec.eqCon k pq.1 pq.2 u = 0) ∧
    (∀ l : Fin nIneq, 0 ≤ spec.ineqCon l pq.1 pq.2 u)}

/-- Definitional unfolding of `SmoothTransmissionSpec.feasibleSet`. -/
theorem feasibleSet_def (spec : SmoothTransmissionSpec n nAux nEq nIneq) :
    spec.feasibleSet =
      {pq | ∃ u : Fin nAux → ℝ,
        (∀ k : Fin nEq, spec.eqCon k pq.1 pq.2 u = 0) ∧
        (∀ l : Fin nIneq, 0 ≤ spec.ineqCon l pq.1 pq.2 u)}  := by rfl

end SmoothTransmissionSpec

/-- Canonical smooth transmission specification for `PolarAcGrid n` with auxiliary voltage
variables `u = (v, θ) ∈ ℝ^n × ℝ^n`, `2n` AC power-flow equalities, `2n` voltage-bound
inequalities, and `4 * grid.branches.length` branch thermal and angle-difference inequalities. -/
noncomputable def polarAcTransmissionSpec {n : ℕ} (grid : PolarAcGrid n) :
    SmoothTransmissionSpec n (n + n) (n + n)
      ((n + n) +
        (grid.branches.length + grid.branches.length +
          (grid.branches.length + grid.branches.length))) where
  eqCon k p q u :=
    let v : Fin n → ℝ := fun i ↦ u (Fin.castAdd n i)
    let θ : Fin n → ℝ := fun i ↦ u (Fin.natAdd n i)
    match Fin.addCases (fun i ↦ p i - polarAcRealInjection grid v θ i)
      (fun i ↦ q i - polarAcReactiveInjection grid v θ i) k with
    | val => val
  ineqCon l _ _ u :=
    let v : Fin n → ℝ := fun i ↦ u (Fin.castAdd n i)
    let θ : Fin n → ℝ := fun i ↦ u (Fin.natAdd n i)
    Fin.addCases
      (Fin.addCases (fun i ↦ v i - grid.vMin i) (fun i ↦ grid.vMax i - v i))
      (Fin.addCases
        (Fin.addCases
          (fun b ↦ (grid.branches[b]).sMax ^ 2 -
            ((polarAcBranchFromReal (grid.branches[b]) v θ) ^ 2 +
             (polarAcBranchFromReactive (grid.branches[b]) v θ) ^ 2))
          (fun b ↦ (grid.branches[b]).sMax ^ 2 -
            ((polarAcBranchToReal (grid.branches[b]) v θ) ^ 2 +
             (polarAcBranchToReactive (grid.branches[b]) v θ) ^ 2)))
        (Fin.addCases
          (fun b ↦ (θ (grid.branches[b]).fromBus - θ (grid.branches[b]).toBus) -
            (grid.branches[b]).dThetaMin)
          (fun b ↦ (grid.branches[b]).dThetaMax -
            (θ (grid.branches[b]).fromBus - θ (grid.branches[b]).toBus))))
      l

/-- Definitional unfolding of `polarAcTransmissionSpec`. -/
theorem polarAcTransmissionSpec_def {n : ℕ} (grid : PolarAcGrid n) :
    polarAcTransmissionSpec grid =
      { eqCon := fun k p q u ↦
          let v : Fin n → ℝ := fun i ↦ u (Fin.castAdd n i)
          let θ : Fin n → ℝ := fun i ↦ u (Fin.natAdd n i)
          match Fin.addCases (fun i ↦ p i - polarAcRealInjection grid v θ i)
            (fun i ↦ q i - polarAcReactiveInjection grid v θ i) k with
          | val => val
        ineqCon := fun l _ _ u ↦
          let v : Fin n → ℝ := fun i ↦ u (Fin.castAdd n i)
          let θ : Fin n → ℝ := fun i ↦ u (Fin.natAdd n i)
          Fin.addCases
            (Fin.addCases (fun i ↦ v i - grid.vMin i) (fun i ↦ grid.vMax i - v i))
            (Fin.addCases
              (Fin.addCases
                (fun b ↦ (grid.branches[b]).sMax ^ 2 -
                  ((polarAcBranchFromReal (grid.branches[b]) v θ) ^ 2 +
                   (polarAcBranchFromReactive (grid.branches[b]) v θ) ^ 2))
                (fun b ↦ (grid.branches[b]).sMax ^ 2 -
                  ((polarAcBranchToReal (grid.branches[b]) v θ) ^ 2 +
                   (polarAcBranchToReactive (grid.branches[b]) v θ) ^ 2)))
              (Fin.addCases
                (fun b ↦ (θ (grid.branches[b]).fromBus - θ (grid.branches[b]).toBus) -
                  (grid.branches[b]).dThetaMin)
                (fun b ↦ (grid.branches[b]).dThetaMax -
                  (θ (grid.branches[b]).fromBus - θ (grid.branches[b]).toBus))))
            l } := by rfl

/-- Value of `(polarAcTransmissionSpec grid).eqCon` on the bus real-power balance constraint
of bus `i`. -/
theorem polarAcTransmissionSpec_eqCon_left {n : ℕ} (grid : PolarAcGrid n) (i : Fin n)
    (p q : Fin n → ℝ) (u : Fin (n + n) → ℝ) :
    (polarAcTransmissionSpec grid).eqCon (Fin.castAdd n i) p q u =
      p i - polarAcRealInjection grid (fun j ↦ u (Fin.castAdd n j))
        (fun j ↦ u (Fin.natAdd n j)) i := by
  dsimp only [polarAcTransmissionSpec]
  exact Fin.addCases_left (motive := fun _ ↦ ℝ)
    (left := fun j ↦ p j - polarAcRealInjection grid
      (fun k ↦ u (Fin.castAdd n k)) (fun k ↦ u (Fin.natAdd n k)) j) i

/-- Value of `(polarAcTransmissionSpec grid).eqCon` on the bus reactive-power balance
constraint of bus `i`. -/
theorem polarAcTransmissionSpec_eqCon_right {n : ℕ} (grid : PolarAcGrid n) (i : Fin n)
    (p q : Fin n → ℝ) (u : Fin (n + n) → ℝ) :
    (polarAcTransmissionSpec grid).eqCon (Fin.natAdd n i) p q u =
      q i - polarAcReactiveInjection grid (fun j ↦ u (Fin.castAdd n j))
        (fun j ↦ u (Fin.natAdd n j)) i := by
  dsimp only [polarAcTransmissionSpec]
  exact Fin.addCases_right (motive := fun _ ↦ ℝ)
    (right := fun j ↦ q j - polarAcReactiveInjection grid
      (fun k ↦ u (Fin.castAdd n k)) (fun k ↦ u (Fin.natAdd n k)) j) i

/-- Value of `(polarAcTransmissionSpec grid).ineqCon` on the lower voltage bound constraint of
bus `i`. -/
theorem polarAcTransmissionSpec_ineqCon_vMin {n : ℕ} (grid : PolarAcGrid n) (i : Fin n)
    (p q : Fin n → ℝ) (u : Fin (n + n) → ℝ) :
    (polarAcTransmissionSpec grid).ineqCon
        (Fin.castAdd
          (grid.branches.length + grid.branches.length +
            (grid.branches.length + grid.branches.length))
          (Fin.castAdd n i)) p q u =
      u (Fin.castAdd n i) - grid.vMin i := by
  dsimp only [polarAcTransmissionSpec]
  rw [Fin.addCases_left]
  exact Fin.addCases_left (motive := fun _ ↦ ℝ)
    (left := fun j ↦ u (Fin.castAdd n j) - grid.vMin j) i

/-- Value of `(polarAcTransmissionSpec grid).ineqCon` on the upper voltage bound constraint of
bus `i`. -/
theorem polarAcTransmissionSpec_ineqCon_vMax {n : ℕ} (grid : PolarAcGrid n) (i : Fin n)
    (p q : Fin n → ℝ) (u : Fin (n + n) → ℝ) :
    (polarAcTransmissionSpec grid).ineqCon
        (Fin.castAdd
          (grid.branches.length + grid.branches.length +
            (grid.branches.length + grid.branches.length))
          (Fin.natAdd n i)) p q u =
      grid.vMax i - u (Fin.castAdd n i) := by
  dsimp only [polarAcTransmissionSpec]
  rw [Fin.addCases_left]
  exact Fin.addCases_right (motive := fun _ ↦ ℝ)
    (right := fun j ↦ grid.vMax j - u (Fin.castAdd n j)) i

/-- The feasible set of `polarAcTransmissionSpec grid` coincides with `polarAcTransmissionSet grid`.
-/
theorem feasibleSet_polarAcTransmissionSpec {n : ℕ} (grid : PolarAcGrid n) :
    (polarAcTransmissionSpec grid).feasibleSet = polarAcTransmissionSet grid := by
  ext ⟨p, q⟩
  rw [SmoothTransmissionSpec.feasibleSet_def, mem_polarAcTransmissionSet_iff]
  simp only [Set.mem_ofPred_eq, polarAcTransmissionSpec]
  constructor
  · rintro ⟨u, heq, hineq⟩
    refine ⟨fun i ↦ u (Fin.castAdd n i), fun i ↦ u (Fin.natAdd n i),
      fun i ↦ ?_, fun b ↦ ?_, ?_, ?_⟩
    · have h1 := hineq (Fin.castAdd _ (Fin.castAdd n i))
      have h2 := hineq (Fin.castAdd _ (Fin.natAdd n i))
      rw [Fin.addCases_left, Fin.addCases_left] at h1
      rw [Fin.addCases_left, Fin.addCases_right] at h2
      exact ⟨sub_nonneg.mp h1, sub_nonneg.mp h2⟩
    · have h1 := hineq (Fin.natAdd _ (Fin.castAdd _ (Fin.castAdd _ b)))
      have h2 := hineq (Fin.natAdd _ (Fin.castAdd _ (Fin.natAdd _ b)))
      have h3 := hineq (Fin.natAdd _ (Fin.natAdd _ (Fin.castAdd _ b)))
      have h4 := hineq (Fin.natAdd _ (Fin.natAdd _ (Fin.natAdd _ b)))
      rw [Fin.addCases_right, Fin.addCases_left, Fin.addCases_left] at h1
      rw [Fin.addCases_right, Fin.addCases_left, Fin.addCases_right] at h2
      rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_left] at h3
      rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right] at h4
      exact ⟨sub_nonneg.mp h1, sub_nonneg.mp h2, sub_nonneg.mp h3, sub_nonneg.mp h4⟩
    · ext i
      have h1 := heq (Fin.castAdd n i)
      rw [Fin.addCases_left] at h1
      exact sub_eq_zero.mp h1
    · ext i
      have h2 := heq (Fin.natAdd n i)
      rw [Fin.addCases_right] at h2
      exact sub_eq_zero.mp h2
  · rintro ⟨v, θ, hv, hbr, hp, hq⟩
    have hcomp : (fun j : Fin n ↦ Fin.append v θ (Fin.castAdd n j)) = v :=
      funext (Fin.append_left v θ)
    have hcompθ : (fun j : Fin n ↦ Fin.append v θ (Fin.natAdd n j)) = θ :=
      funext (Fin.append_right v θ)
    refine ⟨Fin.append v θ, fun k ↦ ?_, fun l ↦ ?_⟩
    · induction k using Fin.addCases with
      | left i =>
        rw [Fin.addCases_left, hcomp, hcompθ, hp, sub_self]
      | right i =>
        rw [Fin.addCases_right, hcomp, hcompθ, hq, sub_self]
    · induction l using Fin.addCases with
      | left l_v =>
        rw [Fin.addCases_left]
        induction l_v using Fin.addCases with
        | left i =>
          rw [Fin.addCases_left, Fin.append_left]
          exact sub_nonneg.mpr (hv i).1
        | right i =>
          rw [Fin.addCases_right, Fin.append_left]
          exact sub_nonneg.mpr (hv i).2
      | right l_br =>
        rw [Fin.addCases_right]
        induction l_br using Fin.addCases with
        | left l_s =>
          rw [Fin.addCases_left]
          induction l_s using Fin.addCases with
          | left b =>
            rw [Fin.addCases_left, hcomp, hcompθ]
            exact sub_nonneg.mpr (hbr b).1
          | right b =>
            rw [Fin.addCases_right, hcomp, hcompθ]
            exact sub_nonneg.mpr (hbr b).2.1
        | right l_ang =>
          rw [Fin.addCases_right]
          induction l_ang using Fin.addCases with
          | left b =>
            rw [Fin.addCases_left, Fin.append_right, Fin.append_right]
            exact sub_nonneg.mpr (hbr b).2.2.1
          | right b =>
            rw [Fin.addCases_right, Fin.append_right, Fin.append_right]
            exact sub_nonneg.mpr (hbr b).2.2.2

/-- Full smooth-transmission KKT conditions for TSC-OPF when `prob.transmissionSet` is given by
a `SmoothTransmissionSpec`, adding the exact transmission multipliers `tauEq` and `tauIneq` and
stationarity with respect to `(p, q, u)`. -/
def IsSmoothTscOpfKktPoint {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) (u : Fin nAux → ℝ)
    (mult : TscOpfKktMultipliers n m ρ) (tauEq : Fin nEq → ℝ) (tauIneq : Fin nIneq → ℝ) : Prop :=
  IsTscOpfKktPoint prob g r h p q mult ∧
  (∀ k : Fin nEq, trans.eqCon k p q u = 0) ∧
  (∀ l : Fin nIneq, 0 ≤ trans.ineqCon l p q u ∧ 0 ≤ tauIneq l ∧
    tauIneq l * trans.ineqCon l p q u = 0) ∧
  (∀ i : Fin n,
    mult.lambda i -
      (∑ rIdx : Fin ρ,
        mult.gamma rIdx *
          partialP prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx i) -
      (∑ k : Fin nEq, tauEq k * deriv (fun t ↦ trans.eqCon k (Function.update p i t) q u) (p i)) -
      (∑ l : Fin nIneq,
        tauIneq l * deriv (fun t ↦ trans.ineqCon l (Function.update p i t) q u) (p i)) = 0) ∧
  (∀ i : Fin n,
    mult.mu i -
      (∑ k : Fin nEq, tauEq k * deriv (fun t ↦ trans.eqCon k p (Function.update q i t) u) (q i)) -
      (∑ l : Fin nIneq,
        tauIneq l * deriv (fun t ↦ trans.ineqCon l p (Function.update q i t) u) (q i)) = 0) ∧
  (∀ s : Fin nAux,
    -(∑ k : Fin nEq, tauEq k * deriv (fun t ↦ trans.eqCon k p q (Function.update u s t)) (u s)) -
      (∑ l : Fin nIneq,
        tauIneq l * deriv (fun t ↦ trans.ineqCon l p q (Function.update u s t)) (u s)) = 0) ∧
  (∀ (rIdx : Fin ρ) (i : Fin n),
    DifferentiableAt ℝ
      (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h)
        (Function.update p i t) rIdx) (p i)) ∧
  (∀ (k : Fin nEq) (i : Fin n),
    DifferentiableAt ℝ (fun t ↦ trans.eqCon k (Function.update p i t) q u) (p i)) ∧
  (∀ (l : Fin nIneq) (i : Fin n),
    DifferentiableAt ℝ (fun t ↦ trans.ineqCon l (Function.update p i t) q u) (p i)) ∧
  (∀ (k : Fin nEq) (i : Fin n),
    DifferentiableAt ℝ (fun t ↦ trans.eqCon k p (Function.update q i t) u) (q i)) ∧
  (∀ (l : Fin nIneq) (i : Fin n),
    DifferentiableAt ℝ (fun t ↦ trans.ineqCon l p (Function.update q i t) u) (q i)) ∧
  (∀ (k : Fin nEq) (s : Fin nAux),
    DifferentiableAt ℝ (fun t ↦ trans.eqCon k p q (Function.update u s t)) (u s)) ∧
  (∀ (l : Fin nIneq) (s : Fin nAux),
    DifferentiableAt ℝ (fun t ↦ trans.ineqCon l p q (Function.update u s t)) (u s))

/-- Definitional unfolding of `IsSmoothTscOpfKktPoint`. -/
theorem isSmoothTscOpfKktPoint_def {n m z ρ nAux nEq nIneq : ℕ}
    (prob : TscOpfProblem n m z ρ) (trans : SmoothTransmissionSpec n nAux nEq nIneq)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) (u : Fin nAux → ℝ)
    (mult : TscOpfKktMultipliers n m ρ) (tauEq : Fin nEq → ℝ) (tauIneq : Fin nIneq → ℝ) :
    IsSmoothTscOpfKktPoint prob trans g r h p q u mult tauEq tauIneq =
      (IsTscOpfKktPoint prob g r h p q mult ∧
       (∀ k : Fin nEq, trans.eqCon k p q u = 0) ∧
       (∀ l : Fin nIneq, 0 ≤ trans.ineqCon l p q u ∧ 0 ≤ tauIneq l ∧
         tauIneq l * trans.ineqCon l p q u = 0) ∧
       (∀ i : Fin n,
         mult.lambda i -
           (∑ rIdx : Fin ρ,
             mult.gamma rIdx *
               partialP prob.stabilityMap g prob.pLoad r prob.qLoad
                 (prob.zoneMat *ᵥ h) p rIdx i) -
           (∑ k : Fin nEq,
             tauEq k * deriv (fun t ↦ trans.eqCon k (Function.update p i t) q u) (p i)) -
           (∑ l : Fin nIneq,
             tauIneq l *
               deriv (fun t ↦ trans.ineqCon l (Function.update p i t) q u) (p i)) = 0) ∧
       (∀ i : Fin n,
         mult.mu i -
           (∑ k : Fin nEq,
             tauEq k * deriv (fun t ↦ trans.eqCon k p (Function.update q i t) u) (q i)) -
           (∑ l : Fin nIneq,
             tauIneq l *
               deriv (fun t ↦ trans.ineqCon l p (Function.update q i t) u) (q i)) = 0) ∧
       (∀ s : Fin nAux,
         -(∑ k : Fin nEq,
             tauEq k * deriv (fun t ↦ trans.eqCon k p q (Function.update u s t)) (u s)) -
           (∑ l : Fin nIneq,
             tauIneq l *
               deriv (fun t ↦ trans.ineqCon l p q (Function.update u s t)) (u s)) = 0) ∧
       (∀ (rIdx : Fin ρ) (i : Fin n),
         DifferentiableAt ℝ
           (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h)
             (Function.update p i t) rIdx) (p i)) ∧
       (∀ (k : Fin nEq) (i : Fin n),
         DifferentiableAt ℝ (fun t ↦ trans.eqCon k (Function.update p i t) q u) (p i)) ∧
       (∀ (l : Fin nIneq) (i : Fin n),
         DifferentiableAt ℝ (fun t ↦ trans.ineqCon l (Function.update p i t) q u) (p i)) ∧
       (∀ (k : Fin nEq) (i : Fin n),
         DifferentiableAt ℝ (fun t ↦ trans.eqCon k p (Function.update q i t) u) (q i)) ∧
       (∀ (l : Fin nIneq) (i : Fin n),
         DifferentiableAt ℝ (fun t ↦ trans.ineqCon l p (Function.update q i t) u) (q i)) ∧
       (∀ (k : Fin nEq) (s : Fin nAux),
         DifferentiableAt ℝ (fun t ↦ trans.eqCon k p q (Function.update u s t)) (u s)) ∧
       (∀ (l : Fin nIneq) (s : Fin nAux),
         DifferentiableAt ℝ (fun t ↦ trans.ineqCon l p q (Function.update u s t)) (u s))) := by rfl

/-- Every full smooth-transmission TSC-OPF KKT point projects directly to `IsTscOpfKktPoint`. -/
theorem IsSmoothTscOpfKktPoint.isTscOpfKktPoint {n m z ρ nAux nEq nIneq : ℕ}
    {prob : TscOpfProblem n m z ρ} {trans : SmoothTransmissionSpec n nAux nEq nIneq}
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ} {u : Fin nAux → ℝ}
    {mult : TscOpfKktMultipliers n m ρ} {tauEq : Fin nEq → ℝ} {tauIneq : Fin nIneq → ℝ}
    (hkkt : IsSmoothTscOpfKktPoint prob trans g r h p q u mult tauEq tauIneq) :
    IsTscOpfKktPoint prob g r h p q mult :=
  hkkt.1

/-- Reserve-free TSC-OPF KKT conditions when reserve `h` is omitted from `f` and the non-smooth
reserve equality (Section II-A Eq. (2c)) is removed. -/
def IsReserveFreeTscOpfKktPoint {n m z ρ : ℕ} (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) (mult : TscOpfKktMultipliers n m ρ) : Prop :=
  prob.IsReserveFreeTscOpfFeasible g r h p q ∧
  (∀ rIdx : Fin ρ, 0 ≤ mult.gamma rIdx) ∧
  (∀ j : Fin m,
    0 ≤ mult.gLower j ∧ 0 ≤ mult.gUpper j ∧
    0 ≤ mult.rLower j ∧ 0 ≤ mult.rUpper j ∧ 0 ≤ mult.hLower j) ∧
  (∀ rIdx : Fin ρ,
    mult.gamma rIdx *
      (prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx -
        prob.threshold rIdx) = 0) ∧
  (∀ j : Fin m,
    mult.gLower j * (g j - (prob.units j).gMin) = 0 ∧
    mult.gUpper j * ((prob.units j).gMax - g j) = 0 ∧
    mult.rLower j * (r j - (prob.units j).rMin) = 0 ∧
    mult.rUpper j * ((prob.units j).rMax - r j) = 0 ∧
    mult.hLower j * h j = 0) ∧
  (∀ j : Fin m,
    partialCostG (prob.units j).cost (g j) (r j) -
      (prob.genBusMatᵀ *ᵥ mult.lambda) j -
      (∑ rIdx : Fin ρ,
        mult.gamma rIdx *
          partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j) -
      mult.gLower j + mult.gUpper j = 0) ∧
  (∀ j : Fin m,
    partialCostR (prob.units j).cost (g j) (r j) -
      (prob.genBusMatᵀ *ᵥ mult.mu) j -
      (∑ rIdx : Fin ρ,
        mult.gamma rIdx *
          partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j) -
      mult.rLower j + mult.rUpper j = 0) ∧
  (∀ j : Fin m,
    -(∑ rIdx : Fin ρ,
        mult.gamma rIdx *
          deriv (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
            (prob.zoneMat *ᵥ Function.update h j t) p rIdx) (h j)) -
      mult.hLower j = 0) ∧
  (∀ j : Fin m,
    DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j)) ∧
  (∀ (rIdx : Fin ρ) (j : Fin m),
    DifferentiableAt ℝ
      (fun t ↦ prob.stabilityMap (Function.update g j t) prob.pLoad r prob.qLoad
        (prob.zoneMat *ᵥ h) p rIdx) (g j)) ∧
  (∀ (rIdx : Fin ρ) (j : Fin m),
    DifferentiableAt ℝ
      (fun t ↦ prob.stabilityMap g prob.pLoad (Function.update r j t) prob.qLoad
        (prob.zoneMat *ᵥ h) p rIdx) (r j)) ∧
  (∀ (rIdx : Fin ρ) (j : Fin m),
    DifferentiableAt ℝ
      (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
        (prob.zoneMat *ᵥ Function.update h j t) p rIdx) (h j))

/-- Definitional unfolding of `IsReserveFreeTscOpfKktPoint`. -/
theorem isReserveFreeTscOpfKktPoint_def {n m z ρ : ℕ} (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p q : Fin n → ℝ) (mult : TscOpfKktMultipliers n m ρ) :
    IsReserveFreeTscOpfKktPoint prob g r h p q mult =
      (prob.IsReserveFreeTscOpfFeasible g r h p q ∧
       (∀ rIdx : Fin ρ, 0 ≤ mult.gamma rIdx) ∧
       (∀ j : Fin m,
         0 ≤ mult.gLower j ∧ 0 ≤ mult.gUpper j ∧
         0 ≤ mult.rLower j ∧ 0 ≤ mult.rUpper j ∧ 0 ≤ mult.hLower j) ∧
       (∀ rIdx : Fin ρ,
         mult.gamma rIdx *
           (prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx -
             prob.threshold rIdx) = 0) ∧
       (∀ j : Fin m,
         mult.gLower j * (g j - (prob.units j).gMin) = 0 ∧
         mult.gUpper j * ((prob.units j).gMax - g j) = 0 ∧
         mult.rLower j * (r j - (prob.units j).rMin) = 0 ∧
         mult.rUpper j * ((prob.units j).rMax - r j) = 0 ∧
         mult.hLower j * h j = 0) ∧
       (∀ j : Fin m,
         partialCostG (prob.units j).cost (g j) (r j) -
           (prob.genBusMatᵀ *ᵥ mult.lambda) j -
           (∑ rIdx : Fin ρ,
             mult.gamma rIdx *
               partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j) -
           mult.gLower j + mult.gUpper j = 0) ∧
       (∀ j : Fin m,
         partialCostR (prob.units j).cost (g j) (r j) -
           (prob.genBusMatᵀ *ᵥ mult.mu) j -
           (∑ rIdx : Fin ρ,
             mult.gamma rIdx *
               partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j) -
           mult.rLower j + mult.rUpper j = 0) ∧
       (∀ j : Fin m,
         -(∑ rIdx : Fin ρ,
             mult.gamma rIdx *
               deriv (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
                 (prob.zoneMat *ᵥ Function.update h j t) p rIdx) (h j)) -
           mult.hLower j = 0) ∧
       (∀ j : Fin m,
         DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j)) ∧
       (∀ (rIdx : Fin ρ) (j : Fin m),
         DifferentiableAt ℝ
           (fun t ↦ prob.stabilityMap (Function.update g j t) prob.pLoad r prob.qLoad
             (prob.zoneMat *ᵥ h) p rIdx) (g j)) ∧
       (∀ (rIdx : Fin ρ) (j : Fin m),
         DifferentiableAt ℝ
           (fun t ↦ prob.stabilityMap g prob.pLoad (Function.update r j t) prob.qLoad
             (prob.zoneMat *ᵥ h) p rIdx) (r j)) ∧
       (∀ (rIdx : Fin ρ) (j : Fin m),
         DifferentiableAt ℝ
           (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
             (prob.zoneMat *ᵥ Function.update h j t) p rIdx) (h j))) := by rfl

/-! ### 3. Market-Clearing Generator Prices (Section III-A Eqs. (6a)–(6c)) -/

section Pricing

variable {n m z ρ : ℕ}

/-- Real-power price `\pi_j = \lambda_i^{\star} + \nabla_{g_j} f^{\star} \gamma^{\star}`
(Eq. (6a)) for generator `j` at bus `i = prob.busOf j`. -/
noncomputable def realPowerPrice (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (lambda : Fin n → ℝ) (gamma : Fin ρ → ℝ)
    (j : Fin m) : ℝ :=
  lambda (prob.busOf j) +
    ∑ rIdx : Fin ρ,
      partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j *
        gamma rIdx

/-- Definitional unfolding of `realPowerPrice`. -/
theorem realPowerPrice_def (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (lambda : Fin n → ℝ) (gamma : Fin ρ → ℝ)
    (j : Fin m) :
    realPowerPrice prob g r h p lambda gamma j =
      lambda (prob.busOf j) +
        ∑ rIdx : Fin ρ,
          partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j *
            gamma rIdx  := by rfl

/-- Reactive-power price `\sigma_j = \mu_i^{\star} + \nabla_{r_j} f^{\star} \gamma^{\star}`
(Eq. (6b)) for generator `j` at bus `i = prob.busOf j`. -/
noncomputable def reactivePowerPrice (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (mu : Fin n → ℝ) (gamma : Fin ρ → ℝ)
    (j : Fin m) : ℝ :=
  mu (prob.busOf j) +
    ∑ rIdx : Fin ρ,
      partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j *
        gamma rIdx

/-- Definitional unfolding of `reactivePowerPrice`. -/
theorem reactivePowerPrice_def (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (mu : Fin n → ℝ) (gamma : Fin ρ → ℝ)
    (j : Fin m) :
    reactivePowerPrice prob g r h p mu gamma j =
      mu (prob.busOf j) +
        ∑ rIdx : Fin ρ,
          partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j *
            gamma rIdx  := by rfl

/-- Reserve price `\alpha_j = \nabla_{Z_k h} f^{\star} \gamma^{\star}` (Eq. (6c)) for
generator `j` in zone `k = prob.zoneOfGen j`. -/
noncomputable def reservePrice (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (gamma : Fin ρ → ℝ) (j : Fin m) : ℝ :=
  ∑ rIdx : Fin ρ,
    partialZH prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx
      (prob.zoneOfGen j) * gamma rIdx

/-- Definitional unfolding of `reservePrice`. -/
theorem reservePrice_def (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (gamma : Fin ρ → ℝ) (j : Fin m) :
    reservePrice prob g r h p gamma j =
      ∑ rIdx : Fin ρ,
        partialZH prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx
          (prob.zoneOfGen j) * gamma rIdx  := by rfl

/-- Full triple of market-clearing prices `(\pi_j, \sigma_j, \alpha_j)` assigned to generator `j`
at KKT point `(g, r, h, p, q; \lambda, \mu, \gamma)`. -/
noncomputable def tscOpfGeneratorPrices (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (lambda mu : Fin n → ℝ) (gamma : Fin ρ → ℝ)
    (j : Fin m) : GeneratorPrices where
  realPrice := realPowerPrice prob g r h p lambda gamma j
  reactivePrice := reactivePowerPrice prob g r h p mu gamma j
  reservePrice := reservePrice prob g r h p gamma j

/-- Definitional unfolding of `tscOpfGeneratorPrices`. -/
theorem tscOpfGeneratorPrices_def (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (lambda mu : Fin n → ℝ) (gamma : Fin ρ → ℝ)
    (j : Fin m) :
    tscOpfGeneratorPrices prob g r h p lambda mu gamma j =
      { realPrice := realPowerPrice prob g r h p lambda gamma j
        reactivePrice := reactivePowerPrice prob g r h p mu gamma j
        reservePrice := reservePrice prob g r h p gamma j } := by rfl

@[simp, grind =]
theorem tscOpfGeneratorPrices_realPrice (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (lambda mu : Fin n → ℝ) (gamma : Fin ρ → ℝ)
    (j : Fin m) :
    (tscOpfGeneratorPrices prob g r h p lambda mu gamma j).realPrice =
      realPowerPrice prob g r h p lambda gamma j  := by rfl

@[simp, grind =]
theorem tscOpfGeneratorPrices_reactivePrice (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (lambda mu : Fin n → ℝ) (gamma : Fin ρ → ℝ)
    (j : Fin m) :
    (tscOpfGeneratorPrices prob g r h p lambda mu gamma j).reactivePrice =
      reactivePowerPrice prob g r h p mu gamma j  := by rfl

@[simp, grind =]
theorem tscOpfGeneratorPrices_reservePrice (prob : TscOpfProblem n m z ρ)
    (g r h : Fin m → ℝ) (p : Fin n → ℝ) (lambda mu : Fin n → ℝ) (gamma : Fin ρ → ℝ)
    (j : Fin m) :
    (tscOpfGeneratorPrices prob g r h p lambda mu gamma j).reservePrice =
      reservePrice prob g r h p gamma j  := by rfl

end Pricing

/-! ### 4. Two-Step Proof of Proposition 1 (Section III-B) -/

/-- Karush–Kuhn–Tucker conditions for the convex-relaxed generator profit maximization problem
over `unit.genRelaxedSet`, replacing `h_j = min(\bar{h}_j, \bar{g}_j - g_j)` with the two linear
inequalities `h_j ≤ \bar{h}_j` (multiplier `muCap ≥ 0`) and `h_j ≤ \bar{g}_j - g_j`
(multiplier `muHeadroom ≥ 0`). -/
def IsRelaxedProfitMaxKktPoint (unit : GeneratorUnit) (prices : GeneratorPrices)
    (g r h etaGL etaGU etaRL etaRU etaHL muCap muHeadroom : ℝ) : Prop :=
  (g, r, h) ∈ unit.genRelaxedSet ∧
  0 ≤ etaGL ∧ 0 ≤ etaGU ∧ 0 ≤ etaRL ∧ 0 ≤ etaRU ∧ 0 ≤ etaHL ∧
  0 ≤ muCap ∧ 0 ≤ muHeadroom ∧
  etaGL * (g - unit.gMin) = 0 ∧
  etaGU * (unit.gMax - g) = 0 ∧
  etaRL * (r - unit.rMin) = 0 ∧
  etaRU * (unit.rMax - r) = 0 ∧
  etaHL * h = 0 ∧
  muCap * (unit.hMax - h) = 0 ∧
  muHeadroom * (unit.gMax - g - h) = 0 ∧
  prices.realPrice - partialCostG unit.cost g r + etaGL - etaGU - muHeadroom = 0 ∧
  prices.reactivePrice - partialCostR unit.cost g r + etaRL - etaRU = 0 ∧
  prices.reservePrice + etaHL - muCap - muHeadroom = 0 ∧
  DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ unit.cost gr.1 gr.2) (g, r)

/-- Definitional unfolding of `IsRelaxedProfitMaxKktPoint`. -/
theorem isRelaxedProfitMaxKktPoint_def (unit : GeneratorUnit) (prices : GeneratorPrices)
    (g r h etaGL etaGU etaRL etaRU etaHL muCap muHeadroom : ℝ) :
    IsRelaxedProfitMaxKktPoint unit prices g r h
      etaGL etaGU etaRL etaRU etaHL muCap muHeadroom =
      ((g, r, h) ∈ unit.genRelaxedSet ∧
       0 ≤ etaGL ∧ 0 ≤ etaGU ∧ 0 ≤ etaRL ∧ 0 ≤ etaRU ∧ 0 ≤ etaHL ∧
       0 ≤ muCap ∧ 0 ≤ muHeadroom ∧
       etaGL * (g - unit.gMin) = 0 ∧
       etaGU * (unit.gMax - g) = 0 ∧
       etaRL * (r - unit.rMin) = 0 ∧
       etaRU * (unit.rMax - r) = 0 ∧
       etaHL * h = 0 ∧
       muCap * (unit.hMax - h) = 0 ∧
       muHeadroom * (unit.gMax - g - h) = 0 ∧
       prices.realPrice - partialCostG unit.cost g r + etaGL - etaGU - muHeadroom = 0 ∧
       prices.reactivePrice - partialCostR unit.cost g r + etaRL - etaRU = 0 ∧
       prices.reservePrice + etaHL - muCap - muHeadroom = 0 ∧
       DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ unit.cost gr.1 gr.2) (g, r)) := by rfl

/-- Step 1 of Proposition 1: under nonnegative reserve prices `0 ≤ \alpha_j`, the TSC-OPF KKT
conditions imply the KKT conditions for the convex-relaxed generator profit maximization problem
with `muCap = (1 - \theta_j)(\alpha_j + \underline{\eta}_{h,j})` and
`muHeadroom = \theta_j(\alpha_j + \underline{\eta}_{h,j})`. -/
theorem tscOpfKkt_implies_relaxedProfitMaxKkt {n m z ρ : ℕ}
    (prob : TscOpfProblem n m z ρ)
    (hM : IsGeneratorBusMatrix prob.genBusMat prob.busOf)
    (hZ : IsZoneMatrix prob.zoneMat prob.zoneOfGen)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ} {mult : TscOpfKktMultipliers n m ρ}
    (hkkt : IsTscOpfKktPoint prob g r h p q mult)
    (hzhDiff : ∀ rIdx : Fin ρ,
      DifferentiableAt ℝ (fun zh' ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p rIdx)
        (prob.zoneMat *ᵥ h))
    (j : Fin m)
    (hAlpha :
      0 ≤ (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j).reservePrice) :
    let prices := tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j
    let nuTilde := prices.reservePrice + mult.hLower j
    IsRelaxedProfitMaxKktPoint (prob.units j) prices (g j) (r j) (h j)
      (mult.gLower j) (mult.gUpper j) (mult.rLower j) (mult.rUpper j) (mult.hLower j)
      ((1 - mult.clarkeWeight j) * nuTilde) (mult.clarkeWeight j * nuTilde) := by
  obtain ⟨hfeas, _, hetaNonneg, hclarke, _, hcompl, hstatG, hstatR, hstatH,
    hcostDiff, _, _, _⟩ := hkkt
  rw [TscOpfProblem.isTscOpfFeasible_iff, TscOpfProblem.isAcOpfFeasible_iff] at hfeas
  obtain ⟨⟨_, _, hgenFeas, _⟩, _⟩ := hfeas
  obtain ⟨hgL, hgU, hrL, hrU, hhL⟩ := hetaNonneg j
  obtain ⟨hθ0, hθ1, hθZero, hθOne⟩ := hclarke j
  obtain ⟨hcGL, hcGU, hcRL, hcRU, hcHL⟩ := hcompl j
  have hmemExact := hgenFeas j
  have hmemRel : (g j, r j, h j) ∈ (prob.units j).genRelaxedSet :=
    (prob.units j).genFeasibleSet_subset_genRelaxedSet hmemExact
  rw [GeneratorUnit.mem_genFeasibleSet_iff] at hmemExact
  have hhEqMin : h j = min (prob.units j).hMax ((prob.units j).gMax - g j) := hmemExact.2.2.2.2.2
  have hchain : (∑ rIdx : Fin ρ,
      mult.gamma rIdx *
        deriv (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
          (prob.zoneMat *ᵥ Function.update h j t) p rIdx) (h j)) =
      reservePrice prob g r h p mult.gamma j := by
    rw [reservePrice_def]
    refine Finset.sum_congr rfl fun rIdx _ ↦ ?_
    rw [deriv_zoneMat_mulVec_update hZ prob.stabilityMap g prob.pLoad r prob.qLoad h p rIdx
      (hzhDiff rIdx) j, mul_comm]
  have hnuEq : -mult.hEq j =
      reservePrice prob g r h p mult.gamma j + mult.hLower j := by
    have hsH := hstatH j
    rw [hchain] at hsH
    linarith
  have hnuNonneg : 0 ≤ reservePrice prob g r h p mult.gamma j + mult.hLower j :=
    add_nonneg hAlpha hhL
  refine ⟨hmemRel, hgL, hgU, hrL, hrU, hhL,
    mul_nonneg (sub_nonneg.mpr hθ1) hnuNonneg, mul_nonneg hθ0 hnuNonneg,
    hcGL, hcGU, hcRL, hcRU, hcHL, ?_, ?_, ?_, ?_, ?_, hcostDiff j⟩
  · rcases lt_trichotomy (prob.units j).hMax ((prob.units j).gMax - g j) with hlt | heq | hgt
    · have hhCap : h j = (prob.units j).hMax := by rw [hhEqMin, min_eq_left hlt.le]
      simp [hhCap]
    · have hhCap : h j = (prob.units j).hMax := by rw [hhEqMin, min_eq_left heq.le]
      simp [hhCap]
    · have hθ : mult.clarkeWeight j = 1 := hθOne hgt
      simp [hθ]
  · rcases lt_trichotomy (prob.units j).hMax ((prob.units j).gMax - g j) with hlt | heq | hgt
    · have hθ : mult.clarkeWeight j = 0 := hθZero hlt
      simp [hθ]
    · have hhHead : h j = (prob.units j).gMax - g j := by rw [hhEqMin, min_eq_right heq.ge]
      simp [hhHead]
    · have hhHead : h j = (prob.units j).gMax - g j := by rw [hhEqMin, min_eq_right hgt.le]
      simp [hhHead]
  · have hsG := hstatG j
    rw [hM.transpose_mulVec_apply] at hsG
    have hpi : (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j).realPrice =
        mult.lambda (prob.busOf j) +
          ∑ rIdx : Fin ρ, mult.gamma rIdx *
            partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j := by
      rw [tscOpfGeneratorPrices_realPrice, realPowerPrice_def]
      congr 1
      refine Finset.sum_congr rfl fun rIdx _ ↦ mul_comm _ _
    have hprod : mult.hEq j * mult.clarkeWeight j =
        -(mult.clarkeWeight j *
          ((tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j).reservePrice +
            mult.hLower j)) := by
      rw [tscOpfGeneratorPrices_reservePrice, ← hnuEq]
      ring
    linarith
  · have hsR := hstatR j
    rw [hM.transpose_mulVec_apply] at hsR
    have hsigma :
        (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j).reactivePrice =
        mult.mu (prob.busOf j) +
          ∑ rIdx : Fin ρ, mult.gamma rIdx *
            partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j := by
      rw [tscOpfGeneratorPrices_reactivePrice, reactivePowerPrice_def]
      congr 1
      refine Finset.sum_congr rfl fun rIdx _ ↦ mul_comm _ _
    linarith
  · simp only [tscOpfGeneratorPrices_reservePrice]
    ring

/-- Step 2 of Proposition 1: any KKT point of the convex-relaxed generator profit maximization
problem with convex differentiable generation cost `unit.cost` is globally optimal over
`unit.genRelaxedSet`. -/
theorem relaxedProfitMaxKkt_implies_isRelaxedProfitMaxOptimal
    (unit : GeneratorUnit) (prices : GeneratorPrices)
    (hconv : ConvexOn ℝ Set.univ (fun gr : ℝ × ℝ ↦ unit.cost gr.1 gr.2))
    {g r h etaGL etaGU etaRL etaRU etaHL muCap muHeadroom : ℝ}
    (hdiff : DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ unit.cost gr.1 gr.2) (g, r))
    (hkkt : IsRelaxedProfitMaxKktPoint unit prices g r h
      etaGL etaGU etaRL etaRU etaHL muCap muHeadroom) :
    IsRelaxedProfitMaxOptimal unit prices (g, r, h) := by
  obtain ⟨hmem, hgL, hgU, hrL, hrU, hhL, hmu1, hmu2,
    hcGL, hcGU, hcRL, hcRU, hcHL, hcmu1, hcmu2, hsG, hsR, hsH, _⟩ := hkkt
  rw [isRelaxedProfitMaxOptimal_iff]
  refine ⟨hmem, fun ⟨g', r', h'⟩ hy ↦ ?_⟩
  rw [GeneratorUnit.mem_genRelaxedSet_iff_linear] at hy
  dsimp only at hy
  simp only [generatorProfit_apply]
  have hsubgrad := convexOn_subgradient_le unit.cost hconv hdiff g' r'
  have ht1 : 0 ≤ etaGL * (g' - unit.gMin) := mul_nonneg hgL (sub_nonneg.mpr hy.1)
  have ht2 : 0 ≤ etaGU * (unit.gMax - g') := mul_nonneg hgU (sub_nonneg.mpr hy.2.1)
  have ht3 : 0 ≤ etaRL * (r' - unit.rMin) := mul_nonneg hrL (sub_nonneg.mpr hy.2.2.1)
  have ht4 : 0 ≤ etaRU * (unit.rMax - r') := mul_nonneg hrU (sub_nonneg.mpr hy.2.2.2.1)
  have ht5 : 0 ≤ etaHL * h' := mul_nonneg hhL hy.2.2.2.2.1
  have ht6 : 0 ≤ muCap * (unit.hMax - h') := mul_nonneg hmu1 (sub_nonneg.mpr hy.2.2.2.2.2.1)
  have ht7 : 0 ≤ muHeadroom * (unit.gMax - g' - h') :=
    mul_nonneg hmu2 (by linarith [hy.2.2.2.2.2.2])
  have hid :
      (prices.realPrice * g' + prices.reactivePrice * r' + prices.reservePrice * h' -
        (unit.cost g r + partialCostG unit.cost g r * (g' - g) +
          partialCostR unit.cost g r * (r' - r))) -
      (prices.realPrice * g + prices.reactivePrice * r + prices.reservePrice * h - unit.cost g r) =
      (prices.realPrice - partialCostG unit.cost g r + etaGL - etaGU - muHeadroom) * (g' - g) +
      (prices.reactivePrice - partialCostR unit.cost g r + etaRL - etaRU) * (r' - r) +
      (prices.reservePrice + etaHL - muCap - muHeadroom) * (h' - h) -
      (etaGL * (g' - unit.gMin) - etaGL * (g - unit.gMin)) -
      (etaGU * (unit.gMax - g') - etaGU * (unit.gMax - g)) -
      (etaRL * (r' - unit.rMin) - etaRL * (r - unit.rMin)) -
      (etaRU * (unit.rMax - r') - etaRU * (unit.rMax - r)) -
      (etaHL * h' - etaHL * h) -
      (muCap * (unit.hMax - h') - muCap * (unit.hMax - h)) -
      (muHeadroom * (unit.gMax - g' - h') - muHeadroom * (unit.gMax - g - h)) := by
    ring
  rw [hsG, hsR, hsH, hcGL, hcGU, hcRL, hcRU, hcHL, hcmu1, hcmu2] at hid
  simp only [zero_mul, sub_zero, zero_add] at hid
  have hle0 :
      (prices.realPrice * g' + prices.reactivePrice * r' + prices.reservePrice * h' -
        (unit.cost g r + partialCostG unit.cost g r * (g' - g) +
          partialCostR unit.cost g r * (r' - r))) -
      (prices.realPrice * g + prices.reactivePrice * r + prices.reservePrice * h -
        unit.cost g r) ≤ 0 := by
    rw [hid]
    linarith
  exact (sub_le_sub_left hsubgrad _).trans (sub_nonpos.mp hle0)

/-- **Proposition 1 (Section III-B)**: At any KKT point `(g⋆, r⋆, h⋆, p⋆, q⋆;
\lambda⋆, \mu⋆, \gamma⋆)` of the TSC-OPF problem (Eq. (1)), if generator prices are set via
Eqs. (6a)–(6c) and reserve prices are nonnegative (`0 ≤ \alpha_j`), then
`(g_j⋆, r_j⋆, h_j⋆)` is a globally optimal solution to each generator `j`'s exact non-convex profit
maximization problem (Eq. (3)). -/
theorem prop1_incentiveAlignment {n m z ρ : ℕ}
    (prob : TscOpfProblem n m z ρ)
    (hM : IsGeneratorBusMatrix prob.genBusMat prob.busOf)
    (hZ : IsZoneMatrix prob.zoneMat prob.zoneOfGen)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ} {mult : TscOpfKktMultipliers n m ρ}
    (hkkt : IsTscOpfKktPoint prob g r h p q mult)
    (hzhDiff : ∀ rIdx : Fin ρ,
      DifferentiableAt ℝ (fun zh' ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p rIdx)
        (prob.zoneMat *ᵥ h))
    (hcostConv : ∀ j : Fin m, ConvexOn ℝ Set.univ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2))
    (hcostDiff : ∀ j : Fin m,
      DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j))
    (hAlpha : ∀ j : Fin m,
      0 ≤ (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j).reservePrice) :
    ∀ j : Fin m,
      IsProfitMaxOptimal (prob.units j)
        (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j)
        (g j, r j, h j) := by
  intro j
  have hfeas := hkkt.1
  rw [TscOpfProblem.isTscOpfFeasible_iff, TscOpfProblem.isAcOpfFeasible_iff] at hfeas
  have hmemExact : (g j, r j, h j) ∈ (prob.units j).genFeasibleSet :=
    hfeas.1.2.2.1 j
  have hkktRel := tscOpfKkt_implies_relaxedProfitMaxKkt prob hM hZ hkkt hzhDiff j (hAlpha j)
  have hoptRel := relaxedProfitMaxKkt_implies_isRelaxedProfitMaxOptimal
    (prob.units j) _ (hcostConv j) (hcostDiff j) hkktRel
  exact isProfitMaxOptimal_of_relaxed hmemExact hoptRel

/-- Corollary of Proposition 1 for any full smooth-transmission TSC-OPF KKT point (including Polar
AC TSC-OPF via `polarAcTransmissionSpec`). -/
theorem IsSmoothTscOpfKktPoint.incentiveAlignment {n m z ρ nAux nEq nIneq : ℕ}
    {prob : TscOpfProblem n m z ρ} {trans : SmoothTransmissionSpec n nAux nEq nIneq}
    (hM : IsGeneratorBusMatrix prob.genBusMat prob.busOf)
    (hZ : IsZoneMatrix prob.zoneMat prob.zoneOfGen)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ} {u : Fin nAux → ℝ}
    {mult : TscOpfKktMultipliers n m ρ} {tauEq : Fin nEq → ℝ} {tauIneq : Fin nIneq → ℝ}
    (hkkt : IsSmoothTscOpfKktPoint prob trans g r h p q u mult tauEq tauIneq)
    (hzhDiff : ∀ rIdx : Fin ρ,
      DifferentiableAt ℝ (fun zh' ↦ prob.stabilityMap g prob.pLoad r prob.qLoad zh' p rIdx)
        (prob.zoneMat *ᵥ h))
    (hcostConv : ∀ j : Fin m, ConvexOn ℝ Set.univ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2))
    (hcostDiff : ∀ j : Fin m,
      DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j))
    (hAlpha : ∀ j : Fin m,
      0 ≤ (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j).reservePrice) :
    ∀ j : Fin m,
      IsProfitMaxOptimal (prob.units j)
        (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j)
        (g j, r j, h j) :=
  prop1_incentiveAlignment prob hM hZ hkkt.isTscOpfKktPoint hzhDiff hcostConv hcostDiff hAlpha

/-- Reserve-free specialization of Proposition 1 (`Main.tex` Section II-A & III-B): when reserve is
omitted from `prob.stabilityMap` and the non-smooth reserve constraint is removed, the reserve price
`α_j` vanishes identically and every KKT dispatch is globally optimal for the reserve-free profit
maximization problem without needing a separate `0 ≤ α` assumption. -/
theorem prop1_incentiveAlignment_reserveFree {n m z ρ : ℕ}
    (prob : TscOpfProblem n m z ρ)
    (hM : IsGeneratorBusMatrix prob.genBusMat prob.busOf)
    {g r h : Fin m → ℝ} {p q : Fin n → ℝ} {mult : TscOpfKktMultipliers n m ρ}
    (hkkt : IsReserveFreeTscOpfKktPoint prob g r h p q mult)
    (hindepZH : ∀ rIdx zh₁ zh₂,
      prob.stabilityMap g prob.pLoad r prob.qLoad zh₁ p rIdx =
        prob.stabilityMap g prob.pLoad r prob.qLoad zh₂ p rIdx)
    (hcostConv : ∀ j : Fin m, ConvexOn ℝ Set.univ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2))
    (hcostDiff : ∀ j : Fin m,
      DifferentiableAt ℝ (fun gr : ℝ × ℝ ↦ (prob.units j).cost gr.1 gr.2) (g j, r j)) :
    ∀ j : Fin m,
      (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j).reservePrice = 0 ∧
      IsReserveFreeProfitMaxOptimal (prob.units j)
        (tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j)
        (g j, r j, h j) := by
  obtain ⟨hfeas, _, hetaNonneg, _, hcompl, hstatG, hstatR, hstatH, _, _, _, _⟩ := hkkt
  rw [TscOpfProblem.isReserveFreeTscOpfFeasible_iff] at hfeas
  obtain ⟨_, _, hgenRF, _, _⟩ := hfeas
  intro j
  let prices := tscOpfGeneratorPrices prob g r h p mult.lambda mult.mu mult.gamma j
  have hAlphaZero : prices.reservePrice = 0 := by
    rw [tscOpfGeneratorPrices_reservePrice, reservePrice_def]
    exact Finset.sum_eq_zero fun rIdx _ ↦ by
      rw [partialZH_eq_zero_of_indep (hindepZH rIdx), zero_mul]
  refine ⟨hAlphaZero,
    (isReserveFreeProfitMaxOptimal_iff _ _ _).2 ⟨hgenRF j, fun ⟨g', r', h'⟩ hy ↦ ?_⟩⟩
  rw [GeneratorUnit.mem_genReserveFreeSet_iff] at hy
  dsimp only at hy
  simp only [generatorProfit_apply]
  obtain ⟨hgL, hgU, hrL, hrU, hhL⟩ := hetaNonneg j
  obtain ⟨hcGL, hcGU, hcRL, hcRU, hcHL⟩ := hcompl j
  have hsubgrad := convexOn_subgradient_le (prob.units j).cost (hcostConv j) (hcostDiff j) g' r'
  have hsG := hstatG j
  rw [hM.transpose_mulVec_apply] at hsG
  have hpi : prices.realPrice - partialCostG (prob.units j).cost (g j) (r j) +
      mult.gLower j - mult.gUpper j = 0 := by
    have hp : prices.realPrice = mult.lambda (prob.busOf j) +
        ∑ rIdx : Fin ρ, mult.gamma rIdx *
          partialG prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j := by
      rw [tscOpfGeneratorPrices_realPrice, realPowerPrice_def]
      congr 1
      exact Finset.sum_congr rfl fun rIdx _ ↦ mul_comm _ _
    linarith
  have hsR := hstatR j
  rw [hM.transpose_mulVec_apply] at hsR
  have hsigma : prices.reactivePrice - partialCostR (prob.units j).cost (g j) (r j) +
      mult.rLower j - mult.rUpper j = 0 := by
    have hq : prices.reactivePrice = mult.mu (prob.busOf j) +
        ∑ rIdx : Fin ρ, mult.gamma rIdx *
          partialR prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx j := by
      rw [tscOpfGeneratorPrices_reactivePrice, reactivePowerPrice_def]
      congr 1
      exact Finset.sum_congr rfl fun rIdx _ ↦ mul_comm _ _
    linarith
  have hhterm : prices.reservePrice + mult.hLower j = 0 := by
    have hsH := hstatH j
    have hderiv0 : (∑ rIdx : Fin ρ,
        mult.gamma rIdx *
          deriv (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
            (prob.zoneMat *ᵥ Function.update h j t) p rIdx) (h j)) = 0 := by
      refine Finset.sum_eq_zero fun rIdx _ ↦ ?_
      have hc : (fun t ↦ prob.stabilityMap g prob.pLoad r prob.qLoad
          (prob.zoneMat *ᵥ Function.update h j t) p rIdx) =
          fun _ ↦ prob.stabilityMap g prob.pLoad r prob.qLoad (prob.zoneMat *ᵥ h) p rIdx :=
        funext fun t ↦ hindepZH rIdx _ _
      rw [hc, deriv_const, mul_zero]
    rw [hderiv0, neg_zero, zero_sub] at hsH
    linarith [hAlphaZero, hsH]
  have ht1 : 0 ≤ mult.gLower j * (g' - (prob.units j).gMin) :=
    mul_nonneg hgL (sub_nonneg.mpr hy.1)
  have ht2 : 0 ≤ mult.gUpper j * ((prob.units j).gMax - g') :=
    mul_nonneg hgU (sub_nonneg.mpr hy.2.1)
  have ht3 : 0 ≤ mult.rLower j * (r' - (prob.units j).rMin) :=
    mul_nonneg hrL (sub_nonneg.mpr hy.2.2.1)
  have ht4 : 0 ≤ mult.rUpper j * ((prob.units j).rMax - r') :=
    mul_nonneg hrU (sub_nonneg.mpr hy.2.2.2.1)
  have ht5 : 0 ≤ mult.hLower j * h' := mul_nonneg hhL hy.2.2.2.2
  have hid :
      (prices.realPrice * g' + prices.reactivePrice * r' + prices.reservePrice * h' -
        ((prob.units j).cost (g j) (r j) +
          partialCostG (prob.units j).cost (g j) (r j) * (g' - g j) +
          partialCostR (prob.units j).cost (g j) (r j) * (r' - r j))) -
      (prices.realPrice * g j + prices.reactivePrice * r j + prices.reservePrice * h j -
        (prob.units j).cost (g j) (r j)) =
      (prices.realPrice - partialCostG (prob.units j).cost (g j) (r j) +
        mult.gLower j - mult.gUpper j) * (g' - g j) +
      (prices.reactivePrice - partialCostR (prob.units j).cost (g j) (r j) +
        mult.rLower j - mult.rUpper j) * (r' - r j) +
      (prices.reservePrice + mult.hLower j) * (h' - h j) -
      (mult.gLower j * (g' - (prob.units j).gMin) - mult.gLower j * (g j - (prob.units j).gMin)) -
      (mult.gUpper j * ((prob.units j).gMax - g') - mult.gUpper j * ((prob.units j).gMax - g j)) -
      (mult.rLower j * (r' - (prob.units j).rMin) - mult.rLower j * (r j - (prob.units j).rMin)) -
      (mult.rUpper j * ((prob.units j).rMax - r') - mult.rUpper j * ((prob.units j).rMax - r j)) -
      (mult.hLower j * h' - mult.hLower j * h j) := by
    ring
  rw [hpi, hsigma, hhterm, hcGL, hcGU, hcRL, hcRU, hcHL] at hid
  simp only [zero_mul, sub_zero, zero_add] at hid
  have hle0 :
      (prices.realPrice * g' + prices.reactivePrice * r' + prices.reservePrice * h' -
        ((prob.units j).cost (g j) (r j) +
          partialCostG (prob.units j).cost (g j) (r j) * (g' - g j) +
          partialCostR (prob.units j).cost (g j) (r j) * (r' - r j))) -
      (prices.realPrice * g j + prices.reactivePrice * r j + prices.reservePrice * h j -
        (prob.units j).cost (g j) (r j)) ≤ 0 := by
    rw [hid]
    linarith
  exact (sub_le_sub_left hsubgrad _).trans (sub_nonpos.mp hle0)

end Papers.arxiv_2502_01844
