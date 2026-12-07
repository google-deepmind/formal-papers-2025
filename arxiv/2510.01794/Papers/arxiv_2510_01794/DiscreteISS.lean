module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Schildbach, "Robust MPC for
   Large-scale Linear Systems", arXiv:2510.01794, https://arxiv.org/abs/2510.01794. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01794.RecursiveFeasibility
public import PaperLib.Dynamics.DiscreteStability.InputStateStability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Discrete-Time Input-to-State Stability (ISS) and ISS-Lyapunov Theorem

This module formalizes Section 2 (comparison functions $\mathcal{K}$, $\mathcal{K}_\infty$,
$\mathcal{KL}$) and Section 4.3, Definition 15, Assumption 16, and the Jiang–Wang
discrete-time ISS-Lyapunov theorem cited in Theorem 17 of Georg
Schildbach, *Robust MPC for Large-scale Linear Systems* (`arXiv:2510.01794v2`):

1. **Discrete-time ISS on an RPI set (`IsDiscreteISSOn`)**:
   formalizes Definition 15 on a feedback RPI set $\mathcal{P} \subseteq \mathbb{X}$ by delegating
   to canonical `Dynamics.IsDiscreteISSOn` and `Dynamics.disturbanceSup` (using `ODE.IsClassKL` and
   `ODE.IsClassK`) via $\|x_k\| \le \beta(\|x_0\|, k) + \gamma(\max_{j < k} \|d_j\|)$.
2. **Stage-cost comparison bounds (`HasStageCostBounds`)**:
   formalizes Assumption 16 ($\varepsilon_1(\|x\|) \le \ell(x, u) \le \varepsilon_2(\|x\|)$ for
   $\varepsilon_1, \varepsilon_2 \in \mathcal{K}_\infty$) and proves $\ell(0, 0) = 0$.
3. **Comparison-function smoothing (`exists_isClassKInf_ge_of_monotoneOn`)**:
   dominates any nonnegative monotone function on $[0, \infty)$ with right-limit $0$ at $0^+$ by an
   `ODE.IsClassKInf` function.
4. **Discrete-time ISS-Lyapunov theorem (`isDiscreteISSOn_of_issLyapunov`)**:
   instantiates the canonical Jiang–Wang discrete-time ISS-Lyapunov theorem
   `Dynamics.isDiscreteISSOn_of_lyapunov` for linear closed-loop dynamics under standard Lean
   axioms.

## Main declarations

- `Papers.arxiv_2510_01794.IsDiscreteISSOn`,
  `Papers.arxiv_2510_01794.isDiscreteISSOn_def`,
  `Papers.arxiv_2510_01794.isDiscreteISSOn_iff`.
- `Papers.arxiv_2510_01794.HasStageCostBounds`,
  `Papers.arxiv_2510_01794.HasStageCostBounds.apply_zero_zero`.
- `Papers.arxiv_2510_01794.exists_isClassKInf_ge_of_monotoneOn`,
  `Papers.arxiv_2510_01794.isDiscreteISSOn_of_issLyapunov`.

## Source correspondence

In `RMPCforLSLinear_vs.tex` (`arXiv:2510.01794v2`):
- Section 2 ($\mathcal{K}$, $\mathcal{K}_\infty$, $\mathcal{KL}$ functions): `ODE.IsClassK`,
  `ODE.IsClassKInf`, `ODE.IsClassKL`.
- Section 4.3, Definition 15:
  `IsDiscreteISSOn`, delegating to `Dynamics.IsDiscreteISSOn` and `Dynamics.disturbanceSup`.
- Assumption 16: `HasStageCostBounds`,
  `HasStageCostBounds.apply_zero_zero`.
- Proof of Theorem 17 (`RMPCforLSLinear_vs.tex:553`, ISS-Lyapunov criterion):
  `isDiscreteISSOn_of_issLyapunov`, delegating to `Dynamics.isDiscreteISSOn_of_lyapunov`.
-/

public section

namespace Papers.arxiv_2510_01794

open Filter Metric Set Topology
open scoped Matrix

/-! ### 1. Discrete-time ISS on a feedback RPI set (Definition 15) -/

section DiscreteISSDefinition

/-- **Definition 15 (`RMPCforLSLinear_vs.tex:536`, input-to-state stability)**:
the closed-loop system $x_{k+1} = A x_k + B \kappa(x_k) + d_k$ is *input-to-state stable (ISS)*
on an RPI set $\mathcal{P} \subseteq \mathbb{X}$ if $\mathcal{P}$ is a feedback RPI set under
$\kappa$ and the closed-loop transition `fun x d ↦ dtStep A B x (κ x) d` satisfies
`Dynamics.IsDiscreteISSOn` on `(P, 𝔻)`, i.e. there exist $\beta \in \mathcal{KL}$ and
$\gamma \in \mathcal{K}$ such that
$\|x_k\| \le \beta(\|x_0\|, k) + \gamma(\max_{j < k} \|d_j\|)$ for all $x_0 \in \mathcal{P}$,
all $d_0, d_1, \dots \in \mathbb{D}$, and all $k \in \mathbb{N}$. -/
@[expose]
def IsDiscreteISSOn {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (κ : (n → ℝ) → (m → ℝ))
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ)) (𝔻 P : Set (n → ℝ)) : Prop :=
  IsFeedbackRPISet A B κ 𝕏 𝕌 𝔻 P ∧
    Dynamics.IsDiscreteISSOn (fun x d ↦ dtStep A B x (κ x) d) P 𝔻

/-- Definitional characterization of `IsDiscreteISSOn`. -/
theorem isDiscreteISSOn_def {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (κ : (n → ℝ) → (m → ℝ))
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ)) (𝔻 P : Set (n → ℝ)) :
    IsDiscreteISSOn A B κ 𝕏 𝕌 𝔻 P =
      (IsFeedbackRPISet A B κ 𝕏 𝕌 𝔻 P ∧
        Dynamics.IsDiscreteISSOn (fun x d ↦ dtStep A B x (κ x) d) P 𝔻) :=
  rfl

private lemma closedLoopState_eq_discreteDisturbanceTraj {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (κ : (n → ℝ) → (m → ℝ))
    (x₀ : n → ℝ) (d : ℕ → n → ℝ) (k : ℕ) :
    closedLoopState A B κ x₀ d k =
      Dynamics.discreteDisturbanceTraj (fun x w ↦ dtStep A B x (κ x) w) x₀ d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [closedLoopState_succ, Dynamics.discreteDisturbanceTraj_succ, ih]

/-- Unfolding characterization of `IsDiscreteISSOn`. -/
@[simp, grind =]
lemma isDiscreteISSOn_iff {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {κ : (n → ℝ) → (m → ℝ)}
    {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)} {𝔻 P : Set (n → ℝ)} :
    IsDiscreteISSOn A B κ 𝕏 𝕌 𝔻 P ↔
      IsFeedbackRPISet A B κ 𝕏 𝕌 𝔻 P ∧
        ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
          ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
          ∀ (x₀ : n → ℝ) (d : ℕ → n → ℝ) (k : ℕ),
            x₀ ∈ P → (∀ j, d j ∈ 𝔻) →
            ‖closedLoopState A B κ x₀ d k‖ ≤ β ‖x₀‖ (k : ℝ) + γ (Dynamics.disturbanceSup d k) := by
  rw [isDiscreteISSOn_def, Dynamics.isDiscreteISSOn_iff]
  simp_rw [closedLoopState_eq_discreteDisturbanceTraj]
  exact and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h x₀ d k hx₀ hd ↦ h x₀ d hx₀ hd k, fun h x₀ d hx₀ hd k ↦ h x₀ d k hx₀ hd⟩

end DiscreteISSDefinition

/-! ### 2. Stage-cost comparison bounds (Assumption 16) -/

section StageCostAssumption

/-- **Assumption 16**:
there exist $\mathcal{K}_\infty$-functions $\varepsilon_1, \varepsilon_2$ such that
$\varepsilon_1(\|x\|) \le \ell(x, u) \le \varepsilon_2(\|x\|)$ for all $x \in \mathbb{X}$ and
$u \in \mathbb{U}$. -/
@[expose]
def HasStageCostBounds {n m : Type*} [Fintype n]
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ))
    (ℓ : (n → ℝ) → (m → ℝ) → ℝ) (ε₁ ε₂ : ℝ → ℝ) : Prop :=
  ODE.IsClassKInf ε₁ ∧ ODE.IsClassKInf ε₂ ∧
    ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, ε₁ ‖x‖ ≤ ℓ x u ∧ ℓ x u ≤ ε₂ ‖x‖

/-- Definitional characterization of `HasStageCostBounds`. -/
theorem hasStageCostBounds_def {n m : Type*} [Fintype n]
    (𝕏 : Set (n → ℝ)) (𝕌 : Set (m → ℝ))
    (ℓ : (n → ℝ) → (m → ℝ) → ℝ) (ε₁ ε₂ : ℝ → ℝ) :
    HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂ =
      (ODE.IsClassKInf ε₁ ∧ ODE.IsClassKInf ε₂ ∧
        ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, ε₁ ‖x‖ ≤ ℓ x u ∧ ℓ x u ≤ ε₂ ‖x‖) :=
  rfl

/-- Unfolding characterization of `HasStageCostBounds`. -/
@[simp, grind =]
lemma hasStageCostBounds_iff {n m : Type*} [Fintype n]
    {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ} :
    HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂ ↔
      ODE.IsClassKInf ε₁ ∧ ODE.IsClassKInf ε₂ ∧
        ∀ x ∈ 𝕏, ∀ u ∈ 𝕌, ε₁ ‖x‖ ≤ ℓ x u ∧ ℓ x u ≤ ε₂ ‖x‖ :=
  Iff.rfl

/-- Under `HasStageCostBounds`, if $0 \in \mathbb{X}$ and $0 \in \mathbb{U}$, then
$\ell(0, 0) = 0$. -/
lemma HasStageCostBounds.apply_zero_zero {n m : Type*} [Fintype n]
    {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)}
    {ℓ : (n → ℝ) → (m → ℝ) → ℝ} {ε₁ ε₂ : ℝ → ℝ}
    (hℓ : HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂)
    (h0X : (0 : n → ℝ) ∈ 𝕏) (h0U : (0 : m → ℝ) ∈ 𝕌) :
    ℓ 0 0 = 0 := by
  obtain ⟨hε₁, hε₂, hbounds⟩ := hℓ
  obtain ⟨hlo, hhi⟩ := hbounds 0 h0X 0 h0U
  rw [norm_zero, hε₁.isClassK.map_zero] at hlo
  rw [norm_zero, hε₂.isClassK.map_zero] at hhi
  exact le_antisymm hhi hlo

end StageCostAssumption

/-! ### 3. Comparison-function smoothing and discrete-time ISS-Lyapunov theorem -/

section DiscreteISSLyapunov

/-- Every nonnegative monotone function `f` on `[0, ∞)` with right-limit `0` at `0⁺` is
dominated on `[0, ∞)` by an `ODE.IsClassKInf` function. -/
theorem exists_isClassKInf_ge_of_monotoneOn {f : ℝ → ℝ}
    (hf_nonneg : ∀ r, 0 ≤ r → 0 ≤ f r)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_zero : Filter.Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧ ∀ r, 0 ≤ r → f r ≤ α r := by
  let F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, f u
  let α : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else (F (2 * r) - F r) / r + r
  have hα0 : α 0 = 0 := by simp [α]
  have hα_pos : ∀ {r : ℝ}, 0 < r → α r = (F (2 * r) - F r) / r + r := fun hr ↦ by
    simp [α, not_le.mpr hr]
  have hint : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable f MeasureTheory.volume a b :=
    fun ha hab ↦
      (hf_mono.mono fun _ hx ↦ ha.trans (Set.uIcc_of_le hab ▸ hx).1).intervalIntegrable
  have hF_sub : ∀ {r : ℝ}, 0 < r → F (2 * r) - F r = ∫ u in r..(2 * r), f u := fun hr ↦
    sub_eq_iff_eq_add'.mpr ((intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl hr.le) (hint hr.le (by linarith))).symm)
  have hα_eq_avg : ∀ {r : ℝ}, 0 < r →
      (F (2 * r) - F r) / r = ∫ s in (0 : ℝ)..1, f ((1 + s) * r) := fun {r} hr ↦ by
    rw [hF_sub hr, div_eq_inv_mul, two_mul]
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := f) (a := (0 : ℝ)) (b := 1) hr.ne' r
    simp only [mul_zero, zero_add, mul_one] at hcomp
    rw [← smul_eq_mul, ← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ring_nf
  have hF_cont : ContinuousOn F (Set.Ici 0) := fun x hx ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hx0 : 0 ≤ x := hx
    let B : ℝ := f (x + 1) + 1
    have hB : 0 < B := by linarith [hf_nonneg (x + 1) (by linarith)]
    refine ⟨min 1 (ε / B), lt_min zero_lt_one (div_pos hε hB), fun y hy hdist ↦ ?_⟩
    have hy0 : 0 ≤ y := hy
    rw [Real.dist_eq, abs_lt] at hdist ⊢
    have hxy_one : -1 < y - x ∧ y - x < 1 :=
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_left 1 (ε / B))) hdist.1,
        hdist.2.trans_le (min_le_left 1 (ε / B))⟩
    have hxy_eps : |y - x| < ε / B :=
      abs_lt.mpr ⟨lt_of_le_of_lt (neg_le_neg (min_le_right 1 (ε / B))) hdist.1,
        hdist.2.trans_le (min_le_right 1 (ε / B))⟩
    have hsub_eq : F y - F x = ∫ u in x..y, f u :=
      sub_eq_iff_eq_add'.mpr ((intervalIntegral.integral_add_adjacent_intervals
        (hint le_rfl hx0) (by
          rcases le_total x y with hle | hle
          · exact hint hx0 hle
          · exact (hint hy0 hle).symm)).symm)
    rw [hsub_eq]
    have habs_int : |∫ u in x..y, f u| ≤ B * |y - x| := by
      rcases le_total x y with hle | hle
      · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hle fun u hu ↦
            hf_nonneg u (hx0.trans hu.1)), abs_of_nonneg (sub_nonneg.mpr hle)]
        calc ∫ u in x..y, f u ≤ ∫ _ in x..y, B :=
              intervalIntegral.integral_mono_on hle (hint hx0 hle) intervalIntegrable_const
                fun u hu ↦ by
                  have hxu : x ≤ u := hu.1
                  have huy : u ≤ y := hu.2
                  exact (hf_mono (Set.mem_Ici.mpr (hx0.trans hxu))
                    (Set.mem_Ici.mpr (by linarith))
                    (by linarith [hxy_one.2])).trans (le_add_of_nonneg_right zero_le_one)
          _ = B * (y - x) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      · rw [intervalIntegral.integral_symm, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hle fun u hu ↦
            hf_nonneg u (hy0.trans hu.1)), abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        calc ∫ u in y..x, f u ≤ ∫ _ in y..x, B :=
              intervalIntegral.integral_mono_on hle (hint hy0 hle) intervalIntegrable_const
                fun u hu ↦ by
                  have hyu : y ≤ u := hu.1
                  have hux : u ≤ x := hu.2
                  exact (hf_mono (Set.mem_Ici.mpr (hy0.trans hyu))
                    (Set.mem_Ici.mpr (by linarith))
                    (by linarith)).trans (le_add_of_nonneg_right zero_le_one)
          _ = B * (x - y) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hBmul : B * |y - x| < ε := by
      calc B * |y - x| < B * (ε / B) := mul_lt_mul_of_pos_left hxy_eps hB
        _ = ε := mul_div_cancel₀ ε hB.ne'
    exact abs_lt.mp (lt_of_le_of_lt habs_int hBmul)
  have hα_pos_bounds : ∀ {r : ℝ}, 0 < r →
      f r ≤ (F (2 * r) - F r) / r ∧ (F (2 * r) - F r) / r ≤ f (2 * r) := fun {r} hr ↦ by
    rw [hF_sub hr, le_div_iff₀ hr, div_le_iff₀ hr]
    have hi : IntervalIntegrable f MeasureTheory.volume r (2 * r) := hint hr.le (by linarith)
    constructor
    · calc f r * r = ∫ _ in r..(2 * r), f r := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ u in r..(2 * r), f u := intervalIntegral.integral_mono_on (by linarith)
            intervalIntegrable_const hi fun _ hu ↦ hf_mono hr.le (hr.le.trans hu.1) hu.1
    · calc ∫ u in r..(2 * r), f u ≤ ∫ _ in r..(2 * r), f (2 * r) :=
            intervalIntegral.integral_mono_on (by linarith) hi intervalIntegrable_const
              fun _ hu ↦ hf_mono (hr.le.trans hu.1) (by change 0 ≤ 2 * r; linarith) hu.2
        _ = f (2 * r) * r := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hα_strict : StrictMonoOn α (Set.Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
    · have hnonneg := (hf_nonneg r₂ hlt.le).trans (hα_pos_bounds hlt).1
      rw [hα0, hα_pos hlt]; linarith
    · have hr₂_pos : 0 < r₂ := hr₁_pos.trans hlt
      rw [hα_pos hr₁_pos, hα_pos hr₂_pos, hα_eq_avg hr₁_pos, hα_eq_avg hr₂_pos]
      have hmono : ∀ r ≥ (0 : ℝ), MonotoneOn (fun s ↦ f ((1 + s) * r)) (Set.uIcc 0 1) :=
        fun r hr a ha b hb hab ↦ by
          rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ha hb
          exact hf_mono (by change 0 ≤ _; nlinarith [ha.1])
            (by change 0 ≤ _; nlinarith [hb.1]) (by nlinarith)
      have hle_int := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        (hmono r₁ hr₁_pos.le).intervalIntegrable (hmono r₂ hr₂_pos.le).intervalIntegrable
        fun _ hs ↦ hf_mono (by change 0 ≤ _; nlinarith [hs.1])
          (by change 0 ≤ _; nlinarith [hs.1]) (by nlinarith [hs.1])
      linarith
  have hα_cont : ContinuousOn α (Set.Ici 0) := fun r₀ hr₀ ↦ by
    rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
    · rw [ContinuousWithinAt, hα0]
      have h20 : Filter.Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_const_mul (2 : ℝ)).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      have h2 : Filter.Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h20
          (eventually_nhdsWithin_of_forall fun _ hr ↦ by
            change 0 < 2 * _; linarith [Set.mem_Ioi.mp hr])
      have hf2 : Filter.Tendsto (fun r ↦ f (2 * r) + r) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hf_zero.comp h2).add (tendsto_id.mono_left nhdsWithin_le_nhds)
      have hlim_pos : Filter.Tendsto α (𝓝[>] 0) (𝓝 0) := squeeze_zero'
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          have hr0 : 0 < r := Set.mem_Ioi.mp hr
          rw [hα_pos hr0]; linarith [(hf_nonneg r hr0.le).trans (hα_pos_bounds hr0).1])
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          have hr0 : 0 < r := Set.mem_Ioi.mp hr
          rw [hα_pos hr0]; linarith [(hα_pos_bounds hr0).2]) hf2
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim_pos ⊢
      intro ε hε; obtain ⟨δ, hδ, hball⟩ := hlim_pos ε hε
      refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simpa [hα0] using hε
      · exact hball hr_pos hdist
    · have hnbhd : Set.Ioi 0 ∈ 𝓝[Set.Ici 0] r₀ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hr₀_pos)
      have hF2 : ContinuousWithinAt (fun r ↦ F (2 * r)) (Set.Ioi 0) r₀ :=
        (hF_cont (2 * r₀) (by change 0 ≤ 2 * r₀; linarith)).comp
          (continuous_const_mul 2).continuousWithinAt
          fun _ hx ↦ by change 0 ≤ 2 * _; linarith [Set.mem_Ioi.mp hx]
      have hcont_pos : ContinuousWithinAt (fun r ↦ (F (2 * r) - F r) / r + r) (Set.Ioi 0) r₀ :=
        ((hF2.sub ((hF_cont r₀ hr₀).mono Set.Ioi_subset_Ici_self)).div
          continuousWithinAt_id hr₀_pos.ne').add continuousWithinAt_id
      exact (hcont_pos.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun _ hr ↦ hα_pos hr)
        (hα_pos hr₀_pos)).mono_of_mem_nhdsWithin hnbhd
  have hα_tendsto : Filter.Tendsto α Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨max B 1, fun r hr ↦ by
      have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right B 1).trans hr)
      rw [hα_pos hr0]
      have := (hf_nonneg r hr0.le).trans (hα_pos_bounds hr0).1
      linarith [le_max_left B 1]⟩
  refine ⟨α, ⟨⟨hα_cont, hα0, hα_strict⟩, hα_tendsto⟩, fun r hr ↦ ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr0
  · rw [hα0]
    exact ge_of_tendsto hf_zero (eventually_nhdsWithin_of_forall fun _ hs ↦
      hf_mono le_rfl (Set.mem_Ioi.mp hs).le (Set.mem_Ioi.mp hs).le)
  · rw [hα_pos hr0]; linarith [(hα_pos_bounds hr0).1]

/-- **Discrete-time ISS-Lyapunov theorem** (Jiang & Wang 2001, cited in Theorem 17): if
$\mathcal{P}$ is a feedback
RPI set under $\kappa$ and $V : \mathbb{R}^n \to \mathbb{R}$ admits $\mathcal{K}_\infty$
sandwich bounds $\alpha_1(\|x\|) \le V(x) \le \alpha_2(\|x\|)$ and one-step dissipation
$V(A x + B \kappa(x) + d) - V(x) \le -\alpha_3(\|x\|) + \sigma(\|d\|)$ on
$\mathcal{P} \times \mathbb{D}$ with $\alpha_3 \in \mathcal{K}_\infty$ and
$\sigma \in \mathcal{K}$, then the closed-loop system is input-to-state stable on
$\mathcal{P}$. -/
theorem isDiscreteISSOn_of_issLyapunov {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {κ : (n → ℝ) → (m → ℝ)}
    {𝕏 : Set (n → ℝ)} {𝕌 : Set (m → ℝ)} {𝔻 P : Set (n → ℝ)}
    (hrpi : IsFeedbackRPISet A B κ 𝕏 𝕌 𝔻 P)
    (V : (n → ℝ) → ℝ) {α₁ α₂ α₃ σ : ℝ → ℝ}
    (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂)
    (hα₃ : ODE.IsClassKInf α₃) (hσ : ODE.IsClassK σ)
    (hV_bounds : ∀ x ∈ P, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖)
    (hV_decay : ∀ x ∈ P, ∀ d ∈ 𝔻, V (dtStep A B x (κ x) d) - V x ≤ -α₃ ‖x‖ + σ ‖d‖) :
    IsDiscreteISSOn A B κ 𝕏 𝕌 𝔻 P := by
  refine ⟨hrpi, Dynamics.isDiscreteISSOn_of_lyapunov (V := V) ?_⟩
  rw [Dynamics.isDiscreteISSLyapunovOn_iff]
  refine ⟨⟨Set.subset_univ P, fun x hx d hd ↦ ?_⟩, α₁, α₂, α₃, σ, hα₁, hα₂, hα₃, hσ,
    hV_bounds, hV_decay⟩
  dsimp only
  rw [dtStep_def]
  exact (hrpi.2 x hx).2 d hd

end DiscreteISSLyapunov

end Papers.arxiv_2510_01794
