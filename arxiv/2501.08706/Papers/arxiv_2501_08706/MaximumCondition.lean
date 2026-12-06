module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. M. Grau, M. M. Ruiz, "Optimal control of counter-terrorism tactics",
   arXiv:2501.08706, https://arxiv.org/abs/2501.08706, DOI:
   https://doi.org/10.1016/j.amc.2018.11.022. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2501_08706.Model

import PaperLib.Optimization.FirstOrder.SimplexMixture.Zangwill
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Two-Block Cyclic Coordinate Descent, Reduced 1D Maximum Condition, and Erratum

Formalization of Section 3.1 (`Eq. (conv)`), Section 3.2 (`Eq. (COORD F)`–`(T3)` and Theorem 1),
and Section 6.2 quadratic-cost specialization of Bayón–Fortuny Ayuso–García-Nieto–Grau–Ruiz,
*"Optimal Control of Counter-Terrorism Tactics"* (`arXiv:2501.08706`).

## Main declarations

- `Papers.arxiv_2501_08706.ccdStep`, `Papers.arxiv_2501_08706.ccdIter`,
  `Papers.arxiv_2501_08706.mem_prod_ccdIter`,
  `Papers.arxiv_2501_08706.ccd_twoBlock_strictDecrease`,
  `Papers.arxiv_2501_08706.ccdIter_clusterPt_fixedPoint`,
  `Papers.arxiv_2501_08706.ccdIter_tendsto_of_unique_fixedPoint`: two-block cyclic coordinate
  descent step, iterate sequence, strict descent outside fixed points, and global convergence on
  compact product sets via Zangwill's theorem.
- `Papers.arxiv_2501_08706.waterBoxMinimizer`, `Papers.arxiv_2501_08706.fireBoxMinimizer`,
  `Papers.arxiv_2501_08706.linearHamiltonian_ccd_tendsto`,
  `Papers.arxiv_2501_08706.quadHamiltonian_ccd_tendsto`: continuous clamped coordinate minimizers
  on `[0, M₁] × [0, M₂]` and CCD convergence to the unique box minimizer for `linearHamiltonian`
  and `quadHamiltonian`.
- `Papers.arxiv_2501_08706.theorem1_complementarity_general`,
  `Papers.arxiv_2501_08706.theorem1_complementarity_piecewise`,
  `Papers.arxiv_2501_08706.theorem1_pos_costate_init`,
  `Papers.arxiv_2501_08706.theorem1_pos_costate_init_piecewise`,
  `Papers.arxiv_2501_08706.counterTerror_reduced_theorem1`,
  `Papers.arxiv_2501_08706.counterTerror_reduced_quad_theorem1`: general integrating-factor
  complementarity and initial-costate positivity on `[0, ∞)` (including piecewise-continuous `f_x`),
  and exact specializations to the reduced one-dimensional (`v ≡ 0`) counter-terrorism problems for
  piecewise-continuous `u_star`. Full trajectory-space coupled CCD instantiations for
  `linearCost` and `quadCost` (plus a coupled non-separable infinite-horizon witness) are given in
  `Papers.arxiv_2501_08706.TrajectoryCCD`.
- `Papers.arxiv_2501_08706.erratum_thm1_general_neg_costate`,
  `Papers.arxiv_2501_08706.erratum_thm1_general_pos_fu`: genuine infinite-horizon `(OCP 1)`
  counterexamples establishing why Theorem 1 (`K ∈ ℝ⁺` and `coordFunctional` complementarity) fails
  without `0 ≤ F_x` (with `0 < F_x t₀` and integrating-factor transversality) and `f_u < 0`.

## Source correspondence

- `20181002-terror-pfa-LUIS.tex` (Section 3.1 `Eq. (conv)`
  L254–274; Section 3.2 `(OCP 1)`, `(Ham)`, `(lambda p)`, `(Min H)`, `(TC)`, `(COORD F)`,
  Theorem 1, `(lambda)`, `(K-T)`, `(der)`, `(EQ COOR)`, `(T1)`, `(T3)` L284–414; Section 6.2
  quadratic Hamiltonian).

## Formalization Notes

- Section 3.2 Theorem 1 (L339–393) is stated for general `(OCP 1)` (`r > 0`, `G` bounded from
  above, `u ≥ 0`) without sign hypotheses on `F_x`, `f_u`, or the integrating-factor transversality
  limit. `erratum_thm1_general_neg_costate` constructs a bounded-cost `(OCP 1)` problem with
  `f_u = -1 < 0`, global minimum `(x* ≡ 1, u* ≡ 0)`, `λ(t) = -(1/2) e^{-t} → 0`, and `H(t) → 0`
  where `coordFunctional 0 = 0` and `coordFunctional 1 < 0` so no `K > 0` satisfies the stated
  complementarity; `erratum_thm1_general_pos_fu` constructs a bounded-cost `(OCP 1)` problem with
  `F_x > 0`, `λ(0) = 1 > 0`, `λ(t) → 0`, `H(t) → 0`, and `f_u = +1 > 0` where
  `coordFunctional 0 = -1 < 0` and `coordFunctional t < 1` for all `t ≥ 0`. The repaired
  formulations `theorem1_complementarity_general`, `theorem1_pos_costate_init`,
  `counterTerror_reduced_theorem1`, and `counterTerror_reduced_quad_theorem1` restore the
  conclusion under `f_u < 0`, `0 ≤ F_x` with `0 < F_x t₀`, and integrating-factor transversality.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_08706

open Dynamics

/-! ### Section 3.1: Two-block cyclic coordinate descent via Zangwill's theorem -/

section CyclicCoordinateDescent

/-- One full two-block cyclic coordinate descent (CCD) step `(u, v) ↦ (T₁ v, T₂ (T₁ v))`. -/
@[expose] def ccdStep {X₁ X₂ : Type*} (T₁ : X₂ → X₁) (T₂ : X₁ → X₂) (z : X₁ × X₂) : X₁ × X₂ :=
  (T₁ z.2, T₂ (T₁ z.2))

/-- Definitional unfolding of `Papers.arxiv_2501_08706.ccdStep`. -/
lemma ccdStep_def {X₁ X₂ : Type*} (T₁ : X₂ → X₁) (T₂ : X₁ → X₂) :
    ccdStep T₁ T₂ = fun z ↦ (T₁ z.2, T₂ (T₁ z.2)) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2501_08706.ccdStep`. -/
@[simp, grind =]
lemma ccdStep_apply {X₁ X₂ : Type*} (T₁ : X₂ → X₁) (T₂ : X₁ → X₂) (z : X₁ × X₂) :
    ccdStep T₁ T₂ z = (T₁ z.2, T₂ (T₁ z.2)) :=
  rfl

/-- Iterated two-block cyclic coordinate descent sequence starting from `z₀`. -/
@[expose] def ccdIter {X₁ X₂ : Type*} (T₁ : X₂ → X₁) (T₂ : X₁ → X₂) (z₀ : X₁ × X₂) :
    ℕ → X₁ × X₂
  | 0 => z₀
  | n + 1 => ccdStep T₁ T₂ (ccdIter T₁ T₂ z₀ n)

/-- Initial iterate `ccdIter T₁ T₂ z₀ 0 = z₀`. -/
@[simp, grind =]
lemma ccdIter_zero {X₁ X₂ : Type*} (T₁ : X₂ → X₁) (T₂ : X₁ → X₂) (z₀ : X₁ × X₂) :
    ccdIter T₁ T₂ z₀ 0 = z₀ :=
  rfl

/-- Recurrence relation `ccdIter T₁ T₂ z₀ (n + 1) = ccdStep T₁ T₂ (ccdIter T₁ T₂ z₀ n)`. -/
@[simp, grind =]
lemma ccdIter_succ {X₁ X₂ : Type*} (T₁ : X₂ → X₁) (T₂ : X₁ → X₂) (z₀ : X₁ × X₂) (n : ℕ) :
    ccdIter T₁ T₂ z₀ (n + 1) = ccdStep T₁ T₂ (ccdIter T₁ T₂ z₀ n) :=
  rfl

/-- Invariance of the product domain `K₁ ×ˢ K₂` under `ccdIter T₁ T₂ z₀`. -/
theorem mem_prod_ccdIter {X₁ X₂ : Type*} {K₁ : Set X₁} {K₂ : Set X₂}
    {T₁ : X₂ → X₁} {T₂ : X₁ → X₂} (hT₁ : MapsTo T₁ K₂ K₁) (hT₂ : MapsTo T₂ K₁ K₂)
    {z₀ : X₁ × X₂} (hz₀ : z₀ ∈ K₁ ×ˢ K₂) (n : ℕ) :
    ccdIter T₁ T₂ z₀ n ∈ K₁ ×ˢ K₂ := by
  induction n with
  | zero => simpa using hz₀
  | succ n ih =>
    rw [ccdIter_succ, ccdStep_apply]
    have hu : T₁ (ccdIter T₁ T₂ z₀ n).2 ∈ K₁ := hT₁ ih.2
    exact ⟨hu, hT₂ hu⟩

/-- **Monotone descent and strict decrease off fixed points for two-block CCD.** When `T₁` and
`T₂` are unique coordinate minimizers on `K₁` and `K₂` (`T₁ : K₂ → K₁`), every `(u, v) ∈ K₁ ×ˢ K₂`
satisfies `f (ccdStep T₁ T₂ (u, v)) ≤ f (u, v)`, with strict decrease whenever
`¬ (u = T₁ v ∧ v = T₂ u)`. -/
theorem ccd_twoBlock_strictDecrease {X₁ X₂ : Type*} (f : X₁ × X₂ → ℝ)
    {K₁ : Set X₁} {K₂ : Set X₂} {T₁ : X₂ → X₁} {T₂ : X₁ → X₂}
    (hT₁_map : MapsTo T₁ K₂ K₁)
    (hT₁_min : ∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v → f (T₁ v, v) < f (u, v))
    (hT₂_min : ∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u → f (u, T₂ u) < f (u, v))
    {u : X₁} {v : X₂} (hu : u ∈ K₁) (hv : v ∈ K₂) :
    f (ccdStep T₁ T₂ (u, v)) ≤ f (u, v) ∧
      (¬ (u = T₁ v ∧ v = T₂ u) → f (ccdStep T₁ T₂ (u, v)) < f (u, v)) := by
  have hu' : T₁ v ∈ K₁ := hT₁_map hv
  have h1 : f (T₁ v, v) ≤ f (u, v) := by
    rcases eq_or_ne u (T₁ v) with rfl | hne
    · exact le_rfl
    · exact (hT₁_min v hv u hu hne).le
  have h2 : f (T₁ v, T₂ (T₁ v)) ≤ f (T₁ v, v) := by
    rcases eq_or_ne v (T₂ (T₁ v)) with h | hne
    · rw [← h]
    · exact (hT₂_min (T₁ v) hu' v hv hne).le
  have hle : f (ccdStep T₁ T₂ (u, v)) ≤ f (u, v) := by
    rw [ccdStep_apply]
    exact h2.trans h1
  refine ⟨hle, fun hnot ↦ ?_⟩
  rw [ccdStep_apply]
  rcases eq_or_ne u (T₁ v) with hu_eq | hu_ne
  · have hv_ne : v ≠ T₂ (T₁ v) := fun hv_eq ↦ hnot ⟨hu_eq, by rwa [hu_eq]⟩
    exact (hT₂_min (T₁ v) hu' v hv hv_ne).trans_le h1
  · exact h2.trans_lt (hT₁_min v hv u hu hu_ne)

private lemma continuousOn_ccdStep {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {K₁ : Set X₁} {K₂ : Set X₂} {T₁ : X₂ → X₁} {T₂ : X₁ → X₂}
    (hT₁_map : MapsTo T₁ K₂ K₁) (hT₁_cont : ContinuousOn T₁ K₂)
    (hT₂_cont : ContinuousOn T₂ K₁) :
    ContinuousOn (ccdStep T₁ T₂) (K₁ ×ˢ K₂) := by
  have h1 : ContinuousOn (fun z : X₁ × X₂ ↦ T₁ z.2) (K₁ ×ˢ K₂) :=
    hT₁_cont.comp continuousOn_snd fun _ hz ↦ hz.2
  have h2 : ContinuousOn (fun z : X₁ × X₂ ↦ T₂ (T₁ z.2)) (K₁ ×ˢ K₂) :=
    hT₂_cont.comp h1 fun _ hz ↦ hT₁_map hz.2
  exact (h1.prodMk h2).congr fun z _ ↦ (ccdStep_apply T₁ T₂ z).symm

private lemma monotone_neg_comp_ccdIter {X₁ X₂ : Type*} (f : X₁ × X₂ → ℝ)
    {K₁ : Set X₁} {K₂ : Set X₂} {T₁ : X₂ → X₁} {T₂ : X₁ → X₂}
    (hT₁_map : MapsTo T₁ K₂ K₁) (hT₂_map : MapsTo T₂ K₁ K₂)
    (hT₁_min : ∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v → f (T₁ v, v) < f (u, v))
    (hT₂_min : ∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u → f (u, T₂ u) < f (u, v))
    {z₀ : X₁ × X₂} (hz₀ : z₀ ∈ K₁ ×ˢ K₂) :
    Monotone ((fun z ↦ -f z) ∘ ccdIter T₁ T₂ z₀) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hn := mem_prod_ccdIter hT₁_map hT₂_map hz₀ n
  have hdec := (ccd_twoBlock_strictDecrease f hT₁_map hT₁_min hT₂_min hn.1 hn.2).1
  simpa only [Function.comp_def, ccdIter_succ, neg_le_neg_iff] using hdec

/-- **Zangwill cluster-point theorem for two-block cyclic coordinate descent.** Every cluster point
`zStar ∈ K₁ ×ˢ K₂` of `ccdIter T₁ T₂ z₀` is a coordinate fixed point
`zStar.1 = T₁ zStar.2 ∧ zStar.2 = T₂ zStar.1`. -/
theorem ccdIter_clusterPt_fixedPoint {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [T2Space X₁] [TopologicalSpace X₂] [T2Space X₂]
    {K₁ : Set X₁} {K₂ : Set X₂} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {f : X₁ × X₂ → ℝ} (hf_cont : ContinuousOn f (K₁ ×ˢ K₂))
    {T₁ : X₂ → X₁} {T₂ : X₁ → X₂}
    (hT₁_map : MapsTo T₁ K₂ K₁) (hT₂_map : MapsTo T₂ K₁ K₂)
    (hT₁_cont : ContinuousOn T₁ K₂) (hT₂_cont : ContinuousOn T₂ K₁)
    (hT₁_min : ∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v → f (T₁ v, v) < f (u, v))
    (hT₂_min : ∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u → f (u, T₂ u) < f (u, v))
    {z₀ : X₁ × X₂} (hz₀ : z₀ ∈ K₁ ×ˢ K₂)
    {zStar : X₁ × X₂} (hzStar_mem : zStar ∈ K₁ ×ˢ K₂)
    (hzStar_cl : MapClusterPt zStar atTop (ccdIter T₁ T₂ z₀)) :
    zStar.1 = T₁ zStar.2 ∧ zStar.2 = T₂ zStar.1 := by
  let Ω : Set (X₁ × X₂) := {z : X₁ × X₂ | z.1 = T₁ z.2 ∧ z.2 = T₂ z.1}
  have hstrict : ∀ a ∈ K₁ ×ˢ K₂, a ∉ Ω → -f a < -f (ccdStep T₁ T₂ a) := fun a ha hΩ ↦ by
    have hnot : ¬ (a.1 = T₁ a.2 ∧ a.2 = T₂ a.1) := by simpa [Ω] using hΩ
    have hlt := (ccd_twoBlock_strictDecrease f hT₁_map hT₁_min hT₂_min ha.1 ha.2).2 hnot
    linarith
  have hmem := PaperLib.Optimization.SimplexMixture.zangwill_clusterPt_of_continuousOn
    (hK₁.prod hK₂) (ccdStep T₁ T₂) (fun z ↦ -f z)
    (continuousOn_ccdStep hT₁_map hT₁_cont hT₂_cont) hf_cont.neg hstrict
    (Eventually.of_forall (mem_prod_ccdIter hT₁_map hT₂_map hz₀))
    (Eventually.of_forall (ccdIter_succ T₁ T₂ z₀))
    (monotone_neg_comp_ccdIter f hT₁_map hT₂_map hT₁_min hT₂_min hz₀)
    hzStar_mem hzStar_cl
  simpa [Ω] using hmem

/-- **Global convergence of two-block CCD to a unique fixed point** on a compact product set via
`Optimization.SimplexMixture.zangwill_tendsto_of_isCompact`. -/
theorem ccdIter_tendsto_of_unique_fixedPoint {X₁ X₂ : Type*}
    [TopologicalSpace X₁] [T2Space X₁] [TopologicalSpace X₂] [T2Space X₂]
    {K₁ : Set X₁} {K₂ : Set X₂} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {f : X₁ × X₂ → ℝ} (hf_cont : ContinuousOn f (K₁ ×ˢ K₂))
    {T₁ : X₂ → X₁} {T₂ : X₁ → X₂}
    (hT₁_map : MapsTo T₁ K₂ K₁) (hT₂_map : MapsTo T₂ K₁ K₂)
    (hT₁_cont : ContinuousOn T₁ K₂) (hT₂_cont : ContinuousOn T₂ K₁)
    (hT₁_min : ∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v → f (T₁ v, v) < f (u, v))
    (hT₂_min : ∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u → f (u, T₂ u) < f (u, v))
    {z₀ : X₁ × X₂} (hz₀ : z₀ ∈ K₁ ×ˢ K₂)
    {zStar : X₁ × X₂}
    (hunique : ∀ z ∈ K₁ ×ˢ K₂, z.1 = T₁ z.2 ∧ z.2 = T₂ z.1 → z = zStar) :
    Tendsto (ccdIter T₁ T₂ z₀) atTop (𝓝 zStar) := by
  let Ω : Set (X₁ × X₂) := {z : X₁ × X₂ | z.1 = T₁ z.2 ∧ z.2 = T₂ z.1}
  have hstrict : ∀ a ∈ K₁ ×ˢ K₂, a ∉ Ω → -f a < -f (ccdStep T₁ T₂ a) := fun a ha hΩ ↦ by
    have hnot : ¬ (a.1 = T₁ a.2 ∧ a.2 = T₂ a.1) := by simpa [Ω] using hΩ
    have hlt := (ccd_twoBlock_strictDecrease f hT₁_map hT₁_min hT₂_min ha.1 ha.2).2 hnot
    linarith
  exact PaperLib.Optimization.SimplexMixture.zangwill_tendsto_of_isCompact
    (hK₁.prod hK₂) (ccdStep T₁ T₂) (fun z ↦ -f z)
    (continuousOn_ccdStep hT₁_map hT₁_cont hT₂_cont) hf_cont.neg hstrict
    (Eventually.of_forall (mem_prod_ccdIter hT₁_map hT₂_map hz₀))
    (Eventually.of_forall (ccdIter_succ T₁ T₂ z₀))
    (monotone_neg_comp_ccdIter f hT₁_map hT₂_map hT₁_min hT₂_min hz₀)
    (fun z hz hΩ ↦ hunique z hz (by simpa [Ω] using hΩ))

end CyclicCoordinateDescent

/-! ### Clamped coordinate minimizers and CCD instantiation on the model Hamiltonians -/

section HamiltonianCCD

/-- Closed-form clamped water-control coordinate minimizer on `[0, M₁]` for `linearHamiltonian`
and `quadHamiltonian`. -/
@[expose] noncomputable def waterBoxMinimizer (p : CounterTerrorParams) (t x lam M₁ : ℝ) : ℝ :=
  min M₁ ((Real.sqrt (2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ + 1) - 1) / 2)

/-- Definitional unfolding of `Papers.arxiv_2501_08706.waterBoxMinimizer`. -/
lemma waterBoxMinimizer_def (p : CounterTerrorParams) (t x lam M₁ : ℝ) :
    waterBoxMinimizer p t x lam M₁ =
      min M₁ ((Real.sqrt (2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ + 1) - 1) / 2) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2501_08706.waterBoxMinimizer`. -/
@[simp, grind =]
lemma waterBoxMinimizer_apply (p : CounterTerrorParams) (t x lam M₁ : ℝ) :
    waterBoxMinimizer p t x lam M₁ =
      min M₁ ((Real.sqrt (2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ + 1) - 1) / 2) :=
  rfl

/-- Closed-form clamped fire-control coordinate minimizer on `[0, M₂]` for `linearHamiltonian`
and `quadHamiltonian`. -/
@[expose] noncomputable def fireBoxMinimizer (p : CounterTerrorParams) (t x lam M₂ : ℝ) : ℝ :=
  let b := 2 + p.k * p.ρ * lam * Real.exp (p.r * t) * x ^ p.α
  let d := lam * (p.k * p.ρ * x ^ p.α - p.γ * x) * Real.exp (p.r * t)
  min M₂ (max 0 ((-b + Real.sqrt (b ^ 2 - 8 * d)) / 4))

/-- Definitional unfolding of `Papers.arxiv_2501_08706.fireBoxMinimizer`. -/
lemma fireBoxMinimizer_def (p : CounterTerrorParams) (t x lam M₂ : ℝ) :
    fireBoxMinimizer p t x lam M₂ =
      let b := 2 + p.k * p.ρ * lam * Real.exp (p.r * t) * x ^ p.α
      let d := lam * (p.k * p.ρ * x ^ p.α - p.γ * x) * Real.exp (p.r * t)
      min M₂ (max 0 ((-b + Real.sqrt (b ^ 2 - 8 * d)) / 4)) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2501_08706.fireBoxMinimizer`. -/
@[simp, grind =]
lemma fireBoxMinimizer_apply (p : CounterTerrorParams) (t x lam M₂ : ℝ) :
    fireBoxMinimizer p t x lam M₂ =
      let b := 2 + p.k * p.ρ * lam * Real.exp (p.r * t) * x ^ p.α
      let d := lam * (p.k * p.ρ * x ^ p.α - p.γ * x) * Real.exp (p.r * t)
      min M₂ (max 0 ((-b + Real.sqrt (b ^ 2 - 8 * d)) / 4)) :=
  rfl

/-- Membership of `waterBoxMinimizer p t x lam M₁` in `[0, M₁]` under admissible parameters,
`0 < x`, `0 ≤ lam`, and `0 ≤ M₁`. -/
theorem mem_Icc_waterBoxMinimizer (p : CounterTerrorParams) (hp : p.Admissible)
    {t x lam M₁ : ℝ} (hx : 0 < x) (hlam : 0 ≤ lam) (hM₁ : 0 ≤ M₁) :
    waterBoxMinimizer p t x lam M₁ ∈ Icc 0 M₁ := by
  have ⟨_, _, _, _, _, _, hβ, _, _, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hp
  have hxθ : 0 < x ^ p.θ := Real.rpow_pos_of_pos hx _
  have harg : 1 ≤ 2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ + 1 := by
    have hnn : 0 ≤ 2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ := by positivity
    linarith
  have hsqrt : 1 ≤ Real.sqrt (2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ + 1) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt harg
  rw [waterBoxMinimizer_apply]
  exact ⟨le_min hM₁ (by linarith), min_le_left _ _⟩

/-- Membership of `fireBoxMinimizer p t x lam M₂` in `[0, M₂]` when `0 ≤ M₂`. -/
theorem mem_Icc_fireBoxMinimizer (p : CounterTerrorParams) (t x lam : ℝ) {M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) :
    fireBoxMinimizer p t x lam M₂ ∈ Icc 0 M₂ := by
  rw [fireBoxMinimizer_apply]
  exact ⟨le_min hM₂ (le_max_left _ _), min_le_left _ _⟩

private lemma lt_of_strictMono_deriv_box {g g' : ℝ → ℝ} {M x₀ xStar x : ℝ}
    (hderiv : ∀ s ≥ 0, HasDerivAt g (g' s) s)
    (hg'_mono : ∀ s₁ s₂, 0 ≤ s₁ → s₁ < s₂ → g' s₁ < g' s₂)
    (hx₀_nn : 0 ≤ x₀) (hxStar : xStar = min M x₀)
    (hg'₀_nonneg : 0 ≤ g' x₀) (hg'₀_pos_eq : 0 < x₀ → g' x₀ = 0)
    (hx_mem : x ∈ Icc 0 M) (hne : x ≠ xStar) :
    g xStar < g x := by
  have hg_cont : ∀ a b, 0 ≤ a → a ≤ b → ContinuousOn g (Icc a b) := fun a _ ha _ s hs ↦
    (hderiv s (ha.trans hs.1)).continuousAt.continuousWithinAt
  rcases ne_iff_lt_or_gt.mp hne with hlt | hgt
  · have hxStar_le : xStar ≤ x₀ := hxStar ▸ min_le_right M x₀
    have hx₀_pos : 0 < x₀ := lt_of_le_of_lt hx_mem.1 (hlt.trans_le hxStar_le)
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (hg_cont x xStar hx_mem.1 hlt.le) fun s hs ↦ hderiv s (hx_mem.1.trans hs.1.le)
    have hc_lt : g' c < 0 := by
      have h1 : g' c < g' x₀ := hg'_mono c x₀ (hx_mem.1.trans hc.1.le) (hc.2.trans_le hxStar_le)
      rwa [hg'₀_pos_eq hx₀_pos] at h1
    rw [hc_eq, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hc_lt
    linarith
  · have hx₀_lt : x₀ < M := by
      by_contra hle
      have hxStar_M : xStar = M := by rw [hxStar, min_eq_left (not_lt.mp hle)]
      linarith [hx_mem.2]
    have hxStar_eq : xStar = x₀ := by rw [hxStar, min_eq_right hx₀_lt.le]
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (hg_cont xStar x (hxStar_eq ▸ hx₀_nn) hgt.le)
      fun s hs ↦ hderiv s ((hxStar_eq ▸ hx₀_nn).trans hs.1.le)
    have hc_pos : 0 < g' c := lt_of_le_of_lt hg'₀_nonneg (hg'_mono x₀ c hx₀_nn (hxStar_eq ▸ hc.1))
    rw [hc_eq, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul] at hc_pos
    linarith

private lemma exp_mul_exp_neg (a : ℝ) : Real.exp a * Real.exp (-a) = 1 := by
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma linearHamiltonian_water_strictMin (p : CounterTerrorParams) (hp : p.Admissible)
    {t x lam M₁ : ℝ} (hx : 0 < x) (hlam : 0 ≤ lam) (v : ℝ)
    {u : ℝ} (hu : u ∈ Icc 0 M₁) (hne : u ≠ waterBoxMinimizer p t x lam M₁) :
    linearHamiltonian p t x (waterBoxMinimizer p t x lam M₁) v lam <
      linearHamiltonian p t x u v lam := by
  have ⟨_, _, _, _, _, _, hβ, _, _, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hp
  let A : ℝ := 2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ + 1
  have hxθ : 0 < x ^ p.θ := Real.rpow_pos_of_pos hx _
  have hA1 : 1 ≤ A := by
    have hnn : 0 ≤ 2 * p.β * lam * Real.exp (p.r * t) * x ^ p.θ := by positivity
    dsimp [A]; linarith
  let S : ℝ := Real.sqrt A
  have hS1 : 1 ≤ S := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hA1
  have hSsq : S ^ 2 = A := Real.sq_sqrt (zero_le_one.trans hA1)
  let u₀ : ℝ := (S - 1) / 2
  have hu₀_nn : 0 ≤ u₀ := by dsimp [u₀]; linarith
  let g : ℝ → ℝ := fun s ↦ linearHamiltonian p t x s v lam
  let g' : ℝ → ℝ := fun s ↦ 2 * s * Real.exp (-p.r * t) - p.β * lam * x ^ p.θ / (1 + s)
  have hderiv : ∀ s ≥ 0, HasDerivAt g (g' s) s := fun s hs ↦
    hasDerivAt_linearHamiltonian_u p t x (by linarith) v lam
  have hg'_mono : ∀ s₁ s₂, 0 ≤ s₁ → s₁ < s₂ → g' s₁ < g' s₂ := fun s₁ s₂ hs₁ h12 ↦ by
    have hexp : 0 < Real.exp (-p.r * t) := Real.exp_pos _
    have hdiv : p.β * lam * x ^ p.θ / (1 + s₂) ≤ p.β * lam * x ^ p.θ / (1 + s₁) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    dsimp [g']; nlinarith
  have hg'₀_zero : g' u₀ = 0 := by
    have h1u : 0 < 1 + u₀ := by linarith
    have hexp : Real.exp (p.r * t) * Real.exp (-p.r * t) = 1 := by
      simpa only [neg_mul] using exp_mul_exp_neg (p.r * t)
    have hnum : 2 * u₀ * Real.exp (-p.r * t) * (1 + u₀) = p.β * lam * x ^ p.θ := by
      have h1 : 2 * u₀ * (1 + u₀) = (S ^ 2 - 1) / 2 := by dsimp [u₀]; ring
      calc
        2 * u₀ * Real.exp (-p.r * t) * (1 + u₀)
            = (2 * u₀ * (1 + u₀)) * Real.exp (-p.r * t) := by ring
        _ = ((S ^ 2 - 1) / 2) * Real.exp (-p.r * t) := by rw [h1]
        _ = (p.β * lam * x ^ p.θ) * (Real.exp (p.r * t) * Real.exp (-p.r * t)) := by
              rw [hSsq]; dsimp [A]; ring
        _ = p.β * lam * x ^ p.θ := by rw [hexp, mul_one]
    dsimp [g']
    rw [sub_eq_zero, eq_div_iff h1u.ne']
    exact hnum
  exact lt_of_strictMono_deriv_box hderiv hg'_mono hu₀_nn (waterBoxMinimizer_apply p t x lam M₁)
    hg'₀_zero.ge (fun _ ↦ hg'₀_zero) hu hne

private lemma linearHamiltonian_fire_strictMin (p : CounterTerrorParams) (hp : p.Admissible)
    {t x lam M₂ : ℝ} (hx : 0 < x) (hlam : 0 ≤ lam) (u : ℝ)
    {v : ℝ} (hv : v ∈ Icc 0 M₂) (hne : v ≠ fireBoxMinimizer p t x lam M₂) :
    linearHamiltonian p t x u (fireBoxMinimizer p t x lam M₂) lam <
      linearHamiltonian p t x u v lam := by
  have ⟨_, hρ, hk, _, _, _, _, _, hγ, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hp
  let B : ℝ := p.k * p.ρ * lam * Real.exp (p.r * t) * x ^ p.α
  let C : ℝ := p.γ * lam * Real.exp (p.r * t) * x
  let b : ℝ := 2 + B
  let d : ℝ := lam * (p.k * p.ρ * x ^ p.α - p.γ * x) * Real.exp (p.r * t)
  have hxα : 0 < x ^ p.α := Real.rpow_pos_of_pos hx _
  have hB0 : 0 ≤ B := by positivity
  have hC0 : 0 ≤ C := by positivity
  have hb0 : 0 < b := by dsimp [b]; linarith
  have hd_eq : d = B - C := by dsimp [d, B, C]; ring
  have hdisc0 : 0 ≤ b ^ 2 - 8 * d := by
    rw [hd_eq]; dsimp [b]; nlinarith [sq_nonneg (B - 2)]
  let S : ℝ := Real.sqrt (b ^ 2 - 8 * d)
  have hSsq : S ^ 2 = b ^ 2 - 8 * d := Real.sq_sqrt hdisc0
  let v_raw : ℝ := (-b + S) / 4
  let v₀ : ℝ := max 0 v_raw
  let g : ℝ → ℝ := fun s ↦ linearHamiltonian p t x u s lam
  let g' : ℝ → ℝ := fun s ↦
    2 * s * Real.exp (-p.r * t) + lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + s))
  have hderiv : ∀ s ≥ 0, HasDerivAt g (g' s) s := fun s hs ↦
    hasDerivAt_linearHamiltonian_v p t x u (by linarith) lam
  have hg'_mono : ∀ s₁ s₂, 0 ≤ s₁ → s₁ < s₂ → g' s₁ < g' s₂ := fun s₁ s₂ hs₁ h12 ↦ by
    have hexp : 0 < Real.exp (-p.r * t) := Real.exp_pos _
    have hdiv : lam * (p.γ * x) / (1 + s₂) ≤ lam * (p.γ * x) / (1 + s₁) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    dsimp [g']
    have h1 : lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + s₁)) =
        lam * (p.k * p.ρ * x ^ p.α) - lam * (p.γ * x) / (1 + s₁) := by ring
    have h2 : lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + s₂)) =
        lam * (p.k * p.ρ * x ^ p.α) - lam * (p.γ * x) / (1 + s₂) := by ring
    nlinarith
  have hexp : Real.exp (p.r * t) * Real.exp (-p.r * t) = 1 := by
    simpa only [neg_mul] using exp_mul_exp_neg (p.r * t)
  have hv_raw_zero : 0 < v_raw → g' v_raw = 0 := fun hv_pos ↦ by
    have h1v : 0 < 1 + v_raw := by linarith
    have hquad : 2 * v_raw ^ 2 + b * v_raw + d = 0 := by
      have h4 : (4 * v_raw + b) ^ 2 = S ^ 2 := by dsimp [v_raw]; ring_nf
      rw [hSsq] at h4; linarith
    have hnum : (2 * v_raw * Real.exp (-p.r * t) + lam * (p.k * p.ρ * x ^ p.α)) *
        (1 + v_raw) = lam * (p.γ * x) := by
      have hB' : B * Real.exp (-p.r * t) = lam * (p.k * p.ρ * x ^ p.α) := by
        dsimp [B]; linear_combination lam * (p.k * p.ρ * x ^ p.α) * hexp
      have hC' : C * Real.exp (-p.r * t) = lam * (p.γ * x) := by
        dsimp [C]; linear_combination lam * (p.γ * x) * hexp
      have hdiff : (2 * v_raw * Real.exp (-p.r * t) + lam * (p.k * p.ρ * x ^ p.α)) *
          (1 + v_raw) - lam * (p.γ * x) = 0 := by
        calc
          (2 * v_raw * Real.exp (-p.r * t) + lam * (p.k * p.ρ * x ^ p.α)) * (1 + v_raw) -
              lam * (p.γ * x)
              = (2 * v_raw * (1 + v_raw) + B * (1 + v_raw) - C) * Real.exp (-p.r * t) := by
                rw [← hB', ← hC']; ring
          _ = (2 * v_raw ^ 2 + b * v_raw + d) * Real.exp (-p.r * t) := by
                rw [hd_eq]; dsimp [b]; ring
          _ = 0 := by rw [hquad, zero_mul]
      linarith
    dsimp [g']
    have hrew : 2 * v_raw * Real.exp (-p.r * t) +
          lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + v_raw)) =
        (2 * v_raw * Real.exp (-p.r * t) + lam * (p.k * p.ρ * x ^ p.α)) -
          lam * (p.γ * x) / (1 + v_raw) := by ring
    rw [hrew, sub_eq_zero, eq_div_iff h1v.ne']
    exact hnum
  have hg'₀_nonneg : 0 ≤ g' v₀ := by
    rcases le_or_gt 0 d with hd_nn | hd_neg
    · have hS_le : S ≤ b := Real.sqrt_le_iff.mpr ⟨hb0.le, by linarith⟩
      have hv₀_eq : v₀ = 0 := max_eq_left (by dsimp [v_raw]; linarith)
      rw [hv₀_eq]; dsimp [g']
      have h0 : 2 * (0 : ℝ) * Real.exp (-p.r * t) +
          lam * (p.k * p.ρ * x ^ p.α - p.γ * x / (1 + 0)) = d * Real.exp (-p.r * t) := by
        dsimp [d]; linear_combination lam * (p.k * p.ρ * x ^ p.α - p.γ * x) * (-hexp)
      rw [h0]
      exact mul_nonneg hd_nn (Real.exp_pos _).le
    · have hb_lt_S : b < S := by
        by_contra hle
        have hsq : S ^ 2 ≤ b ^ 2 := by nlinarith [Real.sqrt_nonneg (b ^ 2 - 8 * d), not_lt.mp hle]
        linarith [hSsq]
      have hv_pos : 0 < v_raw := by dsimp [v_raw]; linarith
      rw [show v₀ = v_raw from max_eq_right hv_pos.le]
      exact (hv_raw_zero hv_pos).ge
  have hg'₀_pos_eq : 0 < v₀ → g' v₀ = 0 := fun hv₀_pos ↦ by
    have hv_pos : 0 < v_raw := by
      rcases le_or_gt v_raw 0 with hle | hlt
      · exfalso; dsimp [v₀] at hv₀_pos; rw [max_eq_left hle] at hv₀_pos; exact lt_irrefl 0 hv₀_pos
      · exact hlt
    dsimp [v₀]
    rw [max_eq_right hv_pos.le]
    exact hv_raw_zero hv_pos
  exact lt_of_strictMono_deriv_box hderiv hg'_mono (le_max_left 0 v_raw)
    (fireBoxMinimizer_apply p t x lam M₂) hg'₀_nonneg hg'₀_pos_eq hv hne

private lemma continuousOn_linearHamiltonian_box (p : CounterTerrorParams)
    (t x lam M₁ M₂ : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ ↦ linearHamiltonian p t x z.1 z.2 lam) (Icc 0 M₁ ×ˢ Icc 0 M₂) := by
  have hlog1 : ContinuousOn (fun z : ℝ × ℝ ↦ Real.log (1 + z.1)) (Icc 0 M₁ ×ˢ Icc 0 M₂) :=
    (Real.continuousOn_log.comp (continuous_const.add continuous_fst).continuousOn)
      fun z hz ↦ (by linarith [hz.1.1] : 0 < 1 + z.1).ne'
  have hlog2 : ContinuousOn (fun z : ℝ × ℝ ↦ Real.log (1 + z.2)) (Icc 0 M₁ ×ˢ Icc 0 M₂) :=
    (Real.continuousOn_log.comp (continuous_const.add continuous_snd).continuousOn)
      fun z hz ↦ (by linarith [hz.2.1] : 0 < 1 + z.2).ne'
  have hcost : ContinuousOn (fun z : ℝ × ℝ ↦ (p.c * x + z.1 ^ 2 + z.2 ^ 2) * Real.exp (-p.r * t))
      (Icc 0 M₁ ×ˢ Icc 0 M₂) := by
    fun_prop
  have hflow : ContinuousOn (fun z : ℝ × ℝ ↦ flow p x z.1 z.2) (Icc 0 M₁ ×ˢ Icc 0 M₂) := by
    refine ContinuousOn.congr ?_ fun z _ ↦ (flow_apply p x z.1 z.2).symm
    have h1 : ContinuousOn (fun z : ℝ × ℝ ↦
        p.τ + (1 + p.ρ * z.2) * p.k * x ^ p.α - p.μ * x) (Icc 0 M₁ ×ˢ Icc 0 M₂) := by
      fun_prop
    have h2 : ContinuousOn (fun z : ℝ × ℝ ↦ p.β * Real.log (1 + z.1) * x ^ p.θ)
        (Icc 0 M₁ ×ˢ Icc 0 M₂) := (continuousOn_const.mul hlog1).mul continuousOn_const
    have h3 : ContinuousOn (fun z : ℝ × ℝ ↦ p.γ * Real.log (1 + z.2) * x)
        (Icc 0 M₁ ×ˢ Icc 0 M₂) := (continuousOn_const.mul hlog2).mul continuousOn_const
    exact (h1.sub h2).sub h3
  exact (hcost.add (continuousOn_const.mul hflow)).congr fun z _ ↦
    (linearHamiltonian_apply p t x z.1 z.2 lam).symm

private lemma quadHamiltonian_sub_eq_linear (p : CounterTerrorParams)
    (t x u₁ u₂ v₁ v₂ lam : ℝ) :
    quadHamiltonian p t x u₁ v₁ lam - quadHamiltonian p t x u₂ v₂ lam =
      linearHamiltonian p t x u₁ v₁ lam - linearHamiltonian p t x u₂ v₂ lam := by
  simp only [quadHamiltonian_apply, linearHamiltonian_apply]
  ring

/-- **CCD convergence on compact control boxes for `linearHamiltonian`.** Under `p.Admissible`,
`0 < x`, `0 ≤ lam`, and `0 ≤ M₁, M₂`, the cyclic coordinate descent iteration with clamped
coordinate minimizers `waterBoxMinimizer` and `fireBoxMinimizer` converges from every starting pair
`z₀ ∈ [0, M₁] × [0, M₂]` to the unique global box minimizer of `linearHamiltonian p t x · · lam`.
-/
theorem linearHamiltonian_ccd_tendsto (p : CounterTerrorParams) (hp : p.Admissible)
    (t x lam M₁ M₂ : ℝ) (hx : 0 < x) (hlam : 0 ≤ lam) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ Icc 0 M₁ ×ˢ Icc 0 M₂) :
    let T₁ : ℝ → ℝ := fun _ ↦ waterBoxMinimizer p t x lam M₁
    let T₂ : ℝ → ℝ := fun _ ↦ fireBoxMinimizer p t x lam M₂
    let zStar : ℝ × ℝ := (waterBoxMinimizer p t x lam M₁, fireBoxMinimizer p t x lam M₂)
    zStar ∈ Icc 0 M₁ ×ˢ Icc 0 M₂ ∧
      (∀ z ∈ Icc 0 M₁ ×ˢ Icc 0 M₂, z ≠ zStar →
        linearHamiltonian p t x zStar.1 zStar.2 lam < linearHamiltonian p t x z.1 z.2 lam) ∧
      Tendsto (ccdIter T₁ T₂ z₀) atTop (𝓝 zStar) := by
  dsimp only
  let T₁ : ℝ → ℝ := fun _ ↦ waterBoxMinimizer p t x lam M₁
  let T₂ : ℝ → ℝ := fun _ ↦ fireBoxMinimizer p t x lam M₂
  let zStar : ℝ × ℝ := (waterBoxMinimizer p t x lam M₁, fireBoxMinimizer p t x lam M₂)
  have huStar_mem : zStar.1 ∈ Icc 0 M₁ := mem_Icc_waterBoxMinimizer p hp hx hlam hM₁
  have hvStar_mem : zStar.2 ∈ Icc 0 M₂ := mem_Icc_fireBoxMinimizer p t x lam hM₂
  have hT₁_min : ∀ v ∈ Icc 0 M₂, ∀ u ∈ Icc 0 M₁, u ≠ T₁ v →
      linearHamiltonian p t x (T₁ v) v lam < linearHamiltonian p t x u v lam :=
    fun v _ u hu hne ↦ linearHamiltonian_water_strictMin p hp hx hlam v hu hne
  have hT₂_min : ∀ u ∈ Icc 0 M₁, ∀ v ∈ Icc 0 M₂, v ≠ T₂ u →
      linearHamiltonian p t x u (T₂ u) lam < linearHamiltonian p t x u v lam :=
    fun u _ v hv hne ↦ linearHamiltonian_fire_strictMin p hp hx hlam u hv hne
  refine ⟨⟨huStar_mem, hvStar_mem⟩, fun z hz hne ↦ ?_, ?_⟩
  · have h2 : linearHamiltonian p t x zStar.1 z.2 lam ≤
        linearHamiltonian p t x z.1 z.2 lam := by
      rcases eq_or_ne z.1 zStar.1 with hz1 | hz1
      · rw [hz1]
      · exact (linearHamiltonian_water_strictMin p hp hx hlam z.2 hz.1 hz1).le
    rcases eq_or_ne z.2 zStar.2 with hz2 | hz2
    · have hz1 : z.1 ≠ zStar.1 := fun h ↦ hne (Prod.ext h hz2)
      rw [hz2]
      exact linearHamiltonian_water_strictMin p hp hx hlam zStar.2 hz.1 hz1
    · exact (linearHamiltonian_fire_strictMin p hp hx hlam zStar.1 hz.2 hz2).trans_le h2
  · exact ccdIter_tendsto_of_unique_fixedPoint isCompact_Icc isCompact_Icc
      (continuousOn_linearHamiltonian_box p t x lam M₁ M₂)
      (fun _ _ ↦ huStar_mem) (fun _ _ ↦ hvStar_mem) continuousOn_const continuousOn_const
      hT₁_min hT₂_min hz₀ fun z _ ⟨h1, h2⟩ ↦ Prod.ext h1 h2

/-- **CCD convergence on compact control boxes for the Section 6.2 `quadHamiltonian`.** Under
`p.Admissible`, `0 < x`, `0 ≤ lam`, and `0 ≤ M₁, M₂`, `ccdIter` with `waterBoxMinimizer` and
`fireBoxMinimizer` converges from every `z₀ ∈ [0, M₁] × [0, M₂]` to the unique box minimizer of
`quadHamiltonian p t x · · lam`. -/
theorem quadHamiltonian_ccd_tendsto (p : CounterTerrorParams) (hp : p.Admissible)
    (t x lam M₁ M₂ : ℝ) (hx : 0 < x) (hlam : 0 ≤ lam) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ Icc 0 M₁ ×ˢ Icc 0 M₂) :
    let T₁ : ℝ → ℝ := fun _ ↦ waterBoxMinimizer p t x lam M₁
    let T₂ : ℝ → ℝ := fun _ ↦ fireBoxMinimizer p t x lam M₂
    let zStar : ℝ × ℝ := (waterBoxMinimizer p t x lam M₁, fireBoxMinimizer p t x lam M₂)
    zStar ∈ Icc 0 M₁ ×ˢ Icc 0 M₂ ∧
      (∀ z ∈ Icc 0 M₁ ×ˢ Icc 0 M₂, z ≠ zStar →
        quadHamiltonian p t x zStar.1 zStar.2 lam < quadHamiltonian p t x z.1 z.2 lam) ∧
      Tendsto (ccdIter T₁ T₂ z₀) atTop (𝓝 zStar) := by
  dsimp only
  let T₁ : ℝ → ℝ := fun _ ↦ waterBoxMinimizer p t x lam M₁
  let T₂ : ℝ → ℝ := fun _ ↦ fireBoxMinimizer p t x lam M₂
  let zStar : ℝ × ℝ := (waterBoxMinimizer p t x lam M₁, fireBoxMinimizer p t x lam M₂)
  have hlin := linearHamiltonian_ccd_tendsto p hp t x lam M₁ M₂ hx hlam hM₁ hM₂ hz₀
  dsimp only at hlin
  have huStar_mem : zStar.1 ∈ Icc 0 M₁ := hlin.1.1
  have hvStar_mem : zStar.2 ∈ Icc 0 M₂ := hlin.1.2
  have hcont : ContinuousOn (fun z : ℝ × ℝ ↦ quadHamiltonian p t x z.1 z.2 lam)
      (Icc 0 M₁ ×ˢ Icc 0 M₂) := by
    have heq : ∀ z ∈ Icc 0 M₁ ×ˢ Icc 0 M₂,
        quadHamiltonian p t x z.1 z.2 lam =
          linearHamiltonian p t x z.1 z.2 lam + (p.c * x ^ 2 - p.c * x) * Real.exp (-p.r * t) :=
      fun z _ ↦ by simp only [quadHamiltonian_apply, linearHamiltonian_apply]; ring
    exact ((continuousOn_linearHamiltonian_box p t x lam M₁ M₂).add
      (continuousOn_const (c := (p.c * x ^ 2 - p.c * x) * Real.exp (-p.r * t)))).congr
      fun z hz ↦ by simp only [Pi.add_apply]; exact heq z hz
  have hT₁_min : ∀ v ∈ Icc 0 M₂, ∀ u ∈ Icc 0 M₁, u ≠ T₁ v →
      quadHamiltonian p t x (T₁ v) v lam < quadHamiltonian p t x u v lam := fun v _ u hu hne ↦ by
    have hlt := linearHamiltonian_water_strictMin p hp hx hlam v hu hne
    linarith [quadHamiltonian_sub_eq_linear p t x (T₁ v) u v v lam]
  have hT₂_min : ∀ u ∈ Icc 0 M₁, ∀ v ∈ Icc 0 M₂, v ≠ T₂ u →
      quadHamiltonian p t x u (T₂ u) lam < quadHamiltonian p t x u v lam := fun u _ v hv hne ↦ by
    have hlt := linearHamiltonian_fire_strictMin p hp hx hlam u hv hne
    linarith [quadHamiltonian_sub_eq_linear p t x u u (T₂ u) v lam]
  refine ⟨hlin.1, fun z hz hne ↦ ?_, ?_⟩
  · have hlt := hlin.2.1 z hz hne
    linarith [quadHamiltonian_sub_eq_linear p t x zStar.1 z.1 zStar.2 z.2 lam]
  · exact ccdIter_tendsto_of_unique_fixedPoint isCompact_Icc isCompact_Icc hcont
      (fun _ _ ↦ huStar_mem) (fun _ _ ↦ hvStar_mem) continuousOn_const continuousOn_const
      hT₁_min hT₂_min hz₀ fun z _ ⟨h1, h2⟩ ↦ Prod.ext h1 h2

end HamiltonianCCD

/-! ### Section 3.2: Reduced 1D Problem, Theorem 1, and Repaired Formulation -/

section ReducedMaximumCondition

private lemma piecewiseContinuous_intervalIntegrable {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {S : Finset ℝ} (hg_cont : ∀ t ∈ Ioo 0 T \ (S : Set ℝ), ContinuousAt g t)
    {M : ℝ} (hg_bdd : ∀ t ∈ Icc 0 T, |g t| ≤ M) :
    IntervalIntegrable g volume 0 T := by
  let U : Set ℝ := Ioo 0 T \ (S : Set ℝ)
  have hU_open : IsOpen U := isOpen_Ioo.sdiff S.finite_toSet.isClosed
  have hg_U : ContinuousOn g U := fun t ht ↦ (hg_cont t ht).continuousWithinAt
  have hmU : AEStronglyMeasurable g (volume.restrict U) :=
    hg_U.aestronglyMeasurable hU_open.measurableSet
  have hU_sub : U ⊆ Ioc 0 T := fun _ ht ↦ ⟨ht.1.1, ht.1.2.le⟩
  have hDiff_zero : volume (Ioc 0 T \ U) = 0 := by
    refine measure_mono_null (fun t ht ↦ ?_)
      ((Set.finite_singleton T).union S.finite_toSet |>.measure_zero volume)
    rcases eq_or_ne t T with rfl | hne
    · exact Or.inl rfl
    · refine Or.inr ?_; by_contra hnot
      exact ht.2 ⟨⟨ht.1.1, lt_of_le_of_ne ht.1.2 hne⟩, hnot⟩
  have hae : (Ioc 0 T : Set ℝ) =ᵐ[volume] U :=
    ae_eq_set.mpr ⟨hDiff_zero, measure_mono_null (fun _ ht ↦ ht.2 (hU_sub ht.1)) measure_empty⟩
  have hm : AEStronglyMeasurable g (volume.restrict (Ioc 0 T)) := by
    rwa [Measure.restrict_congr_set hae]
  have hint : IntegrableOn g (Ioc 0 T) volume :=
    IntegrableOn.of_bound (by simp) hm M <| (ae_restrict_iff' measurableSet_Ioc).mpr <|
      Eventually.of_forall fun t ht ↦ by rw [Real.norm_eq_abs]; exact hg_bdd t ⟨ht.1.le, ht.2⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint

private lemma integratingFactor_adjoint_identity_piecewise
    {F_x f_x lam : ℝ → ℝ} {T : ℝ} {F_lam B_fx : Finset ℝ} {M : ℝ} (hT : 0 ≤ T)
    (hFx_cont : ContinuousOn F_x (Icc 0 T))
    (hfx_cont : ∀ t ∈ Ioo 0 T \ (B_fx : Set ℝ), ContinuousAt f_x t)
    (hfx_bdd : ∀ t ∈ Icc 0 T, |f_x t| ≤ M)
    (hlam_cont : ContinuousOn lam (Icc 0 T))
    (hlam_deriv : ∀ t ∈ Ioo 0 T \ (F_lam : Set ℝ), HasDerivAt lam (-F_x t - lam t * f_x t) t) :
    ∀ t ∈ Icc 0 T,
      lam t * Real.exp (∫ s in (0 : ℝ)..t, f_x s) =
        lam 0 - ∫ s in (0 : ℝ)..t, F_x s * Real.exp (∫ z in (0 : ℝ)..s, f_x z) := by
  let A : ℝ → ℝ := fun s ↦ ∫ z in (0 : ℝ)..s, f_x z
  let U : Set ℝ := Ioo 0 T \ (B_fx : Set ℝ)
  have hU_open : IsOpen U := isOpen_Ioo.sdiff B_fx.finite_toSet.isClosed
  have hfx_U : ContinuousOn f_x U := fun s hs ↦ (hfx_cont s hs).continuousWithinAt
  have hfx_int : IntervalIntegrable f_x volume 0 T :=
    piecewiseContinuous_intervalIntegrable hT hfx_cont hfx_bdd
  have hA_cont : ContinuousOn A (Icc 0 T) := by
    have hA_u : ContinuousOn A (uIcc 0 T) :=
      intervalIntegral.continuousOn_primitive_interval' hfx_int left_mem_uIcc
    rwa [uIcc_of_le hT] at hA_u
  have hprod_cont : ContinuousOn (fun s ↦ lam s * Real.exp (A s)) (Icc 0 T) :=
    hlam_cont.mul (Real.continuous_exp.comp_continuousOn hA_cont)
  have hint_full : IntervalIntegrable (fun s ↦ F_x s * Real.exp (A s)) volume 0 T :=
    (hFx_cont.mul (Real.continuous_exp.comp_continuousOn hA_cont)).intervalIntegrable_of_Icc hT
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  have hprod_cont_t : ContinuousOn (fun s ↦ lam s * Real.exp (A s)) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]; exact hprod_cont.mono hsub
  have huIcc_sub : uIcc 0 t ⊆ uIcc 0 T := by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact hsub
  have hint_t : IntervalIntegrable (fun s ↦ -(F_x s * Real.exp (A s))) volume 0 t :=
    (hint_full.mono_set huIcc_sub).neg
  have hderiv_t : ∀ s ∈ Ioo (min 0 t) (max 0 t) \ ((F_lam ∪ B_fx : Finset ℝ) : Set ℝ),
      HasDerivAt (fun z ↦ lam z * Real.exp (A z)) (-(F_x s * Real.exp (A s))) s := by
    intro s hs
    rw [min_eq_left ht.1, max_eq_right ht.1, Finset.coe_union] at hs
    have hsT : s ∈ Ioo 0 T \ (F_lam : Set ℝ) :=
      ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, fun h ↦ hs.2 (Or.inl h)⟩
    have hsU : s ∈ U := ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, fun h ↦ hs.2 (Or.inr h)⟩
    have huIcc_s : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hsT.1.1.le, uIcc_of_le hT]
      exact fun z hz ↦ ⟨hz.1, hz.2.trans hsT.1.2.le⟩
    have hfx_sm : StronglyMeasurableAtFilter f_x (𝓝 s) := by
      rw [← nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds hsU)]
      exact hfx_U.stronglyMeasurableAtFilter_nhdsWithin hU_open.measurableSet s
    have hA_d : HasDerivAt A (f_x s) s :=
      intervalIntegral.integral_hasDerivAt_right (hfx_int.mono_set huIcc_s) hfx_sm (hfx_cont s hsU)
    convert (hlam_deriv s hsT).mul hA_d.exp using 1; ring
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hprod_cont_t hderiv_t hint_t
  rw [intervalIntegral.integral_neg] at hftc
  have hA0 : A 0 = 0 := by simp [A]
  rw [hA0, Real.exp_zero, mul_one] at hftc; linarith

/-- **Piecewise-continuous integrating-factor complementarity theorem** on `[0, ∞)`, allowing
`f_x` to be piecewise continuous (continuous off finite breakpoint sets `B_fx T` and bounded on
each compact `[0, T]`). -/
theorem theorem1_complementarity_piecewise
    {F_x F_u f_x f_u lam u : ℝ → ℝ} {F_lam B_fx : ℝ → Finset ℝ}
    (hFx_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn F_x (Icc 0 T))
    (hfx_pw : ∀ T : ℝ, 0 ≤ T →
      (∀ t ∈ Ioo 0 T \ (B_fx T : Set ℝ), ContinuousAt f_x t) ∧
        ∃ M : ℝ, ∀ t ∈ Icc 0 T, |f_x t| ≤ M)
    (hlam_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn lam (Icc 0 T))
    (hlam_deriv : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
      HasDerivAt lam (-F_x t - lam t * f_x t) t)
    (hfu_neg : ∀ t ≥ 0, f_u t < 0)
    (hKT : ∀ t ≥ 0, 0 ≤ F_u t + lam t * f_u t)
    (hKT_pos : ∀ t ≥ 0, 0 < u t → F_u t + lam t * f_u t = 0) :
    ∀ t ≥ 0,
      (0 < u t → Dynamics.coordFunctional F_x F_u f_x f_u t = lam 0) ∧
        (u t = 0 → lam 0 ≤ Dynamics.coordFunctional F_x F_u f_x f_u t) := by
  intro t ht
  obtain ⟨hfx_cont, _, hfx_bdd⟩ := hfx_pw t ht
  have hid := integratingFactor_adjoint_identity_piecewise ht
    (hFx_cont t ht) hfx_cont hfx_bdd (hlam_cont t ht) (hlam_deriv t ht) t ⟨ht, le_rfl⟩
  exact Dynamics.coordFunctional_complementarity_of_neg_f_u hid
    (hfu_neg t ht) (hKT t ht) (hKT_pos t ht)

/-- **General integrating-factor complementarity theorem** on `[0, ∞)` (repaired Theorem 1
complementarity without sign assumptions on `F_x` or positivity of `lam 0`). -/
theorem theorem1_complementarity_general
    {F_x F_u f_x f_u lam u : ℝ → ℝ} {F_lam : ℝ → Finset ℝ}
    (hFx_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn F_x (Icc 0 T))
    (hfx_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn f_x (Icc 0 T))
    (hlam_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn lam (Icc 0 T))
    (hlam_deriv : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
      HasDerivAt lam (-F_x t - lam t * f_x t) t)
    (hfu_neg : ∀ t ≥ 0, f_u t < 0)
    (hKT : ∀ t ≥ 0, 0 ≤ F_u t + lam t * f_u t)
    (hKT_pos : ∀ t ≥ 0, 0 < u t → F_u t + lam t * f_u t = 0) :
    ∀ t ≥ 0,
      (0 < u t → Dynamics.coordFunctional F_x F_u f_x f_u t = lam 0) ∧
        (u t = 0 → lam 0 ≤ Dynamics.coordFunctional F_x F_u f_x f_u t) :=
  theorem1_complementarity_piecewise (B_fx := fun _ ↦ ∅) hFx_cont (fun T hT ↦
    ⟨fun t ht ↦ (hfx_cont T hT).continuousAt (Icc_mem_nhds ht.1.1 ht.1.2),
      let ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hfx_cont T hT).abs
      ⟨M, fun t ht ↦ by simpa [Real.norm_eq_abs] using hM t ht⟩⟩)
    hlam_cont hlam_deriv hfu_neg hKT hKT_pos

/-- **Positivity of `lam 0`** for piecewise-continuous `f_x` on `[0, ∞)`. -/
theorem theorem1_pos_costate_init_piecewise
    {F_x f_x lam : ℝ → ℝ} {F_lam B_fx : ℝ → Finset ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hFx_cont : ContinuousOn F_x (Ici 0))
    (hfx_pw : ∀ T : ℝ, 0 ≤ T →
      (∀ t ∈ Ioo 0 T \ (B_fx T : Set ℝ), ContinuousAt f_x t) ∧
        ∃ M : ℝ, ∀ t ∈ Icc 0 T, |f_x t| ≤ M)
    (hlam_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn lam (Icc 0 T))
    (hlam_deriv : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
      HasDerivAt lam (-F_x t - lam t * f_x t) t)
    (hFx_nonneg : ∀ t ≥ 0, 0 ≤ F_x t) (hFx_pos : 0 < F_x t₀)
    (htend : Tendsto (fun t ↦ lam t * Real.exp (∫ s in (0 : ℝ)..t, f_x s)) atTop (𝓝 0)) :
    0 < lam 0 := by
  let A : ℝ → ℝ := fun s ↦ ∫ z in (0 : ℝ)..s, f_x z
  let g : ℝ → ℝ := fun s ↦ F_x s * Real.exp (A s)
  have hA_cont : ContinuousOn A (Ici 0) := fun T hT ↦ by
    have hb0 : 0 ≤ T + 1 := by linarith [show 0 ≤ T from hT]
    obtain ⟨hfx_cont, _, hfx_bdd⟩ := hfx_pw (T + 1) hb0
    have hfx_int := piecewiseContinuous_intervalIntegrable hb0 hfx_cont hfx_bdd
    have hA_b : ContinuousOn A (Icc 0 (T + 1)) := by
      have hA_u : ContinuousOn A (uIcc 0 (T + 1)) :=
        intervalIntegral.continuousOn_primitive_interval' hfx_int left_mem_uIcc
      rwa [uIcc_of_le hb0] at hA_u
    have hnhds : Icc 0 (T + 1) ∈ 𝓝[Ici 0] T :=
      mem_nhdsWithin.mpr ⟨Iio (T + 1), isOpen_Iio, lt_add_one T, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩
    exact (hA_b T ⟨hT, (lt_add_one T).le⟩).mono_left (nhdsWithin_le_iff.mpr hnhds)
  have hg_cont : ContinuousOn g (Ici 0) :=
    hFx_cont.mul (Real.continuous_exp.comp_continuousOn hA_cont)
  have hid : ∀ t ≥ 0, lam t * Real.exp (A t) = lam 0 - ∫ s in (0 : ℝ)..t, g s := fun t ht ↦ by
    obtain ⟨hfx_cont, _, hfx_bdd⟩ := hfx_pw t ht
    exact integratingFactor_adjoint_identity_piecewise ht
      (hFx_cont.mono Icc_subset_Ici_self) hfx_cont hfx_bdd (hlam_cont t ht)
      (hlam_deriv t ht) t ⟨ht, le_rfl⟩
  have hlim_int : Tendsto (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) atTop (𝓝 (lam 0)) := by
    have hev : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) =ᶠ[atTop]
        fun t ↦ lam 0 - lam t * Real.exp (A t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; linarith [hid t ht]
    refine Tendsto.congr' hev.symm ?_; simpa using tendsto_const_nhds.sub htend
  exact Dynamics.lam_zero_pos_of_integral_identity ht₀ hg_cont
    (fun t ht ↦ mul_nonneg (hFx_nonneg t ht) (Real.exp_pos _).le)
    (mul_pos hFx_pos (Real.exp_pos _)) hlim_int

/-- **Positivity of the initial costate `K = lam 0`** on `[0, ∞)` when `F_x, f_x` are continuous on
`[0, ∞)`, `0 ≤ F_x` on `[0, ∞)` with `0 < F_x t₀` at some `t₀ ≥ 0`, `lam` satisfies the adjoint
ODE off finite `F_lam T`, and `lam(t) * exp(∫ 0..t, f_x) → 0`. -/
theorem theorem1_pos_costate_init
    {F_x f_x lam : ℝ → ℝ} {F_lam : ℝ → Finset ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hFx_cont : ContinuousOn F_x (Ici 0)) (hfx_cont : ContinuousOn f_x (Ici 0))
    (hlam_cont : ∀ T : ℝ, 0 ≤ T → ContinuousOn lam (Icc 0 T))
    (hlam_deriv : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
      HasDerivAt lam (-F_x t - lam t * f_x t) t)
    (hFx_nonneg : ∀ t ≥ 0, 0 ≤ F_x t) (hFx_pos : 0 < F_x t₀)
    (htend : Tendsto (fun t ↦ lam t * Real.exp (∫ s in (0 : ℝ)..t, f_x s)) atTop (𝓝 0)) :
    0 < lam 0 := by
  refine Dynamics.lam_zero_pos_of_tendsto_zero ht₀ hFx_cont hfx_cont hFx_nonneg hFx_pos
    (fun t ht ↦ ?_) htend
  exact Dynamics.integratingFactor_adjoint_identity ht
    (hFx_cont.mono Icc_subset_Ici_self) (hfx_cont.mono Icc_subset_Ici_self)
    (hlam_cont t ht) (hlam_deriv t ht) t ⟨ht, le_rfl⟩

private lemma kkt_of_hasDerivAt_isMinOn_Ici {g : ℝ → ℝ} {g' u₀ : ℝ}
    (hderiv : HasDerivAt g g' u₀) (hmin : ∀ u ≥ 0, g u₀ ≤ g u) (hu₀ : 0 ≤ u₀) :
    0 ≤ g' ∧ (0 < u₀ → g' = 0) := by
  refine ⟨?_, fun hu₀_pos ↦ ?_⟩
  · have hslope := hderiv.tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ • (g (u₀ + t) - g u₀) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hge : g u₀ ≤ g (u₀ + t) := hmin (u₀ + t) (by linarith [show 0 < t from ht])
      rw [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (show 0 < t from ht).le) (sub_nonneg.mpr hge)
    exact ge_of_tendsto hslope hev
  · have hloc : IsLocalMin g u₀ := Filter.Eventually.mono (Ioi_mem_nhds hu₀_pos)
      fun u hu ↦ hmin u hu.le
    exact hloc.hasDerivAt_eq_zero hderiv

private lemma flowDerivX_zero_piecewise (p : CounterTerrorParams)
    {x_star u_star : ℝ → ℝ} {B_u : ℝ → Finset ℝ}
    (hx_cont : ContinuousOn x_star (Ici 0))
    (hu_pw : ∀ T : ℝ, 0 ≤ T →
      (∀ t ∈ Ioo 0 T \ (B_u T : Set ℝ), ContinuousAt u_star t) ∧
        ∃ M : ℝ, ∀ t ∈ Icc 0 T, u_star t ≤ M)
    (hx_pos : ∀ t ≥ 0, 0 < x_star t) (hu_nonneg : ∀ t ≥ 0, 0 ≤ u_star t) :
    ∀ T : ℝ, 0 ≤ T →
      (∀ t ∈ Ioo 0 T \ (B_u T : Set ℝ),
        ContinuousAt (fun s ↦ flowDerivX p (x_star s) (u_star s) 0) t) ∧
      ∃ M : ℝ, ∀ t ∈ Icc 0 T, |flowDerivX p (x_star t) (u_star t) 0| ≤ M := by
  intro T hT
  obtain ⟨hu_cont, M_u, hu_le⟩ := hu_pw T hT
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hxc : ContinuousAt x_star t := hx_cont.continuousAt (Ici_mem_nhds ht.1.1)
    have hxp : x_star t ≠ 0 := (hx_pos t ht.1.1.le).ne'
    have hup : 1 + u_star t ≠ 0 := by linarith [hu_nonneg t ht.1.1.le]
    have hlog := (continuousAt_const.add (hu_cont t ht)).log hup
    refine ContinuousAt.congr ?_ (Eventually.of_forall fun s ↦
      (flowDerivX_apply p (x_star s) (u_star s) 0).symm)
    exact ((((continuousAt_const.mul (hxc.rpow_const (Or.inl hxp))).sub continuousAt_const).sub
      (((continuousAt_const.mul hlog).mul continuousAt_const).mul
        (hxc.rpow_const (Or.inl hxp)))).sub continuousAt_const)
  · have hxα_cont : ContinuousOn (fun t ↦ (1 + p.ρ * 0) * p.k * p.α * (x_star t) ^ (p.α - 1) -
        p.μ) (Icc 0 T) :=
      (continuousOn_const.mul ((hx_cont.mono Icc_subset_Ici_self).rpow_const
        fun t ht ↦ Or.inl (hx_pos t ht.1).ne')).sub continuousOn_const
    have hxθ_cont : ContinuousOn (fun t ↦ p.β * p.θ * (x_star t) ^ (p.θ - 1)) (Icc 0 T) :=
      continuousOn_const.mul ((hx_cont.mono Icc_subset_Ici_self).rpow_const
        fun t ht ↦ Or.inl (hx_pos t ht.1).ne')
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hxα_cont
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hxθ_cont
    let M₂' := max 0 M₂; let M_u' := max 0 M_u
    refine ⟨M₁ + M₂' * Real.log (1 + M_u') + |p.γ * Real.log 1|, fun t ht ↦ ?_⟩
    rw [flowDerivX_apply, add_zero]
    have hlog_nn : 0 ≤ Real.log (1 + u_star t) := Real.log_nonneg (by linarith [hu_nonneg t ht.1])
    have hlog_le : Real.log (1 + u_star t) ≤ Real.log (1 + M_u') :=
      Real.log_le_log (by linarith [hu_nonneg t ht.1])
        (by linarith [hu_le t ht, le_max_right 0 M_u])
    have h1 : |(1 + p.ρ * 0) * p.k * p.α * (x_star t) ^ (p.α - 1) - p.μ| ≤ M₁ := by
      simpa [Real.norm_eq_abs] using hM₁ t ht
    have h2 : |p.β * p.θ * (x_star t) ^ (p.θ - 1)| ≤ M₂' := by
      have hm := hM₂ t ht; rw [Real.norm_eq_abs] at hm; exact hm.trans (le_max_right 0 M₂)
    have h3 : |p.β * Real.log (1 + u_star t) * p.θ * (x_star t) ^ (p.θ - 1)| ≤
        M₂' * Real.log (1 + M_u') := by
      rw [show p.β * Real.log (1 + u_star t) * p.θ * (x_star t) ^ (p.θ - 1) =
        (p.β * p.θ * (x_star t) ^ (p.θ - 1)) * Real.log (1 + u_star t) by ring,
        abs_mul, abs_of_nonneg hlog_nn]
      exact mul_le_mul h2 hlog_le hlog_nn (le_max_left 0 M₂)
    have htri := abs_sub ((1 + p.ρ * 0) * p.k * p.α * (x_star t) ^ (p.α - 1) - p.μ -
      p.β * Real.log (1 + u_star t) * p.θ * (x_star t) ^ (p.θ - 1)) (p.γ * Real.log 1)
    have htri2 := abs_sub ((1 + p.ρ * 0) * p.k * p.α * (x_star t) ^ (p.α - 1) - p.μ)
      (p.β * Real.log (1 + u_star t) * p.θ * (x_star t) ^ (p.θ - 1))
    linarith

private lemma reduced_fu_neg (p : CounterTerrorParams) (hp : p.Admissible)
    {x_star u_star : ℝ → ℝ} (hx_pos : ∀ t ≥ 0, 0 < x_star t)
    (hu_nonneg : ∀ t ≥ 0, 0 ≤ u_star t) (t : ℝ) (ht : 0 ≤ t) :
    -(p.β * (x_star t) ^ p.θ / (1 + u_star t)) < 0 := by
  have ⟨_, _, _, _, _, _, hβ, _, _, _, _⟩ := (CounterTerrorParams.admissible_iff p).mp hp
  have hxθ : 0 < (x_star t) ^ p.θ := Real.rpow_pos_of_pos (hx_pos t ht) _
  have h1u : 0 < 1 + u_star t := by linarith [hu_nonneg t ht]
  linarith [div_pos (mul_pos hβ hxθ) h1u]

/-- **Repaired Theorem 1 for the reduced 1D (`v ≡ 0`) counter-terrorism `linearHamiltonian`.**
Along any continuous state trajectory `x_star > 0` and piecewise-continuous control `u_star ≥ 0`
(continuous off finite breakpoint sets `B_u T` and bounded on compact intervals `[0, T]`) with
continuous `lam` solving the adjoint ODE off finite `F_lam T`, pointwise `linearHamiltonian`
minimization on `[0, ∞)`, and vanishing integrating-factor costate at infinity, both `0 < lam 0`
and exact `coordFunctional` complementarity hold for all `t ≥ 0`. -/
theorem counterTerror_reduced_theorem1
    (p : CounterTerrorParams) (hp : p.Admissible)
    {x_star u_star lam : ℝ → ℝ} {F_lam B_u : ℝ → Finset ℝ}
    (hx_cont : ContinuousOn x_star (Ici 0))
    (hu_pw : ∀ T : ℝ, 0 ≤ T →
      (∀ t ∈ Ioo 0 T \ (B_u T : Set ℝ), ContinuousAt u_star t) ∧
        ∃ M : ℝ, ∀ t ∈ Icc 0 T, u_star t ≤ M)
    (hlam_cont : ContinuousOn lam (Ici 0))
    (hx_pos : ∀ t ≥ 0, 0 < x_star t)
    (hu_nonneg : ∀ t ≥ 0, 0 ≤ u_star t)
    (hlam_deriv : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
      HasDerivAt lam (-(p.c * Real.exp (-p.r * t) +
        lam t * flowDerivX p (x_star t) (u_star t) 0)) t)
    (hmin : ∀ t ≥ 0, ∀ u ≥ 0,
      linearHamiltonian p t (x_star t) (u_star t) 0 (lam t) ≤
        linearHamiltonian p t (x_star t) u 0 (lam t))
    (htend : Tendsto (fun t ↦
      lam t * Real.exp (∫ s in (0 : ℝ)..t, flowDerivX p (x_star s) (u_star s) 0))
      atTop (𝓝 0)) :
    let F_x : ℝ → ℝ := fun s ↦ p.c * Real.exp (-p.r * s)
    let F_u : ℝ → ℝ := fun s ↦ 2 * u_star s * Real.exp (-p.r * s)
    let f_x : ℝ → ℝ := fun s ↦ flowDerivX p (x_star s) (u_star s) 0
    let f_u : ℝ → ℝ := fun s ↦ -(p.β * (x_star s) ^ p.θ / (1 + u_star s))
    0 < lam 0 ∧
      ∀ t ≥ 0,
        (0 < u_star t → Dynamics.coordFunctional F_x F_u f_x f_u t = lam 0) ∧
          (u_star t = 0 → lam 0 ≤ Dynamics.coordFunctional F_x F_u f_x f_u t) := by
  have ⟨_, _, _, _, _, _, _, _, _, hc, _⟩ := (CounterTerrorParams.admissible_iff p).mp hp
  let F_x : ℝ → ℝ := fun s ↦ p.c * Real.exp (-p.r * s)
  let F_u : ℝ → ℝ := fun s ↦ 2 * u_star s * Real.exp (-p.r * s)
  let f_x : ℝ → ℝ := fun s ↦ flowDerivX p (x_star s) (u_star s) 0
  let f_u : ℝ → ℝ := fun s ↦ -(p.β * (x_star s) ^ p.θ / (1 + u_star s))
  have hFx_cont : ContinuousOn F_x (Ici 0) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn
  have hfx_pw := flowDerivX_zero_piecewise p hx_cont hu_pw hx_pos hu_nonneg
  have hlam_ode : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
      HasDerivAt lam (-F_x t - lam t * f_x t) t := fun T hT t ht ↦ by
    simpa only [F_x, f_x, neg_add_rev, sub_eq_add_neg, add_comm] using hlam_deriv T hT t ht
  have hkkt : ∀ t ≥ 0, 0 ≤ F_u t + lam t * f_u t ∧ (0 < u_star t → F_u t + lam t * f_u t = 0) :=
      fun t ht ↦ by
    have hd := hasDerivAt_linearHamiltonian_u p t (x_star t)
      (u := u_star t) (by linarith [hu_nonneg t ht]) 0 (lam t)
    have hrew : 2 * u_star t * Real.exp (-p.r * t) -
        p.β * lam t * (x_star t) ^ p.θ / (1 + u_star t) = F_u t + lam t * f_u t := by
      dsimp [F_u, f_u]; ring
    rw [hrew] at hd
    exact kkt_of_hasDerivAt_isMinOn_Ici hd (hmin t ht) (hu_nonneg t ht)
  refine ⟨?_, ?_⟩
  · exact theorem1_pos_costate_init_piecewise (t₀ := 0) le_rfl hFx_cont hfx_pw
      (fun T _ ↦ hlam_cont.mono Icc_subset_Ici_self) hlam_ode
      (fun t _ ↦ mul_nonneg hc.le (Real.exp_pos _).le)
      (by dsimp [F_x]; rw [mul_zero, Real.exp_zero, mul_one]; exact hc) htend
  · exact theorem1_complementarity_piecewise (fun T _ ↦ hFx_cont.mono Icc_subset_Ici_self)
      hfx_pw (fun T _ ↦ hlam_cont.mono Icc_subset_Ici_self)
      hlam_ode (reduced_fu_neg p hp hx_pos hu_nonneg)
      (fun t ht ↦ (hkkt t ht).1) (fun t ht ↦ (hkkt t ht).2)

/-- **Repaired Theorem 1 for the reduced 1D (`v ≡ 0`) Section 6.2 `quadHamiltonian`.** Under the
same continuous state, piecewise-continuous control `u_star ≥ 0`, minimization, adjoint-ODE, and
integrating-factor transversality hypotheses for `quadHamiltonian`, both `0 < lam 0` and exact
`coordFunctional` complementarity hold. -/
theorem counterTerror_reduced_quad_theorem1
    (p : CounterTerrorParams) (hp : p.Admissible)
    {x_star u_star lam : ℝ → ℝ} {F_lam B_u : ℝ → Finset ℝ}
    (hx_cont : ContinuousOn x_star (Ici 0))
    (hu_pw : ∀ T : ℝ, 0 ≤ T →
      (∀ t ∈ Ioo 0 T \ (B_u T : Set ℝ), ContinuousAt u_star t) ∧
        ∃ M : ℝ, ∀ t ∈ Icc 0 T, u_star t ≤ M)
    (hlam_cont : ContinuousOn lam (Ici 0))
    (hx_pos : ∀ t ≥ 0, 0 < x_star t)
    (hu_nonneg : ∀ t ≥ 0, 0 ≤ u_star t)
    (hlam_deriv : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
      HasDerivAt lam (-(2 * p.c * x_star t * Real.exp (-p.r * t) +
        lam t * flowDerivX p (x_star t) (u_star t) 0)) t)
    (hmin : ∀ t ≥ 0, ∀ u ≥ 0,
      quadHamiltonian p t (x_star t) (u_star t) 0 (lam t) ≤
        quadHamiltonian p t (x_star t) u 0 (lam t))
    (htend : Tendsto (fun t ↦
      lam t * Real.exp (∫ s in (0 : ℝ)..t, flowDerivX p (x_star s) (u_star s) 0))
      atTop (𝓝 0)) :
    let F_x : ℝ → ℝ := fun s ↦ 2 * p.c * x_star s * Real.exp (-p.r * s)
    let F_u : ℝ → ℝ := fun s ↦ 2 * u_star s * Real.exp (-p.r * s)
    let f_x : ℝ → ℝ := fun s ↦ flowDerivX p (x_star s) (u_star s) 0
    let f_u : ℝ → ℝ := fun s ↦ -(p.β * (x_star s) ^ p.θ / (1 + u_star s))
    0 < lam 0 ∧
      ∀ t ≥ 0,
        (0 < u_star t → Dynamics.coordFunctional F_x F_u f_x f_u t = lam 0) ∧
          (u_star t = 0 → lam 0 ≤ Dynamics.coordFunctional F_x F_u f_x f_u t) := by
  have ⟨_, _, _, _, _, _, _, _, _, hc, _⟩ := (CounterTerrorParams.admissible_iff p).mp hp
  let F_x : ℝ → ℝ := fun s ↦ 2 * p.c * x_star s * Real.exp (-p.r * s)
  let F_u : ℝ → ℝ := fun s ↦ 2 * u_star s * Real.exp (-p.r * s)
  let f_x : ℝ → ℝ := fun s ↦ flowDerivX p (x_star s) (u_star s) 0
  let f_u : ℝ → ℝ := fun s ↦ -(p.β * (x_star s) ^ p.θ / (1 + u_star s))
  have hFx_cont : ContinuousOn F_x (Ici 0) :=
    ((continuousOn_const.mul hx_cont).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hfx_pw := flowDerivX_zero_piecewise p hx_cont hu_pw hx_pos hu_nonneg
  have hlam_ode : ∀ T : ℝ, 0 ≤ T → ∀ t ∈ Ioo 0 T \ (F_lam T : Set ℝ),
      HasDerivAt lam (-F_x t - lam t * f_x t) t := fun T hT t ht ↦ by
    simpa only [F_x, f_x, neg_add_rev, sub_eq_add_neg, add_comm] using hlam_deriv T hT t ht
  have hkkt : ∀ t ≥ 0, 0 ≤ F_u t + lam t * f_u t ∧ (0 < u_star t → F_u t + lam t * f_u t = 0) :=
      fun t ht ↦ by
    have hd := hasDerivAt_quadHamiltonian_u p t (x_star t)
      (u := u_star t) (by linarith [hu_nonneg t ht]) 0 (lam t)
    have hrew : 2 * u_star t * Real.exp (-p.r * t) -
        p.β * lam t * (x_star t) ^ p.θ / (1 + u_star t) = F_u t + lam t * f_u t := by
      dsimp [F_u, f_u]; ring
    rw [hrew] at hd
    exact kkt_of_hasDerivAt_isMinOn_Ici hd (hmin t ht) (hu_nonneg t ht)
  refine ⟨?_, ?_⟩
  · exact theorem1_pos_costate_init_piecewise (t₀ := 0) le_rfl hFx_cont hfx_pw
      (fun T _ ↦ hlam_cont.mono Icc_subset_Ici_self) hlam_ode
      (fun t ht ↦ mul_nonneg (mul_nonneg (by positivity) (hx_pos t ht).le) (Real.exp_pos _).le)
      (by
        dsimp [F_x]; rw [mul_zero, Real.exp_zero, mul_one]
        exact mul_pos (by positivity) (hx_pos 0 le_rfl)) htend
  · exact theorem1_complementarity_piecewise (fun T _ ↦ hFx_cont.mono Icc_subset_Ici_self)
      hfx_pw (fun T _ ↦ hlam_cont.mono Icc_subset_Ici_self)
      hlam_ode (reduced_fu_neg p hp hx_pos hu_nonneg)
      (fun t ht ↦ (hkkt t ht).1) (fun t ht ↦ (hkkt t ht).2)

end ReducedMaximumCondition

/-! ### Erratum 1 Counterexamples to Theorem 1 in General Form -/

section ErratumTheorem1

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
  simpa only [Function.comp_def, mul_neg_one, neg_eq_zero] using (hasDerivAt_neg' t).exp

private lemma intervalIntegral_exp_neg (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.exp (-t) = 1 - Real.exp (-T) := by
  have hF : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := fun t _ ↦ by
    simpa only [neg_neg] using (hasDerivAt_exp_neg t).fun_neg
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 T)
  rw [hid, neg_zero, Real.exp_zero]
  ring

private lemma tendsto_exp_neg_zero : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

private lemma tendsto_improper_of_abs_le_const_mul_exp_neg {h : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hint : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable h volume 0 T)
    (hbdd : ∀ t ≥ 0, |h t| ≤ M * Real.exp (-t)) :
    ∃ J : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, h t) atTop (𝓝 J) := by
  have hh_Ioi : IntegrableOn h (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded M 0 (fun T ↦ ?_)
      (tendsto_id : Tendsto (fun T : ℝ ↦ T) atTop atTop) ?_
    · rcases le_or_gt T 0 with hT0 | hT0
      · simp [Ioc_eq_empty_of_le hT0]
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0.le).mp (hint T hT0.le)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hMaj : IntervalIntegrable (fun t ↦ M * Real.exp (-t)) volume 0 T :=
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 T
      have hmono : ∫ t in (0 : ℝ)..T, ‖h t‖ ≤ ∫ t in (0 : ℝ)..T, M * Real.exp (-t) := by
        refine intervalIntegral.integral_mono_on hT (hint T hT).norm hMaj fun t ht ↦ ?_
        rw [Real.norm_eq_abs]
        exact hbdd t ht.1
      rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_neg T] at hmono
      have hle : M * (1 - Real.exp (-T)) ≤ M := by nlinarith [Real.exp_pos (-T)]
      exact hmono.trans hle
  exact ⟨∫ t in Ioi (0 : ℝ), h t, intervalIntegral_tendsto_integral_Ioi 0 hh_Ioi tendsto_id⟩

private lemma erratumNegCostate_global :
    let G : ℝ → ℝ → ℝ := fun x u ↦ (1 - Real.exp (-u ^ 2)) - Real.arctan x
    let F : ℝ → ℝ → ℝ → ℝ := fun t x u ↦ G x u * Real.exp (-t)
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ -u
    let Ω : Set ℝ := Ici 0
    let x_star : ℝ → ℝ := fun _ ↦ 1
    let u_star : ℝ → ℝ := fun _ ↦ 0
    (∀ x u : ℝ, |G x u| ≤ 1 + Real.pi / 2) ∧
      Dynamics.IsInfiniteHorizonProcess f F Ω 0 1 x_star u_star ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, F t (x_star t) (u_star t)) atTop
        (𝓝 (-(Real.pi / 4))) ∧
      (∀ x u : ℝ → ℝ, Dynamics.IsInfiniteHorizonProcess f F Ω 0 1 x u →
        ∃ J : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, F t (x t) (u t)) atTop (𝓝 J) ∧
          -(Real.pi / 4) ≤ J) := by
  dsimp only
  let G : ℝ → ℝ → ℝ := fun x u ↦ (1 - Real.exp (-u ^ 2)) - Real.arctan x
  let F : ℝ → ℝ → ℝ → ℝ := fun t x u ↦ G x u * Real.exp (-t)
  let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ -u
  let Ω : Set ℝ := Ici 0
  let x_star : ℝ → ℝ := fun _ ↦ 1
  let u_star : ℝ → ℝ := fun _ ↦ 0
  have hG_bdd : ∀ x u : ℝ, |G x u| ≤ 1 + Real.pi / 2 := fun x u ↦ by
    have hexp0 : 0 < Real.exp (-u ^ 2) := Real.exp_pos _
    have hexp1 : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg u))
    have h1 : |1 - Real.exp (-u ^ 2)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |Real.arctan x| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
    exact (abs_sub (1 - Real.exp (-u ^ 2)) (Real.arctan x)).trans (add_le_add h1 h2)
  have hF_star_eq (t : ℝ) : F t (x_star t) (u_star t) = -(Real.pi / 4) * Real.exp (-t) := by
    simp only [F, G, x_star, u_star, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, Real.exp_zero, sub_self, Real.arctan_one, zero_sub]
  have hadm_star : Dynamics.IsInfiniteHorizonProcess f F Ω 0 1 x_star u_star := by
    rw [Dynamics.isInfiniteHorizonProcess_iff]
    intro T _
    rw [Dynamics.isPiecewiseAdmissibleProcess_iff]
    refine ⟨rfl, continuousOn_const, fun _ _ ↦ le_rfl, ?_, ?_, ∅, fun t _ ↦ ?_⟩
    · simpa only [f, u_star, neg_zero] using continuous_const.intervalIntegrable 0 T
    · simp_rw [hF_star_eq]
      exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 T
    · simpa only [x_star, f, u_star, neg_zero] using hasDerivAt_const t (1 : ℝ)
  have hJ_star :
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, F t (x_star t) (u_star t)) atTop
        (𝓝 (-(Real.pi / 4))) := by
    have heq (T : ℝ) :
        (∫ t in (0 : ℝ)..T, F t (x_star t) (u_star t)) =
          -(Real.pi / 4) * (1 - Real.exp (-T)) := by
      simp_rw [hF_star_eq, intervalIntegral.integral_const_mul, intervalIntegral_exp_neg T]
    simp_rw [heq]
    have ht : Tendsto (fun T ↦ -(Real.pi / 4) * (1 - Real.exp (-T))) atTop
        (𝓝 (-(Real.pi / 4) * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_exp_neg_zero)
    simpa only [sub_zero, mul_one] using ht
  refine ⟨hG_bdd, hadm_star, hJ_star, fun x u hadm ↦ ?_⟩
  have hF_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t ↦ F t (x t) (u t)) volume 0 T :=
    fun T hT ↦ ((Dynamics.isPiecewiseAdmissibleProcess_iff).mp
      ((Dynamics.isInfiniteHorizonProcess_iff.mp hadm) T hT)).2.2.2.2.1
  have hF_bdd : ∀ t ≥ 0, |F t (x t) (u t)| ≤ (1 + Real.pi / 2) * Real.exp (-t) := fun t _ ↦ by
    dsimp [F]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hG_bdd (x t) (u t)) (Real.exp_pos _).le
  obtain ⟨J, hJ⟩ := tendsto_improper_of_abs_le_const_mul_exp_neg
    (by linarith [Real.pi_pos]) hF_int hF_bdd
  have hx_le : ∀ t ≥ 0, x t ≤ 1 := fun t ht ↦ by
    obtain ⟨hx0, hx_cont, hu_mem, hf_int, _, F_brk, hdx⟩ :=
      (Dynamics.isPiecewiseAdmissibleProcess_iff).mp
        ((Dynamics.isInfiniteHorizonProcess_iff.mp hadm) t ht)
    have hcont_u : ContinuousOn x (uIcc 0 t) := (uIcc_of_le ht).symm ▸ hx_cont
    have hderiv_u : ∀ s ∈ Ioo (min 0 t) (max 0 t) \ (F_brk : Set ℝ),
        HasDerivAt x (-u s) s := fun s hs ↦ by
      rw [min_eq_left ht, max_eq_right ht] at hs; exact hdx s hs
    have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hcont_u hderiv_u hf_int
    have hnonpos : ∫ s in (0 : ℝ)..t, (-u s) ≤ 0 := by
      have h0 : ∫ s in (0 : ℝ)..t, (-u s) ≤ ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
        intervalIntegral.integral_mono_on ht hf_int intervalIntegrable_const
          fun s hs ↦ neg_nonpos.mpr (hu_mem s hs)
      simpa only [intervalIntegral.integral_zero] using h0
    linarith
  have hfin_le : ∀ T ≥ 0,
      ∫ t in (0 : ℝ)..T, F t (x_star t) (u_star t) ≤ ∫ t in (0 : ℝ)..T, F t (x t) (u t) :=
    fun T hT ↦ intervalIntegral.integral_mono_on hT
      (((Dynamics.isPiecewiseAdmissibleProcess_iff).mp
        ((Dynamics.isInfiniteHorizonProcess_iff.mp hadm_star) T hT)).2.2.2.2.1)
      (hF_int T hT) fun t ht ↦ by
        have harctan : Real.arctan (x t) ≤ Real.arctan 1 := Real.arctan_mono (hx_le t ht.1)
        have hexp1 : Real.exp (-(u t) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        have hG_le : G (x_star t) (u_star t) ≤ G (x t) (u t) := by
          dsimp [G, x_star, u_star]
          rw [show -(0 : ℝ) ^ 2 = 0 by ring, Real.exp_zero, sub_self, zero_sub]
          linarith
        exact mul_le_mul_of_nonneg_right hG_le (Real.exp_pos _).le
  exact ⟨J, hJ, le_of_tendsto_of_tendsto hJ_star hJ
    ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ hfin_le T hT)⟩

/-- **Erratum 1 Counterexample A (negative initial costate when `F_x < 0`).**
On `(OCP 1)` with discount rate `r = 1 > 0`, bounded smooth current cost
`G(x, u) = (1 - exp(-u²)) - arctan x` (`|G| ≤ 1 + π / 2`), dynamics `f(x, u) = -u`
(`f_u = -1 < 0`), `x₀ = 1`, and control set `[0, ∞)`: the trajectory `(x* ≡ 1, u* ≡ 0)` is a
global minimizer over all infinite-horizon admissible processes `(x, u)` with `ẋ = -u`, `u ≥ 0`,
and `λ(t) = -(1/2) e^{-t}` solves the adjoint ODE with `λ(t) → 0`, `H(t) → 0`, and Pontryagin
minimization at `u* ≡ 0`; yet `coordFunctional 0 = 0` and `coordFunctional 1 < 0`, so no constant
`K > 0` satisfies `K ≤ coordFunctional ... t` for all `t ≥ 0`. -/
theorem erratum_thm1_general_neg_costate :
    let G : ℝ → ℝ → ℝ := fun x u ↦ (1 - Real.exp (-u ^ 2)) - Real.arctan x
    let F : ℝ → ℝ → ℝ → ℝ := fun t x u ↦ G x u * Real.exp (-t)
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ -u
    let Ω : Set ℝ := Ici 0
    let x_star : ℝ → ℝ := fun _ ↦ 1
    let u_star : ℝ → ℝ := fun _ ↦ 0
    let lam : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.exp (-t)
    let F_x : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.exp (-t)
    let F_u : ℝ → ℝ := fun _ ↦ 0
    let f_x : ℝ → ℝ := fun _ ↦ 0
    let f_u : ℝ → ℝ := fun _ ↦ -1
    (∀ x u : ℝ, |G x u| ≤ 1 + Real.pi / 2) ∧
      Dynamics.IsInfiniteHorizonProcess f F Ω 0 1 x_star u_star ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, F t (x_star t) (u_star t)) atTop
        (𝓝 (-(Real.pi / 4))) ∧
      (∀ x u : ℝ → ℝ, Dynamics.IsInfiniteHorizonProcess f F Ω 0 1 x u →
        ∃ J : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, F t (x t) (u t)) atTop (𝓝 J) ∧
          -(Real.pi / 4) ≤ J) ∧
      (∀ t : ℝ, HasDerivAt (fun x ↦ F t x (u_star t)) (F_x t) (x_star t)) ∧
      (∀ t : ℝ, HasDerivAt (fun u ↦ F t (x_star t) u) (F_u t) (u_star t)) ∧
      (∀ t : ℝ, HasDerivAt (fun x ↦ f t x (u_star t)) (f_x t) (x_star t)) ∧
      (∀ t : ℝ, HasDerivAt (fun u ↦ f t (x_star t) u) (f_u t) (u_star t)) ∧
      (∀ t : ℝ, HasDerivAt lam (-F_x t - lam t * f_x t) t) ∧
      Tendsto lam atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Dynamics.pontryaginHamiltonian f F t (x_star t) (lam t) (u_star t))
        atTop (𝓝 0) ∧
      (∀ t ≥ 0, ∀ u ≥ 0,
        Dynamics.pontryaginHamiltonian f F t (x_star t) (lam t) (u_star t) ≤
          Dynamics.pontryaginHamiltonian f F t (x_star t) (lam t) u) ∧
      Dynamics.coordFunctional F_x F_u f_x f_u 0 = 0 ∧
      Dynamics.coordFunctional F_x F_u f_x f_u 1 < 0 ∧
      ∀ K > 0, ¬ (∀ t ≥ 0, K ≤ Dynamics.coordFunctional F_x F_u f_x f_u t) := by
  dsimp only
  let G : ℝ → ℝ → ℝ := fun x u ↦ (1 - Real.exp (-u ^ 2)) - Real.arctan x
  let F : ℝ → ℝ → ℝ → ℝ := fun t x u ↦ G x u * Real.exp (-t)
  let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ -u
  let x_star : ℝ → ℝ := fun _ ↦ 1
  let u_star : ℝ → ℝ := fun _ ↦ 0
  let lam : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.exp (-t)
  let F_x : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.exp (-t)
  let F_u : ℝ → ℝ := fun _ ↦ 0
  let f_x : ℝ → ℝ := fun _ ↦ 0
  let f_u : ℝ → ℝ := fun _ ↦ -1
  obtain ⟨hG_bdd, hadm_star, hJ_star, hglobal⟩ := erratumNegCostate_global
  have hF_star_eq (t : ℝ) : F t (x_star t) (u_star t) = -(Real.pi / 4) * Real.exp (-t) := by
    simp only [F, G, x_star, u_star, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, Real.exp_zero, sub_self, Real.arctan_one, zero_sub]
  have hFx_d : ∀ t : ℝ, HasDerivAt (fun x ↦ F t x (u_star t)) (F_x t) (x_star t) := fun t ↦ by
    have ha := (Real.hasDerivAt_arctan (1 : ℝ)).const_sub (1 - Real.exp (-(0 : ℝ) ^ 2))
    refine ((ha.mul_const (Real.exp (-t))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp [F_x]; norm_num
  have hFu_d : ∀ t : ℝ, HasDerivAt (fun u ↦ F t (x_star t) u) (F_u t) (u_star t) := fun t ↦ by
    have hsq : HasDerivAt (fun u : ℝ ↦ -(u ^ 2)) (-(2 * (0 : ℝ))) 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).fun_neg
    have h1 := ((hsq.exp).const_sub (1 : ℝ)).sub_const (Real.arctan 1)
    refine ((h1.mul_const (Real.exp (-t))).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ rfl)).congr_deriv ?_
    dsimp [F_u]; ring
  have hfx_d : ∀ t : ℝ, HasDerivAt (fun x ↦ f t x (u_star t)) (f_x t) (x_star t) := fun t ↦
    hasDerivAt_const (x_star t) (-u_star t)
  have hfu_d : ∀ t : ℝ, HasDerivAt (fun u ↦ f t (x_star t) u) (f_u t) (u_star t) := fun t ↦ by
    simpa only [f, f_u] using hasDerivAt_neg' (u_star t)
  have hlam_d : ∀ t : ℝ, HasDerivAt lam (-F_x t - lam t * f_x t) t := fun t ↦ by
    refine ((hasDerivAt_exp_neg t).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    dsimp [F_x, lam, f_x]; ring
  have hlam_tend : Tendsto lam atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_exp_neg_zero
  have hH_tend :
      Tendsto (fun t ↦ Dynamics.pontryaginHamiltonian f F t (x_star t) (lam t) (u_star t))
        atTop (𝓝 0) := by
    have hcongr : ∀ t : ℝ,
        Dynamics.pontryaginHamiltonian f F t (x_star t) (lam t) (u_star t) =
          -(Real.pi / 4) * Real.exp (-t) := fun t ↦ by
      rw [Dynamics.pontryaginHamiltonian_apply, Real.inner_apply, hF_star_eq t]
      simp only [f, u_star, neg_zero, mul_zero, add_zero]
    simp_rw [hcongr]
    simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_exp_neg_zero
  have hmin : ∀ t ≥ 0, ∀ u ≥ 0,
      Dynamics.pontryaginHamiltonian f F t (x_star t) (lam t) (u_star t) ≤
        Dynamics.pontryaginHamiltonian f F t (x_star t) (lam t) u := fun t _ u hu ↦ by
    rw [Dynamics.pontryaginHamiltonian_apply, Dynamics.pontryaginHamiltonian_apply,
      Real.inner_apply, Real.inner_apply, hF_star_eq t]
    have hdiff : F t (x_star t) u + lam t * f t (x_star t) u -
        (-(Real.pi / 4) * Real.exp (-t) + lam t * f t (x_star t) (u_star t)) =
        Real.exp (-t) * ((1 - Real.exp (-u ^ 2)) + (1 / 2 : ℝ) * u) := by
      dsimp [F, G, f, x_star, u_star, lam]; rw [Real.arctan_one]; ring
    have hexp1 : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg u))
    have hnonneg : 0 ≤ Real.exp (-t) * ((1 - Real.exp (-u ^ 2)) + (1 / 2 : ℝ) * u) :=
      mul_nonneg (Real.exp_pos _).le (by linarith)
    linarith
  have hcoord_eq (t : ℝ) :
      Dynamics.coordFunctional F_x F_u f_x f_u t = -(1 / 2 : ℝ) * (1 - Real.exp (-t)) := by
    rw [Dynamics.coordFunctional_apply]
    have hzero : ∫ s in (0 : ℝ)..t, f_x s = 0 := by simp [f_x]
    have hint_eq : (fun s : ℝ ↦ F_x s * Real.exp (∫ z in (0 : ℝ)..s, f_x z)) =
        fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-s) := by
      ext s; simp [f_x, F_x]
    rw [hzero, Real.exp_zero, hint_eq, intervalIntegral.integral_const_mul,
      intervalIntegral_exp_neg t]
    dsimp [F_u, f_u]; ring
  have hcoord0 : Dynamics.coordFunctional F_x F_u f_x f_u 0 = 0 := by
    rw [hcoord_eq 0, neg_zero, Real.exp_zero, sub_self, mul_zero]
  have hcoord1 : Dynamics.coordFunctional F_x F_u f_x f_u 1 < 0 := by
    rw [hcoord_eq 1]
    have hexp1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  exact ⟨hG_bdd, hadm_star, hJ_star, hglobal, hFx_d, hFu_d, hfx_d, hfu_d, hlam_d,
    hlam_tend, hH_tend, hmin, hcoord0, hcoord1,
    fun K _ hforall ↦ by linarith [hforall 0 le_rfl, hcoord0]⟩

private lemma erratumPosFu_global :
    let G : ℝ → ℝ → ℝ := fun x u ↦ Real.arctan x + Real.arctan u
    let F : ℝ → ℝ → ℝ → ℝ := fun t x u ↦ G x u * Real.exp (-t)
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ u
    let Ω : Set ℝ := Ici 0
    let x_star : ℝ → ℝ := fun _ ↦ 0
    let u_star : ℝ → ℝ := fun _ ↦ 0
    (∀ x u : ℝ, |G x u| ≤ Real.pi) ∧
      Dynamics.IsInfiniteHorizonProcess f F Ω 0 0 x_star u_star ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, F t (x_star t) (u_star t)) atTop (𝓝 0) ∧
      (∀ x u : ℝ → ℝ, Dynamics.IsInfiniteHorizonProcess f F Ω 0 0 x u →
        ∃ J : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, F t (x t) (u t)) atTop (𝓝 J) ∧ 0 ≤ J) := by
  dsimp only
  let G : ℝ → ℝ → ℝ := fun x u ↦ Real.arctan x + Real.arctan u
  let F : ℝ → ℝ → ℝ → ℝ := fun t x u ↦ G x u * Real.exp (-t)
  let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ u
  let Ω : Set ℝ := Ici 0
  let x_star : ℝ → ℝ := fun _ ↦ 0
  let u_star : ℝ → ℝ := fun _ ↦ 0
  have hG_bdd : ∀ x u : ℝ, |G x u| ≤ Real.pi := fun x u ↦ by
    have h1 : |Real.arctan x| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
    have h2 : |Real.arctan u| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan u).le, (Real.arctan_lt_pi_div_two u).le⟩
    exact (abs_add_le _ _).trans (by linarith)
  have hadm_star : Dynamics.IsInfiniteHorizonProcess f F Ω 0 0 x_star u_star := by
    rw [Dynamics.isInfiniteHorizonProcess_iff]
    intro T _
    rw [Dynamics.isPiecewiseAdmissibleProcess_iff]
    refine ⟨rfl, continuousOn_const, fun _ _ ↦ le_rfl, ?_, ?_, ∅, fun t _ ↦ ?_⟩
    · simpa only [f, u_star] using continuous_const.intervalIntegrable 0 T
    · simpa only [F, G, x_star, u_star, Real.arctan_zero, add_zero, zero_mul] using
        continuous_const.intervalIntegrable 0 T
    · simpa only [x_star, f, u_star] using hasDerivAt_const t (0 : ℝ)
  have hJ_star :
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, F t (x_star t) (u_star t)) atTop (𝓝 0) := by
    have h0 : ∀ t : ℝ, F t (x_star t) (u_star t) = 0 := fun t ↦ by simp [F, G, x_star, u_star]
    simp_rw [h0, intervalIntegral.integral_zero]
    exact tendsto_const_nhds
  refine ⟨hG_bdd, hadm_star, hJ_star, fun x u hadm ↦ ?_⟩
  have hF_int : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t ↦ F t (x t) (u t)) volume 0 T :=
    fun T hT ↦ ((Dynamics.isPiecewiseAdmissibleProcess_iff).mp
      ((Dynamics.isInfiniteHorizonProcess_iff.mp hadm) T hT)).2.2.2.2.1
  have hF_bdd : ∀ t ≥ 0, |F t (x t) (u t)| ≤ Real.pi * Real.exp (-t) := fun t _ ↦ by
    dsimp [F]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hG_bdd (x t) (u t)) (Real.exp_pos _).le
  obtain ⟨J, hJ⟩ := tendsto_improper_of_abs_le_const_mul_exp_neg
    Real.pi_pos.le hF_int hF_bdd
  have hx_nn : ∀ t ≥ 0, 0 ≤ x t := fun t ht ↦ by
    obtain ⟨hx0, hx_cont, hu_mem, hf_int, _, F_brk, hdx⟩ :=
      (Dynamics.isPiecewiseAdmissibleProcess_iff).mp
        ((Dynamics.isInfiniteHorizonProcess_iff.mp hadm) t ht)
    have hcont_u : ContinuousOn x (uIcc 0 t) := (uIcc_of_le ht).symm ▸ hx_cont
    have hderiv_u : ∀ s ∈ Ioo (min 0 t) (max 0 t) \ (F_brk : Set ℝ),
        HasDerivAt x (u s) s := fun s hs ↦ by
      rw [min_eq_left ht, max_eq_right ht] at hs; exact hdx s hs
    have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset hcont_u hderiv_u hf_int
    have hpos : 0 ≤ ∫ s in (0 : ℝ)..t, u s :=
      intervalIntegral.integral_nonneg ht fun s hs ↦ hu_mem s hs
    linarith
  have hnonneg : ∀ T ≥ 0, 0 ≤ ∫ t in (0 : ℝ)..T, F t (x t) (u t) := fun T hT ↦ by
    obtain ⟨_, _, hu_mem, _, _, _, _⟩ :=
      (Dynamics.isPiecewiseAdmissibleProcess_iff).mp
        ((Dynamics.isInfiniteHorizonProcess_iff.mp hadm) T hT)
    refine intervalIntegral.integral_nonneg hT fun t ht ↦ ?_
    have ha1 : 0 ≤ Real.arctan (x t) := by
      simpa only [Real.arctan_zero] using Real.arctan_mono (hx_nn t ht.1)
    have ha2 : 0 ≤ Real.arctan (u t) := by
      simpa only [Real.arctan_zero] using Real.arctan_mono (hu_mem t ht)
    exact mul_nonneg (add_nonneg ha1 ha2) (Real.exp_pos _).le
  exact ⟨J, hJ, ge_of_tendsto hJ ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ hnonneg T hT)⟩

/-- **Erratum 1 Counterexample B (`coordFunctional` complementarity fails when `f_u > 0`, even with
`λ(0) > 0` and `F_x > 0`).**
On `(OCP 1)` with `r = 1 > 0`, bounded smooth cost `G(x, u) = arctan x + arctan u` (`|G| ≤ π`),
dynamics `f(x, u) = u` (`f_u = +1 > 0`), `x₀ = 0`, and `u ≥ 0`: `(x* ≡ 0, u* ≡ 0)` is a global
minimizer over every infinite-horizon admissible process, `λ(t) = e^{-t}` satisfies `λ(0) = 1 > 0`,
`λ(t) → 0`, `H(t) → 0`, the adjoint ODE, and Pontryagin minimization at `u* ≡ 0`; yet
`coordFunctional 0 = -1 < 0` and `coordFunctional t < 1` for all `t ≥ 0`. -/
theorem erratum_thm1_general_pos_fu :
    let G : ℝ → ℝ → ℝ := fun x u ↦ Real.arctan x + Real.arctan u
    let F : ℝ → ℝ → ℝ → ℝ := fun t x u ↦ G x u * Real.exp (-t)
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ u
    let Ω : Set ℝ := Ici 0
    let x_star : ℝ → ℝ := fun _ ↦ 0
    let u_star : ℝ → ℝ := fun _ ↦ 0
    let lam : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let F_x : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let F_u : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let f_x : ℝ → ℝ := fun _ ↦ 0
    let f_u : ℝ → ℝ := fun _ ↦ 1
    (∀ x u : ℝ, |G x u| ≤ Real.pi) ∧
      Dynamics.IsInfiniteHorizonProcess f F Ω 0 0 x_star u_star ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, F t (x_star t) (u_star t)) atTop (𝓝 0) ∧
      (∀ x u : ℝ → ℝ, Dynamics.IsInfiniteHorizonProcess f F Ω 0 0 x u →
        ∃ J : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, F t (x t) (u t)) atTop (𝓝 J) ∧ 0 ≤ J) ∧
      (∀ t : ℝ, HasDerivAt (fun x ↦ F t x (u_star t)) (F_x t) (x_star t)) ∧
      (∀ t : ℝ, HasDerivAt (fun u ↦ F t (x_star t) u) (F_u t) (u_star t)) ∧
      (∀ t : ℝ, HasDerivAt (fun x ↦ f t x (u_star t)) (f_x t) (x_star t)) ∧
      (∀ t : ℝ, HasDerivAt (fun u ↦ f t (x_star t) u) (f_u t) (u_star t)) ∧
      (∀ t : ℝ, HasDerivAt lam (-F_x t - lam t * f_x t) t) ∧
      0 < lam 0 ∧
      Tendsto lam atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Dynamics.pontryaginHamiltonian f F t (x_star t) (lam t) (u_star t))
        atTop (𝓝 0) ∧
      (∀ t ≥ 0, ∀ u ≥ 0,
        Dynamics.pontryaginHamiltonian f F t (x_star t) (lam t) (u_star t) ≤
          Dynamics.pontryaginHamiltonian f F t (x_star t) (lam t) u) ∧
      Dynamics.coordFunctional F_x F_u f_x f_u 0 = -1 ∧
      (∀ t ≥ 0, Dynamics.coordFunctional F_x F_u f_x f_u t < 1) ∧
      ∀ K > 0, ¬ (∀ t ≥ 0, K ≤ Dynamics.coordFunctional F_x F_u f_x f_u t) := by
  dsimp only
  let G : ℝ → ℝ → ℝ := fun x u ↦ Real.arctan x + Real.arctan u
  let F : ℝ → ℝ → ℝ → ℝ := fun t x u ↦ G x u * Real.exp (-t)
  let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ u
  let x_star : ℝ → ℝ := fun _ ↦ 0
  let u_star : ℝ → ℝ := fun _ ↦ 0
  let lam : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let F_x : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let F_u : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let f_x : ℝ → ℝ := fun _ ↦ 0
  let f_u : ℝ → ℝ := fun _ ↦ 1
  obtain ⟨hG_bdd, hadm_star, hJ_star, hglobal⟩ := erratumPosFu_global
  have hF_star_zero (t : ℝ) : F t (x_star t) (u_star t) = 0 := by simp [F, G, x_star, u_star]
  have hFx_d : ∀ t : ℝ, HasDerivAt (fun x ↦ F t x (u_star t)) (F_x t) (x_star t) := fun t ↦ by
    have ha := (Real.hasDerivAt_arctan (0 : ℝ)).add_const (Real.arctan 0)
    refine ((ha.mul_const (Real.exp (-t))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp [F_x]; norm_num
  have hFu_d : ∀ t : ℝ, HasDerivAt (fun u ↦ F t (x_star t) u) (F_u t) (u_star t) := fun t ↦ by
    have ha := (Real.hasDerivAt_arctan (0 : ℝ)).const_add (Real.arctan 0)
    refine ((ha.mul_const (Real.exp (-t))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp [F_u]; norm_num
  have hfx_d : ∀ t : ℝ, HasDerivAt (fun x ↦ f t x (u_star t)) (f_x t) (x_star t) := fun t ↦
    hasDerivAt_const (x_star t) (u_star t)
  have hfu_d : ∀ t : ℝ, HasDerivAt (fun u ↦ f t (x_star t) u) (f_u t) (u_star t) := fun t ↦ by
    simpa only [f, f_u] using hasDerivAt_id' (u_star t)
  have hlam_d : ∀ t : ℝ, HasDerivAt lam (-F_x t - lam t * f_x t) t := fun t ↦ by
    refine (hasDerivAt_exp_neg t).congr_deriv ?_
    dsimp [F_x, lam, f_x]; ring
  have hH_tend :
      Tendsto (fun t ↦ Dynamics.pontryaginHamiltonian f F t (x_star t) (lam t) (u_star t))
        atTop (𝓝 0) := by
    have hcongr : ∀ t : ℝ,
        Dynamics.pontryaginHamiltonian f F t (x_star t) (lam t) (u_star t) = 0 := fun t ↦ by
      rw [Dynamics.pontryaginHamiltonian_apply, Real.inner_apply, hF_star_zero t]
      simp [f, u_star]
    simp_rw [hcongr]; exact tendsto_const_nhds
  have hmin : ∀ t ≥ 0, ∀ u ≥ 0,
      Dynamics.pontryaginHamiltonian f F t (x_star t) (lam t) (u_star t) ≤
        Dynamics.pontryaginHamiltonian f F t (x_star t) (lam t) u := fun t _ u hu ↦ by
    rw [Dynamics.pontryaginHamiltonian_apply, Dynamics.pontryaginHamiltonian_apply,
      Real.inner_apply, Real.inner_apply, hF_star_zero t]
    have ha : 0 ≤ Real.arctan u := by simpa only [Real.arctan_zero] using Real.arctan_mono hu
    have h0 : lam t * f t (x_star t) (u_star t) = 0 := by simp [f, u_star]
    have hrhs : 0 ≤ F t (x_star t) u + lam t * f t (x_star t) u := by
      dsimp [F, G, f, x_star, lam]; rw [Real.arctan_zero, zero_add]
      exact add_nonneg (mul_nonneg ha (Real.exp_pos _).le) (mul_nonneg (Real.exp_pos _).le hu)
    linarith
  have hcoord_eq (t : ℝ) :
      Dynamics.coordFunctional F_x F_u f_x f_u t = 1 - 2 * Real.exp (-t) := by
    rw [Dynamics.coordFunctional_apply]
    have hzero : ∫ s in (0 : ℝ)..t, f_x s = 0 := by simp [f_x]
    have hint_eq : (fun s : ℝ ↦ F_x s * Real.exp (∫ z in (0 : ℝ)..s, f_x z)) =
        fun s : ℝ ↦ Real.exp (-s) := by ext s; simp [f_x, F_x]
    rw [hzero, Real.exp_zero, hint_eq, intervalIntegral_exp_neg t]
    dsimp [F_u, f_u]; ring
  have hcoord0 : Dynamics.coordFunctional F_x F_u f_x f_u 0 = -1 := by
    rw [hcoord_eq 0, neg_zero, Real.exp_zero]; norm_num
  have hcoord_lt : ∀ t ≥ 0, Dynamics.coordFunctional F_x F_u f_x f_u t < 1 := fun t _ ↦ by
    rw [hcoord_eq t]; linarith [Real.exp_pos (-t)]
  exact ⟨hG_bdd, hadm_star, hJ_star, hglobal, hFx_d, hFu_d, hfx_d, hfu_d, hlam_d,
    by simp, tendsto_exp_neg_zero, hH_tend, hmin, hcoord0, hcoord_lt,
    fun K _ hforall ↦ by linarith [hforall 0 le_rfl, hcoord0]⟩

end ErratumTheorem1

attribute [nolint defsWithUnderscore] ccdStep ccdIter waterBoxMinimizer fireBoxMinimizer

end Papers.arxiv_2501_08706
