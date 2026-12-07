module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hardeep Bassi, Yuanran Zhu, Erika Ye, Pu
   Ren, Alec Dektor, Michael W. Mahoney, Harish S. Bhat, Chao Yang, "RELift: Learned
   Coarse-to-Fine Propagators for Time-Dependent PDEs with Applications to Electron Dynamics",
   arXiv:2509.12220, https://arxiv.org/abs/2509.12220. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Basic
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import Papers.arxiv_2509_12220.Defs

/-!
# Statistical One-Step Risks, Variance Scaling, and Rademacher Symmetrization

Formalizes per-instance one-step propagator loss, population and empirical risks, unbiasedness,
exact $1 / m$ finite-sample variance scaling, the parameter-indexed hypothesis class
`reliftLossClass`, and uniform Rademacher symmetrization of the one-sided deviation functional for
`arXiv:2509.12220` (`2026-03-13` revision) under standard Lean axioms.

## Source correspondence

- `arXiv:2509.12220` (`2026-03-13` revision): Section VI (`main.tex:1142--1150`, item 2) and
  Appendix E (`main.tex:3156--3242`, Eq. (29), Fig. 14).
-/

public section

namespace Papers.arxiv_2509_12220

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### One-Step Instance Loss, Population Risk, Empirical Risk, and Variance Scaling -/

/-- Per-instance one-step propagator error `‖P_f u - effectivePropagator N_θ P_c P u‖`. -/
@[expose] def oneStepLoss {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c) (P : U_f → U_c) (u : U_f) : ℝ :=
  ‖P_f u - effectivePropagator N_θ P_c P u‖

/-- Function-level expansion of `oneStepLoss`. -/
theorem oneStepLoss_def {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c) (P : U_f → U_c) :
    oneStepLoss P_f N_θ P_c P = fun u ↦ ‖P_f u - effectivePropagator N_θ P_c P u‖ := by rfl

/-- Pointwise evaluation of `oneStepLoss`. -/
@[simp, grind =]
theorem oneStepLoss_apply {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c) (P : U_f → U_c) (u : U_f) :
    oneStepLoss P_f N_θ P_c P u = ‖P_f u - effectivePropagator N_θ P_c P u‖ := by rfl

/-- The per-instance one-step propagator loss is everywhere nonnegative. -/
theorem oneStepLoss_nonneg {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c) (P : U_f → U_c) (u : U_f) :
    0 ≤ oneStepLoss P_f N_θ P_c P u := by
  rw [oneStepLoss_apply]; exact norm_nonneg _

/-- Borel measurability of `oneStepLoss` on a second-countable Borel seminormed group. -/
theorem measurable_oneStepLoss {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    [SecondCountableTopology U_f] [MeasurableSpace U_f] [BorelSpace U_f] [MeasurableSpace U_c]
    {P_f : U_f → U_f} {N_θ : U_c → U_f} {P_c : U_c → U_c} {P : U_f → U_c}
    (hPf : Measurable P_f) (hN : Measurable N_θ) (hPc : Measurable P_c) (hP : Measurable P) :
    Measurable (oneStepLoss P_f N_θ P_c P) := by
  rw [oneStepLoss_def]; exact continuous_norm.measurable.comp (hPf.sub (hN.comp (hPc.comp hP)))

/-- Expected one-step propagator risk over fine-grid states drawn from `D`. -/
@[expose] noncomputable def populationRisk {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    [MeasurableSpace U_f] (D : Measure U_f) (P_f : U_f → U_f) (N_θ : U_c → U_f)
    (P_c : U_c → U_c) (P : U_f → U_c) : ℝ :=
  ∫ u, oneStepLoss P_f N_θ P_c P u ∂D

/-- Unfolded integral definition of `populationRisk`. -/
theorem populationRisk_def {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    [MeasurableSpace U_f] (D : Measure U_f) (P_f : U_f → U_f) (N_θ : U_c → U_f)
    (P_c : U_c → U_c) (P : U_f → U_c) :
    populationRisk D P_f N_θ P_c P = ∫ u, oneStepLoss P_f N_θ P_c P u ∂D := by rfl

/-- The population one-step risk is nonnegative for any measure `D`. -/
theorem populationRisk_nonneg {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    [MeasurableSpace U_f] (D : Measure U_f) (P_f : U_f → U_f) (N_θ : U_c → U_f)
    (P_c : U_c → U_c) (P : U_f → U_c) : 0 ≤ populationRisk D P_f N_θ P_c P := by
  rw [populationRisk_def]; exact integral_nonneg fun u ↦ oneStepLoss_nonneg P_f N_θ P_c P u

/-- Empirical one-step propagator risk over `S : Fin m → U_f` via `empiricalExpectation`. -/
@[expose] noncomputable def empiricalRisk {U_f U_c : Type*} [SeminormedAddCommGroup U_f] {m : ℕ}
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c) (P : U_f → U_c) (S : Fin m → U_f) : ℝ :=
  ProbabilityTheory.empiricalExpectation S (oneStepLoss P_f N_θ P_c P)

/-- Identification of `empiricalRisk` with `ProbabilityTheory.empiricalExpectation`. -/
@[simp, grind =]
theorem empiricalRisk_apply {U_f U_c : Type*} [SeminormedAddCommGroup U_f] {m : ℕ}
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c) (P : U_f → U_c) (S : Fin m → U_f) :
    empiricalRisk P_f N_θ P_c P S =
      ProbabilityTheory.empiricalExpectation S (oneStepLoss P_f N_θ P_c P) := by rfl

/-- Explicit finite-sample average expansion `m⁻¹ * ∑ i : Fin m, oneStepLoss ... (S i)`. -/
theorem empiricalRisk_def {U_f U_c : Type*} [SeminormedAddCommGroup U_f] {m : ℕ}
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c) (P : U_f → U_c) (S : Fin m → U_f) :
    empiricalRisk P_f N_θ P_c P S = (m : ℝ)⁻¹ * ∑ i : Fin m, oneStepLoss P_f N_θ P_c P (S i) := by
  rw [empiricalRisk_apply, ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]

/-- The empirical one-step risk is nonnegative for every sample `S`. -/
theorem empiricalRisk_nonneg {U_f U_c : Type*} [SeminormedAddCommGroup U_f] {m : ℕ}
    (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c) (P : U_f → U_c) (S : Fin m → U_f) :
    0 ≤ empiricalRisk P_f N_θ P_c P S := by
  rw [empiricalRisk_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun i _ ↦ oneStepLoss_nonneg P_f N_θ P_c P (S i))

/-- Exact rescaling relation between `phase2Loss` over `K + 1` snapshots and `empiricalRisk`. -/
theorem mul_phase2Loss_eq_mul_empiricalRisk {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    {K : ℕ} (hK : 0 < K) (P_f : U_f → U_f) (N_θ : U_c → U_f) (P_c : U_c → U_c)
    (P : U_f → U_c) (S : Fin (K + 1) → U_f) :
    (K : ℝ) * phase2Loss K P_f N_θ P_c P S =
      ((K + 1 : ℕ) : ℝ) * empiricalRisk P_f N_θ P_c P S := by
  have hKne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  have hK1ne : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
  rw [phase2Loss_def, empiricalRisk_def, mul_inv_cancel_left₀ hKne, mul_inv_cancel_left₀ hK1ne]
  simp only [oneStepLoss_apply]

/-- Unbiasedness of `empiricalRisk` under the product distribution `D^m` for `0 < m`. -/
theorem integral_empiricalRisk_pi {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    [MeasurableSpace U_f] (D : Measure U_f) [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m)
    {P_f : U_f → U_f} {N_θ : U_c → U_f} {P_c : U_c → U_c} {P : U_f → U_c}
    (hint : Integrable (oneStepLoss P_f N_θ P_c P) D) :
    ∫ S : Fin m → U_f, empiricalRisk P_f N_θ P_c P S ∂Measure.pi (fun _ : Fin m ↦ D) =
      populationRisk D P_f N_θ P_c P := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  simp_rw [empiricalRisk_apply, populationRisk_def]
  exact ProbabilityTheory.integral_empiricalExpectation_pi hint

/-- Exact `1 / m` variance scaling of `empiricalRisk` under `D^m` for `0 < m`. -/
theorem variance_empiricalRisk_pi {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    [MeasurableSpace U_f] (D : Measure U_f) [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m)
    {P_f : U_f → U_f} {N_θ : U_c → U_f} {P_c : U_c → U_c} {P : U_f → U_c}
    (hL2 : MemLp (oneStepLoss P_f N_θ P_c P) 2 D) :
    Var[empiricalRisk P_f N_θ P_c P; Measure.pi (fun _ : Fin m ↦ D)] =
      Var[oneStepLoss P_f N_θ P_c P; D] / (m : ℝ) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hfn : empiricalRisk P_f N_θ P_c P =
      fun S : Fin m → U_f ↦ ProbabilityTheory.empiricalExpectation S (oneStepLoss P_f N_θ P_c P) :=
    funext (empiricalRisk_apply P_f N_θ P_c P)
  rw [hfn, ProbabilityTheory.variance_empiricalExpectation_pi hL2, Fintype.card_fin]

/-- Finite-sample variance bound `Var(R̂_m(θ)) ≤ B^2 / m` under `D`-a.e. `oneStepLoss ≤ B`. -/
theorem variance_empiricalRisk_pi_le {U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    [MeasurableSpace U_f] (D : Measure U_f) [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m)
    {P_f : U_f → U_f} {N_θ : U_c → U_f} {P_c : U_c → U_c} {P : U_f → U_c}
    (hf : Measurable (oneStepLoss P_f N_θ P_c P)) {B : ℝ}
    (hbdd : ∀ᵐ u ∂D, oneStepLoss P_f N_θ P_c P u ≤ B) :
    Var[empiricalRisk P_f N_θ P_c P; Measure.pi (fun _ : Fin m ↦ D)] ≤ B ^ 2 / (m : ℝ) := by
  let f := oneStepLoss P_f N_θ P_c P
  have hnorm : ∀ᵐ u ∂D, ‖f u‖ ≤ B := hbdd.mono fun u hu ↦ by
    rw [Real.norm_of_nonneg (oneStepLoss_nonneg P_f N_θ P_c P u)]; exact hu
  have hL2 : MemLp f 2 D := MemLp.of_bound hf.aestronglyMeasurable B hnorm
  rw [variance_empiricalRisk_pi D hm hL2]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  refine (ProbabilityTheory.variance_le_expectation_sq hf.aestronglyMeasurable).trans ?_
  exact (integral_mono_ae hL2.integrable_sq (integrable_const (B ^ 2))
    (hbdd.mono fun u hu ↦ pow_le_pow_left₀ (oneStepLoss_nonneg P_f N_θ P_c P u) hu 2)).trans_eq
    (by simp)

/-- Parameter-indexed hypothesis class `{oneStepLoss P_f (N θ) P_c P | θ ∈ Θ_set}`. -/
@[expose] def reliftLossClass {Θ U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (P_c : U_c → U_c) (P : U_f → U_c) (N : Θ → U_c → U_f)
    (Θ_set : Set Θ) : Set (U_f → ℝ) :=
  (fun θ ↦ oneStepLoss P_f (N θ) P_c P) '' Θ_set

/-- Unfolded image definition of `reliftLossClass`. -/
theorem reliftLossClass_def {Θ U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    (P_f : U_f → U_f) (P_c : U_c → U_c) (P : U_f → U_c) (N : Θ → U_c → U_f) (Θ_set : Set Θ) :
    reliftLossClass P_f P_c P N Θ_set = (fun θ ↦ oneStepLoss P_f (N θ) P_c P) '' Θ_set := by rfl

/-- Membership characterization for `reliftLossClass`. -/
@[simp]
theorem mem_reliftLossClass_iff {Θ U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    {P_f : U_f → U_f} {P_c : U_c → U_c} {P : U_f → U_c} {N : Θ → U_c → U_f}
    {Θ_set : Set Θ} {f : U_f → ℝ} :
    f ∈ reliftLossClass P_f P_c P N Θ_set ↔
      ∃ θ ∈ Θ_set, oneStepLoss P_f (N θ) P_c P = f := by rfl

/-- Every feasible parameter `θ ∈ Θ_set` induces a member of `reliftLossClass`. -/
theorem oneStepLoss_mem_reliftLossClass {Θ U_f U_c : Type*} [SeminormedAddCommGroup U_f]
    {P_f : U_f → U_f} {P_c : U_c → U_c} {P : U_f → U_c} {N : Θ → U_c → U_f}
    {Θ_set : Set Θ} {θ : Θ} (hθ : θ ∈ Θ_set) :
    oneStepLoss P_f (N θ) P_c P ∈ reliftLossClass P_f P_c P N Θ_set := by
  exact ⟨θ, hθ, rfl⟩

/-! ### Deviation Functional and Uniform Symmetrization -/

/-- One-sided uniform generalization deviation functional
`Φ(S) = sup_{f ∈ ℱ} (∫ f ∂D - empiricalExpectation S f)` via `empiricalSupExcess`. -/
@[expose] noncomputable def genDeviation {α : Type*} [MeasurableSpace α] {m : ℕ}
    (D : Measure α) (ℱ : Set (α → ℝ)) (S : Fin m → α) : ℝ :=
  ProbabilityTheory.empiricalSupExcess D ((-·) '' ℱ) S

/-- Definitional expansion of `genDeviation` in terms of `ProbabilityTheory.empiricalSupExcess`. -/
theorem genDeviation_def {α : Type*} [MeasurableSpace α] {m : ℕ}
    (D : Measure α) (ℱ : Set (α → ℝ)) (S : Fin m → α) :
    genDeviation D ℱ S = ProbabilityTheory.empiricalSupExcess D ((-·) '' ℱ) S := by rfl

/-- On the empty function class, `genDeviation` vanishes identically. -/
@[simp, grind =]
theorem genDeviation_empty {α : Type*} [MeasurableSpace α] {m : ℕ} (D : Measure α) (S : Fin m → α) :
    genDeviation D (∅ : Set (α → ℝ)) S = 0 := by simp [genDeviation_def]

/-- Explicit `sSup` representation `sSup ((fun f ↦ (∫ u, f u ∂D) - empiricalExpectation S f) '' ℱ)`
of `genDeviation`. -/
theorem genDeviation_eq_sSup {α : Type*} [MeasurableSpace α] {m : ℕ}
    (D : Measure α) (ℱ : Set (α → ℝ)) (S : Fin m → α) :
    genDeviation D ℱ S =
      sSup ((fun f ↦ (∫ u, f u ∂D) - ProbabilityTheory.empiricalExpectation S f) '' ℱ) := by
  rw [genDeviation_def, ProbabilityTheory.empiricalSupExcess_def, Set.image_image]
  congr 1; refine Set.image_congr fun f _ ↦ ?_
  have hneg : (-f : α → ℝ) = fun u ↦ -f u := rfl
  rw [hneg, ProbabilityTheory.empiricalExpectation_neg, integral_neg]; ring

private lemma abs_le_of_mem_Icc_zero {B x : ℝ} (hx : x ∈ Set.Icc 0 B) : |x| ≤ B :=
  (abs_of_nonneg hx.1).trans_le hx.2

private lemma abs_sub_le_of_mem_Icc_zero {B x y : ℝ}
    (hx : x ∈ Set.Icc 0 B) (hy : y ∈ Set.Icc 0 B) : |x - y| ≤ B :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- Every `f ∈ ℱ` in a `[0, B]`-valued class has generalization gap bounded by `genDeviation`. -/
theorem sub_le_genDeviation {α : Type*} [MeasurableSpace α] (D : Measure α)
    [IsProbabilityMeasure D] {m : ℕ} {ℱ : Set (α → ℝ)} {B : ℝ}
    (hbdd : ∀ g ∈ ℱ, ∀ u, g u ∈ Set.Icc 0 B) {f : α → ℝ} (hf : f ∈ ℱ) (S : Fin m → α) :
    (∫ u, f u ∂D) - ProbabilityTheory.empiricalExpectation S f ≤ genDeviation D ℱ S := by
  obtain ⟨u₀⟩ := nonempty_of_isProbabilityMeasure D
  have hB : 0 ≤ B := (hbdd f hf u₀).1.trans (hbdd f hf u₀).2
  rw [genDeviation_eq_sSup]
  refine le_csSup ⟨B, ?_⟩ ⟨f, hf, rfl⟩
  rintro _ ⟨g, hg, rfl⟩
  have hint_le : ∫ u, g u ∂D ≤ B :=
    (integral_mono_of_nonneg (Eventually.of_forall fun u ↦ (hbdd g hg u).1)
      (integrable_const B) (Eventually.of_forall fun u ↦ (hbdd g hg u).2)).trans_eq (by simp)
  have hemp_nn : 0 ≤ ProbabilityTheory.empiricalExpectation S g := by
    rw [ProbabilityTheory.empiricalExpectation_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ (hbdd g hg (S i)).1)
  linarith

/-- Pointwise-dense restriction identity for `genDeviation` on `[0, B]`-valued classes. -/
theorem genDeviation_eq_empiricalSupExcess_dense {α : Type*} [MeasurableSpace α]
    (D : Measure α) [IsProbabilityMeasure D] {m : ℕ} {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {B : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 B)
    (hdense : ∀ f ∈ ℱ, ∃ seq : ℕ → α → ℝ, (∀ k, seq k ∈ ℱ₀) ∧
      ∀ u, Tendsto (fun k ↦ seq k u) atTop (𝓝 (f u))) (S : Fin m → α) :
    genDeviation D ℱ S = ProbabilityTheory.empiricalSupExcess D ((-·) '' ℱ₀) S := by
  rw [genDeviation_def]
  refine ProbabilityTheory.empiricalSupExcess_eq_of_pointwiseDense D (Set.image_mono hsub) ?_
    (C := B) ?_ ?_ S
  · rintro _ ⟨f, hf, rfl⟩; exact (hmeas f hf).neg
  · rintro _ ⟨f, hf, rfl⟩ u; exact (abs_neg (f u)).trans_le (abs_le_of_mem_Icc_zero (hbdd f hf u))
  · rintro _ ⟨f, hf, rfl⟩; obtain ⟨seq, hseq, hlim⟩ := hdense f hf
    exact ⟨fun k ↦ -seq k, fun k ↦ mem_image_of_mem _ (hseq k), fun u ↦ (hlim u).neg⟩

/-- Product Borel measurability of `genDeviation D ℱ` for `[0, B]`-bounded separable classes. -/
theorem measurable_genDeviation {α : Type*} [MeasurableSpace α] (D : Measure α)
    [IsProbabilityMeasure D] {m : ℕ} {ℱ : Set (α → ℝ)}
    (hsep : ProbabilityTheory.HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 B) :
    Measurable (genDeviation D ℱ : (Fin m → α) → ℝ) := by
  rw [ProbabilityTheory.hasCountablePointwiseDense_def] at hsep
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  rw [funext (genDeviation_eq_empiricalSupExcess_dense (m := m) D hsub hmeas hbdd hlim)]
  refine ProbabilityTheory.measurable_empiricalSupExcess D (hcnt.image _) ?_
  rintro _ ⟨f, hf, rfl⟩; exact (hmeas f (hsub hf)).neg

/-- Uniform symmetrization for `[0, B]`-valued pointwise-separable classes (`0 < m`). -/
theorem integral_genDeviation_le_two_mul_popRad {α : Type*} [MeasurableSpace α] (D : Measure α)
    [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m) {ℱ : Set (α → ℝ)}
    (hsep : ProbabilityTheory.HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ u, f u ∈ Set.Icc 0 B) :
    ∫ S : Fin m → α, genDeviation D ℱ S ∂Measure.pi (fun _ : Fin m ↦ D) ≤
      2 * ProbabilityTheory.populationRademacherComplexity (Fin m) D ℱ := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [ProbabilityTheory.hasCountablePointwiseDense_def] at hsep
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have hbdd_abs : ∀ f ∈ ℱ, ∀ u, |f u| ≤ B := fun f hf u ↦ abs_le_of_mem_Icc_zero (hbdd f hf u)
  simp_rw [genDeviation_eq_empiricalSupExcess_dense D hsub hmeas hbdd hlim]
  have hsym := ProbabilityTheory.integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin m) D
    (ℱ := (-·) '' ℱ₀) (hcnt.image _)
    (by rintro _ ⟨f, hf, rfl⟩; exact (hmeas f (hsub hf)).neg) hB
    (by rintro _ ⟨f, hf, rfl⟩ u; exact (abs_neg (f u)).trans_le (hbdd_abs f (hsub hf) u))
  have hneg_rad : ProbabilityTheory.populationRademacherComplexity (Fin m) D ((-·) '' ℱ₀) =
      ProbabilityTheory.populationRademacherComplexity (Fin m) D ℱ₀ := by
    simp_rw [ProbabilityTheory.populationRademacherComplexity_def,
      ProbabilityTheory.empiricalRademacherComplexity_neg]
  have hd_rad :=
    ProbabilityTheory.populationRademacherComplexity_eq_of_pointwiseDense D (Fin m) hsub
      hbdd_abs hlim
  linarith

end Papers.arxiv_2509_12220
