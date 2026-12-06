module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.GenUStatAssumptions

import Mathlib.Data.Nat.Choose.Basic
import Papers.arxiv_2509_12356.CompleteJackknife
import Papers.arxiv_2509_12356.HoeffdingOrthogonality
import Papers.arxiv_2509_12356.HoeffdingVariance
import Papers.arxiv_2509_12356.IncompleteJackknifeNorm
import Papers.arxiv_2509_12356.IncompleteNormBounds
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Horvitz--Thompson Design and Centered Incomplete Jackknife Consistency

Horvitz--Thompson product design reduction, delete-`d` Horvitz--Thompson jackknife variance
estimator (`htJkdVarEst`), centered-kernel Horvitz--Thompson variance scale (`eq:var_scale_u_bar`)
and jackknife consistency (`eq:scaled_ht_jkd`), centered-kernel incomplete jackknife consistency
(`eq:scaled_incomplete_jkd`), and centered empirical-count variance transfer
(`Supp_VarEst_incompl.tex`, lines 181--1116) under standard Lean axioms.

## Main declarations

- `htJkdVarEst`, `htJkdVarEst_def`: Horvitz--Thompson normalized delete-`d` jackknife variance
  estimator $\widehat{\overline{\sigma}}_{JKD}^2(D_{[n]}; d, \rho, \omega)$.
- `tendsto_variance_htGenUStat_div_of_centered`,
  `htJkdVarEst_scaled_tendstoInProbAtTop_of_centered`: centered-kernel Horvitz--Thompson variance
  scale (`eq:var_scale_u_bar`) and jackknife consistency (`eq:scaled_ht_jkd`).
- `incomplJkdVarEst_scaled_tendstoInProbAtTop_of_centered`,
  `tendsto_variance_genUStat_div_of_centered`: centered-kernel incomplete jackknife consistency
  (`eq:scaled_incomplete_jkd`) and empirical-count variance transfer.

## Source correspondence

From `arXiv:2509.12356` (`Parts/Main_GenUStat.tex`, lines 287--299;
`Parts/Supp_VarEst_incompl.tex`, lines 181--1116) under standard Lean axioms:

- Eq. (6.62): `tendsto_variance_htGenUStat_div_of_centered`.
- Eq. (6.82): `htJkdVarEst_scaled_tendstoInProbAtTop_of_centered`.
- Eq. (6.119): `incomplJkdVarEst_scaled_tendstoInProbAtTop_of_centered`.
- `Supp_VarEst_incompl.tex` (1075--1116): `tendsto_variance_genUStat_div_of_centered`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Asymptotics Topology

namespace Papers.arxiv_2509_12356

/-! ### 1. Horvitz--Thompson Product Design and Kernel Identities -/

section HtDesignAndIdentities

private lemma measurable_measure_prodMk_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [IsFiniteMeasure ν] {s : Set (α × β)} (hs : MeasurableSet s) :
    Measurable fun x : α ↦ ν (Prod.mk x ⁻¹' s) := by
  let F : α → β → ℝ := fun x y ↦ s.indicator (fun _ ↦ (1 : ℝ)) (x, y)
  have hsm : StronglyMeasurable fun x : α ↦ ∫ y : β, F x y ∂ν :=
    StronglyMeasurable.integral_prod_right
      ((measurable_const.indicator hs).stronglyMeasurable :
        StronglyMeasurable (Function.uncurry F))
  have heq : (fun x : α ↦ ν (Prod.mk x ⁻¹' s)) =
      fun x : α ↦ ENNReal.ofReal (∫ y : β, F x y ∂ν) := by
    ext x
    have hind : (fun y : β ↦ F x y) = (Prod.mk x ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
      ext y; by_cases hy : (x, y) ∈ s <;> simp [F, hy]
    rw [hind, integral_indicator (hs.preimage measurable_prodMk_left), setIntegral_const,
      smul_eq_mul, mul_one, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [heq]
  exact ENNReal.measurable_ofReal.comp hsm.measurable

private lemma lintegral_pi_prod_fin {k : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : Fin k → α → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin k → α, ∏ i : Fin k, f i (x i) ∂(Measure.pi fun _ : Fin k ↦ μ) =
      ∏ i : Fin k, ∫⁻ a : α, f i a ∂μ := by
  induction k with
  | zero =>
    have hsub : Subsingleton (Fin 0 → α) := inferInstance
    simp [lintegral_const, measure_univ]
  | succ k ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0).symm
    have heq : (fun p : α × (Fin k → α) ↦
          ∏ i : Fin (k + 1), f i (Fin.cons (α := fun _ ↦ α) p.1 p.2 i)) =
        fun p : α × (Fin k → α) ↦ f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j) := by
      ext ⟨a, w⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    have hmeas_prod : Measurable (fun x : Fin (k + 1) → α ↦ ∏ i : Fin (k + 1), f i (x i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
    have hcomp := hmp.lintegral_comp' hmeas_prod.aemeasurable
    have hcons : (fun p : α × (Fin k → α) ↦
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) 0).symm p) =
        fun p ↦ Fin.cons (α := fun _ ↦ α) p.1 p.2 :=
      funext fun p ↦ MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2
    rw [← hcomp]
    simp_rw [hcons, heq]
    have hmeas_tail : Measurable (fun w : Fin k → α ↦ ∏ j : Fin k, f j.succ (w j)) :=
      Finset.measurable_prod Finset.univ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hf 0).aemeasurable hmeas_tail.aemeasurable,
      ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ), Fin.prod_univ_succ]

private lemma measurePreserving_piProd {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β] (μ₁ : Measure α) (μ₂ : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    MeasurePreserving (fun q : (ι → α) × (ι → β) ↦ fun i ↦ (q.1 i, q.2 i))
      ((Measure.pi fun _ : ι ↦ μ₁).prod (Measure.pi fun _ : ι ↦ μ₂))
      (Measure.pi fun _ : ι ↦ μ₁.prod μ₂) := by
  let φ : (ι → α) × (ι → β) → (ι → α × β) := fun q i ↦ (q.1 i, q.2 i)
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply i).comp measurable_fst |>.prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  refine ⟨hφ_meas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hφ_meas (MeasurableSet.univ_pi hs),
    Measure.prod_apply (hφ_meas (MeasurableSet.univ_pi hs))]
  have hpre : ∀ x : ι → α, Prod.mk x ⁻¹' (φ ⁻¹' Set.univ.pi s) =
      Set.univ.pi fun i ↦ Prod.mk (x i) ⁻¹' s i := fun x ↦ by
    ext y; simp [φ]
  simp_rw [hpre, Measure.pi_pi]
  let e := (Fintype.equivFin ι).symm
  let k := Fintype.card ι
  have hmp_e := measurePreserving_piCongrLeft (fun _ : ι ↦ μ₁) e
  have hmeas_prod : Measurable (fun x : ι → α ↦ ∏ i : ι, μ₂ (Prod.mk (x i) ⁻¹' s i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_measure_prodMk_left μ₂ (hs i)).comp (measurable_pi_apply i)
  have hcomp := hmp_e.lintegral_comp' hmeas_prod.aemeasurable
  have he_eq : ∀ w : Fin k → α,
      (∏ i : ι, μ₂ (Prod.mk (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e w i) ⁻¹' s i)) =
      ∏ j : Fin k, μ₂ (Prod.mk (w j) ⁻¹' s (e j)) := fun w ↦
    (Fintype.prod_equiv e (fun j ↦ μ₂ (Prod.mk (w j) ⁻¹' s (e j)))
      (fun i ↦ μ₂ (Prod.mk (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e w i) ⁻¹' s i))
      fun j ↦ by simp [MeasurableEquiv.piCongrLeft]).symm
  rw [← hcomp]
  have hrew : (∫⁻ w : Fin k → α,
        ∏ i : ι, μ₂ (Prod.mk (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e w i) ⁻¹' s i)
        ∂(Measure.pi fun _ ↦ μ₁)) =
      ∫⁻ w : Fin k → α, ∏ j : Fin k, μ₂ (Prod.mk (w j) ⁻¹' s (e j))
        ∂(Measure.pi fun _ ↦ μ₁) := lintegral_congr_ae (Eventually.of_forall he_eq)
  rw [hrew, lintegral_pi_prod_fin μ₁ (fun j a ↦ μ₂ (Prod.mk a ⁻¹' s (e j)))
    fun j ↦ measurable_measure_prodMk_left μ₂ (hs (e j))]
  refine Fintype.prod_equiv e _ _ fun j ↦ ?_
  exact (Measure.prod_apply (hs (e j))).symm

private lemma IsGenUStatDesign.toCompleteHtDesign {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {μ : Measure α} {ν : Measure β}
    {s n : ℕ} {p : unitInterval} {Z : Fin n → Ω → α} {W : (Fin s ↪o Fin n) → Ω → β}
    {ρ : (Fin s ↪o Fin n) → Ω → Bool} (hD : IsGenUStatDesign P μ ν s n p Z W ρ) :
    IsCompleteGenUStatDesign P μ ((bernoulliMeasure true false p).prod ν) s n Z
      (fun e ω ↦ (ρ e ω, W e ω)) := by
  have := hD.prob_P; have := hD.prob_μ; have := hD.prob_ν
  let νB := bernoulliMeasure true false p
  let ν' := νB.prod ν
  let ι := Fin s ↪o Fin n
  let P_Z := Measure.pi fun _ : Fin n ↦ μ
  let P_W := Measure.pi fun _ : ι ↦ ν
  let P_ρ := Measure.pi fun _ : ι ↦ νB
  let P_W' := Measure.pi fun _ : ι ↦ ν'
  have hρ_law : HasLaw (fun ω e ↦ ρ e ω) P_ρ P :=
    (iIndepFun_iff_hasLaw_pi_pi hD.hasLaw_ρ).mp hD.indep_ρ
  have hjoint3 : HasLaw (fun ω ↦ ((fun i ↦ Z i ω, fun e ↦ W e ω), fun e ↦ ρ e ω))
      ((P_Z.prod P_W).prod P_ρ) P :=
    (indepFun_iff_hasLaw_prodMk_prod hD.hasLaw_joint hρ_law).mp hD.indep_ZW_ρ
  let e1 : ((Fin n → α) × (ι → β)) × (ι → Bool) ≃ᵐ (Fin n → α) × ((ι → β) × (ι → Bool)) :=
    MeasurableEquiv.prodAssoc
  let e2 : (Fin n → α) × ((ι → β) × (ι → Bool)) ≃ᵐ (Fin n → α) × ((ι → Bool) × (ι → β)) :=
    (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm
  have hmp1 : MeasurePreserving e1 ((P_Z.prod P_W).prod P_ρ) (P_Z.prod (P_W.prod P_ρ)) :=
    measurePreserving_prodAssoc P_Z P_W P_ρ
  have hmp2 : MeasurePreserving e2 (P_Z.prod (P_W.prod P_ρ)) (P_Z.prod (P_ρ.prod P_W)) :=
    (MeasurePreserving.id P_Z).prod Measure.measurePreserving_swap
  have hmp3 : MeasurePreserving (Prod.map id (fun q : (ι → Bool) × (ι → β) ↦
      fun e ↦ (q.1 e, q.2 e))) (P_Z.prod (P_ρ.prod P_W)) (P_Z.prod P_W') :=
    (MeasurePreserving.id P_Z).prod (measurePreserving_piProd νB ν)
  have hcomp_mp := (hmp3.comp (hmp2.comp hmp1)).hasLaw.comp hjoint3
  have hjoint' : HasLaw (fun ω ↦ (fun i ↦ Z i ω, fun e ↦ (ρ e ω, W e ω)))
      (P_Z.prod P_W') P :=
    hcomp_mp.congr (Eventually.of_forall fun _ ↦ rfl)
  have hW'_pi : HasLaw (fun ω e ↦ (ρ e ω, W e ω)) P_W' P :=
    measurePreserving_snd.hasLaw.comp hjoint'
  have hW'_law : ∀ e, HasLaw (fun ω ↦ (ρ e ω, W e ω)) ν' P := fun e ↦
    (measurePreserving_eval (fun _ : ι ↦ ν') e).hasLaw.comp hW'_pi
  have hZ_pi : HasLaw (fun ω i ↦ Z i ω) P_Z P :=
    measurePreserving_fst.hasLaw.comp hjoint'
  exact ⟨hD.prob_P, hD.prob_μ, inferInstance, hD.hasLaw_Z, hW'_law, hD.indep_Z,
    (iIndepFun_iff_hasLaw_pi_pi hW'_law).mpr hW'_pi,
    (indepFun_iff_hasLaw_prodMk_prod hZ_pi hW'_pi).mpr hjoint'⟩

private lemma htGenUStat_eq_completeGenUStat {α β : Type*} {s n : ℕ} {p : ℝ}
    (h : (Fin s → α) → β → ℝ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ρ : (Fin s ↪o Fin n) → Bool) :
    htGenUStat s n (p * (n.choose s : ℝ)) h Z W ρ =
      completeGenUStat s n (htKernel p h) Z (fun e ↦ (ρ e, W e)) := by
  rw [htGenUStat_def, completeGenUStat_def, mul_inv_rev, mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  cases hre : ρ e <;> simp [htKernel_def]

private lemma htGenUStatDel_eq_completeGenUStatDel {α β : Type*} {s d n : ℕ} {p : ℝ}
    (h : (Fin s → α) → β → ℝ) (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β)
    (ρ : (Fin s ↪o Fin n) → Bool) (ℓ : Fin d ↪o Fin n) :
    htGenUStatDel s d n (p * ((n - d).choose s : ℝ)) h Z W ρ ℓ =
      completeGenUStatDel s d n (htKernel p h) Z (fun e ↦ (ρ e, W e)) ℓ := by
  rw [htGenUStatDel_def, completeGenUStatDel_def, mul_inv_rev, mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  cases hre : ρ e <;> simp [htKernel_def]

/-- Horvitz--Thompson normalized delete-`d` jackknife variance estimator
$\widehat{\overline{\sigma}}_{JKD}^2(D_{[n]}; d, \rho, \omega)$. -/
noncomputable def htJkdVarEst {α β : Type*} (s d n : ℕ) (p : ℝ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool) : ℝ :=
  ((n - d : ℕ) : ℝ) / (d : ℝ) * (n.choose d : ℝ)⁻¹ *
    ∑ ℓ : Fin d ↪o Fin n,
      (htGenUStat s n (p * (n.choose s : ℝ)) h Z W ρ -
        htGenUStatDel s d n (p * ((n - d).choose s : ℝ)) h Z W ρ ℓ) ^ 2

/-- Unfolding lemma for `htJkdVarEst`. -/
lemma htJkdVarEst_def {α β : Type*} (s d n : ℕ) (p : ℝ) (h : (Fin s → α) → β → ℝ)
    (Z : Fin n → α) (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool) :
    htJkdVarEst s d n p h Z W ρ =
      ((n - d : ℕ) : ℝ) / (d : ℝ) * (n.choose d : ℝ)⁻¹ *
        ∑ ℓ : Fin d ↪o Fin n,
          (htGenUStat s n (p * (n.choose s : ℝ)) h Z W ρ -
            htGenUStatDel s d n (p * ((n - d).choose s : ℝ)) h Z W ρ ℓ) ^ 2 := (rfl)

private lemma htJkdVarEst_eq_completeJkdVarEst {α β : Type*} {s d n : ℕ} (hsd : s + d ≤ n)
    {p : ℝ} (h : (Fin s → α) → β → ℝ) (Z : Fin n → α)
    (W : (Fin s ↪o Fin n) → β) (ρ : (Fin s ↪o Fin n) → Bool) :
    htJkdVarEst s d n p h Z W ρ =
      completeJkdVarEst s d n (htKernel p h) Z (fun e ↦ (ρ e, W e)) := by
  rw [htJkdVarEst_def, completeJkdVarEst_def, jkdVarEst_def]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [genUStatDeleteDiff_def, genUStat_true (by omega), genUStatDel_true hsd,
    htGenUStat_eq_completeGenUStat, htGenUStatDel_eq_completeGenUStatDel]

private lemma isRowLrCondition_htKernel {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] (s : ℕ → ℕ) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (p : ℕ → unitInterval) (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (hν : ∀ᶠ n in atTop, IsProbabilityMeasure (ν n))
    (hp : ∀ᶠ n in atTop, (p n : ℝ) ≠ 0) (hLr : IsRowLrCondition s μ ν h) :
    IsRowLrCondition s μ (fun n ↦ (bernoulliMeasure true false (p n)).prod (ν n))
      (fun n ↦ htKernel (p n : ℝ) (h n)) := by
  rcases (isRowLrCondition_iff s μ ν h).mp hLr with ⟨hζ₁, r, hr1, hr2, hInt, hTend⟩
  have heq : ∀ᶠ n in atTop,
      hoeffdingKernel (μ n) ((bernoulliMeasure true false (p n)).prod (ν n)) (s n)
        (htKernel (p n : ℝ) (h n)) 1 =
      hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 ∧
      hoeffdingProjVar (μ n) ((bernoulliMeasure true false (p n)).prod (ν n)) (s n)
        (htKernel (p n : ℝ) (h n)) 1 =
      hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 := by
    filter_upwards [hμ, hν, hp] with n _ _ hpn
    exact ⟨hoeffdingKernel_htKernel (μ n) (ν n) hpn (h n) 1,
      hoeffdingProjVar_htKernel (μ n) (ν n) hpn (h n) 1⟩
  refine (isRowLrCondition_iff _ _ _ _).mpr
    ⟨heq.and hζ₁ |>.mono fun _ ⟨h1, h2⟩ ↦ h1.2 ▸ h2, r, hr1, hr2, ?_, ?_⟩
  · filter_upwards [heq, hInt] with n ⟨hk, hv⟩ hIn
    simpa only [hk, hv] using hIn
  · refine hTend.congr' (heq.mono fun n ⟨hk, hv⟩ ↦ ?_)
    dsimp only; rw [hk, hv]

private lemma extract_as_bounds {α β : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, MeasurableSpace (β n)] {s : ℕ → ℕ} {μ : ∀ n, Measure (α n)} {ν : ∀ n, Measure (β n)}
    {p : ℕ → unitInterval} {h : ∀ n, (Fin (s n) → α n) → β n → ℝ}
    (hH : IsAsymptoticHajekDominance s μ ν h)
    (hAS : IsAsymptoticallySufficientSampling s μ ν h
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)))
    (hζ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C) ∧
      (∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ∧
      (∀ᶠ n in atTop, 0 < (p n : ℝ) * (n.choose (s n) : ℝ)) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) *
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, 0 < (p n : ℝ)) := by
  obtain ⟨C₀, hC₀⟩ := hζ_bdd
  refine ⟨max C₀ 0, le_max_right _ _,
    hC₀.mono fun _ hn ↦ hn.trans (le_max_left _ _), ?_, ?_, ?_, ?_⟩
  · exact (isAsymptoticHajekDominance_iff s μ ν h).mp hH |>.2.2.1
  · exact (isAsymptoticallySufficientSampling_iff s μ ν h _).mp hAS |>.2.1
  · exact (isAsymptoticallySufficientSampling_iff s μ ν h _).mp hAS |>.2.2.2.2
  · exact ((isAsymptoticallySufficientSampling_iff s μ ν h _).mp hAS).2.1.mono fun n hn ↦ by
      by_contra hle
      have h0 : (p n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (p n).2.1
      rw [h0, zero_mul] at hn; exact lt_irrefl 0 hn

end HtDesignAndIdentities

/-! ### 2. Centered-Kernel Horvitz--Thompson Variance Scale and Jackknife Consistency -/

section CenteredHorvitzThompson

private lemma topDelDiff_ht_extra_bound {s d n : ℕ} {p : unitInterval} {ζ₁ ζ_full C : ℝ}
    (hs2 : 2 ≤ s) (hd1 : 1 ≤ d) (hsd : s + d ≤ n) (h2sd : 2 * s * d ≤ n - s - d + 1)
    (hp : 0 < (p : ℝ)) (hζ₁ : 0 < ζ₁) (hζ_nn : 0 ≤ ζ_full) (hζ_le : ζ_full ≤ C) :
    ((n - d : ℕ) : ℝ) / ((n : ℝ) * ζ₁) *
        (((n : ℝ) ^ 2 / ((s : ℝ) ^ 2 * d)) *
          (((n - d).choose s : ℝ)⁻¹ - (n.choose s : ℝ)⁻¹) *
          ((1 - (p : ℝ)) / (p : ℝ)) * ζ_full) ≤
      4 * C * ((n : ℝ) / ((p : ℝ) * (n.choose s : ℝ) * (s : ℝ) * ζ₁)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hns_pos : (0 : ℝ) < n.choose s := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hnds_pos : (0 : ℝ) < (n - d).choose s := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsub_pos : (0 : ℝ) < ((n - s - d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsmall : (s : ℝ) * d ≤ ((n - s - d + 1 : ℕ) : ℝ) / 2 := by
    have h2nat : 2 * (s * d) ≤ n - s - d + 1 := by simpa only [mul_assoc] using h2sd
    have h2r : 2 * ((s : ℝ) * d) ≤ ((n - s - d + 1 : ℕ) : ℝ) := by exact_mod_cast h2nat
    linarith
  have hch := choose_div_choose_sub_sub_one_le (by omega : 1 ≤ s) hd1 hsd hsmall
  have hsd2 : s + d ≤ 2 * s * d := by nlinarith
  have hn_le_2sub : (n : ℝ) ≤ 2 * ((n - s - d + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n ≤ 2 * (n - s - d + 1))
  have hnd_le_n : ((n - d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n d
  have hinv_diff : ((n - d).choose s : ℝ)⁻¹ - (n.choose s : ℝ)⁻¹ =
      (n.choose s : ℝ)⁻¹ * ((n.choose s : ℝ) / ((n - d).choose s : ℝ) - 1) := by
    field_simp [hns_pos.ne', hnds_pos.ne']
  have hdiff_nn : 0 ≤ (n.choose s : ℝ) / ((n - d).choose s : ℝ) - 1 := by
    have hle : ((n - d).choose s : ℝ) ≤ (n.choose s : ℝ) := by
      exact_mod_cast Nat.choose_le_choose s (Nat.sub_le n d)
    linarith [(one_le_div hnds_pos).mpr hle]
  have h1p_le : 1 - (p : ℝ) ≤ 1 := by linarith [p.2.1]
  have h1p_nn : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hstep1 : ((n - d : ℕ) : ℝ) / ((n : ℝ) * ζ₁) *
      (((n : ℝ) ^ 2 / ((s : ℝ) ^ 2 * d)) *
        (((n - d).choose s : ℝ)⁻¹ - (n.choose s : ℝ)⁻¹) *
        ((1 - (p : ℝ)) / (p : ℝ)) * ζ_full) =
      (((n - d : ℕ) : ℝ) / (n : ℝ)) *
        ((n.choose s : ℝ) / ((n - d).choose s : ℝ) - 1) *
        ((1 - (p : ℝ)) * ζ_full *
          ((n : ℝ) ^ 2 / ((p : ℝ) * (n.choose s : ℝ) * (s : ℝ) ^ 2 * d * ζ₁))) := by
    rw [hinv_diff]; field_simp [hn_pos.ne', hs_pos.ne', hd_pos.ne', hns_pos.ne', hp.ne', hζ₁.ne']
  rw [hstep1]
  have hbd1 : (((n - d : ℕ) : ℝ) / (n : ℝ)) *
      ((n.choose s : ℝ) / ((n - d).choose s : ℝ) - 1) ≤
      1 * (2 * (s : ℝ) * d / ((n - s - d + 1 : ℕ) : ℝ)) :=
    mul_le_mul ((div_le_one hn_pos).mpr hnd_le_n) hch hdiff_nn zero_le_one
  have hbd2 : (1 - (p : ℝ)) * ζ_full ≤ 1 * C :=
    mul_le_mul h1p_le hζ_le hζ_nn zero_le_one
  have hcomb : (((n - d : ℕ) : ℝ) / (n : ℝ)) *
      ((n.choose s : ℝ) / ((n - d).choose s : ℝ) - 1) *
      ((1 - (p : ℝ)) * ζ_full *
        ((n : ℝ) ^ 2 / ((p : ℝ) * (n.choose s : ℝ) * (s : ℝ) ^ 2 * d * ζ₁))) ≤
      (2 * (s : ℝ) * d / ((n - s - d + 1 : ℕ) : ℝ)) *
        (C * ((n : ℝ) ^ 2 / ((p : ℝ) * (n.choose s : ℝ) * (s : ℝ) ^ 2 * d * ζ₁))) := by
    rw [one_mul] at hbd1 hbd2
    exact mul_le_mul hbd1 (mul_le_mul_of_nonneg_right hbd2 (by positivity)) (by positivity)
      (by positivity)
  refine hcomb.trans ?_
  have hrew : (2 * (s : ℝ) * d / ((n - s - d + 1 : ℕ) : ℝ)) *
      (C * ((n : ℝ) ^ 2 / ((p : ℝ) * (n.choose s : ℝ) * (s : ℝ) ^ 2 * d * ζ₁))) =
      2 * ((n : ℝ) / ((n - s - d + 1 : ℕ) : ℝ)) * C *
        ((n : ℝ) / ((p : ℝ) * (n.choose s : ℝ) * (s : ℝ) * ζ₁)) := by
    field_simp [hn_pos.ne', hs_pos.ne', hd_pos.ne', hns_pos.ne', hsub_pos.ne', hp.ne', hζ₁.ne']
  rw [hrew]
  have hn_rat : (n : ℝ) / ((n - s - d + 1 : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hsub_pos).mpr hn_le_2sub
  have hC_nn : 0 ≤ C := hζ_nn.trans hζ_le
  have hq_nn : 0 ≤ (n : ℝ) / ((p : ℝ) * (n.choose s : ℝ) * (s : ℝ) * ζ₁) := by positivity
  calc 2 * ((n : ℝ) / ((n - s - d + 1 : ℕ) : ℝ)) * C *
        ((n : ℝ) / ((p : ℝ) * (n.choose s : ℝ) * (s : ℝ) * ζ₁))
      ≤ 2 * 2 * C * ((n : ℝ) / ((p : ℝ) * (n.choose s : ℝ) * (s : ℝ) * ζ₁)) := by gcongr
    _ = 4 * C * ((n : ℝ) / ((p : ℝ) * (n.choose s : ℝ) * (s : ℝ) * ζ₁)) := by ring

private lemma tendsto_sum_htDelDiffRem_sq_zero_of_centered {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s d : ℕ → ℕ) (p : ℕ → unitInterval) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop, IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n) (hd1 : ∀ᶠ n in atTop, 1 ≤ d n)
    (hsd : ∀ᶠ n in atTop, s n + d n ≤ n)
    (hsd_o : Tendsto (fun n : ℕ ↦ ((s n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0))
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hh0 : ∀ᶠ n in atTop, genKernelMean (μ n) (ν n) (s n) (h n) = 0)
    (hH : IsAsymptoticHajekDominance s μ ν h)
    (hAS : IsAsymptoticallySufficientSampling s μ ν h
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)))
    (hζ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C) :
    Tendsto (fun n ↦ ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω,
      (Real.sqrt (((n - d n : ℕ) : ℝ) /
          ((n : ℝ) * (n.choose (d n) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) *
        completeDelDiffRem (μ n) ((bernoulliMeasure true false (p n)).prod (ν n))
          (s n) (d n) (htKernel (p n : ℝ) (h n)) n
          (fun i ↦ Z n i ω) (fun e ↦ (ρ n e ω, W n e ω)) ℓ) ^ 2 ∂(P n)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC_le, hζ₁, _, hAS_lim, hp_pos⟩ := extract_as_bounds hH hAS hζ_bdd
  have h2sd_ev : ∀ᶠ n in atTop, 2 * s n * d n ≤ n - s n - d n + 1 := by
    filter_upwards [hs2, hd1, hsd, (Metric.tendsto_nhds.mp hsd_o) (1 / 4) (by norm_num)] with
        n hs2n hd1n hsdn hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h4 : 4 * (s n * d n) ≤ n := by
      exact_mod_cast (by rw [div_lt_iff₀ hn_pos] at hlt; linarith : 4 * ((s n : ℝ) * d n) ≤ n)
    have : 2 * s n * d n + (s n + d n) ≤ 4 * (s n * d n) := by nlinarith
    omega
  have hcompl := tendsto_sum_completeDelDiffRem_sq_zero P μ ν s d Z W h
    (hD.mono fun _ hDn ↦ hDn.toIsCompleteGenUStatDesign) hs2 hd1 hsd hsd_o hh_meas hh_sym hh2 hH
  have hextra_tend : Tendsto (fun n : ℕ ↦
      4 * C * ((n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) *
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hAS_lim
  have hrhs_tend : Tendsto (fun n : ℕ ↦
      (∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω,
        (Real.sqrt (((n - d n : ℕ) : ℝ) /
            ((n : ℝ) * (n.choose (d n) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) *
          completeDelDiffRem (μ n) (ν n) (s n) (d n) (h n) n
            (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ) ^ 2 ∂(P n)) +
      4 * C * ((n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) *
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1))) atTop (𝓝 0) := by
    simpa only [add_zero] using hcompl.add hextra_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ?_
  filter_upwards [hD, hs2, hd1, hsd, h2sd_ev, hh_meas, hh_sym, hh2, hh0, hζ₁, hp_pos, hC_le] with
      n hDn hs2n hd1n hsdn h2sdn hm hsym h2 h0n hζ1n hpn hCn
  have := hDn.prob_P; have := hDn.prob_μ; have := hDn.prob_ν
  let ν' := (bernoulliMeasure true false (p n)).prod (ν n)
  let c : ℝ := ((n - d n : ℕ) : ℝ) /
    ((n : ℝ) * (n.choose (d n) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)
  have hc_nn : 0 ≤ c := by positivity
  have hrew_ht : ∀ ℓ : Fin (d n) ↪o Fin n,
      ∫ ω, (Real.sqrt c * completeDelDiffRem (μ n) ν' (s n) (d n) (htKernel (p n : ℝ) (h n)) n
        (fun i ↦ Z n i ω) (fun e ↦ (ρ n e ω, W n e ω)) ℓ) ^ 2 ∂(P n) =
      c * ∫ ω, (completeDelDiffRem (μ n) ν' (s n) (d n) (htKernel (p n : ℝ) (h n)) n
        (fun i ↦ Z n i ω) (fun e ↦ (ρ n e ω, W n e ω)) ℓ) ^ 2 ∂(P n) := fun ℓ ↦ by
    simp_rw [mul_pow, Real.sq_sqrt hc_nn, integral_const_mul]
  have hrew_c : ∀ ℓ : Fin (d n) ↪o Fin n,
      ∫ ω, (Real.sqrt c * completeDelDiffRem (μ n) (ν n) (s n) (d n) (h n) n
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ) ^ 2 ∂(P n) =
      c * ∫ ω, (completeDelDiffRem (μ n) (ν n) (s n) (d n) (h n) n
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ) ^ 2 ∂(P n) := fun ℓ ↦ by
    simp_rw [mul_pow, Real.sq_sqrt hc_nn, integral_const_mul]
  have hLHS : (∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (Real.sqrt c * completeDelDiffRem (μ n) ν'
      (s n) (d n) (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω)
      (fun e ↦ (ρ n e ω, W n e ω)) ℓ) ^ 2 ∂(P n)) =
      c * ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (completeDelDiffRem (μ n) ν' (s n) (d n)
        (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω)
        (fun e ↦ (ρ n e ω, W n e ω)) ℓ) ^ 2 ∂(P n) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ hrew_ht ℓ
  have hRHS : (∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (Real.sqrt c * completeDelDiffRem (μ n) (ν n)
      (s n) (d n) (h n) n (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ) ^ 2 ∂(P n)) =
      c * ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (completeDelDiffRem (μ n) (ν n) (s n) (d n) (h n) n
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ) ^ 2 ∂(P n) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ hrew_c ℓ
  change (∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (Real.sqrt c * completeDelDiffRem (μ n) ν'
    (s n) (d n) (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω)
    (fun e ↦ (ρ n e ω, W n e ω)) ℓ) ^ 2 ∂(P n)) ≤
    (∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (Real.sqrt c * completeDelDiffRem (μ n) (ν n)
      (s n) (d n) (h n) n (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ) ^ 2 ∂(P n)) + _
  rw [hLHS, hRHS]
  have hrem_split : ∀ ℓ : Fin (d n) ↪o Fin n,
      ∫ ω, (completeDelDiffRem (μ n) ν' (s n) (d n) (htKernel (p n : ℝ) (h n)) n
        (fun i ↦ Z n i ω) (fun e ↦ (ρ n e ω, W n e ω)) ℓ) ^ 2 ∂(P n) =
      ∫ ω, (completeDelDiffRem (μ n) (ν n) (s n) (d n) (h n) n
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) ℓ) ^ 2 ∂(P n) +
      ((n : ℝ) ^ 2 / ((s n : ℝ) ^ 2 * d n)) *
        (((n - d n).choose (s n) : ℝ)⁻¹ - (n.choose (s n) : ℝ)⁻¹) *
        ((1 - (p n : ℝ)) / (p n : ℝ)) * zetaFullVar (μ n) (ν n) (s n) (h n) := fun ℓ ↦ by
    rw [integral_completeDelDiffRem_sq_eq hDn.toCompleteHtDesign hs2n hd1n hsdn
        (measurable_htKernel (p n : ℝ) hm) (isSymmetricKernel_htKernel (p n : ℝ) hsym)
        (memLp_htKernel (μ n) (ν n) (p n) h2) ℓ,
      integral_completeDelDiffRem_sq_eq hDn.toIsCompleteGenUStatDesign hs2n hd1n hsdn hm hsym h2 ℓ]
    simp_rw [hoeffdingProjVar_htKernel (μ n) (ν n) hpn.ne' (h n)]
    rw [hoeffdingTopVar_htKernel (μ n) (ν n) hpn.ne' hm hsym h2 h0n]
    ring
  simp_rw [hrem_split, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    card_orderEmbedding_fin, nsmul_eq_mul, mul_add, ← mul_assoc]
  refine add_le_add le_rfl ?_
  have hnd_ch_ne : (n.choose (d n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_mul : c * (n.choose (d n) : ℝ) =
      ((n - d n : ℕ) : ℝ) / ((n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) := by
    dsimp only [c]; field_simp [hnd_ch_ne, hn_ne, hζ1n.ne']
  rw [hc_mul]
  have hζ_nn : 0 ≤ zetaFullVar (μ n) (ν n) (s n) (h n) := by
    rw [zetaFullVar_def]; exact variance_nonneg _ _
  have hb := topDelDiff_ht_extra_bound hs2n hd1n hsdn h2sdn hpn hζ1n hζ_nn hCn
  simpa only [mul_assoc] using hb

/-- Centered-kernel Horvitz--Thompson variance scale (`eq:var_scale_u_bar`):
for a centered kernel with bounded full-kernel variance under `asm:hajek_dominance` and
`asm:AS_Sampling`, $\frac{n}{s_n^2}\frac{\overline{\sigma}_n^2}{\zeta_{s,\omega}^1} \to 1$ and
$\overline{\sigma}_n^2 > 0$ eventually. -/
theorem tendsto_variance_htGenUStat_div_of_centered {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s : ℕ → ℕ) (p : ℕ → unitInterval) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop,
      IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n)
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hh0 : ∀ᶠ n in atTop, genKernelMean (μ n) (ν n) (s n) (h n) = 0)
    (hH : IsAsymptoticHajekDominance s μ ν h)
    (hAS : IsAsymptoticallySufficientSampling s μ ν h
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)))
    (hζ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C) :
    (∀ᶠ n in atTop, 0 < Var[fun ω ↦ htGenUStat (s n) n
      ((p n : ℝ) * (n.choose (s n) : ℝ)) (h n)
      (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n]) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / (s n : ℝ) ^ 2 *
        (Var[fun ω ↦ htGenUStat (s n) n ((p n : ℝ) * (n.choose (s n) : ℝ)) (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n] /
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) atTop (𝓝 1) := by
  obtain ⟨C, _, hC_le, hζ₁, hN_pos, hAS_lim, hp_pos⟩ := extract_as_bounds hH hAS hζ_bdd
  have hcomp := tendsto_variance_completeGenUStat_div P μ ν s Z W h
    (hD.mono fun _ hDn ↦ hDn.toIsCompleteGenUStatDesign) hs2 hh_meas hh_sym hh2 hH
  have hvar_eq : ∀ᶠ n in atTop,
      Var[fun ω ↦ htGenUStat (s n) n ((p n : ℝ) * (n.choose (s n) : ℝ)) (h n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n] =
      Var[fun ω ↦ completeGenUStat (s n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω); P n] +
        ((1 - (p n : ℝ)) / ((p n : ℝ) * (n.choose (s n) : ℝ))) *
          zetaFullVar (μ n) (ν n) (s n) (h n) := by
    filter_upwards [hD, hH.eventually_le_sampleSize, hh_meas, hh_sym, hh2, hh0, hp_pos] with
        n hDn hsn hm hsym h2 h0n hpn
    have := hDn.prob_P; have := hDn.prob_μ; have := hDn.prob_ν
    have hfn : (fun ω ↦ htGenUStat (s n) n ((p n : ℝ) * (n.choose (s n) : ℝ)) (h n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω)) =
        fun ω ↦ completeGenUStat (s n) n (htKernel (p n : ℝ) (h n))
          (fun i ↦ Z n i ω) (fun e ↦ (ρ n e ω, W n e ω)) :=
      funext fun ω ↦ htGenUStat_eq_completeGenUStat (h n) _ _ _
    rw [hfn, variance_completeGenUStat_eq_decomp hDn.toCompleteHtDesign hsn
        (measurable_htKernel (p n : ℝ) hm) (isSymmetricKernel_htKernel (p n : ℝ) hsym)
        (memLp_htKernel (μ n) (ν n) (p n) h2),
      variance_completeGenUStat_eq_decomp hDn.toIsCompleteGenUStatDesign hsn hm hsym h2]
    simp_rw [hoeffdingProjVar_htKernel (μ n) (ν n) hpn.ne' (h n)]
    rw [hoeffdingTopVar_htKernel (μ n) (ν n) hpn.ne' hm hsym h2 h0n]
    have hns_ne : (n.choose (s n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hsn).ne'
    have hcoef : (n.choose (s n) : ℝ)⁻¹ * ((1 - (p n : ℝ)) / (p n : ℝ)) =
        (1 - (p n : ℝ)) / ((p n : ℝ) * (n.choose (s n) : ℝ)) := by
      field_simp [hns_ne, hpn.ne']
    rw [mul_add, ← mul_assoc, hcoef, add_assoc]
  have hpos_ev : ∀ᶠ n in atTop, 0 < Var[fun ω ↦ htGenUStat (s n) n
      ((p n : ℝ) * (n.choose (s n) : ℝ)) (h n)
      (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n] := by
    filter_upwards [hcomp.1, hvar_eq, hN_pos] with n hvc hve hNn
    rw [hve]
    have hζ_nn : 0 ≤ zetaFullVar (μ n) (ν n) (s n) (h n) := by
      rw [zetaFullVar_def]; exact variance_nonneg _ _
    have h1p_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
    linarith [show 0 ≤ ((1 - (p n : ℝ)) / ((p n : ℝ) * (n.choose (s n) : ℝ))) *
      zetaFullVar (μ n) (ν n) (s n) (h n) by positivity]
  refine ⟨hpos_ev, ?_⟩
  let rem : ℕ → ℝ := fun n ↦ (n : ℝ) / (s n : ℝ) ^ 2 *
    ((((1 - (p n : ℝ)) / ((p n : ℝ) * (n.choose (s n) : ℝ))) *
      zetaFullVar (μ n) (ν n) (s n) (h n)) /
      hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)
  have hrem_tend : Tendsto rem atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ ↦ C * ((n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) *
        (s n : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hAS_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [hN_pos, hζ₁] with n hNn hζ1n
      have hζ_nn : 0 ≤ zetaFullVar (μ n) (ν n) (s n) (h n) := by
        rw [zetaFullVar_def]; exact variance_nonneg _ _
      have h1p_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
      dsimp only [rem]; positivity
    · filter_upwards [hs2, hN_pos, hζ₁, hC_le] with n hs2n hNn hζ1n hCn
      have hs_pos : (0 : ℝ) < s n := Nat.cast_pos.mpr (by omega)
      have hs1 : (1 : ℝ) ≤ s n := by exact_mod_cast (by omega : 1 ≤ s n)
      have hζ_nn : 0 ≤ zetaFullVar (μ n) (ν n) (s n) (h n) := by
        rw [zetaFullVar_def]; exact variance_nonneg _ _
      have h1p_le : 1 - (p n : ℝ) ≤ 1 := by linarith [(p n).2.1]
      have h1p_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
      have hrew : rem n = (1 - (p n : ℝ)) * zetaFullVar (μ n) (ν n) (s n) (h n) *
          ((n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) ^ 2 *
            hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) := by
        dsimp only [rem]; field_simp [hs_pos.ne', hNn.ne', hζ1n.ne']
      have hden_le : (p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) *
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 ≤
          (p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) ^ 2 *
            hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 := by
        have hssq : (s n : ℝ) ≤ (s n : ℝ) ^ 2 := by nlinarith
        have hpos_f : 0 ≤ (p n : ℝ) * (n.choose (s n) : ℝ) *
            hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 := by positivity
        calc (p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) *
              hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1
            = ((p n : ℝ) * (n.choose (s n) : ℝ) *
                hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) * (s n : ℝ) := by ring
          _ ≤ ((p n : ℝ) * (n.choose (s n) : ℝ) *
                hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) * (s n : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hssq hpos_f
          _ = (p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) ^ 2 *
                hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 := by ring
      have hfrac_le : (n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) ^ 2 *
            hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ≤
          (n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) *
            hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hden_le
      rw [hrew]
      exact mul_le_mul (mul_le_mul h1p_le hCn hζ_nn zero_le_one |>.trans_eq (one_mul C))
        hfrac_le (by positivity) (hζ_nn.trans hCn)
  have hsum : Tendsto (fun n : ℕ ↦ (n : ℝ) / (s n : ℝ) ^ 2 *
      (Var[fun ω ↦ completeGenUStat (s n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω); P n] /
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) + rem n) atTop (𝓝 1) := by
    simpa only [add_zero] using hcomp.2.add hrem_tend
  refine hsum.congr' ?_
  filter_upwards [hvar_eq] with n hve
  dsimp only [rem]; rw [hve, add_div, mul_add]

private lemma scaled_sum_delDiff_tendstoInProbAtTop {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s d : ℕ → ℕ) (p : ℕ → unitInterval) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop,
      IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n) (hd1 : ∀ᶠ n in atTop, 1 ≤ d n)
    (hsd : ∀ᶠ n in atTop, s n + d n ≤ n)
    (hsd_o : Tendsto (fun n : ℕ ↦ ((s n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0))
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hh0 : ∀ᶠ n in atTop, genKernelMean (μ n) (ν n) (s n) (h n) = 0)
    (hH : IsAsymptoticHajekDominance s μ ν h)
    (hLr : IsRowLrCondition s μ ν h)
    (hAS : IsAsymptoticallySufficientSampling s μ ν h
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)))
    (hζ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C)
    (extra : ∀ n, (Fin (d n) ↪o Fin n) → Ω n → ℝ)
    (hextra_mem : ∀ᶠ n in atTop,
      ∀ ℓ ∈ (Finset.univ : Finset (Fin (d n) ↪o Fin n)), MemLp (extra n ℓ) 2 (P n))
    (hextra_exp : Tendsto (fun n ↦
      ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (extra n ℓ ω) ^ 2 ∂(P n)) atTop (𝓝 0)) :
    TendstoInProbAtTop P (fun n ω ↦
      ∑ ℓ : Fin (d n) ↪o Fin n,
        (Real.sqrt (((n - d n : ℕ) : ℝ) / ((n : ℝ) * (n.choose (d n) : ℝ) *
            hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) *
          (completeDelDiffLead (μ n) ((bernoulliMeasure true false (p n)).prod (ν n))
              (s n) (d n) (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω) ℓ +
            completeDelDiffRem (μ n) ((bernoulliMeasure true false (p n)).prod (ν n))
              (s n) (d n) (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω)
              (fun e ↦ (ρ n e ω, W n e ω)) ℓ) +
          extra n ℓ ω) ^ 2) 1 := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hD
  let P' : ∀ n, Measure (Ω n) := fun n ↦ if N₀ ≤ n then P n else 0
  have : ∀ n, IsFiniteMeasure (P' n) := fun n ↦ by
    dsimp only [P']; split_ifs with hn
    · have := (hN₀ n hn).prob_P; infer_instance
    · infer_instance
  let ν' := fun n ↦ (bernoulliMeasure true false (p n)).prod (ν n)
  let W' := fun n (e : Fin (s n) ↪o Fin n) ω ↦ (ρ n e ω, W n e ω)
  let h' := fun n ↦ htKernel (p n : ℝ) (h n)
  have hP'_eq : ∀ᶠ n in atTop, P' n = P n :=
    eventually_ge_atTop N₀ |>.mono fun n hn ↦ by dsimp only [P']; simp only [hn, ↓reduceIte]
  have hD'_incompl : ∀ᶠ n in atTop,
      IsGenUStatDesign (P' n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n) :=
    eventually_ge_atTop N₀ |>.mono fun n hn ↦ by
      dsimp only [P']; simp only [hn, ↓reduceIte]; exact hN₀ n hn
  have hD' : ∀ᶠ n in atTop,
      IsCompleteGenUStatDesign (P' n) (μ n) (ν' n) (s n) n (Z n) (W' n) :=
    hD'_incompl.mono fun _ hDn ↦ hDn.toCompleteHtDesign
  have hdn : ∀ᶠ n in atTop, d n ≤ n := hsd.mono fun _ hk ↦ by omega
  have hd_o : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsd_o
      (Eventually.of_forall fun _ ↦ by positivity) (hs2.mono fun n hs2n ↦
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_left (d n) (by omega))
          (Nat.cast_nonneg _))
  have hh_meas' : ∀ᶠ n in atTop, Measurable (Function.uncurry (h' n)) :=
    hh_meas.mono fun n hm ↦ measurable_htKernel (p n : ℝ) hm
  have hh2' : ∀ᶠ n in atTop, MemLp (Function.uncurry (h' n)) 2
      ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν' n)) := by
    filter_upwards [hD, hh2] with n hDn h2
    have := hDn.prob_μ; have := hDn.prob_ν
    exact memLp_htKernel (μ n) (ν n) (p n) h2
  have hp_pos : ∀ᶠ n in atTop, 0 < (p n : ℝ) :=
    ((isAsymptoticallySufficientSampling_iff _ _ _ _ _).mp hAS).2.1.mono fun n hn ↦ by
      by_contra hle
      have h0 : (p n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (p n).2.1
      rw [h0, zero_mul] at hn; exact lt_irrefl 0 hn
  have hLr' : IsRowLrCondition s μ ν' h' :=
    isRowLrCondition_htKernel s μ ν p h (hD.mono fun _ h ↦ h.prob_μ)
      (hD.mono fun _ h ↦ h.prob_ν) (hp_pos.mono fun _ h ↦ h.ne') hLr
  have hζ₁' : ∀ᶠ n in atTop, 0 < hoeffdingProjVar (μ n) (ν' n) (s n) (h' n) 1 :=
    ((isRowLrCondition_iff _ _ _ _).mp hLr').1
  let scale : ℕ → ℝ := fun n ↦ Real.sqrt (((n - d n : ℕ) : ℝ) /
    ((n : ℝ) * (n.choose (d n) : ℝ) * hoeffdingProjVar (μ n) (ν' n) (s n) (h' n) 1))
  let X : ∀ n, (Fin (d n) ↪o Fin n) → Ω n → ℝ := fun n ℓ ω ↦
    scale n * completeDelDiffLead (μ n) (ν' n) (s n) (d n) (h' n) n (fun i ↦ Z n i ω) ℓ
  let Y : ∀ n, (Fin (d n) ↪o Fin n) → Ω n → ℝ := fun n ℓ ω ↦
    scale n * completeDelDiffRem (μ n) (ν' n) (s n) (d n) (h' n) n
      (fun i ↦ Z n i ω) (fun e ↦ W' n e ω) ℓ
  have hY_exp : Tendsto (fun n ↦ ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (Y n ℓ ω) ^ 2 ∂(P' n))
      atTop (𝓝 0) := by
    have ht := tendsto_sum_htDelDiffRem_sq_zero_of_centered P' μ ν s d p Z W ρ h
      hD'_incompl hs2 hd1 hsd hsd_o hh_meas hh_sym hh2 hh0 hH hAS hζ_bdd
    refine ht.congr' ?_
    filter_upwards [hD, hp_pos] with n hDn hpn
    refine Finset.sum_congr rfl fun ℓ _ ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have := hDn.prob_μ; have := hDn.prob_ν
    dsimp only [Y, scale]
    rw [hoeffdingProjVar_htKernel (μ n) (ν n) hpn.ne' (h n) 1]
  have hextra_mem' : ∀ᶠ n in atTop,
      ∀ ℓ ∈ (Finset.univ : Finset (Fin (d n) ↪o Fin n)), MemLp (extra n ℓ) 2 (P' n) := by
    filter_upwards [hP'_eq, hextra_mem] with n hPn hm ℓ hℓ
    rw [hPn]; exact hm ℓ hℓ
  have hextra_exp' : Tendsto (fun n ↦
      ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (extra n ℓ ω) ^ 2 ∂(P' n)) atTop (𝓝 0) :=
    hextra_exp.congr' (hP'_eq.mono fun n hPn ↦ by simp only [hPn])
  have hY_mem : ∀ᶠ n in atTop,
      ∀ ℓ ∈ (Finset.univ : Finset (Fin (d n) ↪o Fin n)), MemLp (Y n ℓ) 2 (P' n) := by
    filter_upwards [hD', hh_meas', hh2'] with n hDn hm h2 ℓ _
    exact (memLp_completeDelDiffRem hDn hm h2 ℓ).const_mul _
  have hYextra_mem : ∀ᶠ n in atTop,
      ∀ ℓ ∈ (Finset.univ : Finset (Fin (d n) ↪o Fin n)),
        MemLp (fun ω ↦ Y n ℓ ω + extra n ℓ ω) 2 (P' n) := by
    filter_upwards [hY_mem, hextra_mem'] with n hYn hEn ℓ hℓ
    exact (hYn ℓ hℓ).add (hEn ℓ hℓ)
  have hYextra_exp : Tendsto (fun n ↦
      ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (Y n ℓ ω + extra n ℓ ω) ^ 2 ∂(P' n)) atTop (𝓝 0) := by
    have htop : Tendsto (fun n ↦
        2 * (∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (Y n ℓ ω) ^ 2 ∂(P' n)) +
        2 * (∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (extra n ℓ ω) ^ 2 ∂(P' n))) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds.mul hY_exp).add (tendsto_const_nhds.mul hextra_exp')
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      ?_
    filter_upwards [hY_mem, hextra_mem'] with n hYn hEn
    have hpt : ∀ ℓ : Fin (d n) ↪o Fin n,
        ∫ ω, (Y n ℓ ω + extra n ℓ ω) ^ 2 ∂(P' n) ≤
          2 * ∫ ω, (Y n ℓ ω) ^ 2 ∂(P' n) + 2 * ∫ ω, (extra n ℓ ω) ^ 2 ∂(P' n) := fun ℓ ↦ by
      have hYm := hYn ℓ (Finset.mem_univ _)
      have hEm := hEn ℓ (Finset.mem_univ _)
      calc ∫ ω, (Y n ℓ ω + extra n ℓ ω) ^ 2 ∂(P' n)
          ≤ ∫ ω, (2 * (Y n ℓ ω) ^ 2 + 2 * (extra n ℓ ω) ^ 2) ∂(P' n) :=
            integral_mono (hYm.add hEm).integrable_sq
              ((hYm.integrable_sq.const_mul 2).add (hEm.integrable_sq.const_mul 2))
              fun ω ↦ by dsimp only; nlinarith [sq_nonneg (Y n ℓ ω - extra n ℓ ω)]
        _ = 2 * ∫ ω, (Y n ℓ ω) ^ 2 ∂(P' n) + 2 * ∫ ω, (extra n ℓ ω) ^ 2 ∂(P' n) := by
            rw [integral_add (hYm.integrable_sq.const_mul 2) (hEm.integrable_sq.const_mul 2),
              integral_const_mul, integral_const_mul]
    calc ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (Y n ℓ ω + extra n ℓ ω) ^ 2 ∂(P' n)
        ≤ ∑ ℓ : Fin (d n) ↪o Fin n,
            (2 * ∫ ω, (Y n ℓ ω) ^ 2 ∂(P' n) + 2 * ∫ ω, (extra n ℓ ω) ^ 2 ∂(P' n)) :=
          Finset.sum_le_sum fun ℓ _ ↦ hpt ℓ
      _ = 2 * (∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (Y n ℓ ω) ^ 2 ∂(P' n)) +
          2 * (∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (extra n ℓ ω) ^ 2 ∂(P' n)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hpeng := (tendstoInProbAtTop_sum_add_sq P' (fun _ ↦ Finset.univ) X
    (fun n ℓ ω ↦ Y n ℓ ω + extra n ℓ ω)
    (by filter_upwards [hD', hh_meas', hh2'] with n hDn hm h2 ℓ _
        exact (memLp_completeDelDiffLead hDn hm h2 ℓ).const_mul _)
    hYextra_mem
    (sum_normalized_A_sq_tendstoInProbAtTop P' μ ν' s d Z W' h' hD' hd1 hdn hd_o
      hh_meas' hh2' hLr')
    (tendsto_sum_normalized_A_sq_exp P' μ ν' s d Z W' h' hD' hd1 hdn hd_o
      hh_meas' hh2' hζ₁')
    hYextra_exp).1
  rw [tendstoInProbAtTop_iff] at hpeng ⊢
  intro ε hε
  refine (hpeng ε hε).congr' ?_
  filter_upwards [hP'_eq, hD, hp_pos] with n hPn hDn hpn
  have := hDn.prob_μ; have := hDn.prob_ν
  rw [hPn]
  refine congrArg (P n).real (Set.ext fun ω ↦ iff_of_eq (congrArg (fun t ↦ ε ≤ |t - 1|) ?_))
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  dsimp only [X, Y, scale]
  rw [hoeffdingProjVar_htKernel (μ n) (ν n) hpn.ne' (h n) 1, ← add_assoc, ← mul_add]

/-- Centered-kernel Horvitz--Thompson jackknife consistency (`eq:scaled_ht_jkd`):
$\frac{n \widehat{\overline{\sigma}}_{JKD}^2(D_{[n]}; d_n, \rho, \omega)}{s_n^2 \zeta_{s,\omega}^1}
\xrightarrow{\mathbb{P}} 1$. -/
theorem htJkdVarEst_scaled_tendstoInProbAtTop_of_centered {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s d : ℕ → ℕ) (p : ℕ → unitInterval) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop,
      IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n) (hd1 : ∀ᶠ n in atTop, 1 ≤ d n)
    (hsd : ∀ᶠ n in atTop, s n + d n ≤ n)
    (hsd_o : Tendsto (fun n : ℕ ↦ ((s n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0))
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hh0 : ∀ᶠ n in atTop, genKernelMean (μ n) (ν n) (s n) (h n) = 0)
    (hH : IsAsymptoticHajekDominance s μ ν h)
    (hLr : IsRowLrCondition s μ ν h)
    (hAS : IsAsymptoticallySufficientSampling s μ ν h
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)))
    (hζ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C) :
    TendstoInProbAtTop P (fun n ω ↦
      (n : ℝ) * htJkdVarEst (s n) (d n) n (p n : ℝ) (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) /
        ((s n : ℝ) ^ 2 * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) 1 := by
  obtain ⟨_, _, _, hζ₁, _, _, hp_pos⟩ := extract_as_bounds hH hAS hζ_bdd
  have hsum := scaled_sum_delDiff_tendstoInProbAtTop P μ ν s d p Z W ρ h
    hD hs2 hd1 hsd hsd_o hh_meas hh_sym hh2 hh0 hH hLr hAS hζ_bdd
    (fun _ _ _ ↦ 0)
    (hD.mono fun n hDn _ _ ↦ by have := hDn.prob_P; exact memLp_const 0)
    (by simp)
  rw [tendstoInProbAtTop_iff] at hsum ⊢
  intro ε hε
  refine (hsum ε hε).congr' ?_
  filter_upwards [hD, hs2, hd1, hsd, hζ₁, hp_pos] with n hDn hs2n hd1n hsdn hζ1n hpn
  have := hDn.prob_μ; have := hDn.prob_ν
  refine congrArg (P n).real (Set.ext fun ω ↦ iff_of_eq (congrArg (fun t ↦ ε ≤ |t - 1|) ?_))
  have hs_ne : (s n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (d n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnd_ch_ne : (n.choose (d n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hsc_nn : 0 ≤ ((n - d n : ℕ) : ℝ) /
      ((n : ℝ) * (n.choose (d n) : ℝ) * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) := by
    positivity
  have hterm : ∀ ℓ : Fin (d n) ↪o Fin n,
      (Real.sqrt (((n - d n : ℕ) : ℝ) / ((n : ℝ) * (n.choose (d n) : ℝ) *
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) *
        (completeDelDiffLead (μ n) ((bernoulliMeasure true false (p n)).prod (ν n))
            (s n) (d n) (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω) ℓ +
          completeDelDiffRem (μ n) ((bernoulliMeasure true false (p n)).prod (ν n))
            (s n) (d n) (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω)
            (fun e ↦ (ρ n e ω, W n e ω)) ℓ) + 0) ^ 2 =
      ((n - d n : ℕ) : ℝ) / ((n : ℝ) * (n.choose (d n) : ℝ) *
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) *
        (completeDelDiffLead (μ n) ((bernoulliMeasure true false (p n)).prod (ν n))
            (s n) (d n) (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω) ℓ +
          completeDelDiffRem (μ n) ((bernoulliMeasure true false (p n)).prod (ν n))
            (s n) (d n) (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω)
            (fun e ↦ (ρ n e ω, W n e ω)) ℓ) ^ 2 := fun ℓ ↦ by
    rw [add_zero, mul_pow, Real.sq_sqrt hsc_nn]
  simp_rw [hterm, ← Finset.mul_sum, htJkdVarEst_eq_completeJkdVarEst hsdn (h n),
    completeJkdVarEst_def, jkdVarEst_def,
    completeGenUStatDeleteDiff_eq_lead_add_rem (μ n)
      ((bernoulliMeasure true false (p n)).prod (ν n)) hs2n hd1n hsdn]
  have hsqd : (Real.sqrt (d n)) ^ 2 = (d n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  simp_rw [mul_pow, ← Finset.mul_sum, div_pow, mul_pow, hsqd]
  field_simp [hs_ne, hd_ne, hn_ne, hnd_ch_ne, hζ1n.ne']

end CenteredHorvitzThompson

/-! ### 3. Centered-Kernel Incomplete Jackknife and Variance Transfer -/

section CenteredIncomplete

/-- Centered-kernel incomplete jackknife consistency (`eq:scaled_incomplete_jkd`):
$\frac{n \hat{\sigma}_{JKD}^2(D_{[n]}; d_n, \omega)}{s_n^2 \zeta_{s,\omega}^1}
\xrightarrow{\mathbb{P}} 1$. -/
theorem incomplJkdVarEst_scaled_tendstoInProbAtTop_of_centered {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s d : ℕ → ℕ) (p : ℕ → unitInterval) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop,
      IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n) (hd1 : ∀ᶠ n in atTop, 1 ≤ d n)
    (hsd : ∀ᶠ n in atTop, s n + d n ≤ n)
    (hsd_o : Tendsto (fun n : ℕ ↦ ((s n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0))
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hh0 : ∀ᶠ n in atTop, genKernelMean (μ n) (ν n) (s n) (h n) = 0)
    (hH : IsAsymptoticHajekDominance s μ ν h)
    (hLr : IsRowLrCondition s μ ν h)
    (hAS : IsAsymptoticallySufficientSampling s μ ν h
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)))
    (hζ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C) :
    TendstoInProbAtTop P (fun n ω ↦
      (n : ℝ) * jkdVarEst (s n) (d n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) /
        ((s n : ℝ) ^ 2 * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) 1 := by
  obtain ⟨C, _, hC_le, hζ₁, _, _, hp_pos⟩ := extract_as_bounds hH hAS hζ_bdd
  have hM2_bdd : ∃ C₀ : ℝ, ∀ᶠ n in atTop,
      ∫ q : (Fin (s n) → α n) × β n, (h n q.1 q.2) ^ 2
        ∂((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)) ≤ C₀ := by
    refine ⟨C, ?_⟩
    filter_upwards [hD, hh_meas, hh0, hC_le] with n hDn hm h0n hCn
    have := hDn.prob_μ; have := hDn.prob_ν
    have hvar := variance_of_integral_eq_zero hm.aemeasurable
      ((genKernelMean_def _ _ _ _).symm.trans h0n)
    rw [zetaFullVar_def] at hCn
    rw [show (fun p : (Fin (s n) → α n) × β n ↦ h n p.1 p.2) = Function.uncurry (h n) from rfl,
      hvar] at hCn
    exact hCn
  have hN_div_n : Tendsto (fun n : ℕ ↦
      (p n : ℝ) * (n.choose (s n) : ℝ) / (n : ℝ)) atTop atTop :=
    hAS.tendsto_div_natCast_atTop_of_zetaFullVar_le
      (hD.mono fun _ hDn ↦ hDn.prob_μ) (hD.mono fun _ hDn ↦ hDn.prob_ν)
      hs2 hh_meas hh_sym hh2 hC_le
  let c_rem : ℕ → ℝ := fun n ↦ ((n : ℝ) * ((n - d n : ℕ) : ℝ)) /
    ((s n : ℝ) ^ 2 * (d n : ℝ) * (n.choose (d n) : ℝ) *
      hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)
  let Zrem : ∀ n, (Fin (d n) ↪o Fin n) → Ω n → ℝ := fun n ℓ ω ↦
    Real.sqrt (c_rem n) * incomplHtRem (s n) (d n) n (p n : ℝ) (h n)
      (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) ℓ
  have hZ_exp : Tendsto (fun n ↦ ∑ ℓ : Fin (d n) ↪o Fin n, ∫ ω, (Zrem n ℓ ω) ^ 2 ∂(P n))
      atTop (𝓝 0) :=
    tendsto_sum_incomplHtRem_sq_zero P μ ν s d p Z W ρ h
      hD hd1 hsd hsd_o hh2 hM2_bdd hAS hN_div_n
  have hZ_mem : ∀ᶠ n in atTop,
      ∀ ℓ ∈ (Finset.univ : Finset (Fin (d n) ↪o Fin n)), MemLp (Zrem n ℓ) 2 (P n) := by
    filter_upwards [hD, hh2] with n hDn h2 ℓ _
    exact (memLp_two_incomplHtRem hDn h2 ℓ).const_mul _
  have hsum := scaled_sum_delDiff_tendstoInProbAtTop P μ ν s d p Z W ρ h
    hD hs2 hd1 hsd hsd_o hh_meas hh_sym hh2 hh0 hH hLr hAS hζ_bdd Zrem hZ_mem hZ_exp
  rw [tendstoInProbAtTop_iff] at hsum ⊢
  intro ε hε
  refine (hsum ε hε).congr' ?_
  filter_upwards [hD, hs2, hd1, hsd, hζ₁, hp_pos] with n hDn hs2n hd1n hsdn hζ1n hpn
  have := hDn.prob_μ; have := hDn.prob_ν
  refine congrArg (P n).real (Set.ext fun ω ↦ iff_of_eq (congrArg (fun t ↦ ε ≤ |t - 1|) ?_))
  have hs_ne : (s n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_ne : (d n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnd_ch_ne : (n.choose (d n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hsc_rel : Real.sqrt (((n - d n : ℕ) : ℝ) / ((n : ℝ) * (n.choose (d n) : ℝ) *
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) =
      Real.sqrt (c_rem n) * ((s n : ℝ) * Real.sqrt (d n) / (n : ℝ)) := by
    have hcrem_nn : 0 ≤ c_rem n := by dsimp only [c_rem]; positivity
    have hfac_nn : 0 ≤ ((s n : ℝ) * Real.sqrt (d n) / (n : ℝ)) := by positivity
    rw [← Real.sqrt_sq hfac_nn, ← Real.sqrt_mul hcrem_nn]
    congr 1
    have hsqd : (Real.sqrt (d n)) ^ 2 = (d n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    dsimp only [c_rem]; rw [div_pow, mul_pow, hsqd]
    field_simp [hs_ne, hd_ne, hn_ne, hnd_ch_ne, hζ1n.ne']
  have hterm : ∀ ℓ : Fin (d n) ↪o Fin n,
      (Real.sqrt (((n - d n : ℕ) : ℝ) / ((n : ℝ) * (n.choose (d n) : ℝ) *
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) *
        (completeDelDiffLead (μ n) ((bernoulliMeasure true false (p n)).prod (ν n))
            (s n) (d n) (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω) ℓ +
          completeDelDiffRem (μ n) ((bernoulliMeasure true false (p n)).prod (ν n))
            (s n) (d n) (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω)
            (fun e ↦ (ρ n e ω, W n e ω)) ℓ) +
        Zrem n ℓ ω) ^ 2 =
      c_rem n * (genUStatDeleteDiff (s n) (d n) n (h n)
        (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) ℓ) ^ 2 := fun ℓ ↦ by
    have hlead_rem :
        ((s n : ℝ) * Real.sqrt (d n) / (n : ℝ)) *
          (completeDelDiffLead (μ n) ((bernoulliMeasure true false (p n)).prod (ν n))
              (s n) (d n) (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω) ℓ +
            completeDelDiffRem (μ n) ((bernoulliMeasure true false (p n)).prod (ν n))
              (s n) (d n) (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω)
              (fun e ↦ (ρ n e ω, W n e ω)) ℓ) =
        htGenUStat (s n) n ((p n : ℝ) * (n.choose (s n) : ℝ)) (h n)
            (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) -
          htGenUStatDel (s n) (d n) n ((p n : ℝ) * ((n - d n).choose (s n) : ℝ))
            (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) ℓ := by
      rw [← completeGenUStatDeleteDiff_eq_lead_add_rem (μ n)
          ((bernoulliMeasure true false (p n)).prod (ν n)) hs2n hd1n hsdn,
        genUStatDeleteDiff_def, genUStat_true (by omega), genUStatDel_true hsdn,
        htGenUStat_eq_completeGenUStat (h n),
        htGenUStatDel_eq_completeGenUStatDel (h n)]
    have hsum_eq : Real.sqrt (((n - d n : ℕ) : ℝ) / ((n : ℝ) * (n.choose (d n) : ℝ) *
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) *
        (completeDelDiffLead (μ n) ((bernoulliMeasure true false (p n)).prod (ν n))
            (s n) (d n) (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω) ℓ +
          completeDelDiffRem (μ n) ((bernoulliMeasure true false (p n)).prod (ν n))
            (s n) (d n) (htKernel (p n : ℝ) (h n)) n (fun i ↦ Z n i ω)
            (fun e ↦ (ρ n e ω, W n e ω)) ℓ) + Zrem n ℓ ω =
        Real.sqrt (c_rem n) * genUStatDeleteDiff (s n) (d n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) ℓ := by
      dsimp only [Zrem]
      rw [hsc_rel, mul_assoc, hlead_rem, ← mul_add]
      congr 1
      rw [incomplHtRem_def]
      ring
    have hcrem_nn : 0 ≤ c_rem n := by dsimp only [c_rem]; positivity
    rw [hsum_eq, mul_pow, Real.sq_sqrt hcrem_nn]
  simp_rw [hterm, ← Finset.mul_sum, jkdVarEst_def]
  dsimp only [c_rem]
  field_simp [hs_ne, hd_ne, hn_ne, hnd_ch_ne, hζ1n.ne']

/-- Centered-kernel variance transfer (`Supp_VarEst_incompl.tex`, lines 1075--1116):
for a centered kernel with bounded full-kernel variance under `asm:hajek_dominance` and
`asm:AS_Sampling`, $\sigma_n^2 = \mathrm{Var}[U_{n,s,N,\omega}] > 0$ eventually and
$\frac{n \sigma_n^2}{s_n^2 \zeta_{s,\omega}^1} \to 1$. -/
theorem tendsto_variance_genUStat_div_of_centered {Ω α β : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    (P : ∀ n, Measure (Ω n)) (μ : ∀ n, Measure (α n)) (ν : ∀ n, Measure (β n))
    (s : ℕ → ℕ) (p : ℕ → unitInterval) (Z : ∀ n, Fin n → Ω n → α n)
    (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → β n)
    (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool)
    (h : ∀ n, (Fin (s n) → α n) → β n → ℝ)
    (hD : ∀ᶠ n in atTop,
      IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n))
    (hs2 : ∀ᶠ n in atTop, 2 ≤ s n)
    (hh_meas : ∀ᶠ n in atTop, Measurable (Function.uncurry (h n)))
    (hh_sym : ∀ᶠ n in atTop, ∀ w, IsSymmetricKernel (fun y ↦ h n y w))
    (hh2 : ∀ᶠ n in atTop,
      MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)))
    (hh0 : ∀ᶠ n in atTop, genKernelMean (μ n) (ν n) (s n) (h n) = 0)
    (hH : IsAsymptoticHajekDominance s μ ν h)
    (hAS : IsAsymptoticallySufficientSampling s μ ν h
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)))
    (hζ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C) :
    (∀ᶠ n in atTop, 0 < Var[fun ω ↦ genUStat (s n) n (h n)
      (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n]) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) / (s n : ℝ) ^ 2 *
        (Var[fun ω ↦ genUStat (s n) n (h n)
          (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω); P n] /
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) atTop (𝓝 1) := by
  obtain ⟨C, _, hC_le, hζ₁, hN_pos, hAS_lim, hp_pos⟩ := extract_as_bounds hH hAS hζ_bdd
  have hht := tendsto_variance_htGenUStat_div_of_centered P μ ν s p Z W ρ h
    hD hs2 hh_meas hh_sym hh2 hh0 hH hAS ⟨C, hC_le⟩
  let U : ∀ n, Ω n → ℝ := fun n ω ↦
    genUStat (s n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω)
  let Ubar : ∀ n, Ω n → ℝ := fun n ω ↦
    htGenUStat (s n) n ((p n : ℝ) * (n.choose (s n) : ℝ)) (h n)
      (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω)
  let w : ℕ → ℝ := fun n ↦
    (n : ℝ) / ((s n : ℝ) ^ 2 * hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)
  have hw_nn : ∀ᶠ n in atTop, 0 ≤ w n := hζ₁.mono fun _ hζ1n ↦ by dsimp only [w]; positivity
  have hvar_diff_le : ∀ᶠ n in atTop,
      w n * Var[fun ω ↦ U n ω - Ubar n ω; P n] ≤
        C * ((n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) *
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) := by
    filter_upwards [hD, hs2, hH.eventually_le_sampleSize, hh_meas, hh2, hh0, hζ₁, hN_pos,
      hp_pos, hC_le] with n hDn hs2n hsn hm h2 h0n hζ1n hNn hpn hCn
    have := hDn.prob_P; have := hDn.prob_μ; have := hDn.prob_ν
    have hU_mlp : MemLp (U n) 2 (P n) := memLp_two_genUStat_of_memLp_kernel hDn h2
    have hUbar_mlp : MemLp (Ubar n) 2 (P n) := memLp_two_htGenUStat_of_memLp_kernel hDn h2
    have hvar_le : Var[fun ω ↦ U n ω - Ubar n ω; P n] ≤
        ∫ ω, (U n ω - Ubar n ω) ^ 2 ∂(P n) :=
      variance_le_expectation_sq (hU_mlp.sub hUbar_mlp).aestronglyMeasurable
    have herr_le := integral_genUStat_sub_htGenUStat_sq_le hDn hpn hsn h2
    have hM2_eq : ∫ q : (Fin (s n) → α n) × β n, (h n q.1 q.2) ^ 2
        ∂((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)) =
        zetaFullVar (μ n) (ν n) (s n) (h n) := by
      rw [zetaFullVar_def]
      exact (variance_of_integral_eq_zero hm.aemeasurable
        ((genKernelMean_def _ _ _ _).symm.trans h0n)).symm
    rw [hM2_eq] at herr_le
    have hs_pos : (0 : ℝ) < s n := Nat.cast_pos.mpr (by omega)
    have hwn : 0 ≤ w n := by dsimp only [w]; positivity
    have hrew : w n * (zetaFullVar (μ n) (ν n) (s n) (h n) /
          ((p n : ℝ) * (n.choose (s n) : ℝ))) =
        zetaFullVar (μ n) (ν n) (s n) (h n) *
          ((n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) ^ 2 *
            hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) := by
      dsimp only [w]; field_simp [hs_pos.ne', hNn.ne', hζ1n.ne']
    have hden_le : (p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) *
        hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 ≤
        (p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) ^ 2 *
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 := by
      have hs1 : (1 : ℝ) ≤ s n := by exact_mod_cast (by omega : 1 ≤ s n)
      have hssq : (s n : ℝ) ≤ (s n : ℝ) ^ 2 := by nlinarith
      have hpos_f : 0 ≤ (p n : ℝ) * (n.choose (s n) : ℝ) *
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 := by positivity
      calc (p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) *
            hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1
          = ((p n : ℝ) * (n.choose (s n) : ℝ) *
              hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) * (s n : ℝ) := by ring
        _ ≤ ((p n : ℝ) * (n.choose (s n) : ℝ) *
              hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) * (s n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hssq hpos_f
        _ = (p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) ^ 2 *
              hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 := by ring
    have hfrac_le : (n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) ^ 2 *
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) ≤
        (n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) *
          hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) hden_le
    calc w n * Var[fun ω ↦ U n ω - Ubar n ω; P n]
        ≤ w n * (zetaFullVar (μ n) (ν n) (s n) (h n) /
            ((p n : ℝ) * (n.choose (s n) : ℝ))) :=
          mul_le_mul_of_nonneg_left (hvar_le.trans herr_le) hwn
      _ = zetaFullVar (μ n) (ν n) (s n) (h n) *
            ((n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) ^ 2 *
              hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) := hrew
      _ ≤ C * ((n : ℝ) / ((p n : ℝ) * (n.choose (s n) : ℝ) * (s n : ℝ) *
            hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1)) :=
          mul_le_mul hCn hfrac_le (by positivity) (by positivity)
  have hwVar_diff_tend : Tendsto (fun n ↦ w n * Var[fun ω ↦ U n ω - Ubar n ω; P n])
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using tendsto_const_nhds.mul hAS_lim)
      (hw_nn.mono fun _ hwn ↦ mul_nonneg hwn (variance_nonneg _ _)) hvar_diff_le
  have hwUbar_tend : Tendsto (fun n ↦ w n * Var[Ubar n; P n]) atTop (𝓝 1) := by
    refine hht.2.congr' (hs2.mp (hζ₁.mono fun n hζ1n hs2n ↦ ?_))
    have hs_ne : (s n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [w, Ubar]; field_simp [hs_ne, hζ1n.ne']
  have habs_tend : Tendsto (fun n ↦ |w n * Var[U n; P n] - w n * Var[Ubar n; P n]|)
      atTop (𝓝 0) := by
    have hrhs : Tendsto (fun n ↦
        2 * Real.sqrt ((w n * Var[Ubar n; P n]) * (w n * Var[fun ω ↦ U n ω - Ubar n ω; P n])) +
          w n * Var[fun ω ↦ U n ω - Ubar n ω; P n]) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = 2 * Real.sqrt (1 * 0) + 0 by simp]
      exact ((tendsto_const_nhds (x := (2 : ℝ))).mul
        ((hwUbar_tend.mul hwVar_diff_tend).sqrt)).add hwVar_diff_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hD, hh2, hw_nn] with n hDn h2 hwn
    have := hDn.prob_P
    have hU_mlp : MemLp (U n) 2 (P n) := memLp_two_genUStat_of_memLp_kernel hDn h2
    have hUbar_mlp : MemLp (Ubar n) 2 (P n) := memLp_two_htGenUStat_of_memLp_kernel hDn h2
    have hsplit : U n = Ubar n + (U n - Ubar n) := funext fun ω ↦ by
      simp [Pi.add_apply, Pi.sub_apply]
    have habs := abs_variance_add_sub_le hUbar_mlp (hU_mlp.sub hUbar_mlp)
    rw [← hsplit] at habs
    have hsqrt_w : w n * Real.sqrt (Var[Ubar n; P n] * Var[fun ω ↦ U n ω - Ubar n ω; P n]) =
        Real.sqrt ((w n * Var[Ubar n; P n]) * (w n * Var[fun ω ↦ U n ω - Ubar n ω; P n])) := by
      conv_lhs => rw [← Real.sqrt_sq hwn]
      rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; ring
    calc |w n * Var[U n; P n] - w n * Var[Ubar n; P n]|
        = w n * |Var[U n; P n] - Var[Ubar n; P n]| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hwn]
      _ ≤ w n * (2 * Real.sqrt (Var[Ubar n; P n] * Var[fun ω ↦ U n ω - Ubar n ω; P n]) +
            Var[fun ω ↦ U n ω - Ubar n ω; P n]) := mul_le_mul_of_nonneg_left habs hwn
      _ = 2 * Real.sqrt ((w n * Var[Ubar n; P n]) * (w n * Var[fun ω ↦ U n ω - Ubar n ω; P n])) +
            w n * Var[fun ω ↦ U n ω - Ubar n ω; P n] := by
          rw [mul_add, ← mul_assoc, mul_comm (w n) 2, mul_assoc, hsqrt_w]
  have hwU_tend : Tendsto (fun n ↦ w n * Var[U n; P n]) atTop (𝓝 1) := by
    have hsub0 : Tendsto (fun n ↦ w n * Var[U n; P n] - w n * Var[Ubar n; P n]) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs_tend)
    simpa only [sub_add_cancel, zero_add] using hsub0.add hwUbar_tend
  have hpos_ev : ∀ᶠ n in atTop, 0 < Var[U n; P n] := by
    filter_upwards [eventually_ge_atTop 1, hs2, hζ₁,
      hwU_tend.eventually (lt_mem_nhds one_pos)] with n hn1 hs2n hζ1n hpos
    have hw_pos : 0 < w n := by dsimp only [w]; positivity
    exact pos_of_mul_pos_right hpos hw_pos.le
  refine ⟨hpos_ev, hwU_tend.congr' ?_⟩
  filter_upwards [hs2, hζ₁] with n hs2n hζ1n
  have hs_ne : (s n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [w, U]; field_simp [hs_ne, hζ1n.ne']

end CenteredIncomplete

end Papers.arxiv_2509_12356
