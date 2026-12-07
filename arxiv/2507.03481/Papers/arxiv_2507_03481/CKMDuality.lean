module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirPouya Moeini, Albert Guillén i
   Fàbregas, "Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent",
   arXiv:2507.03481 (v1), https://arxiv.org/abs/2507.03481. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03481.SingleClassCoding

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# CKM Variational Duality and $E_{J,1}^{\mathrm{ex}}$ Equivalence (`arXiv:2507.03481v3`)

Exact variational characterization and Fenchel–Moreau strong duality for Csiszár–Körner–Marton's
(CKM) channel expurgated exponent $E_{\mathrm{x}}(Q, \rho)$ and $E_{\mathrm{ex}}(Q, R)$ and
equality with Csiszár's first expurgated JSCC exponent $E_{J,1}^{\mathrm{ex}}(t, P_V)$ for Moeini
and Guillén i Fàbregas,
*Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent*
(`arXiv:2507.03481v3`, Sections II and IV; see `ConcaveHullSeparation` for the concave-hull
separation between $E_{\mathrm{x}}(\lambda)$ and
$\mathrm{concHull}_{[1,\infty)}(E_{\mathrm{x}}')(\lambda)$):

* `admissibleCKMSet`: joint distributions on `X × X` with both marginals equal to `Q` and support
  contained in positive-Bhattacharyya pairs.
* `ex_eq_iInf_admissibleCKM`, `concaveOn_ex`, `ex_lipschitz_Ioi`: variational joint-distribution
  representation, concavity, and `Real.log |X|`-Lipschitz regularity of
  $\rho \mapsto E_{\mathrm{x}}(Q, \rho)$.
* `exEx_eq_dual`: strong primal–dual equality
  $E_{\mathrm{ex}}(Q, R) = \sup_{\rho \ge 1} \{ E_{\mathrm{x}}(Q, \rho) - \rho R \}$.
* `singleComp_exEx_eq_dual`, `singleComp_exEx_achievable`: fixed-composition primal–dual equality
  and achievability for $\inf_R \{ t e(R/t, P_V) + E_{\mathrm{ex}}(Q, R) \}$.
* `gallagerNoPartDualExp_eq_csiszarFirstExp`: exact equality
  $E_{G,\mathrm{ex}}^{\mathrm{dual}}(t) = E_{J,1}^{\mathrm{ex}}(t, P_V)$ for all `0 < t`.
* `cor_csiszar_first_achievable`: single-composition achievability of
  $E_{J,1}^{\mathrm{ex}}(t, P_V)$, and `csiszarSecondExp_le_csiszarFirstExp_of_concaveOn` when
  $E_{\mathrm{x}}'$ is concave.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

/-! ### CKM Variational Representation and Duality with Csiszár's First Exponent -/

section CKMVariationalDuality

/-- Admissible joint distributions on `X × X` for Csiszár–Körner–Marton's (CKM) channel
expurgated exponent `exEx W Q R`: both marginals equal `Q` and `P (x, x') = 0` whenever
`bhattacharyyaCoeff W x x' = 0`. -/
@[expose] def admissibleCKMSet {X Y : Type*} [Fintype Y]
    (W : DiscreteChannel X Y) (Q : PMF X) : Set (PMF (X × X)) :=
  {P | P ∈ admissibleJointSet W Q ∧ P.map Prod.snd = Q}

/-- Definitional unfolding of `admissibleCKMSet`. -/
lemma admissibleCKMSet_def {X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y) (Q : PMF X) :
    admissibleCKMSet W Q = {P | P ∈ admissibleJointSet W Q ∧ P.map Prod.snd = Q} := rfl

/-- Membership characterization for `admissibleCKMSet`. -/
@[simp]
lemma mem_admissibleCKMSet_iff {X Y : Type*} [Fintype Y]
    (W : DiscreteChannel X Y) (Q : PMF X) (P : PMF (X × X)) :
    P ∈ admissibleCKMSet W Q ↔ P ∈ admissibleJointSet W Q ∧ P.map Prod.snd = Q := Iff.rfl

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma ckm_map_fst_eq_sum {α β : Type*} [Fintype β]
    (P : PMF (α × β)) (a : α) : P.map Prod.fst a = ∑ b : β, P (a, b) := by
  classical
  rw [PMF.map_apply, tsum_prod', tsum_eq_single a (fun x hx ↦ by simp [Ne.symm hx]),
    tsum_fintype]
  simp

private lemma ckm_map_snd_eq_sum {α β : Type*} [Fintype α]
    (P : PMF (α × β)) (b : β) : P.map Prod.snd b = ∑ a : α, P (a, b) := by
  classical
  rw [PMF.map_apply, tsum_prod', tsum_fintype]
  exact sum_congr rfl fun a _ ↦ (tsum_eq_single b (fun y hy ↦ by simp [Ne.symm hy])).trans
    (by simp)

private lemma ckm_toReal_map_fst_eq_sum {α β : Type*} [Fintype β]
    (P : PMF (α × β)) (a : α) : (P.map Prod.fst a).toReal = ∑ b : β, (P (a, b)).toReal := by
  rw [ckm_map_fst_eq_sum, ENNReal.toReal_sum (fun b _ ↦ P.apply_ne_top (a, b))]

private lemma ckm_toReal_map_snd_eq_sum {α β : Type*} [Fintype α]
    (P : PMF (α × β)) (b : β) : (P.map Prod.snd b).toReal = ∑ a : α, (P (a, b)).toReal := by
  rw [ckm_map_snd_eq_sum, ENNReal.toReal_sum (fun a _ ↦ P.apply_ne_top (a, b))]

private lemma ckm_map_fst_ne_zero {α β : Type*}
    {P : PMF (α × β)} {a : α} {b : β} (h : P (a, b) ≠ 0) : P.map Prod.fst a ≠ 0 := by
  classical
  rw [PMF.map_apply]
  exact ne_of_gt (lt_of_lt_of_le (by simp [pos_iff_ne_zero, h])
    (le_tsum (fun z : α × β ↦ if a = z.1 then P z else 0) (a, b)))

private lemma ckm_map_snd_ne_zero {α β : Type*}
    {P : PMF (α × β)} {a : α} {b : β} (h : P (a, b) ≠ 0) : P.map Prod.snd b ≠ 0 := by
  classical
  rw [PMF.map_apply]
  exact ne_of_gt (lt_of_lt_of_le (by simp [pos_iff_ne_zero, h])
    (le_tsum (fun z : α × β ↦ if b = z.2 then P z else 0) (a, b)))

private def ckmSimplex (W : DiscreteChannel X Y) (Q : PMF X) : Set (X × X → ℝ) :=
  {p | (∀ z, 0 ≤ p z) ∧ (∀ x, ∑ x', p (x, x') = (Q x).toReal) ∧
    (∀ x x', InformationTheory.bhattacharyyaCoeff W x x' = 0 → p (x, x') = 0) ∧
    (∀ x x', Q x' = 0 → p (x, x') = 0)}

private lemma ckmSimplex_nonempty (W : DiscreteChannel X Y) (Q : PMF X) :
    (ckmSimplex W Q).Nonempty := by
  classical
  refine ⟨fun z ↦ if z.1 = z.2 then (Q z.1).toReal else 0,
    fun _ ↦ by dsimp only; split_ifs <;> positivity,
    fun _ ↦ by simp [sum_ite_eq],
    fun x x' hz ↦ by by_cases h : x = x' <;> simp_all [InformationTheory.bhattacharyyaCoeff_self],
    fun x x' hq ↦ by by_cases h : x = x' <;> simp_all⟩

private lemma ckmSimplex_convex (W : DiscreteChannel X Y) (Q : PMF X) :
    Convex ℝ (ckmSimplex W Q) := by
  rintro p₁ ⟨h1a, h1b, h1c, h1d⟩ p₂ ⟨h2a, h2b, h2c, h2d⟩ a b ha hb hab
  refine ⟨fun z ↦ add_nonneg (mul_nonneg ha (h1a z)) (mul_nonneg hb (h2a z)), fun x ↦ ?_,
    fun x x' hz ↦ by simp [h1c x x' hz, h2c x x' hz],
    fun x x' hq ↦ by simp [h1d x x' hq, h2d x x' hq]⟩
  simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, h1b x, h2b x]
  linear_combination (Q x).toReal * hab

private lemma ckmSimplex_compact (W : DiscreteChannel X Y) (Q : PMF X) :
    IsCompact (ckmSimplex W Q) := by
  refine (isCompact_univ_pi fun _ : X × X ↦
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_
    (fun p ⟨ha, hb, _, _⟩ ⟨x, x'⟩ _ ↦ ⟨ha (x, x'),
      ((single_le_sum (fun u _ ↦ ha (x, u)) (mem_univ x')).trans_eq (hb x)).trans
        (ENNReal.toReal_mono ENNReal.one_ne_top (Q.coe_le_one x))⟩)
  have h1 : IsClosed {p : X × X → ℝ | ∀ z, 0 ≤ p z} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun z ↦ isClosed_le continuous_const (continuous_apply z)
  have h2 : IsClosed {p : X × X → ℝ | ∀ x, ∑ x', p (x, x') = (Q x).toReal} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {p : X × X → ℝ |
      ∀ x x', InformationTheory.bhattacharyyaCoeff W x x' = 0 → p (x, x') = 0} := by
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun x' ↦ ?_
    by_cases hz : InformationTheory.bhattacharyyaCoeff W x x' = 0
    · simpa [hz] using isClosed_eq (continuous_apply (x, x')) continuous_const
    · simp [hz]
  have h4 : IsClosed {p : X × X → ℝ | ∀ x x', Q x' = 0 → p (x, x') = 0} := by
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun x' ↦ ?_
    by_cases hq : Q x' = 0
    · simpa [hq] using isClosed_eq (continuous_apply (x, x')) continuous_const
    · simp [hq]
  convert ((h1.inter h2).inter h3).inter h4 using 1
  ext p
  simp [ckmSimplex, and_assoc]

private def ckmSimplexToPMF (W : DiscreteChannel X Y) (Q : PMF X) (p : X × X → ℝ)
    (hp : p ∈ ckmSimplex W Q) : PMF (X × X) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (p z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hp.1 z), Fintype.sum_prod_type]
    simp_rw [hp.2.1, Q.sum_toReal_eq_one, ENNReal.ofReal_one])

private lemma ckmSimplexToPMF_toReal (W : DiscreteChannel X Y) (Q : PMF X) {p : X × X → ℝ}
    (hp : p ∈ ckmSimplex W Q) (z : X × X) :
    (ckmSimplexToPMF W Q p hp z).toReal = p z := ENNReal.toReal_ofReal (hp.1 z)

private lemma ckmSimplexToPMF_mem_joint (W : DiscreteChannel X Y) (Q : PMF X) {p : X × X → ℝ}
    (hp : p ∈ ckmSimplex W Q) : ckmSimplexToPMF W Q p hp ∈ admissibleJointSet W Q :=
  ⟨by ext x
      refine (ENNReal.toReal_eq_toReal_iff'
        (((ckmSimplexToPMF W Q p hp).map Prod.fst).apply_ne_top x) (Q.apply_ne_top x)).1 ?_
      rw [ckm_toReal_map_fst_eq_sum]
      simp_rw [ckmSimplexToPMF_toReal]
      exact hp.2.1 x,
   fun x x' hp0 hz0 ↦ hp0 (by simp [ckmSimplexToPMF, hp.2.2.1 x x' hz0])⟩

private lemma ckmSimplexToPMF_mem_of_snd (W : DiscreteChannel X Y) (Q : PMF X) {p : X × X → ℝ}
    (hp : p ∈ ckmSimplex W Q) (hsnd : ∀ x', ∑ x, p (x, x') = (Q x').toReal) :
    ckmSimplexToPMF W Q p hp ∈ admissibleCKMSet W Q :=
  ⟨ckmSimplexToPMF_mem_joint W Q hp, by
    ext x'
    refine (ENNReal.toReal_eq_toReal_iff'
      (((ckmSimplexToPMF W Q p hp).map Prod.snd).apply_ne_top x') (Q.apply_ne_top x')).1 ?_
    rw [ckm_toReal_map_snd_eq_sum]
    simp_rw [ckmSimplexToPMF_toReal]
    exact hsnd x'⟩

private lemma mem_ckmSimplex_of_mem (W : DiscreteChannel X Y) (Q : PMF X)
    {P : PMF (X × X)} (hP : P ∈ admissibleCKMSet W Q) :
    (fun z ↦ (P z).toReal) ∈ ckmSimplex W Q := by
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg,
    fun x ↦ by rw [← ckm_toReal_map_fst_eq_sum, hP.1.1],
    fun x x' hz ↦ by by_contra hp0; exact hP.1.2 x x' (fun h ↦ hp0 (by simp [h])) hz,
    fun x x' hq ↦ ?_⟩
  by_contra hp0
  have hne : P (x, x') ≠ 0 := fun h ↦ hp0 (by simp [h])
  exact ckm_map_snd_ne_zero hne ((congrArg (· x') hP.2).trans hq)

private lemma ckmSimplexToPMF_of_mem (W : DiscreteChannel X Y) (Q : PMF X)
    {P : PMF (X × X)} (hP : P ∈ admissibleCKMSet W Q) :
    ckmSimplexToPMF W Q (fun z ↦ (P z).toReal) (mem_ckmSimplex_of_mem W Q hP) = P := by
  ext z
  simp only [ckmSimplexToPMF, PMF.ofFintype_apply]
  exact ENNReal.ofReal_toReal (P.apply_ne_top z)

private lemma ckm_tilted_log_sum_le_kl (W : DiscreteChannel X Y) {Q : PMF X} {p : X × X → ℝ}
    (hp : p ∈ ckmSimplex W Q) (a : X → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : ∀ x ∈ Q.support, 0 < ∑ x' : X, (Q x').toReal *
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) * Real.exp ((a x' - a x) / ρ)) :
    exObj W Q a ρ ≤
      (∑ x : X, ∑ x' : X, p (x, x') * bhattacharyyaDist W x x') -
        (∑ x : X, ∑ x' : X, p (x, x') * (a x' - a x)) +
        ρ * discreteKLDiv p (fun z : X × X ↦ (Q z.1).toReal * (Q z.2).toReal) := by
  rw [exObj_def]
  let S : X → ℝ := fun x ↦ ∑ x' : X, (Q x').toReal *
    (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) * Real.exp ((a x' - a x) / ρ)
  suffices hslice : ∀ x : X, -(ρ * ((Q x).toReal * Real.log (S x))) ≤
      (∑ x' : X, p (x, x') * bhattacharyyaDist W x x') -
        (∑ x' : X, p (x, x') * (a x' - a x)) + ρ * ∑ x' : X, p (x, x') *
          Real.log (p (x, x') / ((Q x).toReal * (Q x').toReal)) by
    have hsum := sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hslice x
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hsum
    rw [discreteKLDiv_eq_sum, Fintype.sum_prod_type]
    exact (by rw [sum_neg_distrib, ← mul_sum]; ring : -ρ * ∑ x : X,
      (Q x).toReal * Real.log (S x) = ∑ x : X, -(ρ * ((Q x).toReal * Real.log (S x)))).trans_le
        hsum
  intro x
  by_cases hqx : Q x = 0
  · have hpx0 : ∀ x' : X, p (x, x') = 0 := fun x' ↦
      le_antisymm ((single_le_sum (fun u _ ↦ hp.1 (x, u)) (mem_univ x')).trans_eq
        ((hp.2.1 x).trans (by simp [hqx]))) (hp.1 (x, x'))
    simp [hqx, hpx0]
  have hqx_pos := ENNReal.toReal_pos hqx (Q.apply_ne_top x)
  have hSx_pos := hS x ((Q.mem_support_iff x).2 hqx)
  let px : X → ℝ := fun x' ↦ p (x, x') / (Q x).toReal
  let rx : X → ℝ := fun x' ↦ (Q x').toReal *
    (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) * Real.exp ((a x' - a x) / ρ) / S x
  have hpos_aux : ∀ x' : X, p (x, x') ≠ 0 → 0 < (Q x').toReal ∧
      0 < InformationTheory.bhattacharyyaCoeff W x x' := fun x' hp0 ↦
    ⟨ENNReal.toReal_pos (fun hq'0 ↦ hp0 (hp.2.2.2 x x' hq'0)) (Q.apply_ne_top x'),
      lt_of_le_of_ne (InformationTheory.bhattacharyyaCoeff_nonneg W x x')
        (fun h ↦ hp0 (hp.2.2.1 x x' h.symm))⟩
  have hkl : 0 ≤ discreteKLDiv px rx :=
    discreteKLDiv_nonneg (fun _ ↦ div_nonneg (hp.1 _) hqx_pos.le)
      (fun x' ↦ div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (InformationTheory.bhattacharyyaCoeff_nonneg W x x') _))
        (Real.exp_pos _).le) hSx_pos.le)
      (by dsimp [px]; rw [← sum_div, hp.2.1 x, div_self hqx_pos.ne'])
      (by dsimp [rx]; rw [← sum_div, div_self hSx_pos.ne']) fun x' hrx0 ↦ by
        by_contra hpx0
        obtain ⟨hq', hz⟩ := hpos_aux x' (fun h ↦ hpx0 (by simp [px, h]))
        exact (div_pos (mul_pos (mul_pos hq' (Real.rpow_pos_of_pos hz _))
          (Real.exp_pos _)) hSx_pos).ne' hrx0
  have hid : ρ * (Q x).toReal * discreteKLDiv px rx =
      (∑ x' : X, p (x, x') * bhattacharyyaDist W x x') -
        (∑ x' : X, p (x, x') * (a x' - a x)) + ρ * (∑ x' : X, p (x, x') *
          Real.log (p (x, x') / ((Q x).toReal * (Q x').toReal))) +
        ρ * ((Q x).toReal * Real.log (S x)) := by
    rw [discreteKLDiv_eq_sum, mul_sum, mul_sum, show ρ * ((Q x).toReal * Real.log (S x)) =
        ∑ x' : X, p (x, x') * (ρ * Real.log (S x)) by
        rw [← sum_mul, hp.2.1 x]; ring,
      ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x' _ ↦ ?_
    dsimp [px, rx]
    by_cases hp0 : p (x, x') = 0
    · simp [hp0]
    have hp_pos := lt_of_le_of_ne (hp.1 (x, x')) (Ne.symm hp0)
    obtain ⟨hq', hz⟩ := hpos_aux x' hp0
    have hnum := mul_pos (mul_pos hq' (Real.rpow_pos_of_pos hz (1 / ρ)))
      (Real.exp_pos ((a x' - a x) / ρ))
    rw [Real.log_div (div_pos hp_pos hqx_pos).ne' (div_pos hnum hSx_pos).ne',
      Real.log_div hp_pos.ne' hqx_pos.ne', Real.log_div hnum.ne' hSx_pos.ne',
      Real.log_mul (mul_pos hq' (Real.rpow_pos_of_pos hz _)).ne' (Real.exp_pos _).ne',
      Real.log_mul hq'.ne' (Real.rpow_pos_of_pos hz _).ne', Real.log_rpow hz, Real.log_exp,
      Real.log_div hp_pos.ne' (mul_pos hqx_pos hq').ne', Real.log_mul hqx_pos.ne' hq'.ne',
      bhattacharyyaDist_def]
    have := hρ.ne'
    have := hqx_pos.ne'
    field_simp
    ring
  linarith [mul_nonneg (mul_nonneg hρ.le hqx_pos.le) hkl]

private lemma ckm_le_tilted_sum (W : DiscreteChannel X Y) (Q : PMF X) (a : X → ℝ)
    (ρ : ℝ) (x : X) : (Q x).toReal ≤ ∑ x' : X, (Q x').toReal *
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) * Real.exp ((a x' - a x) / ρ) := by
  simpa [InformationTheory.bhattacharyyaCoeff_self] using
    single_le_sum (f := fun x' : X ↦ (Q x').toReal *
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) * Real.exp ((a x' - a x) / ρ))
      (fun x' _ ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
        (Real.rpow_nonneg (InformationTheory.bhattacharyyaCoeff_nonneg W x x') _))
        (Real.exp_pos _).le) (mem_univ x)

private lemma exObj_le_admissibleCKM_obj (W : DiscreteChannel X Y) {Q : PMF X} {P : PMF (X × X)}
    (hP : P ∈ admissibleCKMSet W Q) (a : X → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    exObj W Q a ρ ≤ (∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') +
      ρ * pmfMutualInfo P := by
  have hcancel_a : (∑ x : X, ∑ x' : X, (P (x, x')).toReal * (a x' - a x)) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib]
    rw [show (∑ x, ∑ x', (P (x, x')).toReal * a x') = ∑ x', (Q x').toReal * a x' by
        rw [sum_comm]
        exact sum_congr rfl fun x' _ ↦ by rw [← sum_mul, ← ckm_toReal_map_snd_eq_sum, hP.2],
      show (∑ x, ∑ x', (P (x, x')).toReal * a x) = ∑ x, (Q x).toReal * a x from
        sum_congr rfl fun x _ ↦ by rw [← sum_mul, ← ckm_toReal_map_fst_eq_sum, hP.1.1],
      sub_self]
  have hbound := ckm_tilted_log_sum_le_kl W (mem_ckmSimplex_of_mem W Q hP) a hρ fun x hx ↦
    lt_of_lt_of_le (ENNReal.toReal_pos ((Q.mem_support_iff x).1 hx) (Q.apply_ne_top x))
      (ckm_le_tilted_sum W Q a ρ x)
  rw [hcancel_a, sub_zero] at hbound
  simpa [pmfMutualInfo_def, hP.1.1, hP.2] using hbound

/-- Variational joint-distribution representation of Csiszár–Körner–Marton's (CKM) channel
expurgated function: for `ρ > 0`,
$E_{\mathrm{x}}(Q, \rho) =
\inf_{P \in \mathcal{P}_{\mathrm{CKM}}(W, Q)} \bigl(\mathbb{E}_P[d_B] +
  \rho I_P(X; \bar{X})\bigr)$. -/
theorem ex_eq_iInf_admissibleCKM (W : DiscreteChannel X Y) (Q : PMF X) {ρ : ℝ} (hρ : 0 < ρ) :
    ((ex W Q ρ : ℝ) : EReal) =
      ⨅ P : {P : PMF (X × X) // P ∈ admissibleCKMSet W Q},
        (((∑ x : X, ∑ x' : X, (P.1 (x, x')).toReal * bhattacharyyaDist W x x') +
          ρ * pmfMutualInfo P.1 : ℝ) : EReal) := by
  classical
  refine le_antisymm (le_iInf fun ⟨P, hP⟩ ↦ EReal.coe_le_coe_iff.2 ?_) ?_
  · rw [ex_def, ite_eq_right (not_le.2 hρ)]
    exact csSup_le ⟨exObj W Q 0 ρ, 0, rfl⟩ fun _ ⟨a, ha⟩ ↦
      ha ▸ exObj_le_admissibleCKM_obj W hP a hρ
  let K := ckmSimplex W Q
  let q : X × X → ℝ := fun z ↦ (Q z.1).toReal * (Q z.2).toReal
  let D_r : (X × X → ℝ) → ℝ := fun p ↦ ∑ x : X, ∑ x' : X, p (x, x') * bhattacharyyaDist W x x'
  let K_r : (X × X → ℝ) → ℝ := fun p ↦ discreteKLDiv p q
  let L : (X × X → ℝ) → (X → ℝ) → ℝ :=
    fun p a ↦ D_r p + ρ * K_r p - ∑ x : X, ∑ x' : X, p (x, x') * (a x' - a x)
  have hzero_K : ∀ p ∈ K, ∀ z : X × X, q z = 0 → p z = 0 := fun p hp ⟨x, x'⟩ hq0 ↦ by
    rcases mul_eq_zero.1 hq0 with hqx0 | hqx'0
    · exact le_antisymm ((single_le_sum (fun u _ ↦ hp.1 (x, u)) (mem_univ x')).trans_eq
        ((hp.2.1 x).trans hqx0)) (hp.1 (x, x'))
    · exact hp.2.2.2 x x' (by
        by_contra hne
        exact (ENNReal.toReal_pos hne (Q.apply_ne_top x')).ne' hqx'0)
  have hcont_p : ∀ a ∈ (Set.univ : Set (X → ℝ)), ContinuousOn (fun p ↦ L p a) K := fun a _ ↦ by
    have hK_c : ContinuousOn K_r K :=
      (Continuous.continuousOn (f := fun p : X × X → ℝ ↦
        ∑ z : X × X, -(q z) * Real.negMulLog (p z / q z)) (by fun_prop)).congr fun p hp ↦ by
        dsimp only [K_r]
        rw [discreteKLDiv_eq_sum]
        refine sum_congr rfl fun z _ ↦ ?_
        by_cases hqz : q z = 0
        · simp [hqz, hzero_K p hp z hqz]
        · rw [Real.negMulLog]
          calc p z * Real.log (p z / q z)
              = (q z * (p z / q z)) * Real.log (p z / q z) := by rw [mul_div_cancel₀ _ hqz]
            _ = -(q z) * (-(p z / q z) * Real.log (p z / q z)) := by ring
    have hD_c : ContinuousOn D_r K := Continuous.continuousOn (by dsimp [D_r]; fun_prop)
    have hA_c : ContinuousOn (fun p : X × X → ℝ ↦ ∑ x : X, ∑ x' : X, p (x, x') * (a x' - a x)) K :=
      Continuous.continuousOn (by fun_prop)
    exact (hD_c.add (continuousOn_const.mul hK_c)).sub hA_c
  have hconv_p : ∀ a ∈ (Set.univ : Set (X → ℝ)), ConvexOn ℝ K (fun p ↦ L p a) := by
    intro a _
    refine ⟨ckmSimplex_convex W Q, fun p₁ hp₁ p₂ hp₂ u v hu hv huv ↦ ?_⟩
    have hK_conv : K_r (u • p₁ + v • p₂) ≤ u * K_r p₁ + v * K_r p₂ := by
      change discreteKLDiv (fun z ↦ u * p₁ z + v * p₂ z) q ≤
        u * discreteKLDiv p₁ q + v * discreteKLDiv p₂ q
      rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum,
        mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun z _ ↦ ?_
      rcases (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg : 0 ≤ q z).eq_or_lt with
        hq0 | hq_pos
      · have hp1z := hzero_K p₁ hp₁ z hq0.symm
        have hp2z := hzero_K p₂ hp₂ z hq0.symm
        simp [hp1z, hp2z]
      · have hmul_log : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r * Real.log r) := by
          simpa only [Real.negMulLog, neg_neg] using Real.convexOn_mul_log
        have hstep := hmul_log.2 (Set.mem_Ici.2 (div_nonneg (hp₁.1 z) hq_pos.le))
          (Set.mem_Ici.2 (div_nonneg (hp₂.1 z) hq_pos.le)) hu hv huv
        have hcomb_div :
            u * (p₁ z / q z) + v * (p₂ z / q z) = (u * p₁ z + v * p₂ z) / q z := by ring
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb_div] at hstep
        dsimp only at hstep
        have h1 : q z * (((u * p₁ z + v * p₂ z) / q z) * Real.log ((u * p₁ z + v * p₂ z) / q z)) =
            (u * p₁ z + v * p₂ z) * Real.log ((u * p₁ z + v * p₂ z) / q z) := by
          calc q z * (((u * p₁ z + v * p₂ z) / q z) * Real.log ((u * p₁ z + v * p₂ z) / q z))
              = (q z * ((u * p₁ z + v * p₂ z) / q z)) *
                  Real.log ((u * p₁ z + v * p₂ z) / q z) := by ring
            _ = (u * p₁ z + v * p₂ z) * Real.log ((u * p₁ z + v * p₂ z) / q z) := by
                rw [mul_div_cancel₀ _ hq_pos.ne']
        have h2 : q z * (u * ((p₁ z / q z) * Real.log (p₁ z / q z)) +
              v * ((p₂ z / q z) * Real.log (p₂ z / q z))) =
            u * (p₁ z * Real.log (p₁ z / q z)) + v * (p₂ z * Real.log (p₂ z / q z)) := by
          have hpt : ∀ c p : ℝ, q z * (c * ((p / q z) * Real.log (p / q z))) =
              c * (p * Real.log (p / q z)) := fun c p ↦ by
            calc q z * (c * ((p / q z) * Real.log (p / q z)))
                = c * ((q z * (p / q z)) * Real.log (p / q z)) := by ring
              _ = c * (p * Real.log (p / q z)) := by rw [mul_div_cancel₀ _ hq_pos.ne']
          rw [mul_add, hpt u (p₁ z), hpt v (p₂ z)]
        calc (u * p₁ z + v * p₂ z) * Real.log ((u * p₁ z + v * p₂ z) / q z)
            = q z * (((u * p₁ z + v * p₂ z) / q z) *
                Real.log ((u * p₁ z + v * p₂ z) / q z)) := h1.symm
          _ ≤ q z * (u * ((p₁ z / q z) * Real.log (p₁ z / q z)) +
                v * ((p₂ z / q z) * Real.log (p₂ z / q z))) :=
              mul_le_mul_of_nonneg_left hstep hq_pos.le
          _ = u * (p₁ z * Real.log (p₁ z / q z)) + v * (p₂ z * Real.log (p₂ z / q z)) := h2
    have hD_eq : D_r (u • p₁ + v • p₂) = u * D_r p₁ + v * D_r p₂ := by
      simp only [D_r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
        mul_assoc, ← mul_sum]
    have hA_eq : (∑ x : X, ∑ x' : X, (u • p₁ + v • p₂) (x, x') * (a x' - a x)) =
        u * (∑ x : X, ∑ x' : X, p₁ (x, x') * (a x' - a x)) +
        v * (∑ x : X, ∑ x' : X, p₂ (x, x') * (a x' - a x)) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
        mul_assoc, ← mul_sum]
    change D_r (u • p₁ + v • p₂) + ρ * K_r (u • p₁ + v • p₂) -
        ∑ x : X, ∑ x' : X, (u • p₁ + v • p₂) (x, x') * (a x' - a x) ≤
      u * (D_r p₁ + ρ * K_r p₁ - ∑ x : X, ∑ x' : X, p₁ (x, x') * (a x' - a x)) +
        v * (D_r p₂ + ρ * K_r p₂ - ∑ x : X, ∑ x' : X, p₂ (x, x') * (a x' - a x))
    rw [hD_eq, hA_eq]
    nlinarith [mul_le_mul_of_nonneg_left hK_conv hρ.le]
  have hminimax := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    (X := (Set.univ : Set (X → ℝ))) (Y := K) (L := fun a p ↦ -L p a)
    (ckmSimplex_nonempty W Q) (ckmSimplex_convex W Q) (ckmSimplex_compact W Q)
    (fun p _ ↦ by dsimp [L]; fun_prop)
    (fun p _ ↦ ⟨convex_univ, fun a₁ _ a₂ _ u v _ _ huv ↦ le_of_eq (by
      dsimp [L]
      have hsum : (∑ x : X, ∑ x' : X, p (x, x') *
          ((u * a₁ x' + v * a₂ x') - (u * a₁ x + v * a₂ x))) =
          u * (∑ x : X, ∑ x' : X, p (x, x') * (a₁ x' - a₁ x)) +
          v * (∑ x : X, ∑ x' : X, p (x, x') * (a₂ x' - a₂ x)) := by
        simp_rw [show ∀ x x' : X, p (x, x') *
            ((u * a₁ x' + v * a₂ x') - (u * a₁ x + v * a₂ x)) =
            u * (p (x, x') * (a₁ x' - a₁ x)) + v * (p (x, x') * (a₂ x' - a₂ x)) by
          intro x x'; ring, sum_add_distrib, ← mul_sum]
      rw [hsum]
      linear_combination (D_r p + ρ * K_r p) * huv)⟩)
    (fun a _ ↦ (hcont_p a (Set.mem_univ a)).neg)
    (fun a _ ↦ (hconv_p a (Set.mem_univ a)).neg)
  simp_rw [EReal.coe_neg] at hminimax
  have hlhs : ((-ex W Q ρ : ℝ) : EReal) ≤
      ⨅ a ∈ (Set.univ : Set (X → ℝ)), ⨆ p ∈ K, (-L p a : EReal) := by
    refine le_iInf₂ fun a _ ↦ ?_
    have hle_ex : ((-ex W Q ρ : ℝ) : EReal) ≤ ((-exObj W Q a ρ : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.2 (neg_le_neg (exObj_le_ex W Q a hρ))
    refine hle_ex.trans ?_
    let S : X → ℝ := fun x ↦ ∑ x' : X, (Q x').toReal *
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) * Real.exp ((a x' - a x) / ρ)
    have hS : ∀ x ∈ Q.support, 0 < S x := fun x hx ↦
      lt_of_lt_of_le (ENNReal.toReal_pos ((Q.mem_support_iff x).1 hx) (Q.apply_ne_top x))
        (ckm_le_tilted_sum W Q a ρ x)
    let pStar : X × X → ℝ := fun z ↦ (Q z.1).toReal *
      ((Q z.2).toReal * (InformationTheory.bhattacharyyaCoeff W z.1 z.2) ^ (1 / ρ) *
        Real.exp ((a z.2 - a z.1) / ρ) / S z.1)
    have hpStar_nn : ∀ z : X × X, 0 ≤ pStar z := fun ⟨x, x'⟩ ↦ by
      by_cases hqx : Q x = 0
      · simp [pStar, hqx]
      exact mul_nonneg ENNReal.toReal_nonneg (div_nonneg (mul_nonneg (mul_nonneg
        ENNReal.toReal_nonneg (Real.rpow_nonneg (InformationTheory.bhattacharyyaCoeff_nonneg W x x')
          _)) (Real.exp_pos _).le) (hS x ((Q.mem_support_iff x).2 hqx)).le)
    have hpStar_fst : ∀ x : X, (∑ x' : X, pStar (x, x')) = (Q x).toReal := fun x ↦ by
      dsimp [pStar]
      by_cases hqx : Q x = 0
      · simp [hqx]
      rw [← mul_sum, ← sum_div, show ∑ x', (Q x').toReal *
          (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) *
            Real.exp ((a x' - a x) / ρ) = S x from rfl,
        div_self (hS x ((Q.mem_support_iff x).2 hqx)).ne', mul_one]
    have hpStar_mem : pStar ∈ K := ⟨hpStar_nn, hpStar_fst,
      fun x x' hz ↦ by dsimp [pStar]; rw [hz, Real.zero_rpow (one_div_ne_zero hρ.ne')]; ring,
      fun x x' hq ↦ by dsimp [pStar]; simp [hq]⟩
    have heq : L pStar a = exObj W Q a ρ := by
      dsimp [L, D_r, K_r]
      rw [discreteKLDiv_eq_sum, Fintype.sum_prod_type, mul_sum, add_sub_assoc,
        ← sum_sub_distrib, ← sum_add_distrib, exObj_def, show -ρ * ∑ x : X,
          (Q x).toReal * Real.log (S x) = ∑ x : X, -(ρ * ((Q x).toReal * Real.log (S x))) by
          rw [sum_neg_distrib, ← mul_sum]; ring]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib,
        show -(ρ * ((Q x).toReal * Real.log (S x))) =
          ∑ x' : X, pStar (x, x') * (-ρ * Real.log (S x)) by
          rw [← sum_mul, hpStar_fst x]; ring]
      refine sum_congr rfl fun x' _ ↦ ?_
      rcases (hpStar_nn (x, x')).eq_or_lt with hp0 | hp_pos
      · simp [← hp0]
      have hqx_ne : Q x ≠ 0 := fun h ↦ hp_pos.ne' (by simp [pStar, h])
      have hqx_pos := ENNReal.toReal_pos hqx_ne (Q.apply_ne_top x)
      have hqx'_pos := ENNReal.toReal_pos (fun h ↦ hp_pos.ne' (by simp [pStar, h]))
        (Q.apply_ne_top x')
      have hz_pos := lt_of_le_of_ne (InformationTheory.bhattacharyyaCoeff_nonneg W x x')
        (Ne.symm fun h ↦ hp_pos.ne' (hpStar_mem.2.2.1 x x' h))
      have hSx_pos := hS x ((Q.mem_support_iff x).2 hqx_ne)
      rw [show pStar (x, x') / q (x, x') =
          (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) *
            Real.exp ((a x' - a x) / ρ) / S x by
        dsimp [pStar, q]
        have := hqx_pos.ne'
        have := hqx'_pos.ne'
        have := hSx_pos.ne'
        field_simp,
        Real.log_div (mul_pos (Real.rpow_pos_of_pos hz_pos _) (Real.exp_pos _)).ne' hSx_pos.ne',
        Real.log_mul (Real.rpow_pos_of_pos hz_pos _).ne' (Real.exp_pos _).ne',
        Real.log_rpow hz_pos, Real.log_exp, bhattacharyyaDist_def]
      have := hρ.ne'
      field_simp
      ring
    exact (le_iSup₂ (f := fun p (_ : p ∈ K) ↦ (-L p a : EReal)) pStar hpStar_mem).trans'
      (EReal.coe_le_coe_iff.2 (neg_le_neg heq.le))
  let obj : {P : PMF (X × X) // P ∈ admissibleCKMSet W Q} → EReal := fun P ↦
    (((∑ x : X, ∑ x' : X, (P.1 (x, x')).toReal * bhattacharyyaDist W x x') +
      ρ * pmfMutualInfo P.1 : ℝ) : EReal)
  let S_inf : EReal := ⨅ P : {P : PMF (X × X) // P ∈ admissibleCKMSet W Q}, obj P
  have hrhs : (⨆ p ∈ K, ⨅ a ∈ (Set.univ : Set (X → ℝ)), (-L p a : EReal)) ≤ -S_inf := by
    refine iSup₂_le fun p hp ↦ ?_
    by_cases hsnd : ∀ x', ∑ x, p (x, x') = (Q x').toReal
    · let P' := ckmSimplexToPMF W Q p hp
      have hP' : P' ∈ admissibleCKMSet W Q := ckmSimplexToPMF_mem_of_snd W Q hp hsnd
      have hobj_eq : obj ⟨P', hP'⟩ = ((L p 0 : ℝ) : EReal) := by
        dsimp [obj]
        have hD : (∑ x : X, ∑ x' : X, (P' (x, x')).toReal * bhattacharyyaDist W x x') = D_r p :=
          sum_congr rfl fun x _ ↦ sum_congr rfl fun x' _ ↦ by
            rw [ckmSimplexToPMF_toReal W Q hp (x, x')]
        have hI : pmfMutualInfo P' = K_r p := by
          rw [pmfMutualInfo_def, hP'.1.1, hP'.2]
          congr 1
          ext z
          exact ckmSimplexToPMF_toReal W Q hp z
        dsimp [L]
        rw [hD, hI]
        simp
      have hle_S : S_inf ≤ ((L p 0 : ℝ) : EReal) :=
        hobj_eq ▸ iInf_le obj ⟨P', hP'⟩
      have hneg_S : ((-L p 0 : ℝ) : EReal) ≤ -S_inf := by
        rw [EReal.coe_neg]
        exact EReal.neg_le_neg_iff.2 hle_S
      exact (iInf_le_of_le (0 : X → ℝ) (iInf_le _ (Set.mem_univ (0 : X → ℝ)))).trans hneg_S
    · push Not at hsnd
      obtain ⟨x₀, hx₀⟩ := hsnd
      set d : ℝ := (∑ x : X, p (x, x₀)) - (Q x₀).toReal
      have hd : d ≠ 0 := sub_ne_zero.2 hx₀
      have hbot : (⨅ a ∈ (Set.univ : Set (X → ℝ)), (-L p a : EReal)) = ⊥ := by
        set I := ⨅ a ∈ (Set.univ : Set (X → ℝ)), (-L p a : EReal)
        have hle_all : ∀ r : ℝ, I ≤ (r : EReal) := fun r ↦ by
          let c : ℝ := (r + D_r p + ρ * K_r p) / d
          let a : X → ℝ := fun x ↦ if x = x₀ then c else 0
          have hsum_a : (∑ x : X, ∑ x' : X, p (x, x') * (a x' - a x)) = c * d := by
            simp_rw [mul_sub, sum_sub_distrib]
            have h1 : (∑ x : X, ∑ x' : X, p (x, x') * a x') = c * ∑ x : X, p (x, x₀) := by
              rw [Finset.mul_sum]
              refine sum_congr rfl fun x _ ↦ ?_
              simp [a, mul_comm]
            have h2 : (∑ x : X, ∑ x' : X, p (x, x') * a x) = c * (Q x₀).toReal := by
              have hrow : ∀ x : X, (∑ x' : X, p (x, x') * a x) = a x * (Q x).toReal := fun x ↦ by
                rw [← sum_mul, hp.2.1 x, mul_comm]
              simp_rw [hrow]
              simp [a]
            rw [h1, h2]
            dsimp [d]
            ring
          have hL_eq : -L p a = r := by
            dsimp [L]
            rw [hsum_a]
            dsimp [c]
            rw [div_mul_cancel₀ _ hd]
            ring
          exact (iInf_le_of_le a (iInf_le _ (Set.mem_univ a))).trans_eq
            (by rw [← EReal.coe_neg, hL_eq])
        induction hI : I with
        | bot => rfl
        | top => exact False.elim ((EReal.coe_lt_top 0).not_ge (hI ▸ hle_all 0))
        | coe u => exact False.elim (by linarith [EReal.coe_le_coe_iff.1 (hI ▸ hle_all (u - 1))])
      rw [hbot]
      exact bot_le
  have hcomb := hlhs.trans (le_of_eq_of_le hminimax.symm hrhs)
  rw [EReal.coe_neg] at hcomb
  exact EReal.neg_le_neg_iff.1 hcomb

private lemma ex_le_admissibleCKM_obj (W : DiscreteChannel X Y) {Q : PMF X} {P : PMF (X × X)}
    (hP : P ∈ admissibleCKMSet W Q) {ρ : ℝ} (hρ : 0 < ρ) :
    ex W Q ρ ≤ (∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') +
      ρ * pmfMutualInfo P := by
  rw [← EReal.coe_le_coe_iff, ex_eq_iInf_admissibleCKM W Q hρ]
  exact iInf_le (fun P' : {P' : PMF (X × X) // P' ∈ admissibleCKMSet W Q} ↦
    (((∑ x : X, ∑ x' : X, (P'.1 (x, x')).toReal * bhattacharyyaDist W x x') +
      ρ * pmfMutualInfo P'.1 : ℝ) : EReal)) ⟨P, hP⟩

/-- Concavity of `ρ ↦ ex W Q ρ` on `(0, ∞)`. -/
theorem concaveOn_ex (W : DiscreteChannel X Y) (Q : PMF X) :
    ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun ρ ↦ ex W Q ρ) := by
  refine ⟨convex_Ioi 0, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ ?_⟩
  change a * ex W Q ρ₁ + b * ex W Q ρ₂ ≤ ex W Q (a * ρ₁ + b * ρ₂)
  have h1 : 0 < ρ₁ := Set.mem_Ioi.1 hρ₁
  have h2 : 0 < ρ₂ := Set.mem_Ioi.1 hρ₂
  have hρ : 0 < a * ρ₁ + b * ρ₂ := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos h1) (mul_nonneg hb h2.le)
  rw [← EReal.coe_le_coe_iff, ex_eq_iInf_admissibleCKM W Q hρ]
  refine le_iInf fun ⟨P, hP⟩ ↦ EReal.coe_le_coe_iff.2 ?_
  dsimp only
  have hm1 := mul_le_mul_of_nonneg_left (ex_le_admissibleCKM_obj W hP h1) ha
  have hm2 := mul_le_mul_of_nonneg_left (ex_le_admissibleCKM_obj W hP h2) hb
  have hd : (a + b) * (∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') =
      ∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x' := by rw [hab, one_mul]
  linarith

/-- Monotonicity of `ex W Q ρ` for `0 ≤ ρ₁ ≤ ρ₂`. -/
theorem ex_mono_rho (W : DiscreteChannel X Y) (Q : PMF X) {ρ₁ ρ₂ : ℝ}
    (h1 : 0 ≤ ρ₁) (h12 : ρ₁ ≤ ρ₂) : ex W Q ρ₁ ≤ ex W Q ρ₂ := by
  rcases h1.eq_or_lt with rfl | h1_pos
  · rw [ex_def, ite_eq_left le_rfl]
    exact ex_nonneg W Q ρ₂
  rw [← EReal.coe_le_coe_iff, ex_eq_iInf_admissibleCKM W Q (h1_pos.trans_le h12)]
  exact le_iInf fun ⟨P, hP⟩ ↦ EReal.coe_le_coe_iff.2 (by
    dsimp only
    linarith [ex_le_admissibleCKM_obj W hP h1_pos,
      mul_le_mul_of_nonneg_right h12 (pmfMutualInfo_nonneg P)])

/-- Increment bound `ex W Q ρ₂ - ex W Q ρ₁ ≤ (ρ₂ - ρ₁) * H(Q)` for `0 < ρ₁ ≤ ρ₂`. -/
theorem ex_sub_le_mul_entropy (W : DiscreteChannel X Y) (Q : PMF X) {ρ₁ ρ₂ : ℝ}
    (h1 : 0 < ρ₁) (h12 : ρ₁ ≤ ρ₂) :
    ex W Q ρ₂ - ex W Q ρ₁ ≤ (ρ₂ - ρ₁) * pmfShannonEntropyReal Q := by
  suffices ex W Q ρ₂ - (ρ₂ - ρ₁) * pmfShannonEntropyReal Q ≤ ex W Q ρ₁ by linarith
  rw [← EReal.coe_le_coe_iff, ex_eq_iInf_admissibleCKM W Q h1]
  refine le_iInf fun ⟨P, hP⟩ ↦ EReal.coe_le_coe_iff.2 ?_
  dsimp only
  linarith [ex_le_admissibleCKM_obj W hP (h1.trans_le h12),
    mul_le_mul_of_nonneg_left (hP.1.1 ▸ pmfMutualInfo_le_entropy_left P) (sub_nonneg.2 h12)]

/-- Lipschitz continuity of `ex W Q` on `(0, ∞)` with constant `Real.log |X|`. -/
theorem ex_lipschitz_Ioi (W : DiscreteChannel X Y) (Q : PMF X) {ρ₁ ρ₂ : ℝ}
    (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) :
    |ex W Q ρ₂ - ex W Q ρ₁| ≤ Real.log (Fintype.card X : ℝ) * |ρ₂ - ρ₁| := by
  have hdir : ∀ {u v : ℝ}, 0 < u → u ≤ v →
      |ex W Q v - ex W Q u| ≤ Real.log (Fintype.card X : ℝ) * |v - u| := fun hu huv ↦ by
    rw [abs_of_nonneg (sub_nonneg.2 (ex_mono_rho W Q hu.le huv)),
      abs_of_nonneg (sub_nonneg.2 huv), mul_comm]
    exact (ex_sub_le_mul_entropy W Q hu huv).trans
      (mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_log_card Q) (sub_nonneg.2 huv))
  rcases le_total ρ₁ ρ₂ with h12 | h21
  · exact hdir h1 h12
  rw [abs_sub_comm, abs_sub_comm ρ₂ ρ₁]
  exact hdir h2 h21

/-- Strong primal–dual equality for Csiszár–Körner–Marton's (CKM) channel expurgated exponent
(Eq. (8) of the paper):
$E_{\mathrm{ex}}(Q, R) = \sup_{\rho \ge 1} \bigl(E_{\mathrm{x}}(Q, \rho) - \rho R\bigr)$
unconditionally in `EReal` for all `R : ℝ` and `Q : PMF X`. -/
theorem exEx_eq_dual (W : DiscreteChannel X Y) (Q : PMF X) (R : ℝ) :
    exEx W Q R =
      ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((ex W Q ρ.1 - ρ.1 * R : ℝ) : EReal) := by
  classical
  refine le_antisymm ?_ (iSup_le fun ⟨ρ, hρ⟩ ↦ coe_ex_sub_le_exEx W Q R hρ)
  let K_joint : Set (X × X → ℝ) :=
    {p | p ∈ ckmSimplex W Q ∧ ∀ x', ∑ x, p (x, x') = (Q x').toReal}
  have hK_ne : K_joint.Nonempty := by
    refine ⟨fun z ↦ if z.1 = z.2 then (Q z.1).toReal else 0,
      ⟨fun _ ↦ by dsimp only; split_ifs <;> positivity,
       fun _ ↦ by simp,
       fun x x' hz ↦ by by_cases h : x =
         x' <;> simp_all [InformationTheory.bhattacharyyaCoeff_self],
       fun x x' hq ↦ by by_cases h : x = x' <;> simp_all⟩,
      fun _ ↦ by simp⟩
  have hK_conv : Convex ℝ K_joint := by
    rintro p₁ ⟨hp₁, hs₁⟩ p₂ ⟨hp₂, hs₂⟩ a b ha hb hab
    refine ⟨ckmSimplex_convex W Q hp₁ hp₂ ha hb hab, fun x' ↦ ?_⟩
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hs₁ x', hs₂ x']
    linear_combination (Q x').toReal * hab
  have hK_comp : IsCompact K_joint := by
    have hsnd_closed : IsClosed {p : X × X → ℝ | ∀ x', ∑ x, p (x, x') = (Q x').toReal} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const
    exact (ckmSimplex_compact W Q).inter_right hsnd_closed
  let q : X × X → ℝ := fun z ↦ (Q z.1).toReal * (Q z.2).toReal
  let D_r : (X × X → ℝ) → ℝ := fun p ↦ ∑ x : X, ∑ x' : X, p (x, x') * bhattacharyyaDist W x x'
  let I_r : (X × X → ℝ) → ℝ := fun p ↦ discreteKLDiv p q
  have hI_pmf : ∀ p (hp : p ∈ K_joint),
      pmfMutualInfo (ckmSimplexToPMF W Q p hp.1) = I_r p := fun p hp ↦ by
    have hmem := ckmSimplexToPMF_mem_of_snd W Q hp.1 hp.2
    rw [pmfMutualInfo_def, hmem.1.1, hmem.2]
    congr 1
    ext z
    exact ckmSimplexToPMF_toReal W Q hp.1 z
  let M : ℝ → (X × X → ℝ) → ℝ := fun θ p ↦ -(D_r p + I_r p - R) - θ * (I_r p - R)
  have hzero_K : ∀ p ∈ K_joint, ∀ z : X × X, q z = 0 → p z = 0 := fun p hp ⟨x, x'⟩ hq0 ↦ by
    rcases mul_eq_zero.1 hq0 with hqx0 | hqx'0
    · exact le_antisymm ((single_le_sum (fun u _ ↦ hp.1.1 (x, u)) (mem_univ x')).trans_eq
        ((hp.1.2.1 x).trans hqx0)) (hp.1.1 (x, x'))
    · exact hp.1.2.2.2 x x' (by
        by_contra hne
        exact (ENNReal.toReal_pos hne (Q.apply_ne_top x')).ne' hqx'0)
  have hcont_y : ∀ θ ∈ Set.Ici (0 : ℝ), ContinuousOn (fun p ↦ M θ p) K_joint := fun _ _ ↦ by
    have hI_c : ContinuousOn I_r K_joint :=
      (Continuous.continuousOn (f := fun p : X × X → ℝ ↦
        ∑ z : X × X, -(q z) * Real.negMulLog (p z / q z)) (by fun_prop)).congr fun p hp ↦ by
        dsimp only [I_r]
        rw [discreteKLDiv_eq_sum]
        refine sum_congr rfl fun z _ ↦ ?_
        by_cases hqz : q z = 0
        · simp [hqz, hzero_K p hp z hqz]
        · rw [Real.negMulLog]
          calc p z * Real.log (p z / q z)
              = (q z * (p z / q z)) * Real.log (p z / q z) := by rw [mul_div_cancel₀ _ hqz]
            _ = -(q z) * (-(p z / q z) * Real.log (p z / q z)) := by ring
    have hD_c : ContinuousOn D_r K_joint := Continuous.continuousOn (by dsimp [D_r]; fun_prop)
    exact (hD_c.add hI_c |>.sub continuousOn_const).neg.sub
      (continuousOn_const.mul (hI_c.sub continuousOn_const))
  have hconc_y : ∀ θ ∈ Set.Ici (0 : ℝ), ConcaveOn ℝ K_joint (fun p ↦ M θ p) := fun θ hθ ↦ by
    refine ⟨hK_conv, fun p₁ hp₁ p₂ hp₂ u v hu hv huv ↦ ?_⟩
    have hI_conv : I_r (u • p₁ + v • p₂) ≤ u * I_r p₁ + v * I_r p₂ := by
      change discreteKLDiv (fun z ↦ u * p₁ z + v * p₂ z) q ≤
        u * discreteKLDiv p₁ q + v * discreteKLDiv p₂ q
      rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum,
        mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun z _ ↦ ?_
      rcases (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg : 0 ≤ q z).eq_or_lt with
        hq0 | hq_pos
      · have hp1z := hzero_K p₁ hp₁ z hq0.symm
        have hp2z := hzero_K p₂ hp₂ z hq0.symm
        simp [hp1z, hp2z]
      · have hmul_log : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r * Real.log r) := by
          simpa only [Real.negMulLog, neg_neg] using Real.convexOn_mul_log
        have hstep := hmul_log.2 (Set.mem_Ici.2 (div_nonneg (hp₁.1.1 z) hq_pos.le))
          (Set.mem_Ici.2 (div_nonneg (hp₂.1.1 z) hq_pos.le)) hu hv huv
        have hcomb_div :
            u * (p₁ z / q z) + v * (p₂ z / q z) = (u * p₁ z + v * p₂ z) / q z := by ring
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb_div] at hstep
        dsimp only at hstep
        have h1 : q z * (((u * p₁ z + v * p₂ z) / q z) * Real.log ((u * p₁ z + v * p₂ z) / q z)) =
            (u * p₁ z + v * p₂ z) * Real.log ((u * p₁ z + v * p₂ z) / q z) := by
          calc q z * (((u * p₁ z + v * p₂ z) / q z) * Real.log ((u * p₁ z + v * p₂ z) / q z))
              = (q z * ((u * p₁ z + v * p₂ z) / q z)) *
                  Real.log ((u * p₁ z + v * p₂ z) / q z) := by ring
            _ = (u * p₁ z + v * p₂ z) * Real.log ((u * p₁ z + v * p₂ z) / q z) := by
                rw [mul_div_cancel₀ _ hq_pos.ne']
        have h2 : q z * (u * ((p₁ z / q z) * Real.log (p₁ z / q z)) +
              v * ((p₂ z / q z) * Real.log (p₂ z / q z))) =
            u * (p₁ z * Real.log (p₁ z / q z)) + v * (p₂ z * Real.log (p₂ z / q z)) := by
          have hpt : ∀ c p : ℝ, q z * (c * ((p / q z) * Real.log (p / q z))) =
              c * (p * Real.log (p / q z)) := fun c p ↦ by
            calc q z * (c * ((p / q z) * Real.log (p / q z)))
                = c * ((q z * (p / q z)) * Real.log (p / q z)) := by ring
              _ = c * (p * Real.log (p / q z)) := by rw [mul_div_cancel₀ _ hq_pos.ne']
          rw [mul_add, hpt u (p₁ z), hpt v (p₂ z)]
        calc (u * p₁ z + v * p₂ z) * Real.log ((u * p₁ z + v * p₂ z) / q z)
            = q z * (((u * p₁ z + v * p₂ z) / q z) *
                Real.log ((u * p₁ z + v * p₂ z) / q z)) := h1.symm
          _ ≤ q z * (u * ((p₁ z / q z) * Real.log (p₁ z / q z)) +
                v * ((p₂ z / q z) * Real.log (p₂ z / q z))) :=
              mul_le_mul_of_nonneg_left hstep hq_pos.le
          _ = u * (p₁ z * Real.log (p₁ z / q z)) + v * (p₂ z * Real.log (p₂ z / q z)) := h2
    have hmul := mul_le_mul_of_nonneg_left hI_conv (by linarith [Set.mem_Ici.1 hθ] : 0 ≤ 1 + θ)
    have hR_eq : (u + v) * ((1 + θ) * R) = (1 + θ) * R := by rw [huv, one_mul]
    change u * M θ p₁ + v * M θ p₂ ≤ M θ (u • p₁ + v • p₂)
    dsimp [M]
    rw [show D_r (u • p₁ + v • p₂) = u * D_r p₁ + v * D_r p₂ by
      simp only [D_r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib,
        mul_assoc, ← mul_sum]]
    linarith
  have hminimax := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    hK_ne hK_conv hK_comp (fun _ _ ↦ by dsimp [M]; fun_prop)
    (fun p _ ↦ ⟨convex_Ici 0, fun θ₁ _ θ₂ _ u v _ _ huv ↦ le_of_eq (by
      change -(D_r p + I_r p - R) - (u * θ₁ + v * θ₂) * (I_r p - R) =
        u * (-(D_r p + I_r p - R) - θ₁ * (I_r p - R)) +
          v * (-(D_r p + I_r p - R) - θ₂ * (I_r p - R))
      linear_combination (D_r p + I_r p - R) * huv)⟩) hcont_y hconc_y
  let S_sup : EReal := ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((ex W Q ρ.1 - ρ.1 * R : ℝ) : EReal)
  have hlhs : -S_sup ≤ ⨅ θ ∈ Set.Ici (0 : ℝ), ⨆ p ∈ K_joint, (M θ p : EReal) := by
    refine le_iInf₂ fun θ hθ ↦ ?_
    set ρ : ℝ := 1 + θ
    have hρ : 1 ≤ ρ := by linarith [Set.mem_Ici.1 hθ]
    have hρ_pos : 0 < ρ := by linarith
    have hle_S : ((ex W Q ρ - ρ * R : ℝ) : EReal) ≤ S_sup :=
      le_iSup (fun ρ' : {ρ' : ℝ // 1 ≤ ρ'} ↦ ((ex W Q ρ'.1 - ρ'.1 * R : ℝ) : EReal)) ⟨ρ, hρ⟩
    have hneg_S : -S_sup ≤ ((-(ex W Q ρ - ρ * R) : ℝ) : EReal) := by
      rw [EReal.coe_neg]
      exact EReal.neg_le_neg_iff.2 hle_S
    refine hneg_S.trans ?_
    set J : EReal := ⨆ p ∈ K_joint, (M θ p : EReal)
    obtain ⟨p₀, hp₀⟩ := hK_ne
    have hJ_bot : J ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe (M θ p₀))
      (le_iSup_of_le p₀ (le_iSup_of_le hp₀
        (le_rfl : (M θ p₀ : EReal) ≤ (M θ p₀ : EReal))))).ne'
    have hJ_top : J ≠ ⊤ := by
      have hub : J ≤ (((1 + θ) * R : ℝ) : EReal) := iSup₂_le fun p hp ↦ EReal.coe_le_coe_iff.2 (by
        have hP := ckmSimplexToPMF_mem_of_snd W Q hp.1 hp.2
        have hD_nn : 0 ≤ D_r p := sum_nonneg fun x _ ↦ sum_nonneg fun x' _ ↦ by
          by_cases hz : InformationTheory.bhattacharyyaCoeff W x x' = 0
          · simp [hp.1.2.2.1 x x' hz]
          · exact mul_nonneg (hp.1.1 (x, x')) (bhattacharyyaDist_nonneg W x x')
        have hI_nn : 0 ≤ I_r p := by rw [← hI_pmf p hp]; exact pmfMutualInfo_nonneg _
        dsimp [M]
        nlinarith [Set.mem_Ici.1 hθ])
      exact (lt_of_le_of_lt hub (EReal.coe_lt_top _)).ne
    have hJ_coe : ((J.toReal : ℝ) : EReal) = J := EReal.coe_toReal hJ_top hJ_bot
    rw [← hJ_coe, EReal.coe_le_coe_iff]
    have hex_ge : ((ρ * R - J.toReal : ℝ) : EReal) ≤ ((ex W Q ρ : ℝ) : EReal) := by
      rw [ex_eq_iInf_admissibleCKM W Q hρ_pos]
      refine le_iInf fun ⟨P, hP_adm⟩ ↦ ?_
      let p : X × X → ℝ := fun z ↦ (P z).toReal
      have hpK : p ∈ K_joint := ⟨mem_ckmSimplex_of_mem W Q hP_adm,
        fun x' ↦ by rw [← ckm_toReal_map_snd_eq_sum, hP_adm.2]⟩
      have hP_eq := ckmSimplexToPMF_of_mem W Q hP_adm
      have hle_J : M θ p ≤ J.toReal := EReal.coe_le_coe_iff.1 (by
        rw [hJ_coe]
        exact le_iSup_of_le p (le_iSup_of_le hpK (le_rfl : (M θ p : EReal) ≤ (M θ p : EReal))))
      have hD_eq : (∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') = D_r p :=
        rfl
      have hI_eq : pmfMutualInfo P = I_r p := by
        rw [← hI_pmf p hpK, hP_eq]
      rw [EReal.coe_le_coe_iff, hD_eq, hI_eq]
      dsimp [M] at hle_J
      have h1p : ρ = 1 + θ := rfl
      rw [h1p]
      linarith
    have hex_ge' := EReal.coe_le_coe_iff.1 hex_ge
    linarith
  have hrhs : (⨆ p ∈ K_joint, ⨅ θ ∈ Set.Ici (0 : ℝ), (M θ p : EReal)) ≤ -exEx W Q R := by
    refine iSup₂_le fun p hp ↦ ?_
    by_cases hIR : I_r p ≤ R
    · let P := ckmSimplexToPMF W Q p hp.1
      have hP_adm := ckmSimplexToPMF_mem_of_snd W Q hp.1 hp.2
      have hPR : pmfMutualInfo P ≤ R := by rwa [hI_pmf p hp]
      have hex_le : exEx W Q R ≤ ((D_r p + I_r p - R : ℝ) : EReal) := by
        rw [exEx_def]
        refine (iInf_le (fun P' : {P' : PMF (X × X) // P' ∈ admissibleJointSet W Q ∧
            P'.map Prod.snd = Q ∧ pmfMutualInfo P' ≤ R} ↦
          (((∑ x : X, ∑ x' : X, (P'.1 (x, x')).toReal * bhattacharyyaDist W x x') +
            pmfMutualInfo P'.1 - R : ℝ) : EReal)) ⟨P, hP_adm.1, hP_adm.2, hPR⟩).trans_eq ?_
        have hsum_P : (∑ x : X, ∑ x' : X, (P (x, x')).toReal * bhattacharyyaDist W x x') +
            pmfMutualInfo P - R = D_r p + I_r p - R := by
          rw [hI_pmf p hp]
          congr 2
          exact sum_congr rfl fun x _ ↦ sum_congr rfl fun x' _ ↦ by
            rw [ckmSimplexToPMF_toReal W Q hp.1 (x, x')]
        exact congrArg (fun r : ℝ ↦ (r : EReal)) hsum_P
      have hneg_ex : ((-(D_r p + I_r p - R) : ℝ) : EReal) ≤ -exEx W Q R := by
        rw [EReal.coe_neg]
        exact EReal.neg_le_neg_iff.2 hex_le
      have hM0 : (M 0 p : EReal) = ((-(D_r p + I_r p - R) : ℝ) : EReal) := by
        congr 1; dsimp [M]; ring
      exact (iInf_le_of_le (0 : ℝ) (iInf_le _ (Set.mem_Ici.2 le_rfl))).trans
        (hM0.trans_le hneg_ex)
    · push Not at hIR
      have hd : 0 < I_r p - R := sub_pos.2 hIR
      have hbot : (⨅ θ ∈ Set.Ici (0 : ℝ), (M θ p : EReal)) = ⊥ := by
        set I := ⨅ θ ∈ Set.Ici (0 : ℝ), (M θ p : EReal)
        have hle_all : ∀ r : ℝ, I ≤ (r : EReal) := fun r ↦ by
          let θ : ℝ := max 0 ((-r - (D_r p + I_r p - R)) / (I_r p - R))
          have hθ : θ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (le_max_left _ _)
          have hθ_ge : (-r - (D_r p + I_r p - R)) / (I_r p - R) ≤ θ := le_max_right _ _
          have hM_le : M θ p ≤ r := by
            dsimp [M]
            have hmul : -r - (D_r p + I_r p - R) ≤ θ * (I_r p - R) :=
              (div_le_iff₀ hd).1 hθ_ge
            linarith
          exact (iInf_le_of_le θ (iInf_le _ hθ)).trans (EReal.coe_le_coe_iff.2 hM_le)
        induction hI : I with
        | bot => rfl
        | top => exact False.elim ((EReal.coe_lt_top 0).not_ge (hI ▸ hle_all 0))
        | coe u => exact False.elim (by linarith [EReal.coe_le_coe_iff.1 (hI ▸ hle_all (u - 1))])
      rw [hbot]
      exact bot_le
  have hneg_comb : -S_sup ≤ -exEx W Q R :=
    hlhs.trans (le_of_eq_of_le hminimax.symm hrhs)
  exact EReal.neg_le_neg_iff.1 hneg_comb

/-- Strong primal–dual equality at fixed input composition `Q` for Csiszár's first JSCC
expurgated exponent: for `0 < t`,
$\inf_{R} \bigl(t \, e(R / t, P_V) + E_{\mathrm{ex}}(Q, R)\bigr) =
\sup_{\rho \ge 1} \bigl(E_{\mathrm{x}}(Q, \rho) - t \, E_s(\rho, P_V)\bigr)$. -/
theorem singleComp_exEx_eq_dual
    {V : Type*} [Fintype V] [Nonempty X]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t) (Q : PMF X) :
    (⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V + exEx W Q R)) =
      ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((ex W Q ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal) := by
  have heq_exEx : (⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V + exEx W Q R)) =
      ⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V +
        ⨆ ρ : {ρ : ℝ // 1 ≤ ρ}, ((ex W Q ρ.1 - ρ.1 * R : ℝ) : EReal)) :=
    iInf_congr fun R ↦ by rw [exEx_eq_dual W Q R]
  rw [heq_exEx, iInf_sourceExponent_add_biconjugate_eq P_V ht (fun ρ ↦ ex W Q ρ)
    ⟨Real.log (Fintype.card X : ℝ), Real.log_nonneg (Nat.one_le_cast.2 Fintype.card_pos),
      fun ρ₁ h₁ ρ₂ h₂ ↦ ex_lipschitz_Ioi W Q (by linarith) (by linarith)⟩]
  refine iSup_congr fun lam ↦ ?_
  rw [concaveHullIciOne_eq_self_of_concaveOn
    ((concaveOn_ex W Q).subset (fun ρ (hρ : 1 ≤ ρ) ↦ (by linarith : 0 < ρ)) (convex_Ici 1))
    lam.2, ← EReal.coe_sub]

/-- Single-composition coding achieves the fixed-composition Csiszár first-exponent value
`⨅ R : ℝ, (t * sourceExponent (R / t) P_V + exEx W Q R)` for every `Q : PMF X` and `0 < t`. -/
theorem singleComp_exEx_achievable
    {V : Type*} [Fintype V] [Nonempty V] [Nonempty X]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t) (Q : PMF X) :
    IsAchievableJSCCExponent P_V W t
      (⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V + exEx W Q R)) := by
  rw [singleComp_exEx_eq_dual P_V W ht Q]
  exact (lem_primal_nopart_opt P_V W ht Q).1

/-- Exact equality between Gallager's single-class dual exponent and Csiszár's first JSCC
expurgated exponent (`ITW-2025_v02.tex:504`):
$E_{G,\mathrm{ex}}^{\mathrm{dual}}(t) = E_{J,1}^{\mathrm{ex}}(t, P_V)$
for every source `P_V`, discrete channel `W`, and transmission rate `0 < t`. -/
theorem gallagerNoPartDualExp_eq_csiszarFirstExp
    {V : Type*} [Fintype V] [Nonempty X]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t) :
    gallagerNoPartDualExp P_V W t = csiszarFirstExp P_V W t := by
  rw [gallagerNoPartDualExp_eq_iSup_Q P_V W t, csiszarFirstExp_def]
  exact iSup_congr fun Q ↦ (singleComp_exEx_eq_dual P_V W ht Q).symm

/-- Single-composition coding achieves Csiszár's first JSCC expurgated exponent
`csiszarFirstExp P_V W t` for all `0 < t`. -/
theorem cor_csiszar_first_achievable
    {V : Type*} [Fintype V] [Nonempty X]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t) :
    IsAchievableJSCCExponent P_V W t (csiszarFirstExp P_V W t) ∧
    (∀ (k n : ℕ → ℕ) (_hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r),
      Filter.Tendsto n Filter.atTop Filter.atTop →
      Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t) →
      ∃ C : ∀ r, JSCCCode V X Y (k r) (n r),
        (∀ r, ∃ Q_r ∈ empTypes X (n r), ∀ v, (C r).encoder v ∈ typeClassFin (hn r) Q_r) ∧
        ∀ E' : ℝ, (E' : EReal) < csiszarFirstExp P_V W t →
          ∀ᶠ r in Filter.atTop,
            jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E')) := by
  rw [← gallagerNoPartDualExp_eq_csiszarFirstExp P_V W ht]
  exact ⟨(cor_primal_nopart_opt P_V W ht).1, (cor_primal_nopart_opt P_V W ht).2.1⟩

/-- Whenever `ρ ↦ exPrimeGlobal W ρ` is already concave on `[1, ∞)`, Csiszár's second JSCC
expurgated exponent never exceeds Csiszár's first JSCC expurgated exponent:
`csiszarSecondExp P_V W t ≤ csiszarFirstExp P_V W t`. -/
theorem csiszarSecondExp_le_csiszarFirstExp_of_concaveOn
    {V : Type*} [Fintype V] [Nonempty X]
    (P_V : PMF V) (W : DiscreteChannel X Y) {t : ℝ} (ht : 0 < t)
    (hconc : ConcaveOn ℝ (Set.Ici (1 : ℝ)) (exPrimeGlobal W)) :
    csiszarSecondExp P_V W t ≤ csiszarFirstExp P_V W t := by
  rw [csiszarSecondExp_eq_dual P_V W ht, ← gallagerNoPartDualExp_eq_csiszarFirstExp P_V W ht,
    gallagerNoPartDualExp_def]
  refine iSup_mono fun lam ↦ ?_
  rw [concaveHullIciOne_eq_self_of_concaveOn hconc lam.2, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith [exPrimeGlobal_le_exGlobal W lam.1]

end CKMVariationalDuality

end Papers.arxiv_2507_03481

end
