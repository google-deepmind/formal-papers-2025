module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adya Musson-Leymarie, "Computing in
   complete local equicharacteristic Noetherian rings via topological rewriting on commutative
   formal power series", arXiv:2507.04045v1, https://arxiv.org/abs/2507.04045, DOI:
   https://doi.org/10.1007/s11786-025-00618-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04045.PowerSeriesOrder
public import Papers.arxiv_2507_04045.TopologicalRewriting
public import Mathlib.Topology.MetricSpace.Cauchy

import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Rewriting on Formal Power Series and Standard Representations

This module formalizes Subsections 3.1 and 3.2 of Adya Musson-Leymarie, *Computing in complete
local equicharacteristic Noetherian rings via topological rewriting on commutative formal power
series* (arXiv:2507.04045v1), covering:

1. One-step reduction `fpsStep` and the induced topological rewriting relation `fpsTopRew` on
   `MvPowerSeries σ K`, together with coefficient preservation, irreflexivity, normal forms,
   monotonicity, and the sequential characterization `fpsTopRew_iff_exists_seq_tendsto`;
2. Transitivity of `fpsTopRew` (`fpsTopRew_trans`) for degree-compatible monomial orders;
3. Convergence of rewriting sequences (`cauchySeq_of_forall_fpsStep`, `tendsto_of_forall_fpsStep`,
   and the reflexive-closure variants);
4. Topological rewriting with chains `fpsChainsRew`, normalisation (`isNormalising_fpsChainsRew`),
   and global attractivity of normal forms (`hasGloballyAttractiveNF_fpsStep`);
5. Standard representations (`HasStandardRep`) and the construction of standard representations
   from rewriting chains to zero (`hasStandardRep_of_fpsChainsRew_zero`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2507_04045

open scoped MonomialOrder Topology

public section

/-! ### One-step reduction and topological rewriting on `MvPowerSeries σ K` -/

/-- One-step formal power series reduction with respect to an admissible monomial order `m` and a
finite set of rewrite rules `R`. -/
noncomputable def fpsStep {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (R : Finset (MvPowerSeries σ K)) (f g : MvPowerSeries σ K) : Prop :=
  ∃ M ∈ fpsSupport f, ∃ s ∈ R, ∃ q : σ →₀ ℕ,
    M = q + leadingMonomial m s ∧
      g = f - (MvPowerSeries.coeff M f / leadingCoeff m s) •
        (MvPowerSeries.monomial q 1 * s)

/-- Definitional unfolding of `fpsStep`. -/
theorem fpsStep_def {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (R : Finset (MvPowerSeries σ K)) :
    fpsStep m R = fun f g ↦ ∃ M ∈ fpsSupport f, ∃ s ∈ R, ∃ q : σ →₀ ℕ,
      M = q + leadingMonomial m s ∧
        g = f - (MvPowerSeries.coeff M f / leadingCoeff m s) •
          (MvPowerSeries.monomial q 1 * s) := by
  rfl

/-- Characterization of `fpsStep`. -/
theorem fpsStep_iff {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R : Finset (MvPowerSeries σ K)} {f g : MvPowerSeries σ K} :
    fpsStep m R f g ↔
      ∃ M ∈ fpsSupport f, ∃ s ∈ R, ∃ q : σ →₀ ℕ,
        M = q + leadingMonomial m s ∧
          g = f - (MvPowerSeries.coeff M f / leadingCoeff m s) •
            (MvPowerSeries.monomial q 1 * s) := by
  rfl

/-- The topological rewriting relation on `MvPowerSeries σ K` induced by `fpsStep m R` and the
metric topology of `fpsMetricSpace σ K`. -/
noncomputable def fpsTopRew {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (R : Finset (MvPowerSeries σ K)) (f g : MvPowerSeries σ K) : Prop :=
  @topRew (MvPowerSeries σ K) (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace
    (fpsStep m R) f g

/-- Definitional unfolding of `fpsTopRew`. -/
theorem fpsTopRew_def {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (R : Finset (MvPowerSeries σ K)) :
    fpsTopRew m R =
      @topRew (MvPowerSeries σ K) (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace
        (fpsStep m R) := by
  rfl

/-- Characterization of `fpsTopRew` via `topRew`. -/
theorem fpsTopRew_iff {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R : Finset (MvPowerSeries σ K)} {f g : MvPowerSeries σ K} :
    fpsTopRew m R f g ↔
      @topRew (MvPowerSeries σ K) (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace
        (fpsStep m R) f g := by
  rfl

private lemma coeff_monomial_mul_eq_zero_of_lt {σ K : Type*} [Semiring K] {m : MonomialOrder σ}
    {s : MvPowerSeries σ K} {q d : σ →₀ ℕ} (hd : d ≺[m] q + leadingMonomial m s) :
    MvPowerSeries.coeff d (MvPowerSeries.monomial q 1 * s) = 0 := by
  rw [coeff_monomial_mul]
  split_ifs with hle
  · rw [one_mul]
    have hlt : d - q ≺[m] leadingMonomial m s := by
      have hadd : q + (d - q) = d := add_tsub_cancel_of_le hle
      have hsyn : m.toSyn q + m.toSyn (d - q) < m.toSyn q + m.toSyn (leadingMonomial m s) := by
        rw [← map_add, ← map_add, hadd]
        exact hd
      exact (add_lt_add_iff_left (m.toSyn q)).mp hsyn
    exact coeff_eq_zero_of_lt_leadingMonomial hlt
  · rfl

private lemma coeff_add_monomial_mul_one {σ K : Type*} [Semiring K] (m : MonomialOrder σ)
    (q : σ →₀ ℕ) (s : MvPowerSeries σ K) :
    MvPowerSeries.coeff (q + leadingMonomial m s) (MvPowerSeries.monomial q 1 * s) =
      leadingCoeff m s := by
  rw [coeff_monomial_mul, ite_eq_left_iff.mpr fun h ↦ absurd (le_add_right le_rfl) h,
    one_mul, add_tsub_cancel_left, leadingCoeff_def]

/-- A single reduction step at monomial `M` preserves all coefficients strictly below `M`. -/
theorem coeff_lt_of_fpsStep {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {f g s : MvPowerSeries σ K} {M q d : σ →₀ ℕ} (hM : M = q + leadingMonomial m s)
    (hg : g = f - (MvPowerSeries.coeff M f / leadingCoeff m s) •
      (MvPowerSeries.monomial q 1 * s))
    (hd : d ≺[m] M) : MvPowerSeries.coeff d g = MvPowerSeries.coeff d f := by
  subst hM
  rw [hg, map_sub, map_smul, smul_eq_mul, coeff_monomial_mul_eq_zero_of_lt hd, mul_zero, sub_zero]

/-- Reducing a nonzero rule `s` at `M = q + leadingMonomial m s` cancels the `M`-th coefficient
of the result. -/
theorem coeff_eq_zero_of_fpsStep {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {f g s : MvPowerSeries σ K} {M q : σ →₀ ℕ} (hs : s ≠ 0)
    (hM : M = q + leadingMonomial m s)
    (hg : g = f - (MvPowerSeries.coeff M f / leadingCoeff m s) •
      (MvPowerSeries.monomial q 1 * s)) :
    MvPowerSeries.coeff M g = 0 := by
  subst hM
  rw [hg, map_sub, map_smul, smul_eq_mul, coeff_add_monomial_mul_one]
  have hlc : leadingCoeff m s ≠ 0 := leadingCoeff_ne_zero_iff.mpr hs
  rw [div_mul_cancel₀ _ hlc, sub_self]

/-- In a single reduction step from `f` to `g` at `M ∈ fpsSupport f` using a nonzero rule `s`,
`f - g` is nonzero with leading monomial `M`. -/
theorem leadingMonomial_sub_of_fpsStep {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {f g s : MvPowerSeries σ K} {M q : σ →₀ ℕ} (hM_supp : M ∈ fpsSupport f) (hs : s ≠ 0)
    (hM : M = q + leadingMonomial m s)
    (hg : g = f - (MvPowerSeries.coeff M f / leadingCoeff m s) •
      (MvPowerSeries.monomial q 1 * s)) :
    f - g ≠ 0 ∧ leadingMonomial m (f - g) = M := by
  have hcoeffM : MvPowerSeries.coeff M (f - g) = MvPowerSeries.coeff M f := by
    rw [map_sub, coeff_eq_zero_of_fpsStep hs hM hg, sub_zero]
  have hne_coeff : MvPowerSeries.coeff M (f - g) ≠ 0 := by
    rw [hcoeffM]
    exact mem_fpsSupport_iff.mp hM_supp
  have hne : f - g ≠ 0 := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero (f - g)).mpr
    ⟨M, hne_coeff⟩
  refine ⟨hne, (leadingMonomial_eq_iff hne).mpr ⟨hne_coeff, fun d hd ↦ ?_⟩⟩
  rw [map_sub, coeff_lt_of_fpsStep hM hg hd, sub_self]

/-- When all rewrite rules in `R` are nonzero, `fpsStep m R` is irreflexive. -/
theorem fpsStep_irrefl {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R : Finset (MvPowerSeries σ K)} (hR : ∀ s ∈ R, s ≠ 0) (f : MvPowerSeries σ K) :
    ¬ fpsStep m R f f := by
  rintro ⟨M, hM, s, hs, q, hMq, hfeq⟩
  have hzero := coeff_eq_zero_of_fpsStep (hR s hs) hMq hfeq
  exact (mem_fpsSupport_iff.mp hM) hzero

/-- A formal power series is a normal form for `fpsStep m R` if and only if no monomial in its
support is a multiple of the leading monomial of any rule in `R`. -/
theorem isNormalForm_fpsStep_iff {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R : Finset (MvPowerSeries σ K)} {f : MvPowerSeries σ K} :
    Relation.IsNormalForm (fpsStep m R) f ↔
      ∀ M ∈ fpsSupport f, ∀ s ∈ R, ∀ q : σ →₀ ℕ, M ≠ q + leadingMonomial m s := by
  rw [Relation.isNormalForm_iff]
  constructor
  · intro hnf M hM s hs q hMq
    exact hnf _ ⟨M, hM, s, hs, q, hMq, rfl⟩
  · rintro h g ⟨M, hM, s, hs, q, hMq, _⟩
    exact h M hM s hs q hMq

/-- `fpsStep m` is monotone under inclusion of rule sets. -/
theorem fpsStep.mono {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R₁ R₂ : Finset (MvPowerSeries σ K)} (hsub : R₁ ⊆ R₂) {f g : MvPowerSeries σ K}
    (h : fpsStep m R₁ f g) : fpsStep m R₂ f g := by
  obtain ⟨M, hM, s, hs, q, hMq, hgeq⟩ := h
  exact ⟨M, hM, s, hsub hs, q, hMq, hgeq⟩

/-- `fpsTopRew m` is monotone under inclusion of rule sets. -/
theorem fpsTopRew.mono {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R₁ R₂ : Finset (MvPowerSeries σ K)} (hsub : R₁ ⊆ R₂) {f g : MvPowerSeries σ K}
    (h : fpsTopRew m R₁ f g) : fpsTopRew m R₂ f g := by
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  rw [fpsTopRew_iff, topRew_iff_forall_nhds] at h ⊢
  intro U hU
  obtain ⟨c, hc, hrel⟩ := h U hU
  exact ⟨c, hc, Relation.ReflTransGen.mono (fun _ _ hstep ↦ hstep.mono hsub) _ _ hrel⟩

/-- `fpsTopRew m R` is reflexive. -/
theorem fpsTopRew_refl {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (R : Finset (MvPowerSeries σ K)) (f : MvPowerSeries σ K) : fpsTopRew m R f f :=
  fpsTopRew_iff.mpr (@topRew_refl _ (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace _ f)

/-- A single `fpsStep` step is a `fpsTopRew` step. -/
theorem single_to_fpsTopRew {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R : Finset (MvPowerSeries σ K)} {f g : MvPowerSeries σ K} (h : fpsStep m R f g) :
    fpsTopRew m R f g :=
  fpsTopRew_iff.mpr
    (@single_to_topRew _ (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace _ _ _ h)

/-- `Relation.ReflTransGen (fpsStep m R)` is a subrelation of `fpsTopRew m R`. -/
theorem reflTransGen_le_fpsTopRew {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R : Finset (MvPowerSeries σ K)} {f g : MvPowerSeries σ K}
    (h : Relation.ReflTransGen (fpsStep m R) f g) : fpsTopRew m R f g :=
  fpsTopRew_iff.mpr
    (@reflTransGen_le_topRew _ (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace _ _ _ h)

/-! ### Sequential characterization and transitivity (`lem:charac-top-rew-fps`,
`prop:topRew-transitive`) -/

/-- Because `fpsMetricSpace` is first-countable, `fpsTopRew m R f g` holds if and only if `g` is
the limit of a sequence of finite `fpsStep m R`-reducts of `f`. -/
theorem fpsTopRew_iff_exists_seq_tendsto {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R : Finset (MvPowerSeries σ K)} {f g : MvPowerSeries σ K} :
    fpsTopRew m R f g ↔
      ∃ h : ℕ → MvPowerSeries σ K,
        (∀ k, Relation.ReflTransGen (fpsStep m R) f (h k)) ∧
          Filter.Tendsto h Filter.atTop
            (@nhds _ (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace g) := by
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  rw [fpsTopRew_iff]
  exact topRew_iff_exists_seq_tendsto

private lemma fpsTopRew_step_trans {σ K : Type*} [Field K] {m : MonomialOrder σ}
    (hm : MonomialOrder.IsDegreeCompatible m) {R : Finset (MvPowerSeries σ K)}
    (hR : ∀ s ∈ R, s ≠ 0) {f g h : MvPowerSeries σ K} (hfg : fpsTopRew m R f g)
    (hgh : fpsStep m R g h) : fpsTopRew m R f h := by
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  obtain ⟨M, hM, s, hs, q, hMq, hheq⟩ := hgh
  have hlm : g - h ≠ 0 ∧ leadingMonomial m (g - h) = M :=
    leadingMonomial_sub_of_fpsStep hM (hR s hs) hMq hheq
  have hne_gh : g ≠ h := sub_ne_zero.mp hlm.1
  have hdist_gh : fpsDist g h = ((2 : ℝ) ^ M.degree)⁻¹ := by
    rw [fpsDist_eq_pow_degree_leadingMonomial hm hne_gh, hlm.2]
  rw [fpsTopRew_iff] at hfg ⊢
  rw [topRew_iff_forall_dist_lt]
  intro ε hε
  by_cases hnear : fpsDist g h < ε
  · obtain ⟨h', hh'g, hfh'⟩ :=
      topRew_iff_forall_dist_lt.mp hfg (ε - fpsDist g h) (sub_pos.mpr hnear)
    rw [fpsMetricSpace_dist] at hh'g
    refine ⟨h', ?_, hfh'⟩
    rw [fpsMetricSpace_dist]
    have htri := fpsDist_triangle h' g h
    linarith
  · have hle : ε ≤ ((2 : ℝ) ^ M.degree)⁻¹ := by
      rw [← hdist_gh]
      exact not_lt.mp hnear
    obtain ⟨hK, hhKg, hfhK⟩ := topRew_iff_forall_dist_lt.mp hfg ε hε
    have hhKg_lt : fpsDist hK g < ((2 : ℝ) ^ M.degree)⁻¹ := by
      rw [fpsMetricSpace_dist] at hhKg
      exact lt_of_lt_of_le hhKg hle
    have hcoeffM : MvPowerSeries.coeff M hK = MvPowerSeries.coeff M g :=
      fpsDist_lt_pow_inv_iff_coeff.mp hhKg_lt M le_rfl
    have hM_hK : M ∈ fpsSupport hK := by
      rw [mem_fpsSupport_iff, hcoeffM]
      exact mem_fpsSupport_iff.mp hM
    let h' : MvPowerSeries σ K :=
      hK - (MvPowerSeries.coeff M hK / leadingCoeff m s) • (MvPowerSeries.monomial q 1 * s)
    have hstep' : fpsStep m R hK h' := ⟨M, hM_hK, s, hs, q, hMq, rfl⟩
    have hdiff : h - h' = g - hK := by
      dsimp only [h']
      rw [hheq, hcoeffM]
      abel
    have hdist_eq : @dist (MvPowerSeries σ K) (fpsMetricSpace σ K).toDist h' h =
        @dist (MvPowerSeries σ K) (fpsMetricSpace σ K).toDist hK g := by
      rw [fpsMetricSpace_dist, fpsMetricSpace_dist, fpsDist_comm h' h, fpsDist_comm hK g]
      by_cases hheq' : h = h'
      · have hgeq : g = hK := by
          rw [← sub_eq_zero, ← hdiff, sub_eq_zero]
          exact hheq'
        rw [hheq', hgeq, fpsDist_self, fpsDist_self]
      · have hne' : g ≠ hK := by
          intro hgeq
          apply hheq'
          rw [← sub_eq_zero, hdiff, sub_eq_zero]
          exact hgeq
        rw [fpsDist_of_ne hheq', fpsDist_of_ne hne', hdiff]
    refine ⟨h', ?_, Relation.ReflTransGen.tail hfhK hstep'⟩
    rw [hdist_eq]
    exact hhKg

private lemma fpsTopRew_reflTransGen_trans {σ K : Type*} [Field K] {m : MonomialOrder σ}
    (hm : MonomialOrder.IsDegreeCompatible m) {R : Finset (MvPowerSeries σ K)}
    (hR : ∀ s ∈ R, s ≠ 0) {f g h : MvPowerSeries σ K} (hfg : fpsTopRew m R f g)
    (hgh : Relation.ReflTransGen (fpsStep m R) g h) : fpsTopRew m R f h := by
  induction hgh with
  | refl => exact hfg
  | tail _ hstep ih => exact fpsTopRew_step_trans hm hR ih hstep

/-- For a degree-compatible admissible monomial order and nonzero rewrite rules, `fpsTopRew m R`
is transitive. -/
theorem fpsTopRew_trans {σ K : Type*} [Field K] {m : MonomialOrder σ}
    (hm : MonomialOrder.IsDegreeCompatible m) {R : Finset (MvPowerSeries σ K)}
    (hR : ∀ s ∈ R, s ≠ 0) {f g h : MvPowerSeries σ K} (hfg : fpsTopRew m R f g)
    (hgh : fpsTopRew m R g h) : fpsTopRew m R f h := by
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  rw [fpsTopRew_iff, topRew_iff_forall_dist_lt]
  intro ε hε
  rw [fpsTopRew_iff, topRew_iff_forall_dist_lt] at hgh
  obtain ⟨h₁, hh₁h, hgh₁⟩ := hgh (ε / 2) (half_pos hε)
  have hfh₁ : fpsTopRew m R f h₁ := fpsTopRew_reflTransGen_trans hm hR hfg hgh₁
  rw [fpsTopRew_iff, topRew_iff_forall_dist_lt] at hfh₁
  obtain ⟨h', hh'h₁, hfh'⟩ := hfh₁ (ε / 2) (half_pos hε)
  refine ⟨h', ?_, hfh'⟩
  have htri : dist h' h ≤ dist h' h₁ + dist h₁ h := dist_triangle h' h₁ h
  linarith

/-! ### Convergence of rewriting sequences (`lem:cauchy-rewriting-seq`,
`rmk:cauchy-rewriting-sequences`) -/

private lemma exists_two_pow_inv_lt (ε : ℝ) (hε : 0 < ε) : ∃ D : ℕ, ((2 : ℝ) ^ D)⁻¹ < ε := by
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  exact ⟨D, by rwa [inv_pow] at hD⟩

private lemma reflGen_iff_eq_or_rel {α : Type*} {r : α → α → Prop} {a b : α} :
    Relation.ReflGen r a b ↔ a = b ∨ r a b :=
  ⟨fun h ↦ by cases h with | refl => exact Or.inl rfl | single hr => exact Or.inr hr,
   fun h ↦ h.elim (fun heq ↦ heq ▸ Relation.ReflGen.refl) Relation.ReflGen.single⟩

private lemma exists_forall_lt_of_forall_reflGen_fpsStep {σ K : Type*} [Field K] [Finite σ]
    {m : MonomialOrder σ} (hm : MonomialOrder.IsDegreeCompatible m)
    {R : Finset (MvPowerSeries σ K)} (hR : ∀ s ∈ R, s ≠ 0) {h : ℕ → MvPowerSeries σ K}
    (M : ℕ → σ →₀ ℕ) (s : ℕ → MvPowerSeries σ K) (q : ℕ → σ →₀ ℕ)
    (hspec : ∀ k, h (k + 1) ≠ h k →
      M k ∈ fpsSupport (h k) ∧ s k ∈ R ∧ M k = q k + leadingMonomial m (s k) ∧
        h (k + 1) = h k - (MvPowerSeries.coeff (M k) (h k) / leadingCoeff m (s k)) •
          (MvPowerSeries.monomial (q k) 1 * s k)) :
    ∀ X : σ →₀ ℕ, ∃ K : ℕ, ∀ k ≥ K, h (k + 1) ≠ h k → X ≺[m] M k := by
  classical
  intro X
  have hind : ∀ y : m.syn,
      ∃ K : ℕ, ∀ k ≥ K, h (k + 1) ≠ h k → m.toSyn.symm y ≺[m] M k := by
    intro y
    induction y using WellFoundedLT.induction with
    | ind y ih =>
      let X₀ : σ →₀ ℕ := m.toSyn.symm y
      have hfin : {d : σ →₀ ℕ | d ≺[m] X₀}.Finite := finite_lt_of_isDegreeCompatible hm X₀
      let S : Finset (σ →₀ ℕ) := hfin.toFinset
      have hsub : ∀ d ∈ S, ∃ K : ℕ, ∀ k ≥ K, h (k + 1) ≠ h k → d ≺[m] M k := by
        intro d hd
        have hdlt : m.toSyn d < y := by
          have hd' : d ≺[m] X₀ := (Set.Finite.mem_toFinset hfin).mp hd
          simpa [X₀] using hd'
        obtain ⟨Kd, hKd⟩ := ih (m.toSyn d) hdlt
        exact ⟨Kd, fun k hk hact ↦ by simpa using hKd k hk hact⟩
      choose Kd hKd using hsub
      let K₀ : ℕ := S.sup fun d ↦ if hd : d ∈ S then Kd d hd else 0
      have hge_X₀ : ∀ k ≥ K₀, h (k + 1) ≠ h k → X₀ ≼[m] M k := by
        intro k hk hact
        by_contra hlt
        push Not at hlt
        have hmem : M k ∈ S := (Set.Finite.mem_toFinset hfin).mpr hlt
        have hk_ge : Kd (M k) hmem ≤ K₀ := by
          have hle := Finset.le_sup (f := fun d ↦ if hd : d ∈ S then Kd d hd else 0) hmem
          simpa [hmem] using hle
        have hlt' : M k ≺[m] M k := hKd (M k) hmem k (hk_ge.trans hk) hact
        exact lt_irrefl _ hlt'
      by_cases hex : ∃ k₁ ≥ K₀, h (k₁ + 1) ≠ h k₁ ∧ M k₁ = X₀
      · obtain ⟨k₁, hk₁, hact₁, hMk₁⟩ := hex
        obtain ⟨_, hs₁, hMq₁, hstep₁⟩ := hspec k₁ hact₁
        have hcoeff_zero : ∀ k ≥ k₁ + 1, MvPowerSeries.coeff X₀ (h k) = 0 := by
          intro k hk
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
          induction j with
          | zero =>
            rw [Nat.add_zero, ← hMk₁]
            exact coeff_eq_zero_of_fpsStep (hR (s k₁) hs₁) hMq₁ hstep₁
          | succ j ihj =>
            have hge_k₁ : k₁ + 1 + j ≥ k₁ + 1 := Nat.le_add_right _ _
            have h0 : MvPowerSeries.coeff X₀ (h (k₁ + 1 + j)) = 0 := ihj hge_k₁
            rw [← Nat.add_assoc]
            by_cases hact : h (k₁ + 1 + j + 1) ≠ h (k₁ + 1 + j)
            · obtain ⟨hMsupp, _, hMq, hstep⟩ := hspec (k₁ + 1 + j) hact
              have hMne : M (k₁ + 1 + j) ≠ X₀ := by
                intro heq
                apply mem_fpsSupport_iff.mp hMsupp
                rw [heq, h0]
              have hge_K₀ : k₁ + 1 + j ≥ K₀ := by omega
              have hle : X₀ ≼[m] M (k₁ + 1 + j) := hge_X₀ _ hge_K₀ hact
              have hlt : X₀ ≺[m] M (k₁ + 1 + j) :=
                lt_of_le_of_ne hle (fun heq ↦ hMne (m.toSyn.injective heq.symm))
              rw [coeff_lt_of_fpsStep hMq hstep hlt, h0]
            · push Not at hact
              rw [hact, h0]
        refine ⟨k₁ + 1, fun k hk hact ↦ ?_⟩
        obtain ⟨hMsupp, _, _, _⟩ := hspec k hact
        have hMne : M k ≠ X₀ := by
          intro heq
          apply mem_fpsSupport_iff.mp hMsupp
          rw [heq, hcoeff_zero k hk]
        have hle : X₀ ≼[m] M k := hge_X₀ k (by omega) hact
        exact lt_of_le_of_ne hle (fun heq ↦ hMne (m.toSyn.injective heq.symm))
      · push Not at hex
        refine ⟨K₀, fun k hk hact ↦ ?_⟩
        exact lt_of_le_of_ne (hge_X₀ k hk hact)
          (fun heq ↦ hex k hk hact (m.toSyn.injective heq.symm))
  obtain ⟨K, hK⟩ := hind (m.toSyn X)
  exact ⟨K, fun k hk hact ↦ by simpa using hK k hk hact⟩

private lemma exists_stepData_of_forall_reflGen {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R : Finset (MvPowerSeries σ K)} {h : ℕ → MvPowerSeries σ K}
    (hstep : ∀ k, Relation.ReflGen (fpsStep m R) (h k) (h (k + 1))) :
    ∃ (M : ℕ → σ →₀ ℕ) (s : ℕ → MvPowerSeries σ K) (q : ℕ → σ →₀ ℕ),
      ∀ k, h (k + 1) ≠ h k →
        M k ∈ fpsSupport (h k) ∧ s k ∈ R ∧ M k = q k + leadingMonomial m (s k) ∧
          h (k + 1) = h k - (MvPowerSeries.coeff (M k) (h k) / leadingCoeff m (s k)) •
            (MvPowerSeries.monomial (q k) 1 * s k) := by
  classical
  have hex : ∀ k, h (k + 1) ≠ h k →
      ∃ p : (σ →₀ ℕ) × MvPowerSeries σ K × (σ →₀ ℕ),
        p.1 ∈ fpsSupport (h k) ∧ p.2.1 ∈ R ∧ p.1 = p.2.2 + leadingMonomial m p.2.1 ∧
          h (k + 1) = h k - (MvPowerSeries.coeff p.1 (h k) / leadingCoeff m p.2.1) •
            (MvPowerSeries.monomial p.2.2 1 * p.2.1) := by
    intro k hk
    rcases reflGen_iff_eq_or_rel.mp (hstep k) with heq | hst
    · exact absurd heq.symm hk
    · obtain ⟨M, hM, s, hs, q, hMq, heq⟩ := hst
      exact ⟨(M, s, q), hM, hs, hMq, heq⟩
  let data : ℕ → (σ →₀ ℕ) × MvPowerSeries σ K × (σ →₀ ℕ) :=
    fun k ↦ if hk : h (k + 1) ≠ h k then Classical.choose (hex k hk) else (0, 0, 0)
  refine ⟨fun k ↦ (data k).1, fun k ↦ (data k).2.1, fun k ↦ (data k).2.2, fun k hk ↦ ?_⟩
  have hspec := Classical.choose_spec (hex k hk)
  simpa [data, hk] using hspec

/-- Any sequence of `MvPowerSeries σ K` related step-by-step by `Relation.ReflGen (fpsStep m R)`
(for `[Finite σ]`, degree-compatible `m`, and nonzero rules `R`) is Cauchy in `fpsMetricSpace`. -/
theorem cauchySeq_of_forall_reflGen_fpsStep {σ K : Type*} [Field K] [Finite σ]
    {m : MonomialOrder σ} (hm : MonomialOrder.IsDegreeCompatible m)
    {R : Finset (MvPowerSeries σ K)} (hR : ∀ s ∈ R, s ≠ 0) {f : ℕ → MvPowerSeries σ K}
    (hf : ∀ k, Relation.ReflGen (fpsStep m R) (f k) (f (k + 1))) :
    @CauchySeq (MvPowerSeries σ K) ℕ (fpsMetricSpace σ K).toUniformSpace _ f := by
  classical
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  obtain ⟨M, s, q, hspec⟩ := exists_stepData_of_forall_reflGen hf
  have hbound := exists_forall_lt_of_forall_reflGen_fpsStep hm hR M s q hspec
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨D, hD⟩ := exists_two_pow_inv_lt ε hε
  have hfin : {d : σ →₀ ℕ | d.degree ≤ D}.Finite := Finsupp.finite_of_degree_le D
  let S : Finset (σ →₀ ℕ) := hfin.toFinset
  have hKd : ∀ d : σ →₀ ℕ, ∃ K : ℕ, ∀ k ≥ K, f (k + 1) ≠ f k → d ≺[m] M k := hbound
  choose Kd hKd using hKd
  let K : ℕ := S.sup Kd
  have hconst : ∀ k ≥ K, ∀ d : σ →₀ ℕ, d.degree ≤ D →
      MvPowerSeries.coeff d (f k) = MvPowerSeries.coeff d (f K) := by
    intro k hk d hd
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction j with
    | zero => rfl
    | succ j ih =>
      have hge : K + j ≥ K := Nat.le_add_right K j
      have hprev := ih hge
      rw [← Nat.add_assoc]
      by_cases hact : f (K + j + 1) ≠ f (K + j)
      · obtain ⟨_, _, hMq, hstep⟩ := hspec (K + j) hact
        have hdS : d ∈ S := (Set.Finite.mem_toFinset hfin).mpr hd
        have hk_ge : Kd d ≤ K := Finset.le_sup hdS
        have hdlt : d ≺[m] M (K + j) := hKd d (K + j) (hk_ge.trans hge) hact
        rw [coeff_lt_of_fpsStep hMq hstep hdlt, hprev]
      · push Not at hact
        rw [hact, hprev]
  refine ⟨K, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
  have hlt : fpsDist (f k₁) (f k₂) < ((2 : ℝ) ^ D)⁻¹ := by
    rw [fpsDist_lt_pow_inv_iff_coeff]
    intro d hd
    rw [hconst k₁ hk₁ d hd, hconst k₂ hk₂ d hd]
  rw [fpsMetricSpace_dist]
  exact lt_trans hlt hD

/-- Any sequence of `MvPowerSeries σ K` related step-by-step by `Relation.ReflGen (fpsStep m R)`
(for `[Finite σ]`, degree-compatible `m`, and nonzero rules `R`) converges in `fpsMetricSpace`. -/
theorem tendsto_of_forall_reflGen_fpsStep {σ K : Type*} [Field K] [Finite σ]
    {m : MonomialOrder σ} (hm : MonomialOrder.IsDegreeCompatible m)
    {R : Finset (MvPowerSeries σ K)} (hR : ∀ s ∈ R, s ≠ 0) {f : ℕ → MvPowerSeries σ K}
    (hf : ∀ k, Relation.ReflGen (fpsStep m R) (f k) (f (k + 1))) :
    ∃ g : MvPowerSeries σ K, Filter.Tendsto f Filter.atTop
      (@nhds _ (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace g) := by
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  have _ : CompleteSpace (MvPowerSeries σ K) := completeSpace_fpsMetricSpace
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_forall_reflGen_fpsStep hm hR hf)

/-- Any infinite `fpsStep m R`-rewriting sequence (for `[Finite σ]`, degree-compatible `m`, and
nonzero rules `R`) is Cauchy in `fpsMetricSpace`. -/
theorem cauchySeq_of_forall_fpsStep {σ K : Type*} [Field K] [Finite σ]
    {m : MonomialOrder σ} (hm : MonomialOrder.IsDegreeCompatible m)
    {R : Finset (MvPowerSeries σ K)} (hR : ∀ s ∈ R, s ≠ 0) {f : ℕ → MvPowerSeries σ K}
    (hf : ∀ k, fpsStep m R (f k) (f (k + 1))) :
    @CauchySeq (MvPowerSeries σ K) ℕ (fpsMetricSpace σ K).toUniformSpace _ f :=
  cauchySeq_of_forall_reflGen_fpsStep hm hR fun k ↦ Relation.ReflGen.single (hf k)

/-- Any infinite `fpsStep m R`-rewriting sequence (for `[Finite σ]`, degree-compatible `m`, and
nonzero rules `R`) converges in `fpsMetricSpace`. -/
theorem tendsto_of_forall_fpsStep {σ K : Type*} [Field K] [Finite σ]
    {m : MonomialOrder σ} (hm : MonomialOrder.IsDegreeCompatible m)
    {R : Finset (MvPowerSeries σ K)} (hR : ∀ s ∈ R, s ≠ 0) {f : ℕ → MvPowerSeries σ K}
    (hf : ∀ k, fpsStep m R (f k) (f (k + 1))) :
    ∃ g : MvPowerSeries σ K, Filter.Tendsto f Filter.atTop
      (@nhds _ (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace g) :=
  tendsto_of_forall_reflGen_fpsStep hm hR fun k ↦ Relation.ReflGen.single (hf k)

/-! ### Topological rewriting with chains (`fpsChainsRew`,
`prop:topChainsTransRew-normalising`) -/

/-- The topological rewriting with chains relation: `f` reduces to `g` via a sequence starting at
`f`, taking `Relation.ReflGen (fpsStep m R)` steps, and converging to `g` in `fpsMetricSpace`. -/
def fpsChainsRew {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (R : Finset (MvPowerSeries σ K)) (f g : MvPowerSeries σ K) : Prop :=
  ∃ h : ℕ → MvPowerSeries σ K,
    h 0 = f ∧
    (∀ k, Relation.ReflGen (fpsStep m R) (h k) (h (k + 1))) ∧
    Filter.Tendsto h Filter.atTop
      (@nhds _ (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace g)

/-- Definitional unfolding of `fpsChainsRew`. -/
theorem fpsChainsRew_def {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (R : Finset (MvPowerSeries σ K)) :
    fpsChainsRew m R = fun f g ↦ ∃ h : ℕ → MvPowerSeries σ K,
      h 0 = f ∧
      (∀ k, Relation.ReflGen (fpsStep m R) (h k) (h (k + 1))) ∧
      Filter.Tendsto h Filter.atTop
        (@nhds _ (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace g) := by
  rfl

/-- Characterization of `fpsChainsRew`. -/
theorem fpsChainsRew_iff {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R : Finset (MvPowerSeries σ K)} {f g : MvPowerSeries σ K} :
    fpsChainsRew m R f g ↔
      ∃ h : ℕ → MvPowerSeries σ K,
        h 0 = f ∧
        (∀ k, Relation.ReflGen (fpsStep m R) (h k) (h (k + 1))) ∧
        Filter.Tendsto h Filter.atTop
          (@nhds _ (fpsMetricSpace σ K).toUniformSpace.toTopologicalSpace g) := by
  rfl

/-- `fpsChainsRew m R` is reflexive. -/
theorem fpsChainsRew_refl {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (R : Finset (MvPowerSeries σ K)) (f : MvPowerSeries σ K) : fpsChainsRew m R f f := by
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  exact ⟨fun _ ↦ f, rfl, fun _ ↦ Relation.ReflGen.refl, tendsto_const_nhds⟩

/-- Every finite reduction path `Relation.ReflTransGen (fpsStep m R) f g` yields a chain
reduction `fpsChainsRew m R f g`. -/
theorem reflTransGen_le_fpsChainsRew {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R : Finset (MvPowerSeries σ K)} {f g : MvPowerSeries σ K}
    (h : Relation.ReflTransGen (fpsStep m R) f g) : fpsChainsRew m R f g := by
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  have hex : ∃ (n : ℕ) (u : ℕ → MvPowerSeries σ K),
      u 0 = f ∧ (∀ k < n, fpsStep m R (u k) (u (k + 1))) ∧ ∀ k ≥ n, u k = g := by
    induction h with
    | refl => exact ⟨0, fun _ ↦ f, rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, u, hu0, hustep, huend⟩ := ih
      refine ⟨n + 1, fun k ↦ if k ≤ n then u k else c, ?_, ?_, ?_⟩
      · simp [hu0]
      · intro k hk
        by_cases hkn : k < n
        · have hk1 : k + 1 ≤ n := hkn
          have hkle : k ≤ n := Nat.le_of_lt hkn
          simp only [hkle, hk1, ↓reduceIte]
          exact hustep k hkn
        · have hkeq : k = n := by omega
          subst hkeq
          have hk1 : ¬ k + 1 ≤ k := Nat.not_succ_le_self k
          simp only [le_rfl, hk1, ↓reduceIte, huend k le_rfl]
          exact hbc
      · intro k hk
        have hnle : ¬ k ≤ n := by omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnle
  obtain ⟨n, u, hu0, hustep, huend⟩ := hex
  refine ⟨u, hu0, fun k ↦ ?_, tendsto_atTop_of_eventually_const (i₀ := n) huend⟩
  by_cases hk : k < n
  · exact Relation.ReflGen.single (hustep k hk)
  · have hge : k ≥ n := Nat.le_of_not_lt hk
    rw [huend k hge, huend (k + 1) (Nat.le_succ_of_le hge)]

/-- `fpsChainsRew m R` is a subrelation of `fpsTopRew m R`. -/
theorem fpsChainsRew_le_fpsTopRew {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R : Finset (MvPowerSeries σ K)} {f g : MvPowerSeries σ K}
    (h : fpsChainsRew m R f g) : fpsTopRew m R f g := by
  obtain ⟨u, hu0, hustep, hulim⟩ := fpsChainsRew_iff.mp h
  rw [fpsTopRew_iff_exists_seq_tendsto]
  refine ⟨u, fun k ↦ ?_, hulim⟩
  induction k with
  | zero => rw [hu0]
  | succ k ih =>
    rcases reflGen_iff_eq_or_rel.mp (hustep k) with heq | hst
    · rwa [← heq]
    · exact Relation.ReflTransGen.tail ih hst

/-- `fpsChainsRew m` is monotone under inclusion of rule sets. -/
theorem fpsChainsRew.mono {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R₁ R₂ : Finset (MvPowerSeries σ K)} (hsub : R₁ ⊆ R₂) {f g : MvPowerSeries σ K}
    (h : fpsChainsRew m R₁ f g) : fpsChainsRew m R₂ f g := by
  obtain ⟨u, hu0, hustep, hulim⟩ := fpsChainsRew_iff.mp h
  exact ⟨u, hu0, fun k ↦ Relation.ReflGen.mono (fun _ _ hs ↦ hs.mono hsub) _ _ (hustep k), hulim⟩

private def redSet {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (R : Finset (MvPowerSeries σ K)) (u : MvPowerSeries σ K) : Set (σ →₀ ℕ) :=
  {M | M ∈ fpsSupport u ∧ ∃ s ∈ R, ∃ q : σ →₀ ℕ, M = q + leadingMonomial m s}

private noncomputable def minRedStep {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (R : Finset (MvPowerSeries σ K)) (u : MvPowerSeries σ K) : MvPowerSeries σ K := by
  classical
  by_cases hne : (redSet m R u).Nonempty
  · let M := m.toSyn.symm (WellFounded.min wellFounded_lt (m.toSyn '' redSet m R u)
      (hne.image m.toSyn))
    have hM_mem : M ∈ redSet m R u := by
      have hmin := WellFounded.min_mem wellFounded_lt (m.toSyn '' redSet m R u)
        (hne.image m.toSyn)
      rcases hmin with ⟨d, hd, hdeq⟩
      simpa [M, ← hdeq] using hd
    have hrule : ∃ s ∈ R, ∃ q : σ →₀ ℕ, M = q + leadingMonomial m s := hM_mem.2
    let s := Classical.choose hrule
    let q := Classical.choose (Classical.choose_spec hrule).2
    exact u - (MvPowerSeries.coeff M u / leadingCoeff m s) • (MvPowerSeries.monomial q 1 * s)
  · exact u

private lemma minRedStep_spec {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (R : Finset (MvPowerSeries σ K)) (u : MvPowerSeries σ K) :
    Relation.ReflGen (fpsStep m R) u (minRedStep m R u) ∧
      ∀ hne : (redSet m R u).Nonempty,
        let M := m.toSyn.symm (WellFounded.min wellFounded_lt (m.toSyn '' redSet m R u)
          (hne.image m.toSyn))
        M ∈ redSet m R u ∧ (∀ d ∈ redSet m R u, M ≼[m] d) ∧
          ∃ s ∈ R, ∃ q : σ →₀ ℕ, M ∈ fpsSupport u ∧ M = q + leadingMonomial m s ∧
            minRedStep m R u = u - (MvPowerSeries.coeff M u / leadingCoeff m s) •
              (MvPowerSeries.monomial q 1 * s) := by
  classical
  by_cases hne : (redSet m R u).Nonempty
  · let himg : (m.toSyn '' redSet m R u).Nonempty := hne.image m.toSyn
    let M := m.toSyn.symm (WellFounded.min wellFounded_lt (m.toSyn '' redSet m R u) himg)
    have hM_mem : M ∈ redSet m R u := by
      have hmin := WellFounded.min_mem wellFounded_lt (m.toSyn '' redSet m R u) himg
      rcases hmin with ⟨d, hd, hdeq⟩
      simpa [M, ← hdeq] using hd
    have hrule : ∃ s ∈ R, ∃ q : σ →₀ ℕ, M = q + leadingMonomial m s := hM_mem.2
    let s := Classical.choose hrule
    have hs : s ∈ R := (Classical.choose_spec hrule).1
    have hq_ex : ∃ q : σ →₀ ℕ, M = q + leadingMonomial m s := (Classical.choose_spec hrule).2
    let q := Classical.choose hq_ex
    have hMq : M = q + leadingMonomial m s := Classical.choose_spec hq_ex
    have heq : minRedStep m R u =
        u - (MvPowerSeries.coeff M u / leadingCoeff m s) • (MvPowerSeries.monomial q 1 * s) := by
      simp [minRedStep, hne, M, s, q]
    have hstep : fpsStep m R u (minRedStep m R u) :=
      ⟨M, hM_mem.1, s, hs, q, hMq, heq⟩
    refine ⟨Relation.ReflGen.single hstep, fun _ ↦ ⟨hM_mem, fun d hd ↦ ?_, s, hs, q, hM_mem.1,
      hMq, heq⟩⟩
    have hnot : ¬ m.toSyn d < WellFounded.min wellFounded_lt (m.toSyn '' redSet m R u) himg :=
      WellFounded.not_lt_min wellFounded_lt (m.toSyn '' redSet m R u) ⟨d, hd, rfl⟩
    change m.toSyn M ≤ m.toSyn d
    simpa [M, not_lt] using hnot
  · have heq : minRedStep m R u = u := by simp [minRedStep, hne]
    exact ⟨by rw [heq], fun h ↦ absurd h hne⟩

/-- For finitely many indeterminates, a degree-compatible admissible monomial order, and nonzero
rewrite rules, every formal power series reduces via `fpsChainsRew` to a normal form. -/
theorem exists_isNormalForm_fpsChainsRew {σ K : Type*} [Field K] [Finite σ]
    {m : MonomialOrder σ} (hm : MonomialOrder.IsDegreeCompatible m)
    {R : Finset (MvPowerSeries σ K)} (hR : ∀ s ∈ R, s ≠ 0) (f : MvPowerSeries σ K) :
    ∃ α : MvPowerSeries σ K,
      Relation.IsNormalForm (fpsStep m R) α ∧ fpsChainsRew m R f α := by
  let h : ℕ → MvPowerSeries σ K := Nat.rec f fun _ u ↦ minRedStep m R u
  have hstep : ∀ k, Relation.ReflGen (fpsStep m R) (h k) (h (k + 1)) := fun k ↦
    (minRedStep_spec m R (h k)).1
  obtain ⟨g, hlim⟩ := tendsto_of_forall_reflGen_fpsStep hm hR hstep
  refine ⟨g, ?_, h, rfl, hstep, hlim⟩
  by_contra hnot
  have hred_g : (redSet m R g).Nonempty := by
    rw [isNormalForm_fpsStep_iff] at hnot
    push Not at hnot
    obtain ⟨M, hM, s, hs, q, hMq⟩ := hnot
    exact ⟨M, hM, s, hs, q, hMq⟩
  obtain ⟨M, hM_g, s, hs, q, hMq⟩ := hred_g
  obtain ⟨K₀, hK₀⟩ := (tendsto_fpsMetricSpace_iff_coeff.mp hlim) M
  have hred_h : ∀ k ≥ K₀, (redSet m R (h k)).Nonempty := by
    intro k hk
    have hcoeff : MvPowerSeries.coeff M (h k) = MvPowerSeries.coeff M g := hK₀ k hk
    refine ⟨M, ?_, s, hs, q, hMq⟩
    rw [mem_fpsSupport_iff, hcoeff]
    exact mem_fpsSupport_iff.mp hM_g
  let minM : ℕ → σ →₀ ℕ := fun j ↦
    m.toSyn.symm (WellFounded.min wellFounded_lt (m.toSyn '' redSet m R (h (K₀ + j)))
      ((hred_h (K₀ + j) (Nat.le_add_right K₀ j)).image m.toSyn))
  have hle_M : ∀ j, minM j ≼[m] M := by
    intro j
    have hspec := (minRedStep_spec m R (h (K₀ + j))).2
      (hred_h (K₀ + j) (Nat.le_add_right K₀ j))
    exact hspec.2.1 M ⟨by
      rw [mem_fpsSupport_iff, hK₀ (K₀ + j) (Nat.le_add_right K₀ j)]
      exact mem_fpsSupport_iff.mp hM_g, s, hs, q, hMq⟩
  have hstrict : StrictMono (fun j ↦ m.toSyn (minM j)) := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    have hspec_j := (minRedStep_spec m R (h (K₀ + j))).2
      (hred_h (K₀ + j) (Nat.le_add_right K₀ j))
    obtain ⟨sj, hsj, qj, _, hMj_eq, hstep_j⟩ := hspec_j.2.2
    have hspec_succ := (minRedStep_spec m R (h (K₀ + (j + 1)))).2
      (hred_h (K₀ + (j + 1)) (Nat.le_add_right K₀ (j + 1)))
    have hsucc_mem : minM (j + 1) ∈ redSet m R (h (K₀ + j + 1)) := hspec_succ.1
    have hcoeff_ne : MvPowerSeries.coeff (minM (j + 1)) (h (K₀ + j + 1)) ≠ 0 :=
      mem_fpsSupport_iff.mp hsucc_mem.1
    have hnot_lt : ¬ minM (j + 1) ≺[m] minM j := by
      intro hlt
      have heq_coeff := coeff_lt_of_fpsStep hMj_eq hstep_j hlt
      have hin_j : minM (j + 1) ∈ redSet m R (h (K₀ + j)) := by
        refine ⟨?_, hsucc_mem.2⟩
        rw [mem_fpsSupport_iff, ← heq_coeff]
        exact hcoeff_ne
      exact not_lt_of_ge (hspec_j.2.1 (minM (j + 1)) hin_j) hlt
    have hne : minM (j + 1) ≠ minM j := by
      intro heq
      apply hcoeff_ne
      rw [heq]
      exact coeff_eq_zero_of_fpsStep (hR sj hsj) hMj_eq hstep_j
    exact lt_of_le_of_ne (not_lt.mp hnot_lt) (fun hsyn ↦ hne (m.toSyn.injective hsyn).symm)
  obtain ⟨j, hj⟩ := exists_degree_gt_of_strictMono_of_isDegreeCompatible hm hstrict M.degree
  have hj_le := hm.degree_le_of_le (hle_M j)
  exact absurd (hj j le_rfl) (not_lt_of_ge hj_le)

/-- For finitely many indeterminates, a degree-compatible admissible monomial order, and nonzero
rewrite rules, the system is normalising with respect to `fpsChainsRew`. -/
theorem isNormalising_fpsChainsRew {σ K : Type*} [Field K] [Finite σ]
    {m : MonomialOrder σ} (hm : MonomialOrder.IsDegreeCompatible m)
    {R : Finset (MvPowerSeries σ K)} (hR : ∀ s ∈ R, s ≠ 0) :
    IsNormalising (fpsStep m R) (fpsChainsRew m R) := by
  rw [isNormalising_iff]
  intro f
  obtain ⟨α, hα, hrew⟩ := exists_isNormalForm_fpsChainsRew hm hR f
  exact ⟨α, hα, Relation.ReflTransGen.single hrew⟩

/-! ### Global attractivity of normal forms (`prop:Kxx-attractive-nf`) -/

/-- For a degree-compatible admissible monomial order, `fpsStep m R` has globally attractive
normal forms with respect to `fpsMetricSpace σ K`. -/
theorem hasGloballyAttractiveNF_fpsStep {σ K : Type*} [Field K] {m : MonomialOrder σ}
    (hm : MonomialOrder.IsDegreeCompatible m) (R : Finset (MvPowerSeries σ K)) :
    @HasGloballyAttractiveNF (MvPowerSeries σ K) (fpsMetricSpace σ K) (fpsStep m R) := by
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  rw [hasGloballyAttractiveNF_iff_one_step]
  intro α hα f g hfg
  rw [fpsMetricSpace_dist, fpsMetricSpace_dist]
  by_cases hgα : g = α
  · subst hgα
    rw [fpsDist_self]
    exact fpsDist_nonneg f g
  · obtain ⟨M, hM, s, hs, q, hMq, hgeq⟩ := hfg
    have hfα : f ≠ α := by
      intro heq
      subst heq
      exact (isNormalForm_fpsStep_iff.mp hα) M hM s hs q hMq
    have hle_M : leadingMonomial m (f - α) ≼[m] M := by
      by_contra hlt
      push Not at hlt
      have h0 : MvPowerSeries.coeff M (f - α) = 0 := coeff_eq_zero_of_lt_leadingMonomial hlt
      rw [map_sub, sub_eq_zero] at h0
      have hMα : M ∈ fpsSupport α := by
        rw [mem_fpsSupport_iff, ← h0]
        exact mem_fpsSupport_iff.mp hM
      exact (isNormalForm_fpsStep_iff.mp hα) M hMα s hs q hMq
    have hle_lm : leadingMonomial m (f - α) ≼[m] leadingMonomial m (g - α) := by
      apply le_leadingMonomial_of_forall_coeff_eq_zero (sub_ne_zero.mpr hgα)
      intro d hd
      have hdM : d ≺[m] M := lt_of_lt_of_le hd hle_M
      have hdg : MvPowerSeries.coeff d g = MvPowerSeries.coeff d f :=
        coeff_lt_of_fpsStep hMq hgeq hdM
      have hdfα : MvPowerSeries.coeff d (f - α) = 0 := coeff_eq_zero_of_lt_leadingMonomial hd
      rw [map_sub, hdg, ← map_sub, hdfα]
    have hdeg : (leadingMonomial m (f - α)).degree ≤ (leadingMonomial m (g - α)).degree :=
      hm.degree_le_of_le hle_lm
    rw [fpsDist_eq_pow_degree_leadingMonomial hm hgα,
      fpsDist_eq_pow_degree_leadingMonomial hm hfα]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hdeg)

/-! ### Standard representations (`def:standard-rep`, `rmk:standard-rep-reducible`,
`prop:standard-rep-standard-basis`) -/

/-- A nonzero formal power series `f` admits a *standard representation* with respect to `m` and
`R` if `f = ∑ s ∈ R, q s * s` with no cancellation among the minimum leading monomials of the
nonzero terms `q s * s`. -/
def HasStandardRep {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (R : Finset (MvPowerSeries σ K)) (f : MvPowerSeries σ K) : Prop :=
  f ≠ 0 ∧
    ∃ q : MvPowerSeries σ K → MvPowerSeries σ K,
      f = (∑ s ∈ R, q s * s) ∧
        (∃ s₀ ∈ R, q s₀ ≠ 0 ∧ leadingMonomial m (q s₀ * s₀) = leadingMonomial m f) ∧
        ∀ s ∈ R, q s ≠ 0 → leadingMonomial m f ≼[m] leadingMonomial m (q s * s)

/-- Definitional unfolding of `HasStandardRep`. -/
theorem hasStandardRep_def {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (R : Finset (MvPowerSeries σ K)) :
    HasStandardRep m R = fun f ↦ f ≠ 0 ∧
      ∃ q : MvPowerSeries σ K → MvPowerSeries σ K,
        f = (∑ s ∈ R, q s * s) ∧
          (∃ s₀ ∈ R, q s₀ ≠ 0 ∧ leadingMonomial m (q s₀ * s₀) = leadingMonomial m f) ∧
          ∀ s ∈ R, q s ≠ 0 → leadingMonomial m f ≼[m] leadingMonomial m (q s * s) := by
  rfl

/-- Characterization of `HasStandardRep`. -/
theorem hasStandardRep_iff {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R : Finset (MvPowerSeries σ K)} {f : MvPowerSeries σ K} :
    HasStandardRep m R f ↔
      f ≠ 0 ∧
        ∃ q : MvPowerSeries σ K → MvPowerSeries σ K,
          f = (∑ s ∈ R, q s * s) ∧
            (∃ s₀ ∈ R, q s₀ ≠ 0 ∧ leadingMonomial m (q s₀ * s₀) = leadingMonomial m f) ∧
            ∀ s ∈ R, q s ≠ 0 → leadingMonomial m f ≼[m] leadingMonomial m (q s * s) := by
  rfl

/-- Any formal power series admitting a standard representation with respect to `R` belongs to the
ideal generated by `R`. -/
theorem HasStandardRep.mem_ideal {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R : Finset (MvPowerSeries σ K)} {f : MvPowerSeries σ K} (hf : HasStandardRep m R f) :
    f ∈ Ideal.span (R : Set (MvPowerSeries σ K)) := by
  obtain ⟨_, q, hsum, _, _⟩ := hasStandardRep_iff.mp hf
  rw [hsum]
  exact Finset.sum_induction _ (· ∈ Ideal.span (R : Set (MvPowerSeries σ K)))
    (fun _ _ ha hb ↦ Ideal.add_mem _ ha hb) (Ideal.zero_mem _)
    fun s hs ↦ Ideal.mul_mem_left _ (q s) (Ideal.subset_span hs)

/-- Any formal power series admitting a standard representation with respect to nonzero rules `R`
is reducible (not a normal form) for `fpsStep m R`. -/
theorem HasStandardRep.not_isNormalForm {σ K : Type*} [Field K] {m : MonomialOrder σ}
    {R : Finset (MvPowerSeries σ K)} (hR : ∀ s ∈ R, s ≠ 0) {f : MvPowerSeries σ K}
    (hf : HasStandardRep m R f) : ¬ Relation.IsNormalForm (fpsStep m R) f := by
  obtain ⟨hf0, q, _, ⟨s₀, hs₀, hq₀, hlm⟩, _⟩ := hasStandardRep_iff.mp hf
  intro hnf
  have hmul : leadingMonomial m (q s₀ * s₀) = leadingMonomial m (q s₀) + leadingMonomial m s₀ :=
    leadingMonomial_mul m hq₀ (hR s₀ hs₀)
  have hlm_f : leadingMonomial m f = leadingMonomial m (q s₀) + leadingMonomial m s₀ :=
    hlm.symm.trans hmul
  exact (isNormalForm_fpsStep_iff.mp hnf) (leadingMonomial m f)
    (leadingMonomial_mem_fpsSupport hf0) s₀ hs₀ (leadingMonomial m (q s₀)) hlm_f

private noncomputable def cofactorSeq {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (h : ℕ → MvPowerSeries σ K) (M : ℕ → σ →₀ ℕ) (s : ℕ → MvPowerSeries σ K)
    (qMon : ℕ → σ →₀ ℕ) : ℕ → MvPowerSeries σ K → MvPowerSeries σ K
  | 0, _ => 0
  | k + 1, r =>
    @ite _ (h (k + 1) ≠ h k) (Classical.propDecidable _)
      (@ite _ (r = s k) (Classical.propDecidable _)
        (cofactorSeq m h M s qMon k r +
          (MvPowerSeries.coeff (M k) (h k) / leadingCoeff m (s k)) •
            MvPowerSeries.monomial (qMon k) 1)
        (cofactorSeq m h M s qMon k r))
      (cofactorSeq m h M s qMon k r)

private lemma cofactorSeq_zero {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (h : ℕ → MvPowerSeries σ K) (M : ℕ → σ →₀ ℕ) (s : ℕ → MvPowerSeries σ K)
    (qMon : ℕ → σ →₀ ℕ) (r : MvPowerSeries σ K) :
    cofactorSeq m h M s qMon 0 r = 0 :=
  rfl

private lemma cofactorSeq_succ_of_eq {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (h : ℕ → MvPowerSeries σ K) (M : ℕ → σ →₀ ℕ) (s : ℕ → MvPowerSeries σ K)
    (qMon : ℕ → σ →₀ ℕ) {k : ℕ} (heq : h (k + 1) = h k) (r : MvPowerSeries σ K) :
    cofactorSeq m h M s qMon (k + 1) r = cofactorSeq m h M s qMon k r := by
  dsimp only [cofactorSeq]
  exact @ite_eq_right_iff _ (h (k + 1) ≠ h k) (Classical.propDecidable _) _ _ |>.mpr
    fun hne ↦ absurd heq hne

private lemma cofactorSeq_succ_of_ne_eq {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (h : ℕ → MvPowerSeries σ K) (M : ℕ → σ →₀ ℕ) (s : ℕ → MvPowerSeries σ K)
    (qMon : ℕ → σ →₀ ℕ) {k : ℕ} (hne : h (k + 1) ≠ h k) {r : MvPowerSeries σ K}
    (hrs : r = s k) :
    cofactorSeq m h M s qMon (k + 1) r = cofactorSeq m h M s qMon k r +
      (MvPowerSeries.coeff (M k) (h k) / leadingCoeff m (s k)) •
        MvPowerSeries.monomial (qMon k) 1 := by
  dsimp only [cofactorSeq]
  rw [@ite_eq_left_iff _ (h (k + 1) ≠ h k) (Classical.propDecidable _) _ _ |>.mpr
    fun hnot ↦ absurd hne hnot]
  exact @ite_eq_left_iff _ (r = s k) (Classical.propDecidable _) _ _ |>.mpr
    fun hnot ↦ absurd hrs hnot

private lemma cofactorSeq_succ_of_ne_ne {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (h : ℕ → MvPowerSeries σ K) (M : ℕ → σ →₀ ℕ) (s : ℕ → MvPowerSeries σ K)
    (qMon : ℕ → σ →₀ ℕ) {k : ℕ} (hne : h (k + 1) ≠ h k) {r : MvPowerSeries σ K}
    (hrs : r ≠ s k) :
    cofactorSeq m h M s qMon (k + 1) r = cofactorSeq m h M s qMon k r := by
  dsimp only [cofactorSeq]
  rw [@ite_eq_left_iff _ (h (k + 1) ≠ h k) (Classical.propDecidable _) _ _ |>.mpr
    fun hnot ↦ absurd hne hnot]
  exact @ite_eq_right_iff _ (r = s k) (Classical.propDecidable _) _ _ |>.mpr
    fun heq ↦ absurd heq hrs

/-- For finitely many indeterminates, a degree-compatible admissible monomial order, and nonzero
rewrite rules, every nonzero formal power series reducing to `0` via `fpsChainsRew` admits a
standard representation. -/
theorem hasStandardRep_of_fpsChainsRew_zero {σ K : Type*} [Field K] [Finite σ]
    {m : MonomialOrder σ} (hm : MonomialOrder.IsDegreeCompatible m)
    {R : Finset (MvPowerSeries σ K)} (hR : ∀ s ∈ R, s ≠ 0) {f : MvPowerSeries σ K}
    (hf : f ≠ 0) (hrew : fpsChainsRew m R f 0) : HasStandardRep m R f := by
  classical
  let _ : MetricSpace (MvPowerSeries σ K) := fpsMetricSpace σ K
  have _ : CompleteSpace (MvPowerSeries σ K) := completeSpace_fpsMetricSpace
  have _ : IsTopologicalRing (MvPowerSeries σ K) := isTopologicalRing_fpsMetricSpace
  obtain ⟨h, h0, hstep, hlim⟩ := fpsChainsRew_iff.mp hrew
  obtain ⟨M, s, qMon, hspec⟩ := exists_stepData_of_forall_reflGen hstep
  have hbound := exists_forall_lt_of_forall_reflGen_fpsStep hm hR M s qMon hspec
  let q := cofactorSeq m h M s qMon
  have hq_zero : ∀ r, q 0 r = 0 := cofactorSeq_zero m h M s qMon
  have hq_eq : ∀ {k}, h (k + 1) = h k → ∀ r, q (k + 1) r = q k r :=
    fun heq r ↦ cofactorSeq_succ_of_eq m h M s qMon heq r
  have hq_ne_eq : ∀ {k}, h (k + 1) ≠ h k → ∀ {r}, r = s k → q (k + 1) r = q k r +
      (MvPowerSeries.coeff (M k) (h k) / leadingCoeff m (s k)) •
        MvPowerSeries.monomial (qMon k) 1 :=
    fun {_} hne {_} hrs ↦ cofactorSeq_succ_of_ne_eq m h M s qMon hne hrs
  have hq_ne_ne : ∀ {k}, h (k + 1) ≠ h k → ∀ {r}, r ≠ s k → q (k + 1) r = q k r :=
    fun {_} hne {_} hrs ↦ cofactorSeq_succ_of_ne_ne m h M s qMon hne hrs
  have hinv : ∀ k, f = h k + ∑ r ∈ R, q k r * r := by
    intro k
    induction k with
    | zero => simp [hq_zero, h0]
    | succ k ih =>
      by_cases hact : h (k + 1) ≠ h k
      · obtain ⟨_, hs_mem, _, hst⟩ := hspec k hact
        let term : MvPowerSeries σ K :=
          (MvPowerSeries.coeff (M k) (h k) / leadingCoeff m (s k)) •
            MvPowerSeries.monomial (qMon k) 1
        have hq_succ : ∀ r : MvPowerSeries σ K,
            q (k + 1) r * r = q k r * r + if r = s k then term * r else 0 := by
          intro r
          by_cases hrs : r = s k
          · simp only [hrs, ↓reduceIte]
            rw [hq_ne_eq hact (rfl : s k = s k), add_mul]
          · simp only [hrs, ↓reduceIte, add_zero]
            rw [hq_ne_ne hact hrs]
        have hsum_eq : ∑ r ∈ R, q (k + 1) r * r = (∑ r ∈ R, q k r * r) + term * s k := by
          simp only [hq_succ, Finset.sum_add_distrib, Finset.sum_ite_eq', hs_mem, ↓reduceIte]
        have hterm_mul : term * s k = h k - h (k + 1) := by
          dsimp only [term]
          rw [smul_mul_assoc, hst, sub_sub_cancel]
        rw [ih, hsum_eq, hterm_mul]
        abel
      · have heq : h (k + 1) = h k := not_not.mp hact
        simp_rw [heq, hq_eq heq]
        exact ih
  have hq_cauchy : ∀ r : MvPowerSeries σ K, CauchySeq (fun k ↦ q k r) := by
    intro r
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨D, hD⟩ := exists_two_pow_inv_lt ε hε
    let Dmax : ℕ := R.sup fun t ↦ (leadingMonomial m t).degree
    have hfin : {d : σ →₀ ℕ | d.degree ≤ D + Dmax}.Finite :=
      Finsupp.finite_of_degree_le (D + Dmax)
    let S : Finset (σ →₀ ℕ) := hfin.toFinset
    have hKd : ∀ d : σ →₀ ℕ, ∃ K : ℕ, ∀ k ≥ K, h (k + 1) ≠ h k → d ≺[m] M k := hbound
    choose Kd hKd using hKd
    let K : ℕ := S.sup Kd
    have hconst : ∀ k ≥ K, ∀ d : σ →₀ ℕ, d.degree ≤ D →
        MvPowerSeries.coeff d (q k r) = MvPowerSeries.coeff d (q K r) := by
      intro k hk d hd
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction j with
      | zero => rfl
      | succ j ih =>
        have hge : K + j ≥ K := Nat.le_add_right K j
        have hprev := ih hge
        rw [← Nat.add_assoc]
        by_cases hact : h (K + j + 1) ≠ h (K + j)
        · by_cases hrs : r = s (K + j)
          · obtain ⟨_, hs_mem, hMq, _⟩ := hspec (K + j) hact
            have hdeg_gt : D < (qMon (K + j)).degree := by
              have hlt_deg : D + Dmax < (M (K + j)).degree := by
                by_contra hle
                push Not at hle
                have hMS : M (K + j) ∈ S := (Set.Finite.mem_toFinset hfin).mpr hle
                have hk_ge : Kd (M (K + j)) ≤ K := Finset.le_sup hMS
                exact lt_irrefl _ (hKd (M (K + j)) (K + j) (hk_ge.trans hge) hact)
              have hM_deg : (M (K + j)).degree =
                  (qMon (K + j)).degree + (leadingMonomial m (s (K + j))).degree := by
                rw [hMq, map_add]
              have hs_le : (leadingMonomial m (s (K + j))).degree ≤ Dmax :=
                Finset.le_sup (f := fun t ↦ (leadingMonomial m t).degree) hs_mem
              omega
            have hd_ne : d ≠ qMon (K + j) := fun heq ↦ by
              rw [heq] at hd
              omega
            rw [hq_ne_eq hact hrs, map_add, map_smul, smul_eq_mul,
              MvPowerSeries.coeff_monomial_ne hd_ne, mul_zero, add_zero, hprev]
          · rw [hq_ne_ne hact hrs, hprev]
        · rw [hq_eq (not_not.mp hact) r, hprev]
    refine ⟨K, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
    have hlt : fpsDist (q k₁ r) (q k₂ r) < ((2 : ℝ) ^ D)⁻¹ := by
      rw [fpsDist_lt_pow_inv_iff_coeff]
      intro d hd
      rw [hconst k₁ hk₁ d hd, hconst k₂ hk₂ d hd]
    rw [fpsMetricSpace_dist]
    exact lt_trans hlt hD
  have hq_conv : ∀ r : MvPowerSeries σ K, ∃ L : MvPowerSeries σ K,
      Filter.Tendsto (fun k ↦ q k r) Filter.atTop (𝓝 L) := fun r ↦
    cauchySeq_tendsto_of_complete (hq_cauchy r)
  let qInf : MvPowerSeries σ K → MvPowerSeries σ K := fun r ↦ Classical.choose (hq_conv r)
  have hqInf : ∀ r, Filter.Tendsto (fun k ↦ q k r) Filter.atTop (𝓝 (qInf r)) := fun r ↦
    Classical.choose_spec (hq_conv r)
  have hsum_lim : f = ∑ r ∈ R, qInf r * r := by
    have hsum_tendsto : Filter.Tendsto (fun k ↦ ∑ r ∈ R, q k r * r) Filter.atTop
        (𝓝 (∑ r ∈ R, qInf r * r)) := by
      suffices ∀ T : Finset (MvPowerSeries σ K),
          Filter.Tendsto (fun k ↦ ∑ r ∈ T, q k r * r) Filter.atTop
            (𝓝 (∑ r ∈ T, qInf r * r)) from this R
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        simpa [Finset.sum_insert ha] using ((hqInf a).mul tendsto_const_nhds).add ih
    have hlim_rhs : Filter.Tendsto (fun k ↦ h k + ∑ r ∈ R, q k r * r) Filter.atTop
        (𝓝 (0 + ∑ r ∈ R, qInf r * r)) :=
      hlim.add hsum_tendsto
    have hconst_lim : Filter.Tendsto (fun k ↦ h k + ∑ r ∈ R, q k r * r) Filter.atTop (𝓝 f) := by
      simp [← hinv]
    rw [tendsto_nhds_unique hconst_lim hlim_rhs, zero_add]
  let M₀ : σ →₀ ℕ := leadingMonomial m f
  have hbelow : ∀ k, (∀ d, d ≺[m] M₀ → MvPowerSeries.coeff d (h k) = 0) ∧
      ∀ r ∈ R, ∀ d, d ≺[m] M₀ → MvPowerSeries.coeff d (q k r * r) = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun d hd ↦ ?_, fun r _ d _ ↦ by simp [hq_zero]⟩
      rw [h0]
      exact coeff_eq_zero_of_lt_leadingMonomial hd
    | succ k ih =>
      obtain ⟨ih_h, ih_q⟩ := ih
      by_cases hact : h (k + 1) ≠ h k
      · obtain ⟨hMsupp, _, hMq, hst⟩ := hspec k hact
        have hM₀_le : M₀ ≼[m] M k := by
          by_contra hlt
          push Not at hlt
          exact (mem_fpsSupport_iff.mp hMsupp) (ih_h (M k) hlt)
        refine ⟨fun d hd ↦ ?_, fun r hr d hd ↦ ?_⟩
        · have hdMk : d ≺[m] M k := lt_of_lt_of_le hd hM₀_le
          rw [coeff_lt_of_fpsStep hMq hst hdMk, ih_h d hd]
        · by_cases hrs : r = s k
          · have hdMk : d ≺[m] M k := lt_of_lt_of_le hd hM₀_le
            have hmul0 : MvPowerSeries.coeff d (MvPowerSeries.monomial (qMon k) 1 * r) = 0 := by
              rw [hrs]
              exact coeff_monomial_mul_eq_zero_of_lt (hMq ▸ hdMk)
            rw [hq_ne_eq hact hrs, add_mul, map_add,
              smul_mul_assoc, map_smul, smul_eq_mul, hmul0, mul_zero, add_zero, ih_q r hr d hd]
          · rw [hq_ne_ne hact hrs, ih_q r hr d hd]
      · have heq : h (k + 1) = h k := not_not.mp hact
        refine ⟨fun d hd ↦ ?_, fun r hr d hd ↦ ?_⟩
        · rw [heq]
          exact ih_h d hd
        · rw [hq_eq heq r]
          exact ih_q r hr d hd
  have hbelow_inf : ∀ r ∈ R, ∀ d, d ≺[m] M₀ → MvPowerSeries.coeff d (qInf r * r) = 0 := by
    intro r hr d hd
    have hprod : Filter.Tendsto (fun k ↦ q k r * r) Filter.atTop (𝓝 (qInf r * r)) :=
      (hqInf r).mul tendsto_const_nhds
    obtain ⟨K, hK⟩ := (tendsto_fpsMetricSpace_iff_coeff.mp hprod) d
    rw [← hK K le_rfl, (hbelow K).2 r hr d hd]
  have hle_all : ∀ r ∈ R, qInf r ≠ 0 → M₀ ≼[m] leadingMonomial m (qInf r * r) := by
    intro r hr hqr
    have hmul_ne : qInf r * r ≠ 0 := mul_ne_zero hqr (hR r hr)
    exact le_leadingMonomial_of_forall_coeff_eq_zero hmul_ne (hbelow_inf r hr)
  have hex_zero : ∃ k, MvPowerSeries.coeff M₀ (h (k + 1)) = 0 := by
    obtain ⟨K, hK⟩ := (tendsto_fpsMetricSpace_iff_coeff.mp hlim) M₀
    have hK0 : MvPowerSeries.coeff M₀ (h K) = 0 := by
      rw [hK K le_rfl, map_zero]
    cases K with
    | zero =>
      exfalso
      rw [h0] at hK0
      exact (mem_fpsSupport_iff.mp (leadingMonomial_mem_fpsSupport hf)) hK0
    | succ k => exact ⟨k, hK0⟩
  let k₀ : ℕ := Nat.find hex_zero
  have hk₀_zero : MvPowerSeries.coeff M₀ (h (k₀ + 1)) = 0 := Nat.find_spec hex_zero
  have hk₀_ne : MvPowerSeries.coeff M₀ (h k₀) ≠ 0 := by
    cases hk₀ : k₀ with
    | zero =>
      rw [h0]
      exact mem_fpsSupport_iff.mp (leadingMonomial_mem_fpsSupport hf)
    | succ k' =>
      have hlt : k' < k₀ := by omega
      exact Nat.find_min hex_zero hlt
  have hact_k₀ : h (k₀ + 1) ≠ h k₀ := by
    intro heq
    apply hk₀_ne
    rw [← heq, hk₀_zero]
  obtain ⟨_, hs₀_mem, hMk₀_eq, _⟩ := hspec k₀ hact_k₀
  have hMk₀ : M k₀ = M₀ := by
    have hle : M₀ ≼[m] M k₀ := by
      by_contra hlt
      push Not at hlt
      exact (mem_fpsSupport_iff.mp (hspec k₀ hact_k₀).1) ((hbelow k₀).1 (M k₀) hlt)
    by_contra hne
    have hlt : M₀ ≺[m] M k₀ := lt_of_le_of_ne hle (fun hsyn ↦ hne (m.toSyn.injective hsyn).symm)
    have heq_coeff := coeff_lt_of_fpsStep hMk₀_eq (hspec k₀ hact_k₀).2.2.2 hlt
    rw [hk₀_zero] at heq_coeff
    exact hk₀_ne heq_coeff.symm
  have hzero_ge : ∀ k ≥ k₀ + 1, MvPowerSeries.coeff M₀ (h k) = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction j with
    | zero => exact hk₀_zero
    | succ j ih =>
      have hprev := ih (Nat.le_add_right _ _)
      rw [← Nat.add_assoc]
      by_cases hact : h (k₀ + 1 + j + 1) ≠ h (k₀ + 1 + j)
      · obtain ⟨hMsupp, _, hMq, hst⟩ := hspec (k₀ + 1 + j) hact
        have hMne : M (k₀ + 1 + j) ≠ M₀ := by
          intro heq
          apply mem_fpsSupport_iff.mp hMsupp
          rw [heq, hprev]
        have hle : M₀ ≼[m] M (k₀ + 1 + j) := by
          by_contra hlt
          push Not at hlt
          exact (mem_fpsSupport_iff.mp hMsupp) ((hbelow (k₀ + 1 + j)).1 _ hlt)
        have hlt : M₀ ≺[m] M (k₀ + 1 + j) :=
          lt_of_le_of_ne hle (fun hsyn ↦ hMne (m.toSyn.injective hsyn).symm)
        rw [coeff_lt_of_fpsStep hMq hst hlt, hprev]
      · push Not at hact
        rw [hact, hprev]
  have hM₀_lt_of_ne : ∀ k, k ≠ k₀ → h (k + 1) ≠ h k → M₀ ≺[m] M k := by
    intro k hkne hact
    obtain ⟨hMsupp, _, hMq, hst⟩ := hspec k hact
    have hle : M₀ ≼[m] M k := by
      by_contra hlt
      push Not at hlt
      exact (mem_fpsSupport_iff.mp hMsupp) ((hbelow k).1 (M k) hlt)
    have hMne : M k ≠ M₀ := by
      intro heq
      rcases lt_or_gt_of_ne hkne with hklt | hkgt
      · have hk_ne := Nat.find_min hex_zero hklt
        apply hk_ne
        rw [← heq]
        exact coeff_eq_zero_of_fpsStep (hR (s k) (hspec k hact).2.1) hMq hst
      · have h0k : MvPowerSeries.coeff M₀ (h k) = 0 := hzero_ge k hkgt
        apply mem_fpsSupport_iff.mp hMsupp
        rw [heq, h0k]
    exact lt_of_le_of_ne hle (fun hsyn ↦ hMne (m.toSyn.injective hsyn).symm)
  let s₀ : MvPowerSeries σ K := s k₀
  have hs₀_eq : s₀ = s k₀ := rfl
  have hbefore : MvPowerSeries.coeff M₀ (q k₀ s₀ * s₀) = 0 := by
    have hgen : ∀ k ≤ k₀, MvPowerSeries.coeff M₀ (q k s₀ * s₀) = 0 := by
      intro k hk
      induction k with
      | zero => simp [hq_zero]
      | succ k ih =>
        have hprev := ih (Nat.le_of_succ_le hk)
        by_cases hact : h (k + 1) ≠ h k
        · by_cases hrs : s₀ = s k
          · have hlt : M₀ ≺[m] M k := hM₀_lt_of_ne k (by omega) hact
            have hMq := (hspec k hact).2.2.1
            have hmul0 : MvPowerSeries.coeff M₀ (MvPowerSeries.monomial (qMon k) 1 * s₀) = 0 := by
              rw [hrs]
              exact coeff_monomial_mul_eq_zero_of_lt (hMq ▸ hlt)
            rw [hq_ne_eq hact hrs, add_mul, map_add,
              smul_mul_assoc, map_smul, smul_eq_mul, hmul0, mul_zero, add_zero, hprev]
          · rw [hq_ne_ne hact hrs, hprev]
        · rw [hq_eq (not_not.mp hact) s₀, hprev]
    exact hgen k₀ le_rfl
  have hat : MvPowerSeries.coeff M₀ (q (k₀ + 1) s₀ * s₀) = MvPowerSeries.coeff M₀ (h k₀) := by
    have hmul_eq : MvPowerSeries.coeff M₀ (MvPowerSeries.monomial (qMon k₀) 1 * s₀) =
        leadingCoeff m s₀ := by
      have hM₀_eq : M₀ = qMon k₀ + leadingMonomial m s₀ := hMk₀.symm.trans hMk₀_eq
      rw [hM₀_eq]
      exact coeff_add_monomial_mul_one m (qMon k₀) s₀
    have hlc : leadingCoeff m s₀ ≠ 0 := leadingCoeff_ne_zero_iff.mpr (hR s₀ hs₀_mem)
    rw [hq_ne_eq hact_k₀ hs₀_eq, add_mul, map_add, hbefore,
      zero_add, smul_mul_assoc, map_smul, smul_eq_mul, hmul_eq, hMk₀,
      div_mul_cancel₀ _ hlc]
  have hafter : ∀ k ≥ k₀ + 1, MvPowerSeries.coeff M₀ (q k s₀ * s₀) =
      MvPowerSeries.coeff M₀ (h k₀) := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction j with
    | zero => exact hat
    | succ j ih =>
      have hprev := ih (Nat.le_add_right _ _)
      rw [← Nat.add_assoc]
      by_cases hact : h (k₀ + 1 + j + 1) ≠ h (k₀ + 1 + j)
      · by_cases hrs : s₀ = s (k₀ + 1 + j)
        · have hlt : M₀ ≺[m] M (k₀ + 1 + j) := hM₀_lt_of_ne (k₀ + 1 + j) (by omega) hact
          have hMq := (hspec (k₀ + 1 + j) hact).2.2.1
          have hmul0 : MvPowerSeries.coeff M₀
              (MvPowerSeries.monomial (qMon (k₀ + 1 + j)) 1 * s₀) = 0 := by
            rw [hrs]
            exact coeff_monomial_mul_eq_zero_of_lt (hMq ▸ hlt)
          rw [hq_ne_eq hact hrs, add_mul, map_add,
            smul_mul_assoc, map_smul, smul_eq_mul, hmul0, mul_zero, add_zero, hprev]
        · rw [hq_ne_ne hact hrs, hprev]
      · rw [hq_eq (not_not.mp hact) s₀, hprev]
  have hcoeff_inf : MvPowerSeries.coeff M₀ (qInf s₀ * s₀) = MvPowerSeries.coeff M₀ (h k₀) := by
    have hprod : Filter.Tendsto (fun k ↦ q k s₀ * s₀) Filter.atTop (𝓝 (qInf s₀ * s₀)) :=
      (hqInf s₀).mul tendsto_const_nhds
    obtain ⟨K, hK⟩ := (tendsto_fpsMetricSpace_iff_coeff.mp hprod) M₀
    let K' := max K (k₀ + 1)
    rw [← hK K' (le_max_left _ _), hafter K' (le_max_right _ _)]
  have hprod_ne : qInf s₀ * s₀ ≠ 0 := by
    apply (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero _).mpr
    refine ⟨M₀, ?_⟩
    rw [hcoeff_inf]
    exact hk₀_ne
  have hqInf_ne : qInf s₀ ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hlm_s₀ : leadingMonomial m (qInf s₀ * s₀) = M₀ := by
    rw [leadingMonomial_eq_iff hprod_ne]
    refine ⟨?_, hbelow_inf s₀ hs₀_mem⟩
    rw [hcoeff_inf]
    exact hk₀_ne
  exact ⟨hf, qInf, hsum_lim, ⟨s₀, hs₀_mem, hqInf_ne, hlm_s₀⟩, hle_all⟩

end

end Papers.arxiv_2507_04045
