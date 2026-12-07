module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Arenas-Uribe, Hasan A. Poonawala,
   Jesse B. Hoagg, "Geometric Conditions for Lossless Convexification in Linear Optimal Control
   with Discrete-Valued Inputs: Real-Time Implementation for Spacecraft Rendezvous",
   arXiv:2511.07711 (v3), https://arxiv.org/abs/2511.07711v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07711.Defs
public import Papers.arxiv_2511_07711.PolytopeAndExamples
public import Papers.arxiv_2511_07711.EquivalenceAndNormality

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Tactic.Linter.Style

/-!
# Formalization Note Counterexamples and Joint Non-Vacuity Witness

This module formalizes:
1. **Explicit counterexamples** substantiating the four formalization notes in
   `Papers/arxiv_2511_07711/README.md` (`## Formalization Notes`) for
   `main.tex` (`arXiv:2511.07711v3`):
   - `erratum1_augmentedInputSetNonneg_ne`: the literal `[0, \bar{u}]` upper-bound interval in
     $\mathcal{U}_e$ (`main.tex` line 206, `augmentedInputSetNonneg`) excludes $(u, \psi(u))$
     whenever $\underline{u} < 0$, breaking Lemma 1 and Problem 2
     admissibility.
   - `erratum2_not_isMayerStronglyNormal_abnormal`: the literal $\mathbb{R}^{n+1} \setminus \{0\}$
     quantifier in Definition 1 (`main.tex:368`, `IsMayerStronglyNormal`) fails on
     abnormal costate directions $(p_0, p_{c0}) = (0, 1)$ whenever $\psi = 0$ and
     $|\mathcal{U}| \ge 2$.
   - `erratum3_pointwise_everywhere_extremePoint_fails`: the pointwise everywhere inclusion
     $u^*(t) \in \mathcal{U}$ on $[0, t_f]$ in Theorem 1 (`main.tex:420`) fails on
     zero-measure boundary/switching sets where an admissible relaxed control takes an interior
     convex-hull value without changing the trajectory or cost; the conclusion holds off a finite
     switching set $S \cup \{0, t_f\}$ and everywhere for the modified discrete control
     $u_{\mathrm{feas}}$.
   - `erratum4_minCost_conv_and_normality_fails`: defining
     $\underline{u} = \min_{u \in \mathcal{U}} \psi(u)$ rather than
     $\min_{u \in \mathrm{conv}(\mathcal{U})} \psi(u)$ (`main.tex:130, 133, 380`, Lemma 3)
     allows $\psi(u) < \underline{u}$ on
     $\mathrm{conv}(\mathcal{U})$ and breaks literal Lemma 3, since normal-extremal Mayer strong
     normality can hold on $\tilde{\mathcal{U}}_e$ while Lagrange strong normality fails on
     $\mathrm{conv}(\mathcal{U})$.
2. **Joint non-vacuity witness** (`joint_nonvacuity_harmonic_oscillator`): a concrete
   2-dimensional undamped harmonic oscillator ($n = 2, m = 1$) with ternary discrete input set
   $\mathcal{U} = \{-1, 0, 1\}$ (`boxInputSet 1 1`) and $\ell^1$ running cost $\psi(u) = \|u\|_1$,
   proving that all hypotheses of Theorem 1 (`cp_for_micp_pontryagin`) hold jointly on a
   non-degenerate domain instance with a nontrivial optimal trajectory.

## Source correspondence

- `main.tex` (`arXiv:2511.07711v3`), Section 2 (`main.tex:130, 133`), Section 3 (`main.tex:206`),
  and Section 4 (Definition 1, Lemma 2, Lemma 3, Theorem 1; `main.tex:368, 374, 380, 420`).
-/

public section

namespace Papers.arxiv_2511_07711

open Set Finset
open scoped Matrix

/-! ### 1. Counterexamples for Source Discrepancies -/

section SourceErrataCounterexamples

/-- Helper constructor embedding a scalar $x \in \mathbb{R}$ into $\mathbb{R}^1$. -/
@[nolint defsWithUnderscore]
noncomputable def vec1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ x

@[simp]
private lemma vec1_apply (x : ℝ) (i : Fin 1) : vec1 x i = x := rfl

private lemma vec1_inj {x y : ℝ} (h : vec1 x = vec1 y) : x = y :=
  congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h

/-- Binary discrete input set $\mathcal{U} = \{-1, 1\} \subset \mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def bipolarFinset1 : Finset (EuclideanSpace ℝ (Fin 1)) :=
  {vec1 (-1), vec1 1}

/-- Nonemptiness witness for `bipolarFinset1`. -/
lemma bipolarFinset1_nonempty : bipolarFinset1.Nonempty :=
  ⟨vec1 (-1), by simp [bipolarFinset1]⟩

/-- Linear coordinate cost $\psi(u) = u_1$ on $\mathbb{R}^1$. -/
@[nolint defsWithUnderscore]
noncomputable def coord0Fun (u : EuclideanSpace ℝ (Fin 1)) : ℝ := u 0

/-- **Erratum 1 counterexample (`main.tex` line 206)**: for $\mathcal{U} = \{-1, 1\} \subset
\mathbb{R}$ and $\psi(u) = u_1$, we have $\underline{u} = -1 < 0$. The point $(-1, \psi(-1)) =
(-1, -1)$ lies in the corrected augmented set `augmentedInputSet` ($[\underline{u}, \bar{u}] =
[-1, 1]$), whereas it does not lie in the literal source set `augmentedInputSetNonneg`
($[0, \bar{u}] = [0, 1]$). -/
theorem erratum1_augmentedInputSetNonneg_ne :
    (vec1 (-1), coord0Fun (vec1 (-1))) ∈
      augmentedInputSet bipolarFinset1 bipolarFinset1_nonempty coord0Fun ∧
    (vec1 (-1), coord0Fun (vec1 (-1))) ∉
      augmentedInputSetNonneg bipolarFinset1 bipolarFinset1_nonempty coord0Fun ∧
    augmentedInputSetNonneg bipolarFinset1 bipolarFinset1_nonempty coord0Fun ≠
      augmentedInputSet bipolarFinset1 bipolarFinset1_nonempty coord0Fun := by
  have hmem_U : vec1 (-1) ∈ bipolarFinset1 := by simp [bipolarFinset1]
  have hgood : (vec1 (-1), coord0Fun (vec1 (-1))) ∈
      augmentedInputSet bipolarFinset1 bipolarFinset1_nonempty coord0Fun :=
    graph_mem_augmentedInputSet bipolarFinset1_nonempty coord0Fun hmem_U
  have hbad : (vec1 (-1), coord0Fun (vec1 (-1))) ∉
      augmentedInputSetNonneg bipolarFinset1 bipolarFinset1_nonempty coord0Fun := by
    rw [mem_augmentedInputSetNonneg_iff]
    intro h
    have h0 : (0 : ℝ) ≤ -1 := by simpa [coord0Fun, vec1] using h.2.1
    linarith
  exact ⟨hgood, hbad, fun h_eq ↦ hbad (h_eq ▸ hgood)⟩

/-- **Erratum 2 counterexample**: when $\psi = 0$ and
$\mathcal{U} = \{-1, 1\}$, taking the abnormal initial costate $(p_0, p_{c0}) = (0, 1) \neq 0$
gives $p(t) \equiv 0$ and $p_c(t) \equiv 1$, so $H_2 = \mu$ is minimized simultaneously at
$(-1, 0) \neq (1, 0)$ for every $t \in [0, 1]$. Thus literal `IsMayerStronglyNormal` fails even
on a controllable linear system. -/
theorem erratum2_not_isMayerStronglyNormal_abnormal :
    ¬ IsMayerStronglyNormal
      (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      1
      (relaxedAugmentedSet bipolarFinset1 bipolarFinset1_nonempty 0) := by
  intro hnorm
  have hadj0 : IsLtvAdjoint (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) 1 (fun _ ↦ 0) :=
    ⟨continuousOn_const, fun t _ ↦ by
      have hz : HasDerivAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) 0 t :=
        hasDerivAt_const t 0
      convert hz using 1
      simp⟩
  have haug0 : IsAugmentedLtvAdjoint
      (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) 1 (fun _ ↦ 0) (fun _ ↦ 1) :=
    ⟨hadj0, continuousOn_const, fun t _ ↦ hasDerivAt_const t (1 : ℝ)⟩
  obtain ⟨S, hS⟩ := hnorm (0 : EuclideanSpace ℝ (Fin 1)) (1 : ℝ)
    (by simp) (fun _ ↦ 0) (fun _ ↦ 1) haug0 rfl rfl
  have hfin : ((Set.Icc (0 : ℝ) 1) \ (S : Set ℝ)).Infinite :=
    (Set.Icc_infinite zero_lt_one).sdiff S.finite_toSet
  obtain ⟨t, ht⟩ := hfin.nonempty
  obtain ⟨uhat, _, _, huniq⟩ := hS t ht
  have hmem_neg : (vec1 (-1), (0 : ℝ)) ∈
      relaxedAugmentedSet bipolarFinset1 bipolarFinset1_nonempty 0 := by
    rw [mem_relaxedAugmentedSet_iff]
    refine ⟨subset_convexHull ℝ _ (by simp [bipolarFinset1]), ?_, ?_, le_rfl⟩
    · simp [minCost_def, bipolarFinset1]
    · simp [maxCost_def, bipolarFinset1]
  have hmem_pos : (vec1 1, (0 : ℝ)) ∈
      relaxedAugmentedSet bipolarFinset1 bipolarFinset1_nonempty 0 := by
    rw [mem_relaxedAugmentedSet_iff]
    refine ⟨subset_convexHull ℝ _ (by simp [bipolarFinset1]), ?_, ?_, le_rfl⟩
    · simp [minCost_def, bipolarFinset1]
    · simp [maxCost_def, bipolarFinset1]
  have hmin_neg : IsMinOn
      (fun w : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        inner ℝ (0 : EuclideanSpace ℝ (Fin 1))
          (WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ w.1.ofLp)) + (1 : ℝ) * w.2)
      (relaxedAugmentedSet bipolarFinset1 bipolarFinset1_nonempty 0)
      (vec1 (-1), (0 : ℝ)) := by
    intro w hw
    rw [mem_relaxedAugmentedSet_iff] at hw
    change inner ℝ (0 : EuclideanSpace ℝ (Fin 1))
        (WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (vec1 (-1)).ofLp)) + (1 : ℝ) * 0 ≤
      inner ℝ (0 : EuclideanSpace ℝ (Fin 1))
        (WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ w.1.ofLp)) + (1 : ℝ) * w.2
    simp only [inner_zero_left, zero_add, one_mul]
    exact hw.2.2.2
  have hmin_pos : IsMinOn
      (fun w : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        inner ℝ (0 : EuclideanSpace ℝ (Fin 1))
          (WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ w.1.ofLp)) + (1 : ℝ) * w.2)
      (relaxedAugmentedSet bipolarFinset1 bipolarFinset1_nonempty 0)
      (vec1 1, (0 : ℝ)) := by
    intro w hw
    rw [mem_relaxedAugmentedSet_iff] at hw
    change inner ℝ (0 : EuclideanSpace ℝ (Fin 1))
        (WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (vec1 1).ofLp)) + (1 : ℝ) * 0 ≤
      inner ℝ (0 : EuclideanSpace ℝ (Fin 1))
        (WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ w.1.ofLp)) + (1 : ℝ) * w.2
    simp only [inner_zero_left, zero_add, one_mul]
    exact hw.2.2.2
  have heq1 := huniq (vec1 (-1), (0 : ℝ)) hmem_neg hmin_neg
  have heq2 := huniq (vec1 1, (0 : ℝ)) hmem_pos hmin_pos
  have h12 : vec1 (-1) = vec1 1 := congrArg Prod.fst (heq1.trans heq2.symm)
  have : (-1 : ℝ) = 1 := vec1_inj h12
  linarith

/-- **Erratum 3 counterexample**: an admissible normal Pontryagin
extremal $(x^*, x_c^*, u^*, \mu^*)$ of `prob:CP_Mayer` can take an interior value
$u^*(0) = 0 \notin \mathcal{U} = \{-1, 1\}$ at an isolated point $t = 0 \in [0, 1]$ while agreeing
with the discrete minimizer $u_{\mathrm{feas}}(t) \equiv -1 \in \mathcal{U}$ on $(0, 1]$. Thus
$u^*(t) \in \mathcal{U}$ holds off a finite set $S \cup \{0, t_f\}$ (and everywhere for
$u_{\mathrm{feas}}$), rather than pointwise everywhere for $u^*$. -/
theorem erratum3_pointwise_everywhere_extremePoint_fails :
    ∃ (xStar : ℝ → EuclideanSpace ℝ (Fin 1)) (xcStar : ℝ → ℝ)
      (uStar : ℝ → EuclideanSpace ℝ (Fin 1)) (μStar : ℝ → ℝ)
      (p : ℝ → EuclideanSpace ℝ (Fin 1)),
      IsMayerCpAdmissible
        (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        bipolarFinset1 bipolarFinset1_nonempty 0 1
        (vec1 0) (vec1 (-1)) xStar xcStar uStar μStar ∧
      IsLtvAdjoint (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) 1 p ∧
      p 0 ≠ 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        IsMinOn (fun uhat ↦
            mayerHamiltonian
              (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
              (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
              t (WithLp.toLp 2 (xStar t, xcStar t))
              (WithLp.toLp 2 (p t, (1 : ℝ))) uhat)
          (relaxedAugmentedSet bipolarFinset1 bipolarFinset1_nonempty 0)
          (uStar t, μStar t)) ∧
      uStar 0 ∉ (bipolarFinset1 : Set (EuclideanSpace ℝ (Fin 1))) := by
  let xStar : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ vec1 (-t)
  let xcStar : ℝ → ℝ := fun _ ↦ 0
  let uStar : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if t = 0 then vec1 0 else vec1 (-1)
  let μStar : ℝ → ℝ := fun _ ↦ 0
  let p : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 1
  let toLp1 : (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toLinearMap.toContinuousLinearMap
  let toLpCLM : (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 1) × ℝ)).symm.toLinearMap.toContinuousLinearMap
  refine ⟨xStar, xcStar, uStar, μStar, p, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isMayerCpAdmissible_iff, Dynamics.isPiecewiseAdmissibleProcess_iff]
    refine ⟨⟨?_, ?_, ?_, ?_, intervalIntegrable_const, {0}, ?_⟩, ?_⟩
    · apply congrArg (WithLp.toLp 2)
      ext <;> simp [xStar, xcStar, vec1]
    · have hx_c : Continuous xStar :=
        toLp1.continuous.comp (continuous_pi fun _ ↦ continuous_neg)
      exact (toLpCLM.continuous.comp (hx_c.prodMk continuous_const)).continuousOn
    · intro t _
      rw [mem_relaxedAugmentedSet_iff]
      refine ⟨?_, ?_, ?_, le_rfl⟩
      · dsimp only [uStar]
        split_ifs with ht0
        · rw [mem_convexHull_iff_exists_fintype]
          refine ⟨Fin 2, inferInstance, ![1 / 2, 1 / 2], ![vec1 (-1), vec1 1], ?_, ?_, ?_, ?_⟩
          · intro j; fin_cases j <;> norm_num
          · norm_num [Fin.sum_univ_two]
          · intro j; fin_cases j <;> simp [bipolarFinset1]
          · ext i; fin_cases i; simp [Fin.sum_univ_two, vec1]
        · exact subset_convexHull ℝ _ (by simp [bipolarFinset1])
      · simp [minCost_def, μStar]
      · simp [maxCost_def, μStar]
    · have hconst_int : IntervalIntegrable
          (fun _ : ℝ ↦ WithLp.toLp 2 (vec1 (-1), (0 : ℝ))) MeasureTheory.volume 0 1 :=
        intervalIntegrable_const
      refine hconst_int.congr_ae ?_
      rw [Set.uIoc_of_le zero_le_one, Filter.EventuallyEq,
        MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with t htIoc
      have ht0 : t ≠ 0 := ne_of_gt htIoc.1
      apply congrArg (WithLp.toLp 2)
      ext <;> simp [uStar, μStar, ht0, vec1]
    · intro t ht
      have ht0 : t ≠ 0 := ne_of_gt ht.1.1
      have hpi : HasDerivAt (fun s : ℝ ↦ fun _ : Fin 1 ↦ -s) (fun _ : Fin 1 ↦ (-1 : ℝ)) t :=
        hasDerivAt_pi.mpr fun _ ↦ (hasDerivAt_id t).neg
      have hx_d : HasDerivAt xStar (vec1 (-1)) t :=
        (toLp1.hasFDerivAt (x := _)).comp_hasDerivAt t hpi
      have hpair : HasDerivAt (fun s ↦ (xStar s, xcStar s)) (vec1 (-1), (0 : ℝ)) t :=
        hx_d.prodMk (hasDerivAt_const t (0 : ℝ))
      have hcomp := (toLpCLM.hasFDerivAt (x := (xStar t, xcStar t))).comp_hasDerivAt t hpair
      convert hcomp using 1
      · rfl
      · dsimp only [toLpCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_toContinuousLinearMap',
          LinearEquiv.coe_coe, WithLp.linearEquiv_symm_apply]
        apply congrArg (WithLp.toLp 2)
        ext <;> simp [uStar, μStar, ht0, vec1]
    · ext i; fin_cases i; simp [xStar, vec1]
  · refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
    have hz : HasDerivAt p 0 t := hasDerivAt_const t (vec1 1)
    convert hz using 1
    simp
  · intro h
    have : (1 : ℝ) = 0 := vec1_inj h
    norm_num at this
  · intro t ht w hw
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    rw [mem_relaxedAugmentedSet_iff] at hw
    have hw_hull : w.1 ∈ convexHull ℝ (bipolarFinset1 : Set (EuclideanSpace ℝ (Fin 1))) := hw.1
    rw [mem_convexHull_iff_exists_fintype] at hw_hull
    obtain ⟨ι, _, ww, xw, hw_nonneg, hw_sum, hw_mem, hw_eq⟩ := hw_hull
    have hw0_ge : -1 ≤ w.1 0 := by
      have hsum : ∑ i, ww i * (xw i 0) = w.1 0 := by
        simpa [PiLp.toLp_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hw_eq
      rw [← hsum, ← hw_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hw_mem i
      simp only [Finset.mem_coe, bipolarFinset1, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hi | hi
      · rw [hi]; simp [vec1]
      · rw [hi]; simp [vec1]; nlinarith [hw_nonneg i]
    have hμ_ge : 0 ≤ w.2 := by
      have hmin0 : minCost bipolarFinset1 bipolarFinset1_nonempty 0 = 0 := by
        simp [minCost_def]
      linarith [hw.2.1]
    change mayerHamiltonian
        (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        t (WithLp.toLp 2 (xStar t, xcStar t)) (WithLp.toLp 2 (p t, (1 : ℝ)))
        (uStar t, μStar t) ≤
      mayerHamiltonian
        (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
        (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        t (WithLp.toLp 2 (xStar t, xcStar t)) (WithLp.toLp 2 (p t, (1 : ℝ))) w
    rw [mayerHamiltonian_split, mayerHamiltonian_split]
    simp only [uStar, ht0, ↓reduceIte, μStar, p, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.mulVec, dotProduct, Matrix.one_apply, ↓reduceIte, one_mul, vec1]
    linarith
  · simp only [uStar, ↓reduceIte, Finset.mem_coe, bipolarFinset1, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor <;> intro h <;>
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h <;>
      simp [vec1] at h0

private lemma bipolarFinset1_hull_iff (u : EuclideanSpace ℝ (Fin 1)) :
    u ∈ convexHull ℝ (bipolarFinset1 : Set (EuclideanSpace ℝ (Fin 1))) ↔
      -1 ≤ u 0 ∧ u 0 ≤ 1 := by
  constructor
  · intro hu
    rw [mem_convexHull_iff_exists_fintype] at hu
    obtain ⟨ι, _, ww, xw, hw_nonneg, hw_sum, hw_mem, hw_eq⟩ := hu
    have hsum : ∑ i, ww i * (xw i 0) = u 0 := by
      simpa [PiLp.toLp_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hw_eq
    have hbounds : ∀ i : ι, -1 ≤ xw i 0 ∧ xw i 0 ≤ 1 := by
      intro i
      have hi := hw_mem i
      simp only [Finset.mem_coe, bipolarFinset1, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hi | hi <;> simp [hi, vec1]
    refine ⟨?_, ?_⟩
    · rw [← hsum, ← hw_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hw_nonneg i, (hbounds i).1]
    · rw [← hsum, ← hw_sum]
      exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hw_nonneg i, (hbounds i).2]
  · rintro ⟨hge, hle⟩
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨Fin 2, inferInstance, ![(1 - u 0) / 2, (1 + u 0) / 2], ![vec1 (-1), vec1 1],
      ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp <;> linarith
    · simp [Fin.sum_univ_two]; ring
    · intro j; fin_cases j <;> simp [bipolarFinset1]
    · ext i; fin_cases i; simp [Fin.sum_univ_two, vec1]; ring

private lemma minCost_bipolarFinset1_l1 :
    minCost bipolarFinset1 bipolarFinset1_nonempty l1Norm = 1 := by
  have hne_sing : ({vec1 1} : Finset (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    Finset.singleton_nonempty _
  change Finset.inf' {vec1 (-1), vec1 1} bipolarFinset1_nonempty l1Norm = 1
  rw [Finset.inf'_insert hne_sing, Finset.inf'_singleton]
  simp [EuclideanSpace.l1Norm_def, vec1]

private lemma maxCost_bipolarFinset1_l1 :
    maxCost bipolarFinset1 bipolarFinset1_nonempty l1Norm = 1 := by
  have hne_sing : ({vec1 1} : Finset (EuclideanSpace ℝ (Fin 1))).Nonempty :=
    Finset.singleton_nonempty _
  change Finset.sup' {vec1 (-1), vec1 1} bipolarFinset1_nonempty l1Norm = 1
  rw [Finset.sup'_insert hne_sing, Finset.sup'_singleton]
  simp [EuclideanSpace.l1Norm_def, vec1]

private lemma mem_relaxedAugmentedSet_bipolarFinset1_l1_iff
    (w : EuclideanSpace ℝ (Fin 1) × ℝ) :
    w ∈ relaxedAugmentedSet bipolarFinset1 bipolarFinset1_nonempty l1Norm ↔
      (-1 ≤ w.1 0 ∧ w.1 0 ≤ 1) ∧ w.2 = 1 := by
  rw [mem_relaxedAugmentedSet_iff, bipolarFinset1_hull_iff,
    minCost_bipolarFinset1_l1, maxCost_bipolarFinset1_l1]
  constructor
  · rintro ⟨hb, hge1, hle1, _⟩
    exact ⟨hb, le_antisymm hle1 hge1⟩
  · rintro ⟨hb, hw2⟩
    rw [hw2]
    refine ⟨hb, le_rfl, le_rfl, ?_⟩
    simp only [EuclideanSpace.l1Norm_def, Fin.sum_univ_one]
    exact abs_le.mpr hb

private lemma erratum4_mayer_normal_extremal :
    IsMayerNormalExtremalStronglyNormal
      (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      1
      (relaxedAugmentedSet bipolarFinset1 bipolarFinset1_nonempty l1Norm) := by
  intro p₀ hp₀ p hadj hp_init
  have hp_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, p t = p₀ := by
    intro t ht
    rw [← hp_init]
    refine constant_of_has_deriv_right_zero hadj.1 (fun s hs ↦ ?_) t ht
    have hds := (hadj.2 s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt (s := Set.Ici s)
    convert hds using 1
    simp
  have hp₀0 : p₀ 0 ≠ 0 := by
    intro h0
    apply hp₀
    ext i; fin_cases i; exact h0
  refine ⟨∅, fun t ht ↦ ?_⟩
  have hpt : p t = p₀ := hp_const t ht.1
  have hobj : ∀ w : EuclideanSpace ℝ (Fin 1) × ℝ,
      inner ℝ (p t) (WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ w.1.ofLp)) + w.2 =
        p₀ 0 * w.1 0 + w.2 := by
    intro w
    rw [hpt]
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rcases lt_or_gt_of_ne hp₀0 with hneg | hpos
  · refine ⟨(vec1 1, 1), ?_, ?_, ?_⟩
    · rw [mem_relaxedAugmentedSet_bipolarFinset1_l1_iff]
      simp [vec1]
    · rw [isMinOn_iff]
      intro w hw
      rw [mem_relaxedAugmentedSet_bipolarFinset1_l1_iff] at hw
      rw [hobj (vec1 1, 1), hobj w]
      simp only [vec1_apply]
      nlinarith [hw.1.2, hw.2]
    · intro w hw hmin
      have hle := isMinOn_iff.mp hmin (vec1 1, 1)
        ((mem_relaxedAugmentedSet_bipolarFinset1_l1_iff (vec1 1, 1)).mpr (by simp [vec1]))
      rw [mem_relaxedAugmentedSet_bipolarFinset1_l1_iff] at hw
      rw [hobj (vec1 1, 1), hobj w] at hle
      simp only [vec1_apply] at hle
      have hw1 : w.1 0 = 1 := by nlinarith [hw.1.2, hw.2]
      ext i
      · fin_cases i; exact hw1
      · exact hw.2
  · refine ⟨(vec1 (-1), 1), ?_, ?_, ?_⟩
    · rw [mem_relaxedAugmentedSet_bipolarFinset1_l1_iff]
      simp [vec1]
    · rw [isMinOn_iff]
      intro w hw
      rw [mem_relaxedAugmentedSet_bipolarFinset1_l1_iff] at hw
      rw [hobj (vec1 (-1), 1), hobj w]
      simp only [vec1_apply]
      nlinarith [hw.1.1, hw.2]
    · intro w hw hmin
      have hle := isMinOn_iff.mp hmin (vec1 (-1), 1)
        ((mem_relaxedAugmentedSet_bipolarFinset1_l1_iff (vec1 (-1), 1)).mpr (by simp [vec1]))
      rw [mem_relaxedAugmentedSet_bipolarFinset1_l1_iff] at hw
      rw [hobj (vec1 (-1), 1), hobj w] at hle
      simp only [vec1_apply] at hle
      have hw1 : w.1 0 = -1 := by nlinarith [hw.1.1, hw.2]
      ext i
      · fin_cases i; exact hw1
      · exact hw.2

private lemma erratum4_not_lagrange_normal :
    ¬ IsLagrangeStronglyNormal
      (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      l1Norm
      1
      (convexHull ℝ (bipolarFinset1 : Set (EuclideanSpace ℝ (Fin 1)))) := by
  intro hnorm
  have hadj : IsLtvAdjoint (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ)) 1 (fun _ ↦ vec1 1) := by
    refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
    have hz : HasDerivAt (fun _ : ℝ ↦ vec1 1) 0 t := hasDerivAt_const t (vec1 1)
    convert hz using 1
    simp
  have hp0 : vec1 1 ≠ 0 := by
    intro h
    have h0 : (1 : ℝ) = 0 := vec1_inj h
    norm_num at h0
  obtain ⟨S, hS⟩ := hnorm (vec1 1) hp0 (fun _ ↦ vec1 1) hadj rfl
  have hfin : ((Set.Icc (0 : ℝ) 1) \ (S : Set ℝ)).Infinite :=
    (Set.Icc_infinite zero_lt_one).sdiff S.finite_toSet
  obtain ⟨t, ht⟩ := hfin.nonempty
  obtain ⟨uhat, _, _, huniq⟩ := hS t ht
  have hobj : ∀ u : EuclideanSpace ℝ (Fin 1),
      l1Norm u + inner ℝ (vec1 1)
          (WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u.ofLp)) =
        |u 0| + u 0 := by
    intro u
    simp [EuclideanSpace.l1Norm_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, vec1]
  have hmin_neg : IsMinOn
      (fun u : EuclideanSpace ℝ (Fin 1) ↦
        l1Norm u + inner ℝ (vec1 1)
          (WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u.ofLp)))
      (convexHull ℝ (bipolarFinset1 : Set (EuclideanSpace ℝ (Fin 1))))
      (vec1 (-1)) := by
    rw [isMinOn_iff]
    intro u _
    rw [hobj (vec1 (-1)), hobj u]
    simp only [vec1_apply, abs_neg, abs_one]
    linarith [neg_le_abs (u 0)]
  have hmin_zero : IsMinOn
      (fun u : EuclideanSpace ℝ (Fin 1) ↦
        l1Norm u + inner ℝ (vec1 1)
          (WithLp.toLp 2 ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u.ofLp)))
      (convexHull ℝ (bipolarFinset1 : Set (EuclideanSpace ℝ (Fin 1))))
      (vec1 0) := by
    rw [isMinOn_iff]
    intro u _
    rw [hobj (vec1 0), hobj u]
    simp only [vec1_apply, abs_zero]
    linarith [neg_le_abs (u 0)]
  have heq1 := huniq (vec1 (-1)) ((bipolarFinset1_hull_iff _).mpr (by simp [vec1])) hmin_neg
  have heq2 := huniq (vec1 0) ((bipolarFinset1_hull_iff _).mpr (by simp [vec1])) hmin_zero
  have : (-1 : ℝ) = 0 := vec1_inj (heq1.trans heq2.symm)
  linarith

/-- **Erratum 4 counterexample (`main.tex:130, 133, 380`, Lemma 3)**:
defining $\underline{u} = \min_{u \in \mathcal{U}} \psi(u)$ rather than
$\min_{u \in \mathrm{conv}(\mathcal{U})} \psi(u)$ allows $\psi(u) < \underline{u}$ on
$\mathrm{conv}(\mathcal{U})$ and breaks literal Lemma 3. For $\mathcal{U} = \{-1, 1\} \subset
\mathbb{R}$, $\psi(u) = \|u\|_1$, $A = 0$, $B = I_1$, and $t_f = 1$, we have $\underline{u} = 1 >
0 = \psi(0)$ with $0 \in \mathrm{conv}(\mathcal{U})$, normal-extremal Mayer strong normality
holds on $\tilde{\mathcal{U}}_e = [-1, 1] \times \{1\}$, yet Lagrange strong normality fails on
$\mathrm{conv}(\mathcal{U}) = [-1, 1]$ along $p(t) \equiv 1$ (since $u + |u| = 0$ on
$[-1, 0]$). -/
theorem erratum4_minCost_conv_and_normality_fails :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈
      convexHull ℝ (bipolarFinset1 : Set (EuclideanSpace ℝ (Fin 1))) ∧
    l1Norm (0 : EuclideanSpace ℝ (Fin 1)) <
      minCost bipolarFinset1 bipolarFinset1_nonempty l1Norm ∧
    IsMayerNormalExtremalStronglyNormal
      (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      1
      (relaxedAugmentedSet bipolarFinset1 bipolarFinset1_nonempty l1Norm) ∧
    ¬ IsLagrangeStronglyNormal
      (fun _ : ℝ ↦ (0 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      l1Norm
      1
      (convexHull ℝ (bipolarFinset1 : Set (EuclideanSpace ℝ (Fin 1)))) := by
  refine ⟨(bipolarFinset1_hull_iff _).mpr (by simp), ?_,
    erratum4_mayer_normal_extremal, erratum4_not_lagrange_normal⟩
  rw [minCost_bipolarFinset1_l1]
  simp [EuclideanSpace.l1Norm_def]

end SourceErrataCounterexamples

/-! ### 2. Joint Non-Vacuity Witness (2D Undamped Harmonic Oscillator) -/

section JointNonVacuityWitness

/-- System matrix $A = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ of the 2D harmonic
oscillator. -/
@[nolint defsWithUnderscore]
noncomputable def oscA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- Input matrix $B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$ of the 2D harmonic oscillator. -/
@[nolint defsWithUnderscore]
noncomputable def oscB : Matrix (Fin 2) (Fin 1) ℝ :=
  !![0; 1]

/-- Ternary discrete input set $\mathcal{U} = \{-1, 0, 1\} \subset \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def oscU : Finset (EuclideanSpace ℝ (Fin 1)) :=
  boxInputSet 1 1

/-- Nonemptiness witness for `oscU`. -/
lemma oscU_nonempty : oscU.Nonempty :=
  boxInputSet_nonempty 1 1

private lemma oscU_A1 : AssumptionA1 oscU oscU_nonempty l1Norm :=
  boxInputSet_satisfies_A1 1 (by norm_num)

private lemma abs_add_mul_unique_min {α : ℝ} (hα1 : α ≠ 1) (hα2 : α ≠ -1) :
    ∃ uStar ∈ convexHull ℝ (oscU : Set (EuclideanSpace ℝ (Fin 1))),
      IsMinOn (fun u ↦ l1Norm u + α * u 0)
        (convexHull ℝ (oscU : Set (EuclideanSpace ℝ (Fin 1)))) uStar ∧
      ∀ u ∈ convexHull ℝ (oscU : Set (EuclideanSpace ℝ (Fin 1))),
        IsMinOn (fun w ↦ l1Norm w + α * w 0)
          (convexHull ℝ (oscU : Set (EuclideanSpace ℝ (Fin 1)))) u → u = uStar := by
  have hull_iff : ∀ u : EuclideanSpace ℝ (Fin 1),
      u ∈ convexHull ℝ (oscU : Set (EuclideanSpace ℝ (Fin 1))) ↔ |u 0| ≤ 1 := by
    intro u
    rw [oscU, convexHull_boxInputSet (by norm_num)]
    exact ⟨fun h ↦ abs_le.mpr (by simpa using h 0),
      fun h i ↦ by fin_cases i; simpa using abs_le.mp h⟩
  by_cases hgt : 1 < α
  · refine ⟨vec1 (-1), (hull_iff _).mpr (by simp [vec1]), ?_, ?_⟩
    · intro u hu
      have hub : |u 0| ≤ 1 := (hull_iff u).mp hu
      have hu_ge : -1 ≤ u 0 := (abs_le.mp hub).1
      have habs : -u 0 ≤ |u 0| := neg_le_abs (u 0)
      change l1Norm (vec1 (-1)) + α * (vec1 (-1)) 0 ≤ l1Norm u + α * u 0
      simp only [EuclideanSpace.l1Norm_def, Fin.sum_univ_one, vec1, abs_neg, abs_one]
      nlinarith
    · intro u hu hmin
      have hub : |u 0| ≤ 1 := (hull_iff u).mp hu
      have hu_ge : -1 ≤ u 0 := (abs_le.mp hub).1
      have habs : -u 0 ≤ |u 0| := neg_le_abs (u 0)
      have hle : l1Norm u + α * u 0 ≤ l1Norm (vec1 (-1)) + α * (vec1 (-1)) 0 :=
        hmin ((hull_iff (vec1 (-1))).mpr (by simp [vec1]))
      simp only [EuclideanSpace.l1Norm_def, Fin.sum_univ_one, vec1, abs_neg, abs_one] at hle
      have hu0 : u 0 = -1 := by nlinarith
      ext i; fin_cases i; exact hu0
  · by_cases hlt : α < -1
    · refine ⟨vec1 1, (hull_iff _).mpr (by simp [vec1]), ?_, ?_⟩
      · intro u hu
        have hub : |u 0| ≤ 1 := (hull_iff u).mp hu
        have hu_le : u 0 ≤ 1 := (abs_le.mp hub).2
        have habs : u 0 ≤ |u 0| := le_abs_self (u 0)
        change l1Norm (vec1 1) + α * (vec1 1) 0 ≤ l1Norm u + α * u 0
        simp only [EuclideanSpace.l1Norm_def, Fin.sum_univ_one, vec1, abs_one]
        nlinarith
      · intro u hu hmin
        have hub : |u 0| ≤ 1 := (hull_iff u).mp hu
        have hu_le : u 0 ≤ 1 := (abs_le.mp hub).2
        have habs : u 0 ≤ |u 0| := le_abs_self (u 0)
        have hle : l1Norm u + α * u 0 ≤ l1Norm (vec1 1) + α * (vec1 1) 0 :=
          hmin ((hull_iff (vec1 1)).mpr (by simp [vec1]))
        simp only [EuclideanSpace.l1Norm_def, Fin.sum_univ_one, vec1, abs_one] at hle
        have hu0 : u 0 = 1 := by nlinarith
        ext i; fin_cases i; exact hu0
    · have habs_lt : |α| < 1 := abs_lt.mpr ⟨lt_of_le_of_ne (not_lt.mp hlt) hα2.symm,
        lt_of_le_of_ne (not_lt.mp hgt) hα1⟩
      refine ⟨vec1 0, (hull_iff _).mpr (by simp [vec1]), ?_, ?_⟩
      · intro u _
        have hmul : -(|α| * |u 0|) ≤ α * u 0 := by
          rw [← abs_mul]
          linarith [neg_abs_le (α * u 0)]
        change l1Norm (vec1 0) + α * (vec1 0) 0 ≤ l1Norm u + α * u 0
        simp only [EuclideanSpace.l1Norm_def, Fin.sum_univ_one, vec1, abs_zero, mul_zero, add_zero]
        nlinarith [abs_nonneg (u 0)]
      · intro u _ hmin
        have hmul : -(|α| * |u 0|) ≤ α * u 0 := by
          rw [← abs_mul]
          linarith [neg_abs_le (α * u 0)]
        have hle : l1Norm u + α * u 0 ≤ l1Norm (vec1 0) + α * (vec1 0) 0 :=
          hmin ((hull_iff (vec1 0)).mpr (by simp [vec1]))
        simp only [EuclideanSpace.l1Norm_def, Fin.sum_univ_one, vec1, abs_zero, mul_zero,
          add_zero] at hle
        have hu_abs : |u 0| = 0 := by nlinarith [abs_nonneg (u 0)]
        ext i; fin_cases i; exact abs_eq_zero.mp hu_abs

private lemma trig_level_set_finite (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    {t ∈ Set.Icc (0 : ℝ) 1 | -a * Real.sin t + b * Real.cos t = c}.Finite := by
  by_contra hinf
  obtain ⟨t₁, ht₁⟩ := Set.Infinite.nonempty hinf
  obtain ⟨t₂, ht₂, hne12⟩ := (Set.Infinite.sdiff hinf (Set.finite_singleton t₁)).nonempty
  obtain ⟨t₃, ht₃, hne3⟩ :=
    (Set.Infinite.sdiff hinf (Set.finite_singleton t₁ |>.union (Set.finite_singleton t₂))).nonempty
  have hne13 : t₃ ≠ t₁ := fun h ↦ hne3 (Or.inl h)
  have hne23 : t₃ ≠ t₂ := fun h ↦ hne3 (Or.inr h)
  suffices hthree : ∀ s₁ s₂ s₃ : ℝ,
      s₁ ∈ Set.Icc (0 : ℝ) 1 → s₂ ∈ Set.Icc (0 : ℝ) 1 → s₃ ∈ Set.Icc (0 : ℝ) 1 →
      s₁ < s₂ → s₂ < s₃ →
      -a * Real.sin s₁ + b * Real.cos s₁ = c →
      -a * Real.sin s₂ + b * Real.cos s₂ = c →
      -a * Real.sin s₃ + b * Real.cos s₃ = c → False by
    rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
    · rcases lt_trichotomy t₂ t₃ with h23 | rfl | h32
      · exact hthree t₁ t₂ t₃ ht₁.1 ht₂.1 ht₃.1 h12 h23 ht₁.2 ht₂.2 ht₃.2
      · exact hne23 rfl
      · rcases lt_trichotomy t₁ t₃ with h13 | rfl | h31
        · exact hthree t₁ t₃ t₂ ht₁.1 ht₃.1 ht₂.1 h13 h32 ht₁.2 ht₃.2 ht₂.2
        · exact hne13 rfl
        · exact hthree t₃ t₁ t₂ ht₃.1 ht₁.1 ht₂.1 h31 h12 ht₃.2 ht₁.2 ht₂.2
    · exact hne12 rfl
    · rcases lt_trichotomy t₁ t₃ with h13 | rfl | h31
      · exact hthree t₂ t₁ t₃ ht₂.1 ht₁.1 ht₃.1 h21 h13 ht₂.2 ht₁.2 ht₃.2
      · exact hne13 rfl
      · rcases lt_trichotomy t₂ t₃ with h23 | rfl | h32
        · exact hthree t₂ t₃ t₁ ht₂.1 ht₃.1 ht₁.1 h23 h31 ht₂.2 ht₃.2 ht₁.2
        · exact hne23 rfl
        · exact hthree t₃ t₂ t₁ ht₃.1 ht₂.1 ht₁.1 h32 h21 ht₃.2 ht₂.2 ht₁.2
  intro s₁ s₂ s₃ hs₁ hs₂ hs₃ h12 h23 heq1 heq2 heq3
  have hmid_orth : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → u < v →
      -a * Real.sin u + b * Real.cos u = c →
      -a * Real.sin v + b * Real.cos v = c →
      a * Real.cos ((u + v) / 2) + b * Real.sin ((u + v) / 2) = 0 := by
    intro u v hu hv huv hequ heqv
    have hdiff : -a * (Real.sin v - Real.sin u) + b * (Real.cos v - Real.cos u) = 0 := by
      linarith
    rw [Real.sin_sub_sin, Real.cos_sub_cos] at hdiff
    have hsin_pos : 0 < Real.sin ((v - u) / 2) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by linarith) ?_
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      linarith [hu.1, hv.2]
    rw [add_comm v u] at hdiff
    have hfac : (-2 * Real.sin ((v - u) / 2)) *
        (a * Real.cos ((u + v) / 2) + b * Real.sin ((u + v) / 2)) = 0 := by
      linear_combination hdiff
    rcases mul_eq_zero.mp hfac with h0 | h0
    · linarith
    · exact h0
  let m₁ := (s₁ + s₂) / 2
  let m₂ := (s₂ + s₃) / 2
  have hm1 : a * Real.cos m₁ + b * Real.sin m₁ = 0 := hmid_orth s₁ s₂ hs₁ hs₂ h12 heq1 heq2
  have hm2 : a * Real.cos m₂ + b * Real.sin m₂ = 0 := hmid_orth s₂ s₃ hs₂ hs₃ h23 heq2 heq3
  have hsin_m : 0 < Real.sin (m₂ - m₁) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by dsimp [m₁, m₂]; linarith) ?_
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    dsimp [m₁, m₂]
    linarith [hs₁.1, hs₃.2]
  have hsin_eq : Real.sin (m₂ - m₁) = Real.sin m₂ * Real.cos m₁ - Real.cos m₂ * Real.sin m₁ :=
    Real.sin_sub m₂ m₁
  have ha0 : a * Real.sin (m₂ - m₁) = 0 := by
    rw [hsin_eq]
    linear_combination Real.sin m₂ * hm1 - Real.sin m₁ * hm2
  have hb0 : b * Real.sin (m₂ - m₁) = 0 := by
    rw [hsin_eq]
    linear_combination Real.cos m₁ * hm2 - Real.cos m₂ * hm1
  have ha : a = 0 := (mul_eq_zero.mp ha0).resolve_right (ne_of_gt hsin_m)
  have hb : b = 0 := (mul_eq_zero.mp hb0).resolve_right (ne_of_gt hsin_m)
  rcases hab with ha' | hb'
  · exact ha' ha
  · exact hb' hb

private lemma osc_adjoint_closed_form {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hadj : IsLtvAdjoint (fun _ : ℝ ↦ oscA) (1 / 2) p) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      p t 0 = p 0 0 * Real.cos t + p 0 1 * Real.sin t ∧
      p t 1 = -p 0 0 * Real.sin t + p 0 1 * Real.cos t := by
  let q0 : ℝ → ℝ := fun t ↦ p 0 0 * Real.cos t + p 0 1 * Real.sin t
  let q1 : ℝ → ℝ := fun t ↦ -p 0 0 * Real.sin t + p 0 1 * Real.cos t
  let energy : ℝ → ℝ := fun t ↦ (p t 0 - q0 t) ^ 2 + (p t 1 - q1 t) ^ 2
  have hderiv_energy : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt energy 0 t := by
    intro t ht
    have hp_t := hadj.2 t (Set.Ioo_subset_Icc_self ht)
    have hcoord0 : HasDerivAt (fun s ↦ p s 0) (p t 1) t := by
      have hc : HasDerivAt (fun s ↦ p s 0)
          ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0)
            (WithLp.toLp 2 (-(((fun _ : ℝ ↦ oscA) t)ᵀ *ᵥ (p t).ofLp)))) t :=
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t hp_t
      convert hc using 1
      simp [PiLp.proj_apply, oscA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hcoord1 : HasDerivAt (fun s ↦ p s 1) (-p t 0) t := by
      have hc : HasDerivAt (fun s ↦ p s 1)
          ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1)
            (WithLp.toLp 2 (-(((fun _ : ℝ ↦ oscA) t)ᵀ *ᵥ (p t).ofLp)))) t :=
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t hp_t
      convert hc using 1
      simp [PiLp.proj_apply, oscA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hq0_d : HasDerivAt q0 (q1 t) t := by
      have h := ((Real.hasDerivAt_cos t).const_mul (p 0 0)).add
        ((Real.hasDerivAt_sin t).const_mul (p 0 1))
      convert h using 1
      dsimp [q1]; ring
    have hq1_d : HasDerivAt q1 (-q0 t) t := by
      have h := ((Real.hasDerivAt_sin t).const_mul (-p 0 0)).add
        ((Real.hasDerivAt_cos t).const_mul (p 0 1))
      convert h using 1
      dsimp [q0]; ring
    have hd1 : HasDerivAt (fun s ↦ (p s 0 - q0 s) ^ 2)
        (2 * (p t 0 - q0 t) * (p t 1 - q1 t)) t := by
      convert (hcoord0.sub hq0_d).mul (hcoord0.sub hq0_d) using 1
      · ext s; simp [sq]
      · simp only [Pi.sub_apply]; ring
    have hd2 : HasDerivAt (fun s ↦ (p s 1 - q1 s) ^ 2)
        (2 * (p t 1 - q1 t) * (-p t 0 - -q0 t)) t := by
      convert (hcoord1.sub hq1_d).mul (hcoord1.sub hq1_d) using 1
      · ext s; simp [sq]
      · simp only [Pi.sub_apply]; ring
    convert hd1.add hd2 using 1
    ring
  have hcont_energy : ContinuousOn energy (Set.Icc (0 : ℝ) (1 / 2)) := by
    have hp0_c : ContinuousOn (fun s ↦ p s 0) (Set.Icc 0 (1 / 2)) :=
      (PiLp.continuous_apply 2 _ 0).comp_continuousOn hadj.1
    have hp1_c : ContinuousOn (fun s ↦ p s 1) (Set.Icc 0 (1 / 2)) :=
      (PiLp.continuous_apply 2 _ 1).comp_continuousOn hadj.1
    have hq0_c : Continuous q0 :=
      (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
    have hq1_c : Continuous q1 :=
      (continuous_const.mul Real.continuous_sin).add (continuous_const.mul Real.continuous_cos)
    exact ((hp0_c.sub hq0_c.continuousOn).pow 2).add ((hp1_c.sub hq1_c.continuousOn).pow 2)
  intro t ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := ∅)
    (hcont_energy.mono (by rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2))
    (fun s hs ↦ hderiv_energy s ⟨by simpa [min_eq_left ht.1] using hs.1.1,
      lt_of_lt_of_le (by simpa [max_eq_right ht.1] using hs.1.2) ht.2⟩)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  have he0_zero : energy 0 = 0 := by
    simp [energy, q0, q1]
  have heq0 : energy t = 0 := by linarith
  have hsq1 : (p t 0 - q0 t) ^ 2 = 0 := by nlinarith [sq_nonneg (p t 1 - q1 t)]
  have hsq2 : (p t 1 - q1 t) ^ 2 = 0 := by nlinarith [sq_nonneg (p t 0 - q0 t)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hsq1), sub_eq_zero.mp (sq_eq_zero_iff.mp hsq2)⟩

private lemma osc_isLagrangeStronglyNormal :
    IsLagrangeStronglyNormal (fun _ : ℝ ↦ oscA) (fun _ : ℝ ↦ oscB) l1Norm (1 / 2)
      (convexHull ℝ (oscU : Set (EuclideanSpace ℝ (Fin 1)))) := by
  intro p₀ hp₀ p hadj hp_init
  have hab : p 0 0 ≠ 0 ∨ p 0 1 ≠ 0 := by
    rw [hp_init]
    by_contra hboth
    push Not at hboth
    apply hp₀
    ext i; fin_cases i <;> simp [hboth]
  have hS_fin : {t ∈ Set.Icc (0 : ℝ) (1 / 2) |
      -p 0 0 * Real.sin t + p 0 1 * Real.cos t = 1 ∨
      -p 0 0 * Real.sin t + p 0 1 * Real.cos t = -1}.Finite := by
    have h1 : {t ∈ Set.Icc (0 : ℝ) (1 / 2) |
        -p 0 0 * Real.sin t + p 0 1 * Real.cos t = 1}.Finite :=
      (trig_level_set_finite (p 0 0) (p 0 1) 1 hab).subset
        (by rintro t ⟨⟨ht0, ht1⟩, htrig⟩; exact ⟨⟨ht0, by linarith⟩, htrig⟩)
    have h2 : {t ∈ Set.Icc (0 : ℝ) (1 / 2) |
        -p 0 0 * Real.sin t + p 0 1 * Real.cos t = -1}.Finite :=
      (trig_level_set_finite (p 0 0) (p 0 1) (-1) hab).subset
        (by rintro t ⟨⟨ht0, ht1⟩, htrig⟩; exact ⟨⟨ht0, by linarith⟩, htrig⟩)
    convert h1.union h2 using 1
    ext t
    simp [and_or_left]
  refine ⟨hS_fin.toFinset, fun t ht ↦ ?_⟩
  have hcf := osc_adjoint_closed_form hadj t ht.1
  have hnot_pm : p t 1 ≠ 1 ∧ p t 1 ≠ -1 := by
    have ht_not : t ∉ hS_fin.toFinset := ht.2
    rw [Set.Finite.mem_toFinset] at ht_not
    simp only [Set.mem_ofPred_eq, ht.1, true_and, not_or] at ht_not
    rw [hcf.2]
    exact ht_not
  obtain ⟨uStar, hu_mem, hu_min, hu_uniq⟩ := abs_add_mul_unique_min hnot_pm.1 hnot_pm.2
  have hinner_eq : ∀ u : EuclideanSpace ℝ (Fin 1),
      inner ℝ (p t) (WithLp.toLp 2 (oscB *ᵥ u.ofLp)) = p t 1 * u 0 := by
    intro u
    simp [oscB, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      dotProduct, mul_comm]
  refine ⟨uStar, hu_mem, ?_, ?_⟩
  · intro u hu
    have h := hu_min hu
    change l1Norm uStar + inner ℝ (p t) (WithLp.toLp 2 (oscB *ᵥ uStar.ofLp)) ≤
      l1Norm u + inner ℝ (p t) (WithLp.toLp 2 (oscB *ᵥ u.ofLp))
    rw [hinner_eq, hinner_eq]
    exact h
  · intro u hu hmin
    refine hu_uniq u hu fun w hw ↦ ?_
    have h : l1Norm u + inner ℝ (p t) (WithLp.toLp 2 (oscB *ᵥ u.ofLp)) ≤
        l1Norm w + inner ℝ (p t) (WithLp.toLp 2 (oscB *ᵥ w.ofLp)) := hmin hw
    rwa [hinner_eq, hinner_eq] at h

/-- **Joint non-vacuity witness for Theorem 1 (`cp_for_micp_pontryagin`)**: on the 2-dimensional
undamped harmonic oscillator ($A = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$,
$B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$) over $[0, 1/2]$ with ternary discrete input set
$\mathcal{U} = \{-1, 0, 1\}$ (`boxInputSet 1 1`) and $\ell^1$ running cost $\psi(u) = \|u\|_1$,
every hypothesis of `cp_for_micp_pontryagin` holds jointly on the nontrivial normal Pontryagin
extremal $x^*(t) = (\cos t - 1, -\sin t)$, $x_c^*(t) = t$, $u^*(t) = -1$, $\mu^*(t) = 1$,
$p(t) = (2 \sin t, 2 \cos t)$, proving that `cp_for_micp_pontryagin` is non-vacuously instantiated
on a genuine non-degenerate system. -/
theorem joint_nonvacuity_harmonic_oscillator :
    ∃ (S : Finset ℝ) (uFeas : ℝ → EuclideanSpace ℝ (Fin 1)),
      MeasureTheory.IsPiecewiseConstantWithFiniteJumps (S ∪ {0, (1 / 2 : ℝ)}) uFeas ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), uFeas t ∈ oscU) ∧
      IsLagrangeMicpAdmissible (fun _ : ℝ ↦ oscA) (fun _ : ℝ ↦ oscB) oscU l1Norm (1 / 2)
        0 (WithLp.toLp 2 ![(Real.cos (1 / 2) - 1), -Real.sin (1 / 2)])
        (fun t ↦ WithLp.toLp 2 ![(Real.cos t - 1), -Real.sin t]) uFeas ∧
      lagrangeCost l1Norm (1 / 2) uFeas = 1 / 2 ∧
      IsLagrangeMicpOptimal (fun _ : ℝ ↦ oscA) (fun _ : ℝ ↦ oscB) oscU l1Norm (1 / 2)
        0 (WithLp.toLp 2 ![(Real.cos (1 / 2) - 1), -Real.sin (1 / 2)])
        (fun t ↦ WithLp.toLp 2 ![(Real.cos t - 1), -Real.sin t]) uFeas := by
  let xStar : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![(Real.cos t - 1), -Real.sin t]
  let xcStar : ℝ → ℝ := fun t ↦ t
  let uStar : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ vec1 (-1)
  let μStar : ℝ → ℝ := fun _ ↦ 1
  let p : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ WithLp.toLp 2 ![2 * Real.sin t, 2 * Real.cos t]
  let toLp2 : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap.toContinuousLinearMap
  let toLpAug : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)).symm.toLinearMap.toContinuousLinearMap
  have hmem_zero : vec1 0 ∈ oscU := by
    rw [oscU, mem_boxInputSet_iff]
    intro i; fin_cases i; simp [vec1]
  have hmem_neg1 : vec1 (-1) ∈ oscU := by
    rw [oscU, mem_boxInputSet_iff]
    intro i; fin_cases i; simp [vec1]
  have hmin_le_zero : minCost oscU oscU_nonempty l1Norm ≤ 0 := by
    rw [minCost_def]
    exact (Finset.inf'_le l1Norm hmem_zero).trans
      (by simp [EuclideanSpace.l1Norm_def, vec1])
  have hlower : ∀ u ∈ convexHull ℝ (oscU : Set (EuclideanSpace ℝ (Fin 1))),
      minCost oscU oscU_nonempty l1Norm ≤ l1Norm u :=
    fun u _ ↦ hmin_le_zero.trans (EuclideanSpace.l1Norm_nonneg u)
  have hadm : IsMayerCpAdmissible (fun _ : ℝ ↦ oscA) (fun _ : ℝ ↦ oscB)
      oscU oscU_nonempty l1Norm (1 / 2)
      0 (WithLp.toLp 2 ![(Real.cos (1 / 2) - 1), -Real.sin (1 / 2)])
      xStar xcStar uStar μStar := by
    rw [isMayerCpAdmissible_iff, Dynamics.isPiecewiseAdmissibleProcess_iff]
    refine ⟨⟨?_, ?_, ?_, ?_, intervalIntegrable_const, ∅, ?_⟩, rfl⟩
    · apply congrArg (WithLp.toLp 2)
      apply Prod.ext
      · ext i; fin_cases i <;> simp [xStar]
      · simp [xcStar]
    · have hx_c : Continuous xStar := toLp2.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact Real.continuous_cos.sub continuous_const
        · exact Real.continuous_sin.neg)
      exact (toLpAug.continuous.comp (hx_c.prodMk continuous_id)).continuousOn
    · intro t _
      rw [mem_relaxedAugmentedSet_iff]
      refine ⟨subset_convexHull ℝ _ hmem_neg1, ?_, ?_, ?_⟩
      · linarith
      · simpa [EuclideanSpace.l1Norm_def, uStar, vec1] using convexHull_le_maxCost oscU_nonempty
          l1Norm_isPolyhedralConvexFun.convexOn (subset_convexHull ℝ _ hmem_neg1)
      · simp [EuclideanSpace.l1Norm_def, uStar, μStar, vec1]
    · have hf_c : Continuous (fun t : ℝ ↦
          augmentedDrift (fun _ : ℝ ↦ oscA) (fun _ : ℝ ↦ oscB) t
            (WithLp.toLp 2 (xStar t, xcStar t)) (uStar t, μStar t)) := by
        let f0 : ℝ → ℝ := fun t ↦ -Real.sin t
        let f1 : ℝ → ℝ := fun t ↦ -(Real.cos t - 1) - 1
        have hf0 : Continuous f0 := Real.continuous_sin.neg
        have hf1 : Continuous f1 :=
          (Real.continuous_cos.sub continuous_const).neg.sub continuous_const
        have hfn : (fun t : ℝ ↦
            WithLp.toLp 2 (oscA *ᵥ (xStar t).ofLp + oscB *ᵥ (uStar t).ofLp)) =
            (⇑toLp2 ∘ fun t : ℝ ↦ ![f0 t, f1 t]) := by
          funext t
          dsimp only [Function.comp_apply, toLp2, ContinuousLinearMap.coe_mk',
            LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
            WithLp.linearEquiv_symm_apply]
          apply congrArg (WithLp.toLp 2)
          ext i; fin_cases i
          · simp [f0, oscA, oscB, xStar, uStar, dotProduct, vec1]
          · simp [f1, oscA, oscB, xStar, uStar, dotProduct, vec1]
            ring
        have hpi_c : Continuous (fun t : ℝ ↦ ![f0 t, f1 t]) :=
          continuous_pi fun i ↦ by fin_cases i <;> assumption
        have haug_eq : (fun t : ℝ ↦
            augmentedDrift (fun _ : ℝ ↦ oscA) (fun _ : ℝ ↦ oscB) t
              (WithLp.toLp 2 (xStar t, xcStar t)) (uStar t, μStar t)) =
            (⇑toLpAug ∘ fun t : ℝ ↦ ((⇑toLp2 ∘ fun s : ℝ ↦ ![f0 s, f1 s]) t, μStar t)) := by
          funext t
          have hfn_t : WithLp.toLp 2 (oscA *ᵥ (xStar t).ofLp + oscB *ᵥ (uStar t).ofLp) =
              (⇑toLp2 ∘ fun s : ℝ ↦ ![f0 s, f1 s]) t := congrFun hfn t
          dsimp only [Function.comp_apply] at hfn_t ⊢
          rw [← hfn_t]
          rfl
        rw [haug_eq]
        exact toLpAug.continuous.comp ((toLp2.continuous.comp hpi_c).prodMk continuous_const)
      exact hf_c.intervalIntegrable 0 (1 / 2)
    · intro t _
      have hx_d : HasDerivAt xStar
          (WithLp.toLp 2 ![-Real.sin t, -Real.cos t]) t := by
        have hpi : HasDerivAt (fun s : ℝ ↦ ![(Real.cos s - 1), -Real.sin s])
            ![-Real.sin t, -Real.cos t] t := by
          rw [hasDerivAt_pi]
          intro i; fin_cases i
          · simpa using (Real.hasDerivAt_cos t).sub_const 1
          · exact (Real.hasDerivAt_sin t).neg
        exact (toLp2.hasFDerivAt (x := _)).comp_hasDerivAt t hpi
      have hpair : HasDerivAt (fun s ↦ (xStar s, xcStar s))
          (WithLp.toLp 2 ![-Real.sin t, -Real.cos t], (1 : ℝ)) t :=
        hx_d.prodMk (hasDerivAt_id t)
      have hcomp := (toLpAug.hasFDerivAt (x := _)).comp_hasDerivAt t hpair
      convert hcomp using 1
      · rfl
      · dsimp only [toLpAug, ContinuousLinearMap.coe_mk', LinearMap.coe_toContinuousLinearMap',
          LinearEquiv.coe_coe, WithLp.linearEquiv_symm_apply]
        apply congrArg (WithLp.toLp 2)
        apply Prod.ext
        · ext i; fin_cases i <;>
            simp [oscA, oscB, xStar, uStar, dotProduct, vec1]; ring
        · rfl
  have hadj : IsLtvAdjoint (fun _ : ℝ ↦ oscA) (1 / 2) p := by
    refine ⟨?_, fun t _ ↦ ?_⟩
    · exact (toLp2.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const.mul Real.continuous_sin
        · exact continuous_const.mul Real.continuous_cos)).continuousOn
    · have hderiv1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.cos s) (-2 * Real.sin t) t := by
        convert (Real.hasDerivAt_cos t).const_mul 2 using 1
        ring
      have hpi : HasDerivAt (fun s : ℝ ↦ ![2 * Real.sin s, 2 * Real.cos s])
          ![2 * Real.cos t, -2 * Real.sin t] t := by
        rw [hasDerivAt_pi]
        intro i; fin_cases i
        · simpa [mul_comm] using (Real.hasDerivAt_sin t).const_mul 2
        · exact hderiv1
      have hcomp : HasDerivAt p (toLp2 ![2 * Real.cos t, -2 * Real.sin t]) t :=
        (toLp2.hasFDerivAt (x := _)).comp_hasDerivAt t hpi
      convert hcomp using 1
      dsimp only [toLp2, ContinuousLinearMap.coe_mk', LinearMap.coe_toContinuousLinearMap',
        LinearEquiv.coe_coe, WithLp.linearEquiv_symm_apply]
      apply congrArg (WithLp.toLp 2)
      ext i; fin_cases i <;>
        simp [oscA, p]
  have hp0 : p 0 ≠ 0 := by
    intro h
    have h1 : p 0 1 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp [p] at h1
  have hmin : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      IsMinOn (fun uhat ↦
          mayerHamiltonian (fun _ : ℝ ↦ oscA) (fun _ : ℝ ↦ oscB) t
            (WithLp.toLp 2 (xStar t, xcStar t)) (WithLp.toLp 2 (p t, (1 : ℝ))) uhat)
        (relaxedAugmentedSet oscU oscU_nonempty l1Norm) (uStar t, μStar t) := by
    intro t ht w hw
    rw [mem_relaxedAugmentedSet_iff] at hw
    have hw_hull : w.1 ∈ convexHull ℝ (oscU : Set (EuclideanSpace ℝ (Fin 1))) := hw.1
    rw [oscU, convexHull_boxInputSet (by norm_num)] at hw_hull
    have hw0_ge : -1 ≤ w.1 0 := (hw_hull 0).1
    have hcos_gt : (1 : ℝ) / 2 < Real.cos t := by
      have habs_t : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hquad := Real.cos_bound habs_t
      have hcos_lb : 1 - t ^ 2 / 2 - |t| ^ 4 * (5 / 96) ≤ Real.cos t :=
        (abs_sub_le_iff.mp hquad).2 |> fun h ↦ by linarith
      have habs_eq : |t| = t := abs_of_pos ht.1
      rw [habs_eq] at hcos_lb
      have ht_sq : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
      have ht_fourth : t ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg t]
      linarith
    have hw_cost : |w.1 0| ≤ w.2 := by
      simpa [EuclideanSpace.l1Norm_def] using hw.2.2.2
    have habs_neg : -w.1 0 ≤ |w.1 0| := neg_le_abs (w.1 0)
    change mayerHamiltonian (fun _ : ℝ ↦ oscA) (fun _ : ℝ ↦ oscB) t
        (WithLp.toLp 2 (xStar t, xcStar t)) (WithLp.toLp 2 (p t, (1 : ℝ)))
        (uStar t, μStar t) ≤
      mayerHamiltonian (fun _ : ℝ ↦ oscA) (fun _ : ℝ ↦ oscB) t
        (WithLp.toLp 2 (xStar t, xcStar t)) (WithLp.toLp 2 (p t, (1 : ℝ))) w
    rw [mayerHamiltonian_split, mayerHamiltonian_split]
    simp [oscB, p, uStar, μStar, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, vec1]
    nlinarith
  obtain ⟨S, uFeas, hpw, hmem, _, hadm_lag, _, hcost, _, _, hopt_lag⟩ :=
    cp_for_micp_pontryagin (by norm_num) continuousOn_const continuousOn_const oscU_nonempty
      l1Norm_isPolyhedralConvexFun hlower osc_isLagrangeStronglyNormal
      oscU_A1 hadm hadj hp0 hmin
  refine ⟨S, uFeas, hpw, hmem, hadm_lag, ?_, hopt_lag⟩
  simpa [xcStar] using hcost

end JointNonVacuityWitness

end Papers.arxiv_2511_07711
