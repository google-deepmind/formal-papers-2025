module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12038.MarkovAdditive

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Forward Kolmogorov Dynamics, Tilted Fourier Matrices, and Fourier Inversion

This file formalizes the joint probability mass function `p_n(s, t)` of the Markov additive pair
`(S_n, T_n)`, its forward Kolmogorov recurrence, its characteristic function `\hat p_n(s, k)`
governed by powers of the tilted `4 × 4` Fourier matrix `P_k`, and the inverse Fourier transform
recovering `p_n(s, t)`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.12038».jointPMF`, `Papers.«arxiv-2510.12038».jointPMF_succ`: joint
  probability mass function `p_n(s, t)` of `(S_n, T_n)` and its forward recurrence.
* `Papers.«arxiv-2510.12038».jointFourier`, `Papers.«arxiv-2510.12038».tiltedMatrix`,
  `Papers.«arxiv-2510.12038».jointFourier_eq_tiltedMatrix_pow`,
  `Papers.«arxiv-2510.12038».jointFourier_eq_transpose_pow_mulVec`: characteristic function of
  `(S_n, T_n)` and representation via row `0` of `(tiltedMatrix θ k) ^ n`.
* `Papers.«arxiv-2510.12038».tiltedMatrix_mulVec_single_zero_ne_jointFourier`: counterexample at
  `n = 1, s = 1, k = 0` for `0 < θ < π` disproving the un-transposed column-vector formula.
* `Papers.«arxiv-2510.12038».jointPMF_eq_fourier_inversion_complex`,
  `Papers.«arxiv-2510.12038».jointPMF_eq_fourier_inversion`: inverse Fourier transform for
  `jointPMF`.

## Source correspondence

Formalizes the first half of Section 3.2 of `arXiv:2510.12038v2`:
* Section 3.2 (`\label{eqns: Fourier_dynamics_of_joint}`, `\label{eqns: tilted_kernel_matrix}`,
  `\label{eqns: joint_marginal_Fourier_inversion}`, `Section3.tex` lines 82–137):
  `jointPMF`, `jointPMF_succ`, `jointFourier`, `tiltedMatrix`, `jointFourier_succ`,
  `jointFourier_eq_tiltedMatrix_pow`, `jointFourier_eq_transpose_pow_mulVec`,
  `jointPMF_eq_fourier_inversion_complex`, `jointPMF_eq_fourier_inversion`.

-/

public section

open scoped NNReal ENNReal Nat ComplexConjugate Matrix
open MeasureTheory ProbabilityTheory Filter Topology

namespace Papers.arxiv_2510_12038

/-! ### Joint distribution, tilted Fourier matrices, and Fourier inversion -/

/-- Joint probability mass function `p_n(s, t) = P.real {ω | S_n = s ∧ T_n = t}` of `(S_n, T_n)`. -/
noncomputable def jointPMF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ → Ω → ℕ)
    (n : ℕ) (s : ZMod 4) (t : ℤ) : ℝ :=
  P.real {ω | maState N n ω = s ∧ maAdditive N n ω = t}

theorem jointPMF_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ → Ω → ℕ)
    (n : ℕ) (s : ZMod 4) (t : ℤ) :
    jointPMF P N n s t = P.real {ω | maState N n ω = s ∧ maAdditive N n ω = t} := by rfl

/-- At step `n`, the additive functional satisfies `|maAdditive N n ω| ≤ n`. -/
theorem abs_maAdditive_le {Ω : Type*} (N : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    |maAdditive N n ω| ≤ (n : ℤ) := by
  rw [maAdditive_def]
  calc
    |∑ j ∈ Finset.range n, (-1 : ℤ) ^ (maState N j ω).val|
      ≤ ∑ j ∈ Finset.range n, |(-1 : ℤ) ^ (maState N j ω).val| := Finset.abs_sum_le_sum_abs _ _
    _ = (n : ℤ) := by simp

/-- `jointPMF P N n s t` vanishes outside `t ∈ [-(n : ℤ), (n : ℤ)]`. -/
theorem jointPMF_eq_zero_of_abs_gt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℕ → Ω → ℕ) (n : ℕ) (s : ZMod 4) {t : ℤ} (ht : (n : ℤ) < |t|) :
    jointPMF P N n s t = 0 := by
  rw [jointPMF_def]
  have hemp : {ω | maState N n ω = s ∧ maAdditive N n ω = t} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hT
    have hle := abs_maAdditive_le N n ω
    rw [hT] at hle
    omega
  rw [hemp]
  simp

/-- Initial value `jointPMF P N 0 s t = if s = 0 ∧ t = 0 then 1 else 0` under a probability
measure `P`. -/
@[simp]
theorem jointPMF_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → Ω → ℕ) (s : ZMod 4) (t : ℤ) :
    jointPMF P N 0 s t = if s = 0 ∧ t = 0 then 1 else 0 := by
  rw [jointPMF_def]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hemp : {ω : Ω | maState N 0 ω = s ∧ maAdditive N 0 ω = t} = ∅ := by
      ext ω; simp [eq_comm, h]
    rw [hemp]
    simp

/-- One-step forward Kolmogorov recurrence for `jointPMF`. -/
theorem jointPMF_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (n : ℕ) (s : ZMod 4) (t : ℤ) :
    jointPMF P N (n + 1) s t =
      ∑ s' : ZMod 4, jointPMF P N n s' (t - (-1 : ℤ) ^ s'.val) * mod4Prob (θ : ℝ) (s - s') := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_poisson hLaw
  let E : ZMod 4 → Set Ω := fun s' ↦
    {ω | (maState N n ω = s' ∧ maAdditive N n ω = t - (-1 : ℤ) ^ s'.val) ∧
      (N n ω : ZMod 4) = s - s'}
  have hunion :
      {ω | maState N (n + 1) ω = s ∧ maAdditive N (n + 1) ω = t} = ⋃ s' : ZMod 4, E s' := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E, maState_succ, maAdditive_succ]
    constructor
    · rintro ⟨hS, hT⟩
      refine ⟨maState N n ω, ⟨rfl, by omega⟩, ?_⟩
      rw [← hS]; ring
    · rintro ⟨s', ⟨rfl, hT⟩, hN⟩
      exact ⟨by rw [hN]; ring, by omega⟩
  have hdisj : Pairwise fun s₁ s₂ : ZMod 4 ↦ Disjoint (E s₁) (E s₂) := by
    intro s₁ s₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.1.1.symm.trans h2.1.1)
  have hnull : ∀ s' : ZMod 4, NullMeasurableSet (E s') P := fun s' ↦ by
    have hN_ae : AEMeasurable (fun ω ↦ (N n ω : ZMod 4)) P :=
      (Measurable.of_discrete : Measurable fun k : ℕ ↦ (k : ZMod 4)).comp_aemeasurable
        (hLaw n).aemeasurable
    have hpair : AEMeasurable
        (fun ω ↦ ((maState N n ω, maAdditive N n ω), (N n ω : ZMod 4))) P :=
      ((aemeasurable_maState hLaw n).prodMk (aemeasurable_maAdditive hLaw n)).prodMk hN_ae
    have hpre : E s' =
        (fun ω ↦ ((maState N n ω, maAdditive N n ω), (N n ω : ZMod 4))) ⁻¹'
          {((s', t - (-1 : ℤ) ^ s'.val), s - s')} := by
      ext ω; simp [E, Set.mem_ofPred_eq]
    rw [hpre]
    exact hpair.nullMeasurable (MeasurableSet.singleton _)
  rw [jointPMF_def, hunion, measureReal_def, measure_iUnion₀
    (fun i j hij ↦ (hdisj hij).aedisjoint) hnull,
    ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), tsum_fintype]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  let stMap : (Fin n → ℕ) → ZMod 4 × ℤ := fun g ↦
    (((∑ i : Fin n, g i : ℕ) : ZMod 4),
      ∑ j : Fin n,
        (-1 : ℤ) ^ (((∑ i ∈ Finset.univ.filter (· < j), g i : ℕ) : ZMod 4).val))
  have hst_eq : ∀ ω, (maState N n ω, maAdditive N n ω) = stMap (fun i ↦ N i.1 ω) := by
    intro ω
    refine Prod.ext ?_ ?_
    · dsimp [stMap]
      rw [maState_def, Fin.sum_univ_eq_sum_range (fun i ↦ N i ω) n]
    · dsimp [stMap]
      rw [maAdditive_def, ← Fin.sum_univ_eq_sum_range (fun j ↦ (-1 : ℤ) ^ (maState N j ω).val) n]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [maState_def]
      refine congr_arg (fun m : ℕ ↦ (-1 : ℤ) ^ (m : ZMod 4).val) ?_
      have hfilt : Finset.univ.filter (· < j) =
          (Finset.range j.1).attach.map
            ⟨fun i ↦ ⟨i.1, lt_trans (Finset.mem_range.mp i.2) j.2⟩,
              fun _ _ hab ↦ Subtype.ext (congr_arg Fin.val hab)⟩ := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
          Subtype.exists]
        exact ⟨fun hm ↦ ⟨m.1, Finset.mem_range.mpr hm, Fin.ext rfl⟩,
          fun ⟨_, ha, h⟩ ↦ h ▸ Finset.mem_range.mp ha⟩
      rw [hfilt, Finset.sum_map]
      exact (Finset.sum_attach (Finset.range j.1) (fun i ↦ N i ω)).symm
  have hind : IndepFun (fun ω ↦ (maState N n ω, maAdditive N n ω))
      (fun ω ↦ (N n ω : ZMod 4)) P := by
    have hcomp1 : (fun ω ↦ (maState N n ω, maAdditive N n ω)) =
        stMap ∘ (fun ω (i : Fin n) ↦ N i.1 ω) := funext hst_eq
    have hcomp2 : (fun ω ↦ (N n ω : ZMod 4)) = (fun k : ℕ ↦ (k : ZMod 4)) ∘ N n := rfl
    rw [hcomp1, hcomp2]
    exact (indepFun_prefix_curr hInd hLaw n).comp
      (Measurable.of_discrete : Measurable stMap)
      (Measurable.of_discrete : Measurable fun k : ℕ ↦ (k : ZMod 4))
  have hinter :
      E s' = (fun ω ↦ (maState N n ω, maAdditive N n ω)) ⁻¹' {(s', t - (-1 : ℤ) ^ s'.val)} ∩
        (fun ω ↦ (N n ω : ZMod 4)) ⁻¹' {s - s'} := by
    ext ω; simp [E, Set.mem_ofPred_eq]
  rw [hinter, indepFun_iff_measure_inter_preimage_eq_mul.mp hind _ _
      MeasurableSet.of_discrete MeasurableSet.of_discrete,
    ENNReal.toReal_mul]
  have hL : (P ((fun ω ↦ (maState N n ω, maAdditive N n ω)) ⁻¹'
      {(s', t - (-1 : ℤ) ^ s'.val)})).toReal =
      jointPMF P N n s' (t - (-1 : ℤ) ^ s'.val) := by
    rw [← measureReal_def, jointPMF_def]
    congr 1; ext ω; simp [Set.mem_ofPred_eq]
  have hR : (P ((fun ω ↦ (N n ω : ZMod 4)) ⁻¹' {s - s'})).toReal = mod4Prob (θ : ℝ) (s - s') := by
    rw [← measureReal_def]
    exact prob_natCast_zmod4_eq_mod4Prob (hLaw n) (s - s')
  rw [hL, hR]

/-- Characteristic function `\hat p_n(s, k) = ∑_{|t| ≤ n} p_n(s, t) exp(i k t)` of `(S_n, T_n)`. -/
noncomputable def jointFourier {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ → Ω → ℕ)
    (n : ℕ) (s : ZMod 4) (k : ℝ) : ℂ :=
  ∑ t ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    (jointPMF P N n s t : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))

theorem jointFourier_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : ℕ → Ω → ℕ)
    (n : ℕ) (s : ZMod 4) (k : ℝ) :
    jointFourier P N n s k =
      ∑ t ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (jointPMF P N n s t : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) := by rfl

private lemma bochner_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ S, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ S, f i ω) ∂P = ∑ i ∈ S, ∫ ω, f i ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
      have hs : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear ha ih hf hfa
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact (hs b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    rw [integral_add hfa hsum_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- `jointFourier P N n s k` equals the expectation `∫ ω, 1_{S_n = s} exp(i k T_n) ∂P`. -/
theorem jointFourier_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {θ : ℝ≥0} {N : ℕ → Ω → ℕ} (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (n : ℕ) (s : ZMod 4) (k : ℝ) :
    jointFourier P N n s k =
      ∫ ω, (if maState N n ω = s then Complex.exp (Complex.I * (k : ℂ) * (maAdditive N n ω : ℂ))
        else 0) ∂P := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_poisson hLaw
  have hpoint :
      (fun ω ↦ if maState N n ω = s then
          Complex.exp (Complex.I * (k : ℂ) * (maAdditive N n ω : ℂ)) else 0) =
        fun ω ↦ ∑ t ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) *
            {ω' | maAdditive N n ω' = t ∧ maState N n ω' = s}.indicator (fun _ ↦ (1 : ℂ)) ω := by
    ext ω
    have hmem : maAdditive N n ω ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) :=
      Finset.mem_Icc.mpr (abs_le.mp (abs_maAdditive_le N n ω))
    split_ifs with hs
    · rw [Finset.sum_eq_single (maAdditive N n ω)]
      · simp [Set.indicator_of_mem, Set.mem_ofPred_eq, hs]
      · intro t _ hne; simp [Set.indicator_of_notMem, Set.mem_ofPred_eq, hne.symm]
      · intro hnot; exact absurd hmem hnot
    · exact (Finset.sum_eq_zero fun t _ ↦ by
        simp [Set.indicator_of_notMem, Set.mem_ofPred_eq, hs]).symm
  rw [hpoint, bochner_integral_finset_sum _ fun t _ ↦
    ((integrable_const (1 : ℂ)).indicator₀ (nullMeasurableSet_joint_event hLaw n t s)).const_mul _,
    jointFourier_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_const_mul, integral_indicator₀ (nullMeasurableSet_joint_event hLaw n t s),
    setIntegral_const, Complex.real_smul, mul_one, jointPMF_def, mul_comm]
  have hset : {ω | maState N n ω = s ∧ maAdditive N n ω = t} =
      {ω | maAdditive N n ω = t ∧ maState N n ω = s} := by
    ext ω; exact and_comm
  rw [hset]

/-- Tilted `4 × 4` Fourier transition matrix
`(P_k)_{s', s} = exp(i k (-1)^(s')) mod4Prob θ (s - s')`. -/
noncomputable def tiltedMatrix (θ : ℝ) (k : ℝ) : Matrix (ZMod 4) (ZMod 4) ℂ :=
  Matrix.of fun s' s ↦
    Complex.exp (Complex.I * (k : ℂ) * ((-1 : ℤ) ^ s'.val : ℂ)) * (mod4Prob θ (s - s') : ℂ)

@[simp]
theorem tiltedMatrix_apply (θ : ℝ) (k : ℝ) (s' s : ZMod 4) :
    tiltedMatrix θ k s' s =
      Complex.exp (Complex.I * (k : ℂ) * ((-1 : ℤ) ^ s'.val : ℂ)) * (mod4Prob θ (s - s') : ℂ) := by
  rfl

/-- Initial value `jointFourier P N 0 s k = if s = 0 then 1 else 0` under a probability measure. -/
@[simp]
theorem jointFourier_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → Ω → ℕ) (s : ZMod 4) (k : ℝ) :
    jointFourier P N 0 s k = if s = 0 then 1 else 0 := by
  rw [jointFourier_def]
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, jointPMF_zero,
    and_true, Int.cast_zero, mul_zero, Complex.exp_zero, mul_one]
  split_ifs <;> simp

/-- One-step Fourier recurrence `\hat p_{n+1}(s, k) = ∑_{s'} \hat p_n(s', k) (P_k)_{s', s}`. -/
theorem jointFourier_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (n : ℕ) (s : ZMod 4) (k : ℝ) :
    jointFourier P N (n + 1) s k =
      ∑ s' : ZMod 4, jointFourier P N n s' k * tiltedMatrix (θ : ℝ) k s' s := by
  rw [jointFourier_def]
  simp_rw [jointPMF_succ θ N hInd hLaw n s, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [jointFourier_def, Finset.sum_mul]
  let f : ℤ := (-1 : ℤ) ^ s'.val
  have hf_abs : |f| = 1 := by dsimp [f]; simp
  let g : ℤ → ℂ := fun u ↦
    (jointPMF P N n s' u : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) *
      tiltedMatrix (θ : ℝ) k s' s
  have hterm : ∀ t : ℤ,
      ((jointPMF P N n s' (t - f) * mod4Prob (θ : ℝ) (s - s') : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) = g (t - f) := by
    intro t
    dsimp [g, f]
    rw [tiltedMatrix_apply, Complex.ofReal_mul]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((t - (-1 : ℤ) ^ s'.val : ℤ) : ℂ)) *
          Complex.exp (Complex.I * (k : ℂ) * ((-1 : ℤ) ^ s'.val : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t]
  have hfl : -1 ≤ f ∧ f ≤ 1 := abs_le.mp (le_of_eq hf_abs)
  let S₁ : Finset ℤ := Finset.Icc (-(↑(n + 1) : ℤ) - f) ((↑(n + 1) : ℤ) - f)
  have hbij : ∑ t ∈ Finset.Icc (-↑(n + 1)) ↑(n + 1), g (t - f) = ∑ u ∈ S₁, g u := by
    refine Finset.sum_nbij' (fun t ↦ t - f) (fun u ↦ u + f) ?_ ?_
      (fun _ _ ↦ by omega) (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
    · intro t ht; simp only [Finset.mem_Icc, S₁] at ht ⊢; omega
    · intro u hu; simp only [Finset.mem_Icc, S₁] at hu ⊢; omega
  rw [hbij]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro u hu
    simp only [Finset.mem_Icc, S₁] at hu ⊢
    push_cast; omega
  · intro u _ hnot
    have hgt : (n : ℤ) < |u| := by
      rw [Finset.mem_Icc, not_and_or] at hnot
      rcases hnot with h | h <;> (rw [lt_abs]; omega)
    dsimp [g]
    rw [jointPMF_eq_zero_of_abs_gt P N n s' hgt, Complex.ofReal_zero, zero_mul, zero_mul]

/-- At step `n`, `jointFourier P N n s k` equals row `0`, column `s` of `(tiltedMatrix θ k) ^ n`. -/
theorem jointFourier_eq_tiltedMatrix_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (n : ℕ) (s : ZMod 4) (k : ℝ) :
    jointFourier P N n s k = ((tiltedMatrix (θ : ℝ) k) ^ n) 0 s := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_poisson hLaw
  induction n generalizing s with
  | zero =>
    rw [jointFourier_zero, pow_zero, Matrix.one_apply]
    simp [eq_comm]
  | succ n ih =>
    rw [jointFourier_succ θ N hInd hLaw n s k, pow_succ, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun s' _ ↦ by rw [ih s']

/-- Equivalent transpose-vector formulation `((tiltedMatrix θ k)ᵀ ^ n *ᵥ Pi.single 0 1) s` of
`jointFourier P N n s k`. -/
theorem jointFourier_eq_transpose_pow_mulVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (n : ℕ) (s : ZMod 4) (k : ℝ) :
    jointFourier P N n s k =
      (((tiltedMatrix (θ : ℝ) k)ᵀ ^ n) *ᵥ (Pi.single (0 : ZMod 4) (1 : ℂ))) s := by
  rw [jointFourier_eq_tiltedMatrix_pow θ N hInd hLaw n s k, ← Matrix.transpose_pow,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply]

/-- Counterexample to the un-transposed column-vector expression `(tiltedMatrix θ k *ᵥ e₀) s`:
at `n = 1, s = 1, k = 0` and any `0 < θ < π`, `(tiltedMatrix θ 0 *ᵥ Pi.single 0 1) 1` differs
from `jointFourier P N 1 1 0`. -/
theorem tiltedMatrix_mulVec_single_zero_ne_jointFourier {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (θ : ℝ≥0) (hθ_pos : 0 < (θ : ℝ)) (hθ_lt : (θ : ℝ) < Real.pi)
    (N : ℕ → Ω → ℕ) (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P) :
    (tiltedMatrix (θ : ℝ) 0 *ᵥ (Pi.single (0 : ZMod 4) (1 : ℂ))) 1 ≠
      jointFourier P N 1 1 0 := by
  rw [jointFourier_eq_tiltedMatrix_pow θ N hInd hLaw 1 1 0, pow_one, Matrix.mulVec_single_one,
    Matrix.col_apply]
  intro heq
  have hreal : mod4Prob (θ : ℝ) (0 - 1) = mod4Prob (θ : ℝ) (1 - 0) := by
    simp only [tiltedMatrix_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      one_mul] at heq
    exact Complex.ofReal_injective heq
  have h01 : (0 - 1 : ZMod 4) = 3 := by decide
  have h10 : (1 - 0 : ZMod 4) = 1 := by decide
  rw [h01, h10, mod4Prob_three, mod4Prob_one] at hreal
  have hexp_ne : Real.exp (-(θ : ℝ)) / 2 ≠ 0 := by positivity
  have hsin_pos : 0 < Real.sin (θ : ℝ) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hdiff : Real.sinh (θ : ℝ) - Real.sin (θ : ℝ) = Real.sinh (θ : ℝ) + Real.sin (θ : ℝ) :=
    mul_left_cancel₀ hexp_ne hreal
  linarith

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (S : Finset ι)
    {f : ι → ℝ → ℂ} {a b : ℝ} (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    (∫ k in a..b, ∑ i ∈ S, f i k) = ∑ i ∈ S, ∫ k in a..b, f i k := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    have hfc : IntervalIntegrable (f c) volume a b := hf c (Finset.mem_insert_self c s)
    have hsum_int : IntervalIntegrable (fun k ↦ ∑ i ∈ s, f i k) volume a b := by
      have hs : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
        fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear hc ih hf hfc
      induction s using Finset.induction_on with
      | empty => simp
      | @insert d t hd iht =>
        simp_rw [Finset.sum_insert hd]
        exact (hs d (Finset.mem_insert_self d t)).add
          (iht fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert hc]
    rw [intervalIntegral.integral_add hfc hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_exp_I_int_sub (m : ℤ) :
    ∫ k in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (m : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, Complex.real_smul, Complex.ofReal_add]
    ring
  · set c : ℂ := Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hrew : (fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (m : ℂ))) =
        fun k : ℝ ↦ Complex.exp (c * (k : ℂ)) := by
      ext k; dsimp [c]; ring
    rw [hrew, integral_exp_mul_complex hc]
    have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      refine ⟨m, ?_⟩
      dsimp [c]; push_cast; ring
    rw [hper, sub_self, zero_div]

/-- Complex Fourier inversion formula recovering `(jointPMF P N n s t : ℂ)` from
`((tiltedMatrix θ k) ^ n) 0 s`. -/
theorem jointPMF_eq_fourier_inversion_complex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (n : ℕ) (s : ZMod 4) (t : ℤ) :
    (jointPMF P N n s t : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ k in (-Real.pi)..Real.pi,
          ((tiltedMatrix (θ : ℝ) k) ^ n) 0 s *
            Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by
  have hcongr :
      (fun k : ℝ ↦ ((tiltedMatrix (θ : ℝ) k) ^ n) 0 s *
          Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))) =
        fun k : ℝ ↦ ∑ u ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          (jointPMF P N n s u : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * ((u - t : ℤ) : ℂ)) := by
    ext k
    rw [← jointFourier_eq_tiltedMatrix_pow θ N hInd hLaw n s k, jointFourier_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hcongr, intervalIntegral_finset_sum_aux _ fun u _ ↦ by
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_I_int_sub, sub_eq_zero]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  by_cases ht : t ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)
  · rw [Finset.sum_eq_single t]
    · simp only [↓reduceIte]; field_simp [hpi]
    · intro u _ hne; simp [hne]
    · intro hnot; exact absurd ht hnot
  · have hzero : jointPMF P N n s t = 0 := by
      apply jointPMF_eq_zero_of_abs_gt
      rw [Finset.mem_Icc, not_and_or] at ht
      rcases ht with ht | ht <;> (rw [lt_abs]; omega)
    rw [hzero, Complex.ofReal_zero, Finset.sum_eq_zero]
    · simp
    · intro u hu
      have hne : u ≠ t := fun heq ↦ ht (heq ▸ hu)
      simp [hne]

/-- Real Fourier inversion formula recovering `jointPMF P N n s t` from the real part of the
inverse Fourier integral of `((tiltedMatrix θ k) ^ n) 0 s`. -/
theorem jointPMF_eq_fourier_inversion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (θ : ℝ≥0) (N : ℕ → Ω → ℕ)
    (hInd : iIndepFun N P) (hLaw : ∀ j, HasLaw (N j) (poissonMeasure θ) P)
    (n : ℕ) (s : ZMod 4) (t : ℤ) :
    jointPMF P N n s t =
      (1 / (2 * Real.pi)) *
        (∫ k in (-Real.pi)..Real.pi,
          ((tiltedMatrix (θ : ℝ) k) ^ n) 0 s *
            Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))).re := by
  have h := congr_arg Complex.re (jointPMF_eq_fourier_inversion_complex θ N hInd hLaw n s t)
  have hc : (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  rw [Complex.ofReal_re, hc, Complex.re_ofReal_mul] at h
  exact h

end Papers.arxiv_2510_12038
