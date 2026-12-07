module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TOM HUTCHCROFT, NICOLAS MONOD, OMER TAMUZ,
   "A fixed-point theorem for face maps, or deletion-tolerant random finite sets",
   arXiv:2505.21484v2 (arXiv:2505.21484), https://arxiv.org/abs/2505.21484, DOI:
   https://doi.org/10.1017/s0305004126101868. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2505_21484.FaceShiftDefs
import Mathlib.Data.Set.BoolIndicator
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Probability.Ergodic.BernoulliShift
import TauCeti.Probability.Ergodic.MeanErgodic

/-!
# Ergodic Theory of the Face Relations: A De Finetti Type Theorem

Formalization of the main ergodic theorems of Section 6 (`\label{sec:Finetti}`, lines 592--709) of
Tom Hutchcroft, Nicolas Monod, and Omer Tamuz, *A fixed-point theorem for face maps, or
deletion-tolerant random finite sets*, `arXiv:2505.21484v2` (`arXiv:2505.21484`; compiled source
`sums.tex`).

Combining the Koopman von Neumann mean ergodic theorem
(`TauCeti.Probability.birkhoffAverage_tendsto_metProjection`) with the simplicial face relations
from `Papers.arxiv_2505_21484.FaceShiftDefs`, we prove that every probability measure on
`ℕ+ → X` that is invariant and jointly ergodic under all coordinate deletion maps `faceShift i` is
an i.i.d. product measure, and that any measure-preserving representation of the face relations that
is ergodic for `s 1` but not ergodic for `s 2` admits a non-Dirac equivariant i.i.d. Bernoulli
factor on `ℕ+ → Bool`.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_21484.eq_infinitePi_of_isFaceInvariant_of_isFaceErgodic`,
  `Papers.arxiv_2505_21484.isIIDMeasure_of_isFaceInvariant_of_isFaceErgodic` — every
  face-invariant, face-ergodic probability measure on `ℕ+ → X` equals the infinite product of its
  first-coordinate marginal and is therefore i.i.d.
- `Papers.arxiv_2505_21484.exists_equivariant_bernoulli_factor` — an `s 1`-ergodic,
  non-`s 2`-ergodic measure-preserving action of the face relations on a probability space admits
  a measurable equivariant factor `φ : Θ → (ℕ+ → Bool)` whose pushforward law is i.i.d. and not a
  Dirac point mass.
- `Papers.arxiv_2505_21484.fairCoin`, `Papers.arxiv_2505_21484.fairBernoulli`,
  `Papers.arxiv_2505_21484.bernoulli_faceShift_nonvacuity` — intended-domain non-vacuity witness
  on `ℕ+ → Bool` equipped with the fair i.i.d. Bernoulli measure.

## Source correspondence

- Proposition 6.1 (`\label{prop:ergodic}`, `sums.tex`, lines 609--672):
  `Papers.arxiv_2505_21484.eq_infinitePi_of_isFaceInvariant_of_isFaceErgodic`,
  `Papers.arxiv_2505_21484.isIIDMeasure_of_isFaceInvariant_of_isFaceErgodic`.
- Proposition 6.3 (`sums.tex`, lines 682--708):
  `Papers.arxiv_2505_21484.exists_equivariant_bernoulli_factor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21484

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Topology

/-! ## Koopman Operator and Mean Ergodic Estimates -/

section KoopmanHelpers

private def shiftIdx (i : ℕ+) (k : ℕ) : ℕ+ :=
  ⟨(i : ℕ) + k, Nat.add_pos_left i.pos k⟩

private lemma shiftIdx_zero (i : ℕ+) : shiftIdx i 0 = i :=
  PNat.coe_inj.mp (Nat.add_zero (i : ℕ))

private lemma shiftIdx_succ (i : ℕ+) (k : ℕ) : shiftIdx i (k + 1) = shiftIdx i k + 1 :=
  PNat.coe_inj.mp (Nat.add_assoc (i : ℕ) k 1).symm

private lemma shiftIdx_add_one (i : ℕ+) (k : ℕ) : shiftIdx (i + 1) k = shiftIdx i k + 1 :=
  PNat.coe_inj.mp (by change (i : ℕ) + 1 + k = (i : ℕ) + k + 1; omega)

private lemma shiftIdx_one_eq (k : ℕ) : shiftIdx 1 k = Nat.succPNat k :=
  PNat.coe_inj.mp (by change 1 + k = k + 1; omega)

private lemma le_shiftIdx (i : ℕ+) (k : ℕ) : i ≤ shiftIdx i k :=
  Nat.le_add_right (i : ℕ) k

private lemma shiftIdx_eq_shiftIdx_one (M : ℕ+) (k : ℕ) :
    shiftIdx M k = shiftIdx 1 (k + M.natPred) := by
  refine PNat.coe_inj.mp ?_
  have h1 : M.natPred + 1 = (M : ℕ) := PNat.natPred_add_one M
  change (M : ℕ) + k = 1 + (k + M.natPred); omega

private lemma faceShift_one_iterate_apply {X : Type*} (k : ℕ) (ω : ℕ+ → X) (n : ℕ+) :
    (faceShift (X := X) 1)^[k] ω n = ω (shiftIdx n k) := by
  induction k generalizing n with
  | zero => simp [shiftIdx_zero]
  | succ k ih =>
      rw [Function.iterate_succ_apply', faceShift_one_apply, ih, shiftIdx_add_one, shiftIdx_succ]

private lemma compMeasurePreserving_const_lp {X : Type*} [MeasurableSpace X]
    {μ : Measure (ℕ+ → X)} [IsProbabilityMeasure μ] (i : ℕ+)
    (hmp : MeasurePreserving (faceShift i) μ μ) (c : ℝ) :
    Lp.compMeasurePreserving (faceShift i) hmp (Lp.const (2 : ℝ≥0∞) μ c) =
      Lp.const (2 : ℝ≥0∞) μ c := by
  rw [← indicatorConstLp_univ (2 : ℝ≥0∞) μ c]
  simpa only [Set.preimage_univ] using
    Lp.indicatorConstLp_compMeasurePreserving (E := ℝ) (p := 2) (f := faceShift i)
      MeasurableSet.univ (measure_ne_top μ Set.univ) c hmp

private lemma compMeasurePreserving_indicatorConstLp_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure (ℕ+ → X)} [IsProbabilityMeasure μ] {T : (ℕ+ → X) → (ℕ+ → X)}
    (hT : MeasurePreserving T μ μ) {A B : Set (ℕ+ → X)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hpre : T ⁻¹' A = B) :
    Lp.compMeasurePreserving T hT (indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)) =
      indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℝ) := by
  rw [Lp.indicatorConstLp_compMeasurePreserving]
  apply Lp.ext
  have h1 := indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := μ) (s := T ⁻¹' A)
    (hs := hA.preimage hT.measurable)
    (hμs := by rw [hT.measure_preimage hA.nullMeasurableSet]; exact measure_ne_top μ A)
    (c := (1 : ℝ))
  have h2 := indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (μ := μ) (s := B)
    (hs := hB) (hμs := measure_ne_top μ B) (c := (1 : ℝ))
  filter_upwards [h1, h2] with ω h1ω h2ω
  rw [h1ω, h2ω, hpre]

private lemma constLp_eq_smul_indicatorConstLp_univ {X : Type*} [MeasurableSpace X]
    (μ : Measure (ℕ+ → X)) [IsProbabilityMeasure μ] (c : ℝ) :
    Lp.const (2 : ℝ≥0∞) μ c =
      c • indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ) := by
  rw [indicatorConstLp_univ (2 : ℝ≥0∞) μ (1 : ℝ)]
  apply Lp.ext
  filter_upwards [Lp.coeFn_const 2 μ c, Lp.coeFn_smul c (Lp.const 2 μ (1 : ℝ)),
    Lp.coeFn_const 2 μ (1 : ℝ)] with ω hcf hsmul h1ω
  rw [hcf, hsmul, Pi.smul_apply, h1ω, Function.const_apply, Function.const_apply, smul_eq_mul,
    mul_one]

private lemma birkhoffAverage_faceShift_one_tendsto_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure (ℕ+ → X)) [IsProbabilityMeasure μ]
    (hinv : IsFaceInvariant μ) (herg1 : Ergodic (faceShift (X := X) 1) μ)
    {Z : Set X} (hZm : MeasurableSet Z) :
    let F : ℕ+ → Set (ℕ+ → X) := fun i ↦ (fun ω ↦ ω i) ⁻¹' Z
    let hFm : ∀ i : ℕ+, MeasurableSet (F i) := fun i ↦ hZm.preimage (measurable_pi_apply i)
    let f : ℕ+ → Lp ℝ 2 μ := fun i ↦
      indicatorConstLp 2 (hFm i) (measure_ne_top μ (F i)) (1 : ℝ) - Lp.const 2 μ (μ.real (F 1))
    let U1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
      (Lp.compMeasurePreservingₗᵢ ℝ (faceShift 1) (hinv.measurePreserving 1)).toContinuousLinearMap
    Tendsto (birkhoffAverage ℝ U1 id · (f 1)) atTop (𝓝 0) := by
  intro F hFm f U1
  have hmp1 : MeasurePreserving (faceShift (X := X) 1) μ μ := hinv.measurePreserving 1
  have hF_meas : ∀ i : ℕ+, μ (F i) = μ (F 1) := by
    intro i
    have hF_pre : F i = (faceShift (X := X) 1)^[i.natPred] ⁻¹' F 1 := by
      ext ω
      simp only [F, Set.mem_preimage, faceShift_one_iterate_apply, shiftIdx_one_eq,
        PNat.succPNat_natPred]
    rw [hF_pre]
    exact (hmp1.iterate i.natPred).measure_preimage (hFm 1).nullMeasurableSet
  have hF_real : ∀ i : ℕ+, μ.real (F i) = μ.real (F 1) := fun i ↦ by
    simp [measureReal_def, hF_meas i]
  have hU1_f : ∀ n : ℕ+, U1 (f n) = f (n + 1) := by
    intro n
    have hpre : faceShift (X := X) 1 ⁻¹' F n = F (n + 1) := by
      ext ω
      simp [F]
    have hind : U1 (indicatorConstLp 2 (hFm n) (measure_ne_top μ (F n)) (1 : ℝ)) =
        indicatorConstLp 2 (hFm (n + 1)) (measure_ne_top μ (F (n + 1))) (1 : ℝ) :=
      compMeasurePreserving_indicatorConstLp_eq hmp1 (hFm n) (hFm (n + 1)) hpre
    have hc : U1 (Lp.const 2 μ (μ.real (F 1))) = Lp.const 2 μ (μ.real (F 1)) :=
      compMeasurePreserving_const_lp 1 hmp1 (μ.real (F 1))
    calc
      U1 (f n) = U1 (indicatorConstLp 2 (hFm n) (measure_ne_top μ (F n)) (1 : ℝ)) -
          U1 (Lp.const 2 μ (μ.real (F 1))) := map_sub U1 _ _
      _ = f (n + 1) := by rw [hind, hc]
  have hU1_iter : ∀ k : ℕ, U1^[k] (f 1) = f (shiftIdx 1 k) := by
    intro k
    induction k with
    | zero => simp [shiftIdx_zero]
    | succ k ih => rw [Function.iterate_succ_apply', ih, shiftIdx_succ, hU1_f]
  let oneLp : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)
  have hone1 : ⟪oneLp, oneLp⟫_ℝ = 1 := by
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one MeasurableSet.univ
      MeasurableSet.univ, Set.inter_self, probReal_univ]
  have hone_inner_f : ∀ n : ℕ+, ⟪oneLp, f n⟫_ℝ = 0 := by
    intro n
    have h1 : ⟪oneLp, indicatorConstLp 2 (hFm n) (measure_ne_top μ (F n)) (1 : ℝ)⟫_ℝ =
        μ.real (F n) := by
      rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one MeasurableSet.univ (hFm n),
        Set.univ_inter]
    have h2 : ⟪oneLp, Lp.const 2 μ (μ.real (F 1))⟫_ℝ = μ.real (F 1) := by
      rw [constLp_eq_smul_indicatorConstLp_univ, inner_smul_right, hone1, mul_one]
    rw [inner_sub_right, h1, h2, hF_real n, sub_self]
  let p0 : Lp ℝ 2 μ := TauCeti.Probability.metProjection (𝕜 := ℝ) (faceShift 1) hmp1 (f 1)
  have hBA1 : Tendsto (birkhoffAverage ℝ U1 id · (f 1)) atTop (𝓝 p0) :=
    TauCeti.Probability.birkhoffAverage_tendsto_metProjection (𝕜 := ℝ) (faceShift 1) hmp1 (f 1)
  have hp0_fixed : (p0 : (ℕ+ → X) → ℝ) ∘ faceShift 1 =ᵐ[μ] p0 := by
    have hmem := TauCeti.Probability.metProjection_mem_fixedSpace (𝕜 := ℝ)
      (faceShift 1) hmp1 (f 1)
    rwa [TauCeti.Probability.mem_fixedSpace_iff,
      TauCeti.Probability.compMeasurePreserving_eq_self_iff] at hmem
  obtain ⟨c0, hc0⟩ := herg1.ae_eq_const_of_ae_eq_comp_ae (Lp.aestronglyMeasurable p0) hp0_fixed
  have hp0_eq_const : p0 = Lp.const 2 μ c0 :=
    Lp.ext (hc0.trans (Lp.coeFn_const 2 μ c0).symm)
  have hinner_BA1 : ∀ N : ℕ, ⟪oneLp, birkhoffAverage ℝ U1 id N (f 1)⟫_ℝ = 0 := by
    intro N
    simp only [birkhoffAverage, birkhoffSum, id_eq, inner_smul_right, inner_sum]
    have hzero : ∀ k ∈ Finset.range N, ⟪oneLp, U1^[k] (f 1)⟫_ℝ = 0 := fun k _ ↦ by
      rw [hU1_iter k]
      exact hone_inner_f (shiftIdx 1 k)
    rw [Finset.sum_eq_zero hzero, mul_zero]
  have hp0_inner_zero : ⟪oneLp, p0⟫_ℝ = 0 := by
    have hcont : Continuous fun y : Lp ℝ 2 μ ↦ ⟪oneLp, y⟫_ℝ :=
      continuous_inner.comp (continuous_const.prodMk continuous_id)
    have htend : Tendsto (fun N ↦ ⟪oneLp, birkhoffAverage ℝ U1 id N (f 1)⟫_ℝ) atTop
        (𝓝 ⟪oneLp, p0⟫_ℝ) := (hcont.tendsto p0).comp hBA1
    have htend0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 ⟪oneLp, p0⟫_ℝ) := by
      simpa [hinner_BA1] using htend
    exact (tendsto_const_nhds_iff.mp htend0).symm
  have hc0_zero : c0 = 0 := by
    have hp0_smul : p0 = c0 • oneLp := by
      rw [hp0_eq_const, constLp_eq_smul_indicatorConstLp_univ]
    rw [hp0_smul, inner_smul_right, hone1, mul_one] at hp0_inner_zero
    exact hp0_inner_zero
  have hp0_zero : p0 = 0 := by
    rw [hp0_eq_const, hc0_zero]
    rfl
  exact hp0_zero ▸ hBA1

private lemma birkhoffAverage_faceShift_sub_tendsto_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure (ℕ+ → X)) (M : ℕ+)
    {f : ℕ+ → Lp ℝ 2 μ} (hf_norm : ∀ i : ℕ+, ‖f i‖ ≤ 2)
    {UM U1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hUM_iter : ∀ k : ℕ, UM^[k] (f M) = f (shiftIdx M k))
    (hU1_iter : ∀ k : ℕ, U1^[k] (f 1) = f (shiftIdx 1 k)) :
    Tendsto (fun N ↦ birkhoffAverage ℝ UM id N (f M) - birkhoffAverage ℝ U1 id N (f 1))
      atTop (𝓝 0) := by
  let m : ℕ := M.natPred
  let seq : ℕ → Lp ℝ 2 μ := fun k ↦ f (shiftIdx 1 k)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbound_tendsto : Tendsto (fun N : ℕ ↦ (4 * m : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto
    (Filter.Eventually.of_forall fun N ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hsumM : ∑ k ∈ Finset.range N, UM^[k] (f M) = ∑ k ∈ Finset.range N, seq (k + m) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hUM_iter k, shiftIdx_eq_shiftIdx_one M k]
  have hsum1 : ∑ k ∈ Finset.range N, U1^[k] (f 1) = ∑ k ∈ Finset.range N, seq k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hU1_iter k]
  have htele : ∑ k ∈ Finset.range N, seq (k + m) - ∑ k ∈ Finset.range N, seq k =
      ∑ k ∈ Finset.range m, seq (N + k) - ∑ k ∈ Finset.range m, seq k := by
    have hshift : ∑ k ∈ Finset.range N, seq (k + m) = ∑ k ∈ Finset.range N, seq (m + k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm]
    have ha : ∑ k ∈ Finset.range m, seq k + ∑ k ∈ Finset.range N, seq (k + m) =
        ∑ k ∈ Finset.range (m + N), seq k := by
      rw [hshift, ← Finset.sum_range_add seq m N]
    have hb : ∑ k ∈ Finset.range N, seq k + ∑ k ∈ Finset.range m, seq (N + k) =
        ∑ k ∈ Finset.range (N + m), seq k :=
      (Finset.sum_range_add seq N m).symm
    rw [Nat.add_comm m N] at ha
    have heq := ha.trans hb.symm
    refine sub_eq_sub_iff_add_eq_add.mpr ?_
    rw [add_comm (∑ k ∈ Finset.range N, seq (k + m)), heq, add_comm]
  have hdiff_eq : birkhoffAverage ℝ UM id N (f M) - birkhoffAverage ℝ U1 id N (f 1) =
      (N : ℝ)⁻¹ • (∑ k ∈ Finset.range m, seq (N + k) - ∑ k ∈ Finset.range m, seq k) := by
    simp only [birkhoffAverage, birkhoffSum, id_eq, hsumM, hsum1, ← smul_sub, htele]
  rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hb1 : ∑ k ∈ Finset.range m, ‖seq (N + k)‖ ≤ 2 * m := by
    calc
      ∑ k ∈ Finset.range m, ‖seq (N + k)‖ ≤ ∑ _k ∈ Finset.range m, (2 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ hf_norm (shiftIdx 1 (N + k))
      _ = 2 * m := by simp [mul_comm]
  have hb2 : ∑ k ∈ Finset.range m, ‖seq k‖ ≤ 2 * m := by
    calc
      ∑ k ∈ Finset.range m, ‖seq k‖ ≤ ∑ _k ∈ Finset.range m, (2 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ hf_norm (shiftIdx 1 k)
      _ = 2 * m := by simp [mul_comm]
  have hs1 := norm_sum_le (Finset.range m) (fun k ↦ seq (N + k))
  have hs2 := norm_sum_le (Finset.range m) seq
  have hnorm_tele : ‖∑ k ∈ Finset.range m, seq (N + k) - ∑ k ∈ Finset.range m, seq k‖ ≤
      4 * m :=
    (norm_sub_le _ _).trans (by linarith)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc
    (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range m, seq (N + k) - ∑ k ∈ Finset.range m, seq k‖
        ≤ (N : ℝ)⁻¹ * (4 * m) := by gcongr
    _ = (4 * m : ℝ) / N := by rw [div_eq_inv_mul]

private lemma measure_inter_coord_eq_mul_of_faceShift_invariant {X : Type*} [MeasurableSpace X]
    (μ : Measure (ℕ+ → X)) [IsProbabilityMeasure μ]
    (hinv : IsFaceInvariant μ) (herg : IsFaceErgodic μ)
    (M : ℕ+) {G : Set (ℕ+ → X)} (hGm : MeasurableSet G) (hGinv : faceShift M ⁻¹' G = G)
    {Z : Set X} (hZm : MeasurableSet Z) :
    μ (G ∩ (fun ω : ℕ+ → X ↦ ω M) ⁻¹' Z) =
      μ G * μ ((fun ω : ℕ+ → X ↦ ω 1) ⁻¹' Z) := by
  let herg1 : Ergodic (faceShift (X := X) 1) μ :=
    ergodic_faceShift_one_of_isFaceInvariant_of_isFaceErgodic μ hinv herg
  let F : ℕ+ → Set (ℕ+ → X) := fun i ↦ (fun ω ↦ ω i) ⁻¹' Z
  have hFm : ∀ i : ℕ+, MeasurableSet (F i) := fun i ↦ hZm.preimage (measurable_pi_apply i)
  let indF : ℕ+ → Lp ℝ 2 μ := fun i ↦
    indicatorConstLp 2 (hFm i) (measure_ne_top μ (F i)) (1 : ℝ)
  let cF : Lp ℝ 2 μ := Lp.const 2 μ (μ.real (F 1))
  let f : ℕ+ → Lp ℝ 2 μ := fun i ↦ indF i - cF
  let U : ℕ+ → (Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ) := fun i ↦
    Lp.compMeasurePreservingₗᵢ ℝ (faceShift i) (hinv.measurePreserving i)
  have hU_iter_f : ∀ (i : ℕ+) (k : ℕ),
      ((U i).toContinuousLinearMap)^[k] (f i) = f (shiftIdx i k) := by
    intro i k
    induction k with
    | zero => simp [shiftIdx_zero]
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, shiftIdx_succ]
        have hpre : faceShift (X := X) i ⁻¹' F (shiftIdx i k) = F (shiftIdx i k + 1) := by
          ext ω
          simp [F, faceShift_apply_ge (le_shiftIdx i k)]
        have hind : (U i).toContinuousLinearMap (indF (shiftIdx i k)) =
            indF (shiftIdx i k + 1) :=
          compMeasurePreserving_indicatorConstLp_eq (hinv.measurePreserving i) (hFm _) (hFm _) hpre
        have hc : (U i).toContinuousLinearMap cF = cF :=
          compMeasurePreserving_const_lp i (hinv.measurePreserving i) (μ.real (F 1))
        calc
          (U i).toContinuousLinearMap (f (shiftIdx i k))
              = (U i).toContinuousLinearMap (indF (shiftIdx i k)) -
                  (U i).toContinuousLinearMap cF := map_sub _ _ _
          _ = f (shiftIdx i k + 1) := by rw [hind, hc]
  have hf_norm_le : ∀ i : ℕ+, ‖f i‖ ≤ 2 := by
    intro i
    have hreal_nonneg_i : 0 ≤ μ.real (F i) := measureReal_nonneg
    have hreal_le_i : μ.real (F i) ≤ 1 := by simp
    have hrpow : μ.real (F i) ^ (2 : ℝ)⁻¹ ≤ 1 :=
      Real.rpow_le_one hreal_nonneg_i hreal_le_i (by norm_num)
    have h1 : ‖indF i‖ ≤ 1 := by
      have hind_le := norm_indicatorConstLp_le (p := (2 : ℝ≥0∞)) (μ := μ) (s := F i)
        (hs := hFm i) (hμs := measure_ne_top μ (F i)) (c := (1 : ℝ))
      simp only [ENNReal.toReal_ofNat, one_div, norm_one, one_mul] at hind_le
      exact hind_le.trans hrpow
    have h2 : ‖cF‖ ≤ 1 := by
      have hcF_le := Lp.norm_const_le 2 μ (μ.real (F 1))
      have hreal_nonneg : 0 ≤ μ.real (F 1) := measureReal_nonneg
      have hreal_le : μ.real (F 1) ≤ 1 := by simp
      rw [probReal_univ, Real.one_rpow, mul_one, Real.norm_of_nonneg hreal_nonneg] at hcF_le
      exact hcF_le.trans hreal_le
    exact (norm_sub_le (indF i) cF).trans (by linarith)
  have hBA1_zero : Tendsto (birkhoffAverage ℝ (U 1).toContinuousLinearMap id · (f 1))
      atTop (𝓝 0) :=
    birkhoffAverage_faceShift_one_tendsto_zero μ hinv herg1 hZm
  have hdiff_tendsto := birkhoffAverage_faceShift_sub_tendsto_zero μ M hf_norm_le
    (hU_iter_f M) (hU_iter_f 1)
  have hBAM_zero : Tendsto (birkhoffAverage ℝ (U M).toContinuousLinearMap id · (f M))
      atTop (𝓝 0) := by
    simpa [sub_add_cancel] using hdiff_tendsto.add hBA1_zero
  let g : Lp ℝ 2 μ := indicatorConstLp 2 hGm (measure_ne_top μ G) (1 : ℝ)
  have hUM_g : (U M).toContinuousLinearMap g = g :=
    compMeasurePreserving_indicatorConstLp_eq (hinv.measurePreserving M) hGm hGm hGinv
  have hUM_iter_g : ∀ k : ℕ, ((U M).toContinuousLinearMap)^[k] g = g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, hUM_g]
  have hUM_inner_pres : ∀ (k : ℕ) (x y : Lp ℝ 2 μ),
      ⟪((U M).toContinuousLinearMap)^[k] x, ((U M).toContinuousLinearMap)^[k] y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro k x y
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change ⟪U M (((U M).toContinuousLinearMap)^[k] x),
          U M (((U M).toContinuousLinearMap)^[k] y)⟫_ℝ = ⟪x, y⟫_ℝ
        rw [(U M).inner_map_map, ih]
  have hinner_BAM : ∀ N : ℕ, 0 < N →
      ⟪g, birkhoffAverage ℝ (U M).toContinuousLinearMap id N (f M)⟫_ℝ = ⟪g, f M⟫_ℝ := by
    intro N hN
    simp only [birkhoffAverage, birkhoffSum, id_eq, inner_smul_right, inner_sum]
    have hterm : ∀ k ∈ Finset.range N,
        ⟪g, ((U M).toContinuousLinearMap)^[k] (f M)⟫_ℝ = ⟪g, f M⟫_ℝ := by
      intro k _
      calc
        ⟪g, ((U M).toContinuousLinearMap)^[k] (f M)⟫_ℝ
            = ⟪((U M).toContinuousLinearMap)^[k] g,
                ((U M).toContinuousLinearMap)^[k] (f M)⟫_ℝ := by rw [hUM_iter_g k]
        _ = ⟪g, f M⟫_ℝ := hUM_inner_pres k g (f M)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN0]
  have hgfM_zero : ⟪g, f M⟫_ℝ = 0 := by
    have hcont : Continuous fun y : Lp ℝ 2 μ ↦ ⟪g, y⟫_ℝ :=
      continuous_inner.comp (continuous_const.prodMk continuous_id)
    have htend : Tendsto (fun N ↦ ⟪g, birkhoffAverage ℝ (U M).toContinuousLinearMap id N (f M)⟫_ℝ)
        atTop (𝓝 ⟪g, 0⟫_ℝ) := (hcont.tendsto 0).comp hBAM_zero
    have hev : (fun N ↦ ⟪g, birkhoffAverage ℝ (U M).toContinuousLinearMap id N (f M)⟫_ℝ) =ᶠ[atTop]
        fun _ ↦ ⟪g, f M⟫_ℝ := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact hinner_BAM N hN
    have htend' : Tendsto (fun _ : ℕ ↦ ⟪g, f M⟫_ℝ) atTop (𝓝 (0 : ℝ)) := by
      simpa [inner_zero_right] using htend.congr' hev
    exact tendsto_const_nhds_iff.mp htend'
  have hinner_g_indF : ⟪g, indF M⟫_ℝ = μ.real (G ∩ F M) := by
    simpa [g, indF] using
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hGm (hFm M)
        (measure_ne_top μ G) (measure_ne_top μ (F M))
  have hinner_g_cF : ⟪g, cF⟫_ℝ = μ.real G * μ.real (F 1) := by
    have hg1 : ⟪g, indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)⟫_ℝ =
        μ.real G := by
      rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hGm MeasurableSet.univ,
        Set.inter_univ]
    rw [show cF = Lp.const 2 μ (μ.real (F 1)) from rfl, constLp_eq_smul_indicatorConstLp_univ,
      inner_smul_right, hg1, mul_comm]
  have hreal_eq : μ.real (G ∩ F M) = μ.real G * μ.real (F 1) := by
    have hsub : ⟪g, indF M⟫_ℝ - ⟪g, cF⟫_ℝ = 0 := by
      simpa [f, inner_sub_right] using hgfM_zero
    linarith
  rw [← ofReal_measureReal (μ := μ) (s := G ∩ F M) (measure_ne_top μ _),
    ← ofReal_measureReal (μ := μ) (s := G) (measure_ne_top μ _),
    ← ofReal_measureReal (μ := μ) (s := F 1) (measure_ne_top μ _),
    ← ENNReal.ofReal_mul measureReal_nonneg, hreal_eq]

end KoopmanHelpers

/-! ## Rigidity of Invariant Ergodic Measures -/

section IIDRigidity

/-- Explicit i.i.d. factorization for every face-invariant, face-ergodic probability measure on
`ℕ+ → X`: it equals the infinite product of copies of its first-coordinate marginal. -/
theorem eq_infinitePi_of_isFaceInvariant_of_isFaceErgodic {X : Type*} [MeasurableSpace X]
    (μ : Measure (ℕ+ → X)) [IsProbabilityMeasure μ]
    (hinv : IsFaceInvariant μ) (herg : IsFaceErgodic μ) :
    μ = Measure.infinitePi (fun _ : ℕ+ ↦ μ.map (fun ω ↦ ω 1)) := by
  let η : Measure X := μ.map (fun ω ↦ ω 1)
  have hprefix : ∀ (m : ℕ) (Y : ℕ+ → Set X), (∀ i : ℕ+, MeasurableSet (Y i)) →
      μ (⋂ k ∈ Finset.range m, (fun ω ↦ ω (Nat.succPNat k)) ⁻¹' Y (Nat.succPNat k)) =
        ∏ k ∈ Finset.range m, η (Y (Nat.succPNat k)) := by
    intro m Y hY
    induction m with
    | zero => simp
    | succ m ih =>
        let G : Set (ℕ+ → X) :=
          ⋂ k ∈ Finset.range m, (fun ω ↦ ω (Nat.succPNat k)) ⁻¹' Y (Nat.succPNat k)
        let M : ℕ+ := Nat.succPNat m
        have hGm : MeasurableSet G := by
          refine MeasurableSet.biInter (Finset.range m).countable_toSet fun k _ ↦ ?_
          exact (hY _).preimage (measurable_pi_apply _)
        have hGinv : faceShift (X := X) M ⁻¹' G = G :=
          faceShift_preimage_prefix_eq rfl Y
        have hinter : (⋂ k ∈ Finset.range (m + 1),
            (fun ω : ℕ+ → X ↦ ω (Nat.succPNat k)) ⁻¹' Y (Nat.succPNat k)) =
            G ∩ (fun ω : ℕ+ → X ↦ ω M) ⁻¹' Y M := by
          ext ω
          simp only [G, M, Finset.mem_range, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
          constructor
          · intro h
            exact ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h m (Nat.lt_succ_self m)⟩
          · rintro ⟨h1, h2⟩ k hk
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
            · exact h1 k hk'
            · exact h2
        rw [hinter,
          measure_inter_coord_eq_mul_of_faceShift_invariant μ hinv herg M hGm hGinv (hY M),
          ih, Finset.prod_range_succ]
        have hηM : η (Y M) = μ ((fun ω : ℕ+ → X ↦ ω 1) ⁻¹' Y M) :=
          Measure.map_apply (measurable_pi_apply (1 : ℕ+)) (hY M)
        rw [hηM]
  refine Measure.eq_infinitePi (fun _ : ℕ+ ↦ η) fun s t ht ↦ ?_
  let m : ℕ := s.sup (fun i : ℕ+ ↦ (i : ℕ))
  let t' : ℕ+ → Set X := fun i ↦ if i ∈ s then t i else Set.univ
  have ht' : ∀ i : ℕ+, MeasurableSet (t' i) := fun i ↦ by
    by_cases hi : i ∈ s
    · simp [t', hi, ht i]
    · simp [t', hi]
  have hpi_eq : (s : Set ℕ+).pi t =
      ⋂ k ∈ Finset.range m, (fun ω : ℕ+ → X ↦ ω (Nat.succPNat k)) ⁻¹' t' (Nat.succPNat k) := by
    ext ω
    simp only [Set.mem_pi, Finset.mem_coe, Set.mem_iInter, Finset.mem_range, Set.mem_preimage, t']
    constructor
    · intro h k _
      by_cases hks : Nat.succPNat k ∈ s
      · simp [hks, h _ hks]
      · simp [hks]
    · intro h i hi
      have him : (i : ℕ) ≤ m := Finset.le_sup (f := fun j : ℕ+ ↦ (j : ℕ)) hi
      have hip : i.natPred < m := by
        have h1 : i.natPred + 1 = (i : ℕ) := PNat.natPred_add_one i
        omega
      have hk := h i.natPred hip
      simp only [PNat.succPNat_natPred, hi, ↓reduceIte] at hk
      exact hk
  have hprod_eq : ∏ i ∈ s, η (t i) = ∏ k ∈ Finset.range m, η (t' (Nat.succPNat k)) := by
    have hsub : s ⊆ Finset.image Nat.succPNat (Finset.range m) := by
      intro i hi
      refine Finset.mem_image.mpr ⟨i.natPred, Finset.mem_range.mpr ?_, PNat.succPNat_natPred i⟩
      have him : (i : ℕ) ≤ m := Finset.le_sup (f := fun j : ℕ+ ↦ (j : ℕ)) hi
      have h1 : i.natPred + 1 = (i : ℕ) := PNat.natPred_add_one i
      omega
    have hprod_img :
        ∏ i ∈ Finset.image Nat.succPNat (Finset.range m), η (t' i) = ∏ i ∈ s, η (t i) := by
      rw [← Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [t', hi]
      · intro i _ his
        simp [t', his]
    rw [← hprod_img, Finset.prod_image (fun a _ b _ hab ↦ Nat.succPNat_inj.mp hab)]
  rw [hpi_eq, hprod_eq]
  exact hprefix m t' ht'

/-- Every face-invariant, face-ergodic probability measure on `ℕ+ → X` is an i.i.d. measure. -/
theorem isIIDMeasure_of_isFaceInvariant_of_isFaceErgodic {X : Type*} [MeasurableSpace X]
    (μ : Measure (ℕ+ → X)) [IsProbabilityMeasure μ]
    (hinv : IsFaceInvariant μ) (herg : IsFaceErgodic μ) :
    IsIIDMeasure μ :=
  isIIDMeasure_iff.mpr
    ⟨μ.map (fun ω ↦ ω 1), inferInstance,
      eq_infinitePi_of_isFaceInvariant_of_isFaceErgodic μ hinv herg⟩

end IIDRigidity

/-! ## Equivariant Bernoulli Factors for Non-Ergodic Second Generators -/

section BernoulliFactor

private lemma measurable_boolIndicator {Θ : Type*} [MeasurableSpace Θ]
    {E : Set Θ} (hE : MeasurableSet E) : Measurable E.boolIndicator := by
  intro t _
  rw [Set.preimage_boolIndicator_eq_union]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact hE
    · exact MeasurableSet.empty
  · split_ifs
    · exact hE.compl
    · exact MeasurableSet.empty

/-- If `s : ℕ+ → Θ → Θ` is a measure-preserving representation of the face relations on a
probability space `(Θ, μ)` such that `s 1` is ergodic and `s 2` is not ergodic, then there exists
an equivariant measurable factor `φ : Θ → (ℕ+ → Bool)` (with respect to `faceShift` on
`ℕ+ → Bool`) whose pushforward `μ.map φ` is an i.i.d. measure and not a Dirac point mass. -/
theorem exists_equivariant_bernoulli_factor {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {s : ℕ+ → Θ → Θ}
    (hmp : ∀ i : ℕ+, MeasurePreserving (s i) μ μ) (hs : SatisfiesFaceRelations s)
    (herg1 : Ergodic (s 1) μ) (hn2 : ¬ Ergodic (s 2) μ) :
    ∃ φ : Θ → (ℕ+ → Bool),
      Measurable φ ∧
      (∀ i : ℕ+, ∀ θ : Θ, φ (s i θ) = faceShift i (φ θ)) ∧
      IsIIDMeasure (μ.map φ) ∧
      (∀ x : ℕ+ → Bool, μ.map φ ≠ Measure.dirac x) := by
  have hex : ∃ E : Set Θ, MeasurableSet E ∧ s 2 ⁻¹' E = E ∧ μ E ≠ 0 ∧ μ E ≠ 1 := by
    by_contra hnone
    push Not at hnone
    refine hn2 ((ergodic_iff_prob_eq_zero_or_one (hmp 2)).mpr fun E hEm hE2 ↦ ?_)
    by_cases h0 : μ E = 0
    · exact Or.inl h0
    · exact Or.inr (hnone E hEm hE2 h0)
  rcases hex with ⟨E, hEm, hE2, hE0, hE1⟩
  let φ : Θ → (ℕ+ → Bool) := fun θ n ↦ E.boolIndicator ((s 1)^[n.natPred] θ)
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun n ↦
      (measurable_boolIndicator hEm).comp ((hmp 1).measurable.iterate n.natPred)
  have hφ_equiv : ∀ i : ℕ+, ∀ θ : Θ, φ (s i θ) = faceShift i (φ θ) := by
    intro i θ
    funext n
    by_cases hni : n < i
    · rw [faceShift_apply_lt hni]
      have hnat : n.natPred < i.natPred := PNat.natPred_lt_natPred.mpr hni
      dsimp only [φ]
      rw [iterate_one_comp_of_lt hs hnat θ]
      have hn_pred : n.natPred + 1 = (n : ℕ) := PNat.natPred_add_one n
      have hlt : (n : ℕ) < (i : ℕ) := hni
      let j : ℕ+ := ⟨(i : ℕ) - n.natPred, Nat.sub_pos_of_lt (by omega)⟩
      have hj2 : (2 : ℕ+) ≤ j := by
        change 2 ≤ (i : ℕ) - n.natPred
        omega
      have hj_pre : s j ⁻¹' E = E := preimage_eq_of_preimage_two_eq hs hE2 hj2
      by_cases hy : (s 1)^[n.natPred] θ ∈ E
      · have hsy : s j ((s 1)^[n.natPred] θ) ∈ E := by
          rwa [← Set.mem_preimage, hj_pre]
        rw [(E.mem_iff_boolIndicator _).mp hsy, (E.mem_iff_boolIndicator _).mp hy]
      · have hsy : s j ((s 1)^[n.natPred] θ) ∉ E := by
          rwa [← Set.mem_preimage, hj_pre]
        rw [(E.notMem_iff_boolIndicator _).mp hsy, (E.notMem_iff_boolIndicator _).mp hy]
    · have hin : i ≤ n := not_lt.mp hni
      rw [faceShift_apply_ge hin]
      dsimp only [φ]
      rw [iterate_one_comp_of_ge hs hin θ]
  let ν : Measure (ℕ+ → Bool) := μ.map φ
  have hφ_mp : MeasurePreserving φ μ ν := hφ_meas.measurePreserving μ
  have hν_inv : IsFaceInvariant ν := isFaceInvariant_iff.mpr fun i ↦
    hφ_mp.of_semiconj (hmp i) (fun θ ↦ hφ_equiv i θ) (measurable_faceShift i)
  have hν_erg1 : Ergodic (faceShift (X := Bool) 1) ν :=
    hφ_mp.ergodic_of_ergodic_semiconj herg1 (measurable_faceShift 1) (fun θ ↦ hφ_equiv 1 θ)
  have hν_erg : IsFaceErgodic ν :=
    (isFaceErgodic_iff_ergodic_faceShift_one ν hν_inv).mpr hν_erg1
  have hν_iid : IsIIDMeasure ν :=
    isIIDMeasure_of_isFaceInvariant_of_isFaceErgodic ν hν_inv hν_erg
  have hν_ne_dirac : ∀ x : ℕ+ → Bool, ν ≠ Measure.dirac x := by
    intro x hx
    let C : Set (ℕ+ → Bool) := (fun ω : ℕ+ → Bool ↦ ω 1) ⁻¹' {true}
    have hCm : MeasurableSet C := (measurableSet_singleton true).preimage (measurable_pi_apply 1)
    have hpreC : φ ⁻¹' C = E := by
      ext θ
      simp [C, φ, PNat.natPred, ← E.mem_iff_boolIndicator]
    have hνC : ν C = μ E := by
      rw [← hpreC]
      exact Measure.map_apply hφ_meas hCm
    rw [hx, Measure.dirac_apply' x hCm] at hνC
    by_cases hx1 : x ∈ C
    · rw [Set.indicator_of_mem hx1] at hνC
      exact hE1 hνC.symm
    · rw [Set.indicator_of_notMem hx1] at hνC
      exact hE0 hνC.symm
  exact ⟨φ, hφ_meas, hφ_equiv, hν_iid, hν_ne_dirac⟩

end BernoulliFactor

/-! ## Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Fair Bernoulli coin measure on `Bool` assigning probability `1 / 2` to each of `true` and
`false`. -/
noncomputable def fairCoin : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

/-- Definitional equation for `fairCoin`. -/
theorem fairCoin_def :
    fairCoin = ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := by
  rfl

/-- Fair i.i.d. Bernoulli sequence measure on `ℕ+ → Bool`. -/
noncomputable def fairBernoulli : Measure (ℕ+ → Bool) :=
  Measure.infinitePi (fun _ : ℕ+ ↦ fairCoin)

/-- Definitional equation for `fairBernoulli`. -/
theorem fairBernoulli_def :
    fairBernoulli = Measure.infinitePi (fun _ : ℕ+ ↦ fairCoin) := by
  rfl

/-- The fair coin measure on `Bool` is a probability measure. -/
instance instIsProbabilityMeasureFairCoin : IsProbabilityMeasure fairCoin := by
  rw [fairCoin_def]; infer_instance

/-- The fair i.i.d. Bernoulli sequence measure on `ℕ+ → Bool` is a probability measure. -/
instance instIsProbabilityMeasureFairBernoulli : IsProbabilityMeasure fairBernoulli := by
  rw [fairBernoulli_def]; infer_instance

/-- Joint intended-domain non-vacuity witness: on `ℕ+ → Bool` equipped with `fairBernoulli` and
`faceShift`, all hypotheses of the main results hold simultaneously, and `fairBernoulli` is not a
Dirac mass. -/
theorem bernoulli_faceShift_nonvacuity :
    IsProbabilityMeasure fairBernoulli ∧
    IsIIDMeasure fairBernoulli ∧
    IsFaceInvariant fairBernoulli ∧
    IsFaceErgodic fairBernoulli ∧
    SatisfiesFaceRelations (faceShift (X := Bool)) ∧
    Ergodic (faceShift (X := Bool) 1) fairBernoulli ∧
    ¬ Ergodic (faceShift (X := Bool) 2) fairBernoulli ∧
    (∀ x : ℕ+ → Bool, fairBernoulli ≠ Measure.dirac x) := by
  have hiid : IsIIDMeasure fairBernoulli :=
    fairBernoulli_def ▸ isIIDMeasure_infinitePi fairCoin
  have hinv : IsFaceInvariant fairBernoulli := hiid.isFaceInvariant
  let e : (ℕ → Bool) ≃ᵐ (ℕ+ → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ : ℕ+ ↦ Bool) Equiv.pnatEquivNat.symm
  have hmap : (Measure.infinitePi (fun _ : ℕ ↦ fairCoin)).map e = fairBernoulli := by
    rw [fairBernoulli_def]
    exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ+ ↦ fairCoin) Equiv.pnatEquivNat.symm
  have he_mp : MeasurePreserving e (Measure.infinitePi (fun _ : ℕ ↦ fairCoin)) fairBernoulli :=
    ⟨e.measurable, hmap⟩
  have he_semi : Semiconj e (TauCeti.Probability.shift Bool) (faceShift (X := Bool) 1) := by
    intro x
    funext n
    have hshift_eval :
        e (TauCeti.Probability.shift Bool x) (Equiv.pnatEquivNat.symm n.natPred) =
          TauCeti.Probability.shift Bool x n.natPred :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ+ ↦ Bool)
        Equiv.pnatEquivNat.symm (TauCeti.Probability.shift Bool x) n.natPred
    have hn1 : Equiv.pnatEquivNat.symm (n.natPred + 1) = n + 1 := PNat.coe_inj.mp (by
      have hpred : n.natPred + 1 = (n : ℕ) := PNat.natPred_add_one n
      change (n.natPred + 1) + 1 = (n : ℕ) + 1
      omega)
    have hface_eval : e x (Equiv.pnatEquivNat.symm (n.natPred + 1)) = x (n.natPred + 1) :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ+ ↦ Bool)
        Equiv.pnatEquivNat.symm x (n.natPred + 1)
    rw [Equiv.pnatEquivNat_symm_apply, PNat.succPNat_natPred] at hshift_eval
    rw [hn1] at hface_eval
    rw [hshift_eval, faceShift_one_apply, hface_eval, TauCeti.Probability.shift_apply]
  have herg_shift : Ergodic (TauCeti.Probability.shift Bool)
      (Measure.infinitePi (fun _ : ℕ ↦ fairCoin)) :=
    Measure.ergodic_shift_infinitePi_const fairCoin
  have herg1 : Ergodic (faceShift (X := Bool) 1) fairBernoulli :=
    he_mp.ergodic_of_ergodic_semiconj herg_shift (measurable_faceShift 1) he_semi
  have herg : IsFaceErgodic fairBernoulli :=
    (isFaceErgodic_iff_ergodic_faceShift_one fairBernoulli hinv).mpr herg1
  have hE_half : fairBernoulli ((fun ω : ℕ+ → Bool ↦ ω 1) ⁻¹' {true}) = 1 / 2 := by
    rw [← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton true)]
    have hmap1 : fairBernoulli.map (fun ω : ℕ+ → Bool ↦ ω 1) = fairCoin := by
      rw [fairBernoulli_def]
      exact Measure.infinitePi_map_eval (fun _ : ℕ+ ↦ fairCoin) 1
    rw [hmap1]
    have hmem : (true : Bool) ∈ ({true} : Set Bool) := Set.mem_singleton true
    have hnot : (false : Bool) ∉ ({true} : Set Bool) := by simp
    have hval := ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem
      (p := (⟨1 / 2, by norm_num⟩ : unitInterval)) (measurableSet_singleton true) hmem hnot
    have hp0 : unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = 2⁻¹ := by
      ext
      norm_num
    rw [fairCoin_def, hval, hp0]
    norm_num
  have hnot2 : ¬ Ergodic (faceShift (X := Bool) 2) fairBernoulli := by
    intro h2
    let E : Set (ℕ+ → Bool) := (fun ω : ℕ+ → Bool ↦ ω 1) ⁻¹' {true}
    have hEm : MeasurableSet E := (measurableSet_singleton true).preimage (measurable_pi_apply 1)
    have hEinv : faceShift (X := Bool) 2 ⁻¹' E = E := by
      ext ω
      simp [E]
    have h01 := h2.prob_eq_zero_or_one hEm.nullMeasurableSet (by rw [hEinv])
    rw [hE_half] at h01
    norm_num at h01
  have hne_dirac : ∀ x : ℕ+ → Bool, fairBernoulli ≠ Measure.dirac x := by
    intro x hx
    let E : Set (ℕ+ → Bool) := (fun ω : ℕ+ → Bool ↦ ω 1) ⁻¹' {true}
    have hEm : MeasurableSet E := (measurableSet_singleton true).preimage (measurable_pi_apply 1)
    have hval := hE_half
    rw [hx, Measure.dirac_apply' x hEm] at hval
    by_cases hxE : x ∈ E
    · simp only [Set.indicator_of_mem hxE, Pi.one_apply] at hval
      have hval' := congrArg ENNReal.toReal hval
      norm_num at hval'
    · simp only [Set.indicator_of_notMem hxE] at hval
      have hval' := congrArg ENNReal.toReal hval
      norm_num at hval'
  exact ⟨inferInstance, hiid, hinv, herg, satisfiesFaceRelations_faceShift Bool, herg1, hnot2,
    hne_dirac⟩

end NonVacuity

end Papers.arxiv_2505_21484
