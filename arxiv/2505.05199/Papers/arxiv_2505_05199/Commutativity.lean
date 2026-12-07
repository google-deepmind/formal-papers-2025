module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campos Venuti, Jovan Odavić,
   Alioscia Hamma, "Integrability and Chaos via fractal analysis of Spectral Form Factors:
   Gaussian approximations and exact results", arXiv:2505.05199 (v3),
   https://arxiv.org/abs/2505.05199v3, DOI: https://doi.org/10.1103/5xw1-x4kh. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05199.Defs
public import Papers.arxiv_2505_05199.KroneckerWeyl
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Commutativity of Ensemble and Infinite Time Averages (Theorem 1)

Formalizes Theorem 1 (`thm:commutativity`) and its complete proof in Appendix A
(`sec:Proof-of-commutativity`) of Campos Venuti, Odavić, and Hamma (`arXiv:2505.05199v3`),
*Integrability and Chaos via fractal analysis of Spectral Form Factors: Gaussian approximations and
exact results*.

## Main declarations

- `Papers.arxiv_2505_05199.diagSffMoment`: diagonal multi-index moment sum
  `∑_{s, r} f(s, r) δ_{n^s, n^r}`.
- `Papers.arxiv_2505_05199.sff_pow_eq_sum_multiIndex`: multi-index occupation-number expansion
  of `|χ(t)|^{2m}` (`eq:commut_start`).
- `Papers.arxiv_2505_05199.hasTimeAvg_sff_pow_of_linearIndependent`: infinite time average of
  `|χ(t)|^{2m}` equals `diagSffMoment d m` for `ℚ`-linearly independent energies.
- `Papers.arxiv_2505_05199.ae_linearIndependent_of_map_absolutelyContinuous`: almost-sure
  `ℚ`-linear independence of eigenvalues whose joint law is absolutely continuous with respect to
  Lebesgue measure.
- `Papers.arxiv_2505_05199.tendsto_integral_cexp_neg_I_mul_dot_of_ac`: Riemann–Lebesgue decay of
  off-diagonal ensemble characteristic functions under absolute continuity.
- `Papers.arxiv_2505_05199.offDiagSffEnsemble`: the off-diagonal ensemble average `O(t)`.
- `Papers.arxiv_2505_05199.thm_commutativity`: Theorem 1 establishing the four-way equality
  among the long-time limit of the ensemble average, the time average of the ensemble average,
  the ensemble average of the time average, and the almost-sure single-realization time average.
- `Papers.arxiv_2505_05199.thm_commutativity_hamiltonian`,
  `Papers.arxiv_2505_05199.thm_commutativity_hamiltonian_infTemp`: matrix-Hamiltonian versions
  for random spectral resolutions `H(x) = ∑ j, E_j(x) Π_j(x)` with constant weights `tr(ρ Π_j(x))`
  and at infinite temperature (`ρ = 1`) with constant degeneracies `tr(Π_j(x))`.

## Source correspondence

- `SFF_v5.tex` §II (`thm:commutativity`, L430–440) and Appendix A
  (`sec:Proof-of-commutativity`, `eq:commut_start`, `eq:occupation_mapping-1`, L864–923).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_05199

open scoped BigOperators Real FourierTransform
open MeasureTheory Filter Topology

/-! ### Multi-index occupation-number expansion -/

/-- The diagonal multi-index moment sum
`∑_{s, r} (∏_l d(s l) d(r l)) δ_{n^s, n^r}` giving the limiting moment of the spectral form
factor. -/
def diagSffMoment {N : ℕ} (d : Fin N → ℝ) (m : ℕ) : ℝ :=
  ∑ s : Fin m → Fin N, ∑ r : Fin m → Fin N,
    if occupationNumber s = occupationNumber r then ∏ l : Fin m, d (s l) * d (r l) else 0

lemma diagSffMoment_def {N : ℕ} (d : Fin N → ℝ) (m : ℕ) :
    diagSffMoment d m =
      ∑ s : Fin m → Fin N, ∑ r : Fin m → Fin N,
        if occupationNumber s = occupationNumber r then ∏ l : Fin m, d (s l) * d (r l) else 0 :=
  rfl

/-- Double-sum expansion of the spectral form factor
`|χ(t)|² = ∑_{i, j} d_i d_j e^{-i t (E_i - E_j)}`. -/
lemma sff_eq_double_sum {N : ℕ} (d E : Fin N → ℝ) (t : ℝ) :
    ((sff d E t : ℝ) : ℂ) =
      ∑ i : Fin N, ∑ j : Fin N,
        ((d i * d j : ℝ) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * ((E i - E j : ℝ) : ℂ))) := by
  rw [sff_def]
  have hnorm : ((‖sffAmplitude d E t‖ ^ 2 : ℝ) : ℂ) =
      sffAmplitude d E t * starRingEnd ℂ (sffAmplitude d E t) := by
    simpa [Complex.ofReal_pow] using (Complex.mul_conj' (sffAmplitude d E t)).symm
  rw [hnorm, sffAmplitude_def, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, map_mul, map_mul,
    Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
  have hmul :
      ((d i : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (E i : ℂ)))) *
        ((d j : ℂ) * Complex.exp (-(-Complex.I * (t : ℂ) * (E j : ℂ)))) =
      ((d i * d j : ℝ) : ℂ) *
        (Complex.exp (-(Complex.I * (t : ℂ) * (E i : ℂ))) *
          Complex.exp (-(-Complex.I * (t : ℂ) * (E j : ℂ)))) := by
    push_cast; ring
  rw [hmul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Multi-index occupation-number expansion of `|χ(t)|^{2m}` as a double sum over `m`-tuples
`s, r : Fin m → Fin N`. -/
theorem sff_pow_eq_sum_multiIndex {N : ℕ} (d E : Fin N → ℝ) (m : ℕ) (t : ℝ) :
    ((sff d E t ^ m : ℝ) : ℂ) =
      ∑ s : Fin m → Fin N, ∑ r : Fin m → Fin N,
        ((∏ l : Fin m, d (s l) * d (r l) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (t : ℂ) *
            ((∑ k : Fin N,
              ((occupationNumber s k : ℝ) - (occupationNumber r k : ℝ)) * E k : ℝ) : ℂ))) := by
  rw [Complex.ofReal_pow, sff_eq_double_sum]
  have hpair :
      (∑ i : Fin N, ∑ j : Fin N,
        ((d i * d j : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (t : ℂ) * ((E i - E j : ℝ) : ℂ)))) =
      ∑ p : Fin N × Fin N,
        ((d p.1 * d p.2 : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (t : ℂ) * ((E p.1 - E p.2 : ℝ) : ℂ))) :=
    (Fintype.sum_prod_type fun p : Fin N × Fin N ↦
      ((d p.1 * d p.2 : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (t : ℂ) * ((E p.1 - E p.2 : ℝ) : ℂ)))).symm
  rw [hpair, Finset.sum_pow', Fintype.piFinset_univ]
  let e : (Fin m → Fin N × Fin N) ≃ (Fin m → Fin N) × (Fin m → Fin N) :=
    Equiv.arrowProdEquivProdArrow (Fin m) (fun _ ↦ Fin N) (fun _ ↦ Fin N)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have hsymm : ∀ l : Fin m, e.symm (s, r) l = (s l, r l) := fun _ ↦ rfl
  simp only [hsymm]
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.exp_sum]
  congr 2
  have hexp :
      ∑ l : Fin m, -(Complex.I * (t : ℂ) * ((E (s l) - E (r l) : ℝ) : ℂ)) =
        -(Complex.I * (t : ℂ) *
          (((∑ l : Fin m, E (s l) - ∑ l : Fin m, E (r l) : ℝ) : ℂ))) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 2
    push_cast
    rw [Finset.sum_sub_distrib]
  have hsub :
      ∑ k : Fin N, (occupationNumber s k : ℝ) * E k -
        ∑ k : Fin N, (occupationNumber r k : ℝ) * E k =
      ∑ k : Fin N, ((occupationNumber s k : ℝ) - (occupationNumber r k : ℝ)) * E k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hexp, sum_comp_eq_sum_occupationNumber E s, sum_comp_eq_sum_occupationNumber E r, hsub]

/-- For `ℚ`-linearly independent energies `E`, the energy difference
`∑ k, (n^s_k - n^r_k) E_k` vanishes if and only if the occupation-number vectors coincide. -/
lemma sum_sub_occupationNumber_mul_eq_zero_iff {N m : ℕ} {E : Fin N → ℝ}
    (hE : LinearIndependent ℚ E) (s r : Fin m → Fin N) :
    (∑ k : Fin N, ((occupationNumber s k : ℝ) - (occupationNumber r k : ℝ)) * E k = 0) ↔
      occupationNumber s = occupationNumber r := by
  constructor
  · intro hsum
    let q : Fin N → ℚ := fun k ↦ (occupationNumber s k : ℚ) - (occupationNumber r k : ℚ)
    have hq : ∑ k : Fin N, q k • E k = 0 := by
      simpa [q, Rat.smul_def] using hsum
    have hcoeff := (Fintype.linearIndependent_iff.mp hE) q hq
    ext k
    have hk : (occupationNumber s k : ℚ) = (occupationNumber r k : ℚ) := sub_eq_zero.mp (hcoeff k)
    exact Nat.cast_injective hk
  · intro hocc
    simp [hocc]

/-- Under `ℚ`-linear independence of the eigenenergies `E`, the infinite time average of
`|χ(t)|^{2m}` equals the diagonal multi-index moment `diagSffMoment d m`. -/
theorem hasTimeAvg_sff_pow_of_linearIndependent {N : ℕ} (d E : Fin N → ℝ)
    (hE : LinearIndependent ℚ E) (m : ℕ) :
    HasTimeAvg (fun t : ℝ ↦ sff d E t ^ m) (diagSffMoment d m) := by
  let ω : (Fin m → Fin N) → (Fin m → Fin N) → ℝ := fun s r ↦
    ∑ k : Fin N, ((occupationNumber s k : ℝ) - (occupationNumber r k : ℝ)) * E k
  let c : (Fin m → Fin N) → (Fin m → Fin N) → ℝ := fun s r ↦
    ∏ l : Fin m, d (s l) * d (r l)
  have hterm : ∀ s r : Fin m → Fin N,
      HasTimeAvg
        (fun t : ℝ ↦ ((c s r : ℝ) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (ω s r : ℂ))))
        (((if occupationNumber s = occupationNumber r then c s r else 0 : ℝ) : ℂ)) := by
    intro s r
    have hbase := (hasTimeAvg_cexp_neg_I_mul (ω s r)).const_mul_complex ((c s r : ℝ) : ℂ)
    have hlim :
        ((c s r : ℝ) : ℂ) * (if ω s r = 0 then (1 : ℂ) else 0) =
          (((if occupationNumber s = occupationNumber r then c s r else 0 : ℝ) : ℂ)) := by
      have hiff : ω s r = 0 ↔ occupationNumber s = occupationNumber r :=
        sum_sub_occupationNumber_mul_eq_zero_iff hE s r
      by_cases hsr : occupationNumber s = occupationNumber r
      · simp [hiff.mpr hsr, hsr]
      · simp [mt hiff.mp hsr, hsr]
    rwa [hlim] at hbase
  have hinner : ∀ s : Fin m → Fin N,
      HasTimeAvg
        (fun t : ℝ ↦ ∑ r : Fin m → Fin N,
          ((c s r : ℝ) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (ω s r : ℂ))))
        (∑ r : Fin m → Fin N,
          (((if occupationNumber s = occupationNumber r then c s r else 0 : ℝ) : ℂ))) := by
    intro s
    refine HasTimeAvg.finset_sum Finset.univ (fun r _ ↦ hterm s r) fun r _ T _ ↦ ?_
    exact (Continuous.intervalIntegrable (by fun_prop) 0 T)
  have houter :
      HasTimeAvg
        (fun t : ℝ ↦ ∑ s : Fin m → Fin N, ∑ r : Fin m → Fin N,
          ((c s r : ℝ) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (ω s r : ℂ))))
        (∑ s : Fin m → Fin N, ∑ r : Fin m → Fin N,
          (((if occupationNumber s = occupationNumber r then c s r else 0 : ℝ) : ℂ))) := by
    refine HasTimeAvg.finset_sum Finset.univ (fun s _ ↦ hinner s) fun s _ T _ ↦ ?_
    exact (Continuous.intervalIntegrable (by fun_prop) 0 T)
  have hcomplex :
      HasTimeAvg (fun t : ℝ ↦ ((sff d E t ^ m : ℝ) : ℂ)) ((diagSffMoment d m : ℝ) : ℂ) := by
    have hfun : (fun t : ℝ ↦ ((sff d E t ^ m : ℝ) : ℂ)) =
        (fun t : ℝ ↦ ∑ s : Fin m → Fin N, ∑ r : Fin m → Fin N,
          ((c s r : ℝ) : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (ω s r : ℂ)))) := by
      ext t
      exact sff_pow_eq_sum_multiIndex d E m t
    have hval : ((diagSffMoment d m : ℝ) : ℂ) =
        ∑ s : Fin m → Fin N, ∑ r : Fin m → Fin N,
          (((if occupationNumber s = occupationNumber r then c s r else 0 : ℝ) : ℂ)) := by
      rw [diagSffMoment_def]
      push_cast
      rfl
    rw [hfun, hval]
    exact houter
  have hre := hcomplex.re fun T _ ↦
    (Complex.continuous_ofReal.comp ((continuous_sff d E).pow m)).intervalIntegrable 0 T
  simpa only [Complex.ofReal_re] using hre

/-! ### Almost-sure rational independence under absolute continuity -/

/-- If the induced law `μ.map E` of the eigenenergy vector `E : Ω → Fin N → ℝ` is absolutely
continuous with respect to Lebesgue measure on `Fin N → ℝ`, then `E x` is linearly independent over
`ℚ` for `μ`-almost every `x`. -/
theorem ae_linearIndependent_of_map_absolutelyContinuous
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {E : Ω → Fin N → ℝ} (hEm : Measurable E) (hac : μ.map E ≪ volume) :
    ∀ᵐ x ∂μ, LinearIndependent ℚ (E x) := by
  have hall : ∀ᵐ x ∂μ, ∀ q : Fin N → ℚ, q ≠ 0 → ∑ k : Fin N, (q k : ℝ) * E x k ≠ 0 := by
    rw [ae_all_iff]
    intro q
    by_cases hq : q = 0
    · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hq hne
    · have hne_q : ∃ k₀ : Fin N, q k₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hq (funext h)
      rcases hne_q with ⟨k₀, hk₀⟩
      let φ : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ ∑ k : Fin N, (q k : ℝ) * v k
          map_add' := fun u v ↦ by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a v ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring }
      let S : Submodule ℝ (Fin N → ℝ) := LinearMap.ker φ
      have hS_ne_top : S ≠ ⊤ := by
        intro htop
        let e₀ : Fin N → ℝ := Pi.single k₀ (1 : ℝ)
        have hmem : e₀ ∈ S := by
          rw [htop]
          exact Submodule.mem_top
        have hval : φ e₀ = 0 := hmem
        have hcalc : φ e₀ = (q k₀ : ℝ) := by
          classical
          change ∑ k : Fin N, (q k : ℝ) * e₀ k = (q k₀ : ℝ)
          rw [Finset.sum_eq_single k₀]
          · simp [e₀]
          · intro k _ hk
            simp [e₀, Pi.single_eq_of_ne hk]
          · intro hmem'
            exact absurd (Finset.mem_univ k₀) hmem'
        rw [hcalc] at hval
        exact hk₀ (Rat.cast_eq_zero.mp hval)
      have hvol_zero : (volume : Measure (Fin N → ℝ)) (S : Set (Fin N → ℝ)) = 0 :=
        Measure.addHaar_submodule volume S hS_ne_top
      have hmap_zero : (μ.map E) (S : Set (Fin N → ℝ)) = 0 := hac hvol_zero
      have hS_set : (S : Set (Fin N → ℝ)) = {v : Fin N → ℝ | ∑ k : Fin N, (q k : ℝ) * v k = 0} :=
        rfl
      have hS_meas : MeasurableSet (S : Set (Fin N → ℝ)) := by
        rw [hS_set]
        exact (isClosed_eq (by fun_prop) continuous_const).measurableSet
      have hpre_zero : μ {x : Ω | ∑ k : Fin N, (q k : ℝ) * E x k = 0} = 0 := by
        have hpre_eq : {x : Ω | ∑ k : Fin N, (q k : ℝ) * E x k = 0} = E ⁻¹' (S : Set (Fin N → ℝ)) :=
          rfl
        rw [hpre_eq, ← Measure.map_apply hEm hS_meas, hmap_zero]
      have hae_ne : ∀ᵐ x ∂μ, ∑ k : Fin N, (q k : ℝ) * E x k ≠ 0 := by
        rw [ae_iff]
        simpa using hpre_zero
      filter_upwards [hae_ne] with x hx _ using hx
  filter_upwards [hall] with x hx
  rw [Fintype.linearIndependent_iff]
  intro q hq
  by_contra hnot
  have hne : q ≠ 0 := fun h0 ↦ hnot fun k ↦ by simp [h0]
  have hsum0 : ∑ k : Fin N, (q k : ℝ) * E x k = 0 := by
    simpa [Rat.smul_def] using hq
  exact hx q hne hsum0

/-! ### Riemann–Lebesgue decay of off-diagonal ensemble averages -/

/-- Under absolute continuity of `μ.map E` with respect to Lebesgue measure on `Fin N → ℝ`, the
ensemble characteristic function `t ↦ ∫ x, exp(-i t (v · E x)) ∂μ` vanishes as `t → ∞` for every
nonzero integer frequency vector `v : Fin N → ℤ`. -/
theorem tendsto_integral_cexp_neg_I_mul_dot_of_ac
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {E : Ω → Fin N → ℝ} (hEm : Measurable E) (hac : μ.map E ≪ volume)
    (v : Fin N → ℤ) (hv : v ≠ 0) :
    Tendsto
      (fun t : ℝ ↦
        ∫ x, Complex.exp (-(Complex.I * (t : ℂ) * ((∑ k : Fin N, (v k : ℝ) * E x k : ℝ) : ℂ))) ∂μ)
      atTop (𝓝 0) := by
  let ν : Measure (Fin N → ℝ) := μ.map E
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hEm.aemeasurable).mpr inferInstance
  let p : (Fin N → ℝ) → ℂ := fun u ↦ (((ν.rnDeriv volume u).toReal : ℝ) : ℂ)
  let L : StrongDual ℝ (Fin N → ℝ) :=
    ∑ k : Fin N, (v k : ℝ) • ContinuousLinearMap.proj (R := ℝ) k
  have hL_apply : ∀ u : Fin N → ℝ, L u = ∑ k : Fin N, (v k : ℝ) * u k := by
    intro u
    simp [L, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hL_ne : L ≠ 0 := by
    have hex : ∃ k₀ : Fin N, v k₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    rcases hex with ⟨k₀, hk₀⟩
    intro h0
    let e₀ : Fin N → ℝ := Pi.single k₀ (1 : ℝ)
    have hval : L e₀ = 0 := by rw [h0]; rfl
    rw [hL_apply] at hval
    have hcalc : ∑ k : Fin N, (v k : ℝ) * e₀ k = (v k₀ : ℝ) := by
      classical
      rw [Finset.sum_eq_single k₀]
      · simp [e₀]
      · intro k _ hk
        simp [e₀, Pi.single_eq_of_ne hk]
      · intro hmem
        exact absurd (Finset.mem_univ k₀) hmem
    rw [hcalc] at hval
    exact hk₀ (Int.cast_eq_zero.mp hval)
  have hpos : 0 < ‖L‖ / (2 * Real.pi) :=
    div_pos (norm_pos_iff.mpr hL_ne) (by positivity)
  have hdist : Tendsto (fun t : ℝ ↦ dist ((t / (2 * Real.pi)) • L) (0 : StrongDual ℝ (Fin N → ℝ)))
      atTop atTop := by
    refine Tendsto.congr' ?_ (tendsto_id.atTop_mul_const hpos)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ht (by positivity))]
    dsimp only [id_eq]
    ring
  have hcocomp : Tendsto (fun t : ℝ ↦ (t / (2 * Real.pi)) • L)
      atTop (cocompact (StrongDual ℝ (Fin N → ℝ))) :=
    tendsto_cocompact_of_tendsto_dist_comp_atTop 0 hdist
  have hrl : Tendsto (fun t : ℝ ↦
      ∫ u : Fin N → ℝ, 𝐞 (-(((t / (2 * Real.pi)) • L) u)) • p u ∂volume) atTop (𝓝 0) :=
    (tendsto_integral_exp_smul_cocompact p (volume : Measure (Fin N → ℝ))).comp hcocomp
  refine hrl.congr fun t ↦ ?_
  symm
  have hg_cont : Continuous (fun u : Fin N → ℝ ↦
      Complex.exp (-(Complex.I * (t : ℂ) * ((∑ k : Fin N, (v k : ℝ) * u k : ℝ) : ℂ)))) := by
    fun_prop
  calc
    ∫ x, Complex.exp (-(Complex.I * (t : ℂ) * ((∑ k : Fin N, (v k : ℝ) * E x k : ℝ) : ℂ))) ∂μ
        = ∫ u : Fin N → ℝ,
            Complex.exp (-(Complex.I * (t : ℂ) * ((∑ k : Fin N, (v k : ℝ) * u k : ℝ) : ℂ))) ∂ν := by
          exact (integral_map hEm.aemeasurable hg_cont.aestronglyMeasurable).symm
    _ = ∫ u : Fin N → ℝ,
          Complex.exp (-(Complex.I * (t : ℂ) * ((∑ k : Fin N, (v k : ℝ) * u k : ℝ) : ℂ)))
            ∂(volume.withDensity (ν.rnDeriv volume)) := by
          rw [Measure.withDensity_rnDeriv_eq ν volume hac]
    _ = ∫ u : Fin N → ℝ,
          (ν.rnDeriv volume u).toReal •
            Complex.exp (-(Complex.I * (t : ℂ) * ((∑ k : Fin N, (v k : ℝ) * u k : ℝ) : ℂ)))
            ∂volume :=
          integral_withDensity_eq_integral_toReal_smul
            (Measure.measurable_rnDeriv ν volume) (Measure.rnDeriv_lt_top ν volume) _
    _ = ∫ u : Fin N → ℝ, 𝐞 (-(((t / (2 * Real.pi)) • L) u)) • p u ∂volume := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
          dsimp only
          simp only [Circle.smul_def, Real.fourierChar_apply, FunLike.coe_smul, Pi.smul_apply,
            hL_apply u, smul_eq_mul, Complex.real_smul]
          have harg :
              ((2 * Real.pi * -((t / (2 * Real.pi)) * ∑ k : Fin N, (v k : ℝ) * u k) : ℝ) : ℂ) *
                Complex.I =
              -(Complex.I * (t : ℂ) * ((∑ k : Fin N, (v k : ℝ) * u k : ℝ) : ℂ)) := by
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            push_cast
            field_simp [hpi]
          rw [harg]
          simp only [p]
          ring

/-! ### Off-diagonal ensemble average and Theorem 1 -/

/-- The off-diagonal ensemble average
`O(t) = ∑_{n^s ≠ n^r} (∏_l d(s l) d(r l)) ∫ exp(-i t (E(x) · (n^s - n^r))) dμ(x)`. -/
noncomputable def offDiagSffEnsemble {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (E : Ω → Fin N → ℝ) (d : Fin N → ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  ∑ s : Fin m → Fin N, ∑ r : Fin m → Fin N,
    if occupationNumber s ≠ occupationNumber r then
      ((∏ l : Fin m, d (s l) * d (r l) : ℝ) : ℂ) *
        ∫ x, Complex.exp (-(Complex.I * (t : ℂ) *
          ((∑ k : Fin N,
            ((occupationNumber s k : ℝ) - (occupationNumber r k : ℝ)) * E x k : ℝ) : ℂ))) ∂μ
    else 0

lemma offDiagSffEnsemble_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (E : Ω → Fin N → ℝ) (d : Fin N → ℝ) (m : ℕ) (t : ℝ) :
    offDiagSffEnsemble μ E d m t =
      ∑ s : Fin m → Fin N, ∑ r : Fin m → Fin N,
        if occupationNumber s ≠ occupationNumber r then
          ((∏ l : Fin m, d (s l) * d (r l) : ℝ) : ℂ) *
            ∫ x, Complex.exp (-(Complex.I * (t : ℂ) *
              ((∑ k : Fin N,
                ((occupationNumber s k : ℝ) - (occupationNumber r k : ℝ)) * E x k : ℝ) : ℂ))) ∂μ
        else 0 :=
  rfl

private lemma integrable_cexp_neg_I_mul_dot
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    {E : Ω → Fin N → ℝ} (hEm : Measurable E) (w : Fin N → ℝ) (t : ℝ) :
    Integrable
      (fun x : Ω ↦ Complex.exp (-(Complex.I * (t : ℂ) * ((∑ k : Fin N, w k * E x k : ℝ) : ℂ))))
      μ := by
  have hcont : Continuous
      (fun u : Fin N → ℝ ↦
        Complex.exp (-(Complex.I * (t : ℂ) * ((∑ k : Fin N, w k * u k : ℝ) : ℂ)))) := by
    fun_prop
  refine Integrable.of_bound (hcont.measurable.comp hEm).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have harg :
      -(Complex.I * (t : ℂ) * ((∑ k : Fin N, w k * E x k : ℝ) : ℂ)) =
        ((-(t * ∑ k : Fin N, w k * E x k) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma integrable_finset_sum_complex {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_complex s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Decomposition of the ensemble-averaged spectral form factor moment into its diagonal plateau
and off-diagonal oscillating part: `E_x[|χ_x(t)|^{2m}] = diagSffMoment d m + O(t)`. -/
theorem integral_sff_pow_eq_diag_add_offDiag
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    (E : Ω → Fin N → ℝ) (hEm : Measurable E) (d : Fin N → ℝ) (m : ℕ) (t : ℝ) :
    ((∫ x, sff d (E x) t ^ m ∂μ : ℝ) : ℂ) =
      ((diagSffMoment d m : ℝ) : ℂ) + offDiagSffEnsemble μ E d m t := by
  let w : (Fin m → Fin N) → (Fin m → Fin N) → Fin N → ℝ := fun s r k ↦
    (occupationNumber s k : ℝ) - (occupationNumber r k : ℝ)
  let c : (Fin m → Fin N) → (Fin m → Fin N) → ℝ := fun s r ↦
    ∏ l : Fin m, d (s l) * d (r l)
  have hterm_int : ∀ s r : Fin m → Fin N,
      Integrable
        (fun x : Ω ↦
          ((c s r : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (t : ℂ) * ((∑ k : Fin N, w s r k * E x k : ℝ) : ℂ))))
        μ := fun s r ↦ (integrable_cexp_neg_I_mul_dot hEm (w s r) t).const_mul _
  have hcast :
      ((∫ x, sff d (E x) t ^ m ∂μ : ℝ) : ℂ) = ∫ x, ((sff d (E x) t ^ m : ℝ) : ℂ) ∂μ :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [hcast]
  have hfun : (fun x : Ω ↦ ((sff d (E x) t ^ m : ℝ) : ℂ)) =
      fun x : Ω ↦ ∑ s : Fin m → Fin N, ∑ r : Fin m → Fin N,
        ((c s r : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (t : ℂ) * ((∑ k : Fin N, w s r k * E x k : ℝ) : ℂ))) := by
    ext x
    exact sff_pow_eq_sum_multiIndex d (E x) m t
  rw [hfun, integral_finset_sum_complex Finset.univ fun s _ ↦
    integrable_finset_sum_complex Finset.univ fun r _ ↦ hterm_int s r]
  simp_rw [integral_finset_sum_complex Finset.univ fun r _ ↦ hterm_int _ r, integral_const_mul]
  rw [diagSffMoment_def, offDiagSffEnsemble_def]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hsr : occupationNumber s = occupationNumber r
  · have hw0 : ∀ k : Fin N, w s r k = 0 := fun k ↦ by simp [w, hsr]
    simp only [hsr, ↓reduceIte, ne_eq, not_true_eq_false, add_zero]
    simp [hw0, c]
  · simp [hsr, w, c]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∑ i ∈ s, f i t) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Under absolute continuity of `μ.map E`, the off-diagonal ensemble average `O(t)` vanishes as
`t → ∞`. -/
theorem tendsto_offDiagSffEnsemble_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    (E : Ω → Fin N → ℝ) (hEm : Measurable E) (hac : μ.map E ≪ volume)
    (d : Fin N → ℝ) (m : ℕ) :
    Tendsto (offDiagSffEnsemble μ E d m) atTop (𝓝 0) := by
  have hdef : offDiagSffEnsemble μ E d m = fun t : ℝ ↦
      ∑ s : Fin m → Fin N, ∑ r : Fin m → Fin N,
        if occupationNumber s ≠ occupationNumber r then
          ((∏ l : Fin m, d (s l) * d (r l) : ℝ) : ℂ) *
            ∫ x, Complex.exp (-(Complex.I * (t : ℂ) *
              ((∑ k : Fin N,
                ((occupationNumber s k : ℝ) - (occupationNumber r k : ℝ)) * E x k : ℝ) : ℂ))) ∂μ
        else 0 := by
    ext t; exact offDiagSffEnsemble_def μ E d m t
  rw [hdef]
  refine tendsto_finset_sum_zero Finset.univ fun s _ ↦ ?_
  refine tendsto_finset_sum_zero Finset.univ fun r _ ↦ ?_
  by_cases hsr : occupationNumber s = occupationNumber r
  · simp only [hsr, ne_eq, not_true_eq_false, ↓reduceIte]
    exact tendsto_const_nhds
  · simp only [hsr, ne_eq, not_false_eq_true, ↓reduceIte]
    let v : Fin N → ℤ := fun k ↦ (occupationNumber s k : ℤ) - (occupationNumber r k : ℤ)
    have hv : v ≠ 0 := by
      intro hv0
      apply hsr
      ext k
      have hk : (occupationNumber s k : ℤ) - (occupationNumber r k : ℤ) = 0 := congr_fun hv0 k
      exact Int.ofNat.inj (sub_eq_zero.mp hk)
    have hrl := tendsto_integral_cexp_neg_I_mul_dot_of_ac hEm hac v hv
    have hEq : ∀ t : ℝ,
        ∫ x, Complex.exp (-(Complex.I * (t : ℂ) *
          ((∑ k : Fin N,
            ((occupationNumber s k : ℝ) - (occupationNumber r k : ℝ)) * E x k : ℝ) : ℂ))) ∂μ =
        ∫ x, Complex.exp (-(Complex.I * (t : ℂ) *
          ((∑ k : Fin N, (v k : ℝ) * E x k : ℝ) : ℂ))) ∂μ := by
      intro t
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have hsum :
          ∑ k : Fin N, ((occupationNumber s k : ℝ) - (occupationNumber r k : ℝ)) * E x k =
            ∑ k : Fin N, (v k : ℝ) * E x k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [v]
      dsimp only
      rw [hsum]
    simp_rw [hEq]
    simpa using hrl.const_mul ((∏ l : Fin m, d (s l) * d (r l) : ℝ) : ℂ)

/-- Continuity of the ensemble-averaged spectral form factor moment `t ↦ E_x[|χ_x(t)|^{2m}]`. -/
lemma continuous_integral_sff_pow
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    (E : Ω → Fin N → ℝ) (hEm : Measurable E) (d : Fin N → ℝ) (m : ℕ) :
    Continuous (fun t : ℝ ↦ ∫ x, sff d (E x) t ^ m ∂μ) := by
  let B : ℝ := ((∑ j : Fin N, |d j|) ^ 2) ^ m
  refine MeasureTheory.continuous_of_dominated (bound := fun _ : Ω ↦ B) ?_ ?_
    (integrable_const B) ?_
  · intro t
    have hcontE : Continuous (fun u : Fin N → ℝ ↦ sff d u t ^ m) := by
      have hamp : Continuous (fun u : Fin N → ℝ ↦ sffAmplitude d u t) := by
        have heq : (fun u : Fin N → ℝ ↦ sffAmplitude d u t) =
            fun u : Fin N → ℝ ↦
              ∑ j : Fin N, (d j : ℂ) * Complex.exp (-(Complex.I * (t : ℂ) * (u j : ℂ))) := by
          ext u; exact sffAmplitude_def d u t
        rw [heq]
        fun_prop
      have hsff : (fun u : Fin N → ℝ ↦ sff d u t ^ m) =
          fun u : Fin N → ℝ ↦ (‖sffAmplitude d u t‖ ^ 2) ^ m := by
        ext u; rw [sff_def]
      rw [hsff]
      exact (hamp.norm.pow 2).pow m
    exact (hcontE.measurable.comp hEm).aestronglyMeasurable
  · intro t
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sff_nonneg d (E x) t) m), sff_def]
    refine pow_le_pow_left₀ (sq_nonneg _) ?_ m
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sffAmplitude_le d (E x) t) 2
  · exact Filter.Eventually.of_forall fun x ↦ (continuous_sff d (E x)).pow m

/-- Commutativity of ensemble and infinite time averages for random spectral form factor moments:
if `μ.map E ≪ volume`, then the long-time limit of the ensemble average, the infinite time average
of the ensemble average, the almost-sure single-realization infinite time average, and the ensemble
average of the infinite time average all coincide and equal `diagSffMoment d m`. -/
theorem thm_commutativity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    (E : Ω → Fin N → ℝ) (hEm : Measurable E) (hac : μ.map E ≪ volume)
    (d : Fin N → ℝ) (m : ℕ) :
    Tendsto (fun t : ℝ ↦ ∫ x, sff d (E x) t ^ m ∂μ) atTop (𝓝 (diagSffMoment d m)) ∧
    HasTimeAvg (fun t : ℝ ↦ ∫ x, sff d (E x) t ^ m ∂μ) (diagSffMoment d m) ∧
    (∀ᵐ x ∂μ, HasTimeAvg (fun t : ℝ ↦ sff d (E x) t ^ m) (diagSffMoment d m)) ∧
    ∫ x, timeAvg (fun t : ℝ ↦ sff d (E x) t ^ m) ∂μ = diagSffMoment d m := by
  have h1 : Tendsto (fun t : ℝ ↦ ∫ x, sff d (E x) t ^ m ∂μ) atTop (𝓝 (diagSffMoment d m)) := by
    have hcomplex :
        Tendsto (fun t : ℝ ↦ ((∫ x, sff d (E x) t ^ m ∂μ : ℝ) : ℂ))
          atTop (𝓝 ((diagSffMoment d m : ℝ) : ℂ)) := by
      have hadd :=
        (tendsto_const_nhds (x := ((diagSffMoment d m : ℝ) : ℂ))).add
          (tendsto_offDiagSffEnsemble_zero E hEm hac d m)
      rw [add_zero] at hadd
      exact hadd.congr fun t ↦ (integral_sff_pow_eq_diag_add_offDiag E hEm d m t).symm
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hcomplex
    simpa only [Function.comp_def, Complex.ofReal_re] using hre
  have h2 : HasTimeAvg (fun t : ℝ ↦ ∫ x, sff d (E x) t ^ m ∂μ) (diagSffMoment d m) :=
    hasTimeAvg_of_tendsto
      (fun T _ ↦ (continuous_integral_sff_pow E hEm d m).intervalIntegrable 0 T) h1
  have h3 : ∀ᵐ x ∂μ, HasTimeAvg (fun t : ℝ ↦ sff d (E x) t ^ m) (diagSffMoment d m) := by
    filter_upwards [ae_linearIndependent_of_map_absolutelyContinuous hEm hac] with x hx
    exact hasTimeAvg_sff_pow_of_linearIndependent d (E x) hx m
  have h4 : ∫ x, timeAvg (fun t : ℝ ↦ sff d (E x) t ^ m) ∂μ = diagSffMoment d m := by
    have hae_eq : ∀ᵐ x ∂μ, timeAvg (fun t : ℝ ↦ sff d (E x) t ^ m) = diagSffMoment d m :=
      h3.mono fun x hx ↦ hx.timeAvg_eq
    rw [integral_congr_ae hae_eq, integral_const, probReal_univ, one_smul]
  exact ⟨h1, h2, h3, h4⟩

/-- Explicit commutativity and almost-sure realization-independence equalities for the infinite
time average and ensemble average of `sff d (E x) t ^ m`. -/
theorem timeAvg_integral_eq_integral_timeAvg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ}
    (E : Ω → Fin N → ℝ) (hEm : Measurable E) (hac : μ.map E ≪ volume)
    (d : Fin N → ℝ) (m : ℕ) :
    timeAvg (fun t : ℝ ↦ ∫ x, sff d (E x) t ^ m ∂μ) =
      ∫ x, timeAvg (fun t : ℝ ↦ sff d (E x) t ^ m) ∂μ ∧
    ∀ᵐ x ∂μ, timeAvg (fun t : ℝ ↦ sff d (E x) t ^ m) =
      timeAvg (fun t : ℝ ↦ ∫ y, sff d (E y) t ^ m ∂μ) := by
  obtain ⟨_, h2, h3, h4⟩ := thm_commutativity E hEm hac d m
  refine ⟨h2.timeAvg_eq.trans h4.symm, ?_⟩
  filter_upwards [h3] with x hx
  rw [hx.timeAvg_eq, h2.timeAvg_eq]

/-! ### Matrix-Hamiltonian commutativity theorems -/

/-- Random matrix-Hamiltonian commutativity theorem: for a random Hamiltonian
`H(x) = ∑ j, E_j(x) P_j(x)` resolved into mutually orthogonal idempotent projectors summing to `1`,
an operator `ρ` with `x`-independent spectral weights `tr(ρ P_j(x)) = d_j`, and absolutely
continuous eigenvalue law `μ.map E ≪ volume`, the long-time ensemble limit, time-averaged ensemble
moment, almost-sure single-realization time average, and ensemble-averaged time average of
`‖tr(ρ exp(-i t H(x)))‖^{2m}` all equal `diagSffMoment d m`. -/
theorem thm_commutativity_hamiltonian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {D N : ℕ}
    (ρ : Matrix (Fin D) (Fin D) ℂ)
    (E : Ω → Fin N → ℝ) (hEm : Measurable E) (hac : μ.map E ≪ volume)
    (d : Fin N → ℝ) (P : Ω → Fin N → Matrix (Fin D) (Fin D) ℂ)
    (hidem : ∀ x j, P x j * P x j = P x j)
    (horth : ∀ x j k, j ≠ k → P x j * P x k = 0)
    (hsum : ∀ x, ∑ j : Fin N, P x j = 1)
    (hd : ∀ x j, (ρ * P x j).trace = (d j : ℂ))
    (m : ℕ) :
    Tendsto
      (fun t : ℝ ↦
        ∫ x, ‖(ρ * NormedSpace.exp
          ((-(Complex.I * (t : ℂ))) • ∑ j : Fin N, (E x j : ℂ) • P x j)).trace‖ ^ (2 * m) ∂μ)
      atTop (𝓝 (diagSffMoment d m)) ∧
    HasTimeAvg
      (fun t : ℝ ↦
        ∫ x, ‖(ρ * NormedSpace.exp
          ((-(Complex.I * (t : ℂ))) • ∑ j : Fin N, (E x j : ℂ) • P x j)).trace‖ ^ (2 * m) ∂μ)
      (diagSffMoment d m) ∧
    (∀ᵐ x ∂μ,
      HasTimeAvg
        (fun t : ℝ ↦
          ‖(ρ * NormedSpace.exp
            ((-(Complex.I * (t : ℂ))) • ∑ j : Fin N, (E x j : ℂ) • P x j)).trace‖ ^ (2 * m))
        (diagSffMoment d m)) ∧
    ∫ x, timeAvg
      (fun t : ℝ ↦
        ‖(ρ * NormedSpace.exp
          ((-(Complex.I * (t : ℂ))) • ∑ j : Fin N, (E x j : ℂ) • P x j)).trace‖ ^ (2 * m)) ∂μ =
      diagSffMoment d m := by
  have hbridge : ∀ x : Ω, ∀ t : ℝ,
      ‖(ρ * NormedSpace.exp
        ((-(Complex.I * (t : ℂ))) • ∑ j : Fin N, (E x j : ℂ) • P x j)).trace‖ ^ (2 * m) =
        sff d (E x) t ^ m := by
    intro x t
    rw [trace_mul_exp_spectralResolution ρ (E x) d (P x) (hidem x) (horth x) (hsum x) (hd x) t,
      pow_mul, ← sff_def]
  simp_rw [hbridge]
  exact thm_commutativity E hEm hac d m

/-- Infinite-temperature (`ρ = 1`) matrix-Hamiltonian commutativity corollary: when the spectral
projectors `P_j(x)` have `x`-independent degeneracies `tr(P_j(x)) = deg j`, all four averages of
`‖tr(exp(-i t H(x)))‖^{2m}` coincide and equal `diagSffMoment (fun j ↦ (deg j : ℝ)) m`. -/
theorem thm_commutativity_hamiltonian_infTemp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {D N : ℕ}
    (E : Ω → Fin N → ℝ) (hEm : Measurable E) (hac : μ.map E ≪ volume)
    (deg : Fin N → ℕ) (P : Ω → Fin N → Matrix (Fin D) (Fin D) ℂ)
    (hidem : ∀ x j, P x j * P x j = P x j)
    (horth : ∀ x j k, j ≠ k → P x j * P x k = 0)
    (hsum : ∀ x, ∑ j : Fin N, P x j = 1)
    (hdeg : ∀ x j, (P x j).trace = (deg j : ℂ))
    (m : ℕ) :
    Tendsto
      (fun t : ℝ ↦
        ∫ x, ‖(NormedSpace.exp
          ((-(Complex.I * (t : ℂ))) • ∑ j : Fin N, (E x j : ℂ) • P x j)).trace‖ ^ (2 * m) ∂μ)
      atTop (𝓝 (diagSffMoment (fun j ↦ (deg j : ℝ)) m)) ∧
    HasTimeAvg
      (fun t : ℝ ↦
        ∫ x, ‖(NormedSpace.exp
          ((-(Complex.I * (t : ℂ))) • ∑ j : Fin N, (E x j : ℂ) • P x j)).trace‖ ^ (2 * m) ∂μ)
      (diagSffMoment (fun j ↦ (deg j : ℝ)) m) ∧
    (∀ᵐ x ∂μ,
      HasTimeAvg
        (fun t : ℝ ↦
          ‖(NormedSpace.exp
            ((-(Complex.I * (t : ℂ))) • ∑ j : Fin N, (E x j : ℂ) • P x j)).trace‖ ^ (2 * m))
        (diagSffMoment (fun j ↦ (deg j : ℝ)) m)) ∧
    ∫ x, timeAvg
      (fun t : ℝ ↦
        ‖(NormedSpace.exp
          ((-(Complex.I * (t : ℂ))) • ∑ j : Fin N, (E x j : ℂ) • P x j)).trace‖ ^ (2 * m)) ∂μ =
      diagSffMoment (fun j ↦ (deg j : ℝ)) m := by
  have hd : ∀ x j, ((1 : Matrix (Fin D) (Fin D) ℂ) * P x j).trace = (((deg j : ℝ) : ℂ)) := by
    intro x j
    rw [Matrix.one_mul, hdeg x j, Complex.ofReal_natCast]
  simpa only [Matrix.one_mul] using
    thm_commutativity_hamiltonian (1 : Matrix (Fin D) (Fin D) ℂ) E hEm hac
      (fun j ↦ (deg j : ℝ)) P hidem horth hsum hd m

end Papers.arxiv_2505_05199
