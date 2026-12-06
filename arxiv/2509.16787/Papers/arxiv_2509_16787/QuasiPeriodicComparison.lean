module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.Floquet
public import PaperLib.Probability.AntiConcentration.LeastCommonDenom

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Degenerate Periodic Hopping Counterexample and Quasi-Periodic Liouville Comparison

Formalization of two structural comparisons for Rui Han and Moises Gomez Solis, *On the Ballistic
Transport for limit-periodic Jacobi Matrices* (`arXiv:2509.16787v1`), proved under standard Lean
axioms:
- Necessity of the uniform positive lower bound $\inf_n a_n > 0$: when a $q$-periodic Jacobi
  operator has $a_{n_0} = 0$ at some site $n_0$, it admits a nonzero eigenstate supported in the
  finite box $[n_0 + 1, n_0 + q]$ whose Schrödinger time evolution is purely phase-stationary and
  has vanishing upper and lower quantum transport exponents for all $p > 0$.
- Local periodic approximation for quasi-periodic discrete Schrödinger operators with Liouville
  frequencies on $\ell^2(\mathbb{Z}; \mathbb{C})$ restricted to exponentially large boxes
  $[-e^{\beta q / 2}, e^{\beta q / 2}]$.

## Main declarations

- `exists_localized_eigenstate_of_periodic_zero`: construction of a compactly supported eigenstate
  in $[n_0 + 1, n_0 + q]$ with stationary Schrödinger dynamics and zero transport exponents when
  $a_{n_0} = 0$ for a $q$-periodic Jacobi operator.
- `torusDist_eq_ciInf`, `periodic_torusDist`, `torusDist_int_mul_le`,
  `torusDist_le_iff_exists_int`: infimum, $1$-periodicity, and integer-scaling properties of
  `ProbabilityTheory.torusDist` ($\|x\|_{\mathbb{T}}$).
- `quasiPeriodicPotential`, `quasiPeriodicSchrodinger`, `isPeriodic_quasiPeriodicPotential`:
  bounded quasi-periodic potentials $v(\theta + n\omega)$, associated discrete Schrödinger
  operators $H_{\omega,\theta}$, and $q$-periodicity at rational frequencies $p/q$.
- `boxCutoff`, `norm_quasiPeriodicSchrodinger_sub_boxCutoff_le`,
  `exists_periodic_approx_of_torusDist_le`: finite-box cutoff projection on $[-L, L]$ and the
  local periodic approximation bounds on $[-e^{\beta q / 2}, e^{\beta q / 2}]$.

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Section 1, Remark on $\inf_n a_n \ge 1/R > 0$:
  `exists_localized_eigenstate_of_periodic_zero` under standard Lean axioms.
- Section 6: `torusDist_eq_ciInf`, `periodic_torusDist`,
  `torusDist_int_mul_le`, `torusDist_le_iff_exists_int`, `quasiPeriodicPotential`,
  `quasiPeriodicSchrodinger`, `isPeriodic_quasiPeriodicPotential`, `boxCutoff`,
  `norm_quasiPeriodicSchrodinger_sub_boxCutoff_le`, and
  `exists_periodic_approx_of_torusDist_le` under standard Lean axioms.

## Formalization notes

None in this module; see `Papers/arxiv_2509_16787/README.md` (`## Formalization Notes`) for
paper-wide notes.
-/

public section

noncomputable section

open Filter Topology Complex
open scoped BigOperators ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2509_16787

/-! ### Necessity of Positive Hopping: Periodic $a_{n_0} = 0$ Counterexample -/

private def embedBox (q : ℕ) (n₀ : ℤ) (v : EuclideanSpace ℂ (Fin q)) : L2Z :=
  ∑ k : Fin q, v.ofLp k • lp.single 2 (n₀ + 1 + (k.1 : ℤ)) (1 : ℂ)

private lemma embedBox_smul (q : ℕ) (n₀ : ℤ) (c : ℂ) (v : EuclideanSpace ℂ (Fin q)) :
    embedBox q n₀ (c • v) = c • embedBox q n₀ v := by
  simp only [embedBox, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul]

private lemma embedBox_apply_box (q : ℕ) (n₀ : ℤ) (v : EuclideanSpace ℂ (Fin q)) (k : Fin q) :
    embedBox q n₀ v (n₀ + 1 + (k.1 : ℤ)) = v.ofLp k := by
  simp only [embedBox, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_single, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hne : n₀ + 1 + (k.1 : ℤ) ≠ n₀ + 1 + (j.1 : ℤ) :=
      fun heq ↦ hjk (Fin.ext (by omega))
    simp [hne]
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

private lemma embedBox_apply_of_notMem (q : ℕ) (n₀ : ℤ) (v : EuclideanSpace ℂ (Fin q)) {n : ℤ}
    (hn : n ∉ Set.Icc (n₀ + 1) (n₀ + (q : ℤ))) :
    embedBox q n₀ v n = 0 := by
  simp only [embedBox, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_single, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk_mem : n₀ + 1 + (k.1 : ℤ) ∈ Set.Icc (n₀ + 1) (n₀ + (q : ℤ)) :=
    ⟨by omega, by have := k.2; omega⟩
  have hne : n ≠ n₀ + 1 + (k.1 : ℤ) := fun heq ↦ hn (heq ▸ hk_mem)
  simp [hne]

private def boxJacobiMatrix (q : ℕ) (a b : LInftyReal) (n₀ : ℤ) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦
    (if i = j then (b (n₀ + 1 + (i.1 : ℤ)) : ℂ) else 0) +
    (if i.1 + 1 = j.1 then (a (n₀ + 1 + (i.1 : ℤ)) : ℂ) else 0) +
    (if j.1 + 1 = i.1 then (a (n₀ + 1 + (j.1 : ℤ)) : ℂ) else 0)

private lemma isHermitian_boxJacobiMatrix (q : ℕ) (a b : LInftyReal) (n₀ : ℤ) :
    (boxJacobiMatrix q a b n₀).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, boxJacobiMatrix, Matrix.of_apply, RCLike.star_def,
    map_add, apply_ite (starRingEnd ℂ), map_zero, Complex.conj_ofReal]
  by_cases hij : i = j
  · subst hij; ring
  · simp only [hij, Ne.symm hij, ↓reduceIte]; ring

private lemma jacobiOperator_embedBox {q : ℕ} {a b : LInftyReal} (hp : isPeriodic q a b)
    {n₀ : ℤ} (ha0 : a n₀ = 0) (v : EuclideanSpace ℂ (Fin q)) :
    JacobiOperator.jacobiOperator a b (embedBox q n₀ v) =
      embedBox q n₀ (WithLp.toLp 2 (boxJacobiMatrix q a b n₀ *ᵥ v.ofLp)) := by
  have haq : a (n₀ + (q : ℤ)) = 0 := (hp.2 n₀).1.trans ha0
  ext n
  by_cases hn : n ∈ Set.Icc (n₀ + 1) (n₀ + (q : ℤ))
  · obtain ⟨hn_lo, hn_hi⟩ := hn
    let i : Fin q := ⟨(n - (n₀ + 1)).toNat, by omega⟩
    have hni : n = n₀ + 1 + (i.1 : ℤ) := by dsimp only [i]; omega
    rw [hni, embedBox_apply_box, JacobiOperator.jacobiOperator_apply, embedBox_apply_box]
    simp only [Matrix.mulVec, dotProduct, boxJacobiMatrix, Matrix.of_apply,
      add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    have hdiag : (∑ x : Fin q, if i = x then (b (n₀ + 1 + (i.1 : ℤ)) : ℂ) * v.ofLp x else 0) =
        (b (n₀ + 1 + (i.1 : ℤ)) : ℂ) * v.ofLp i := by
      rw [Finset.sum_ite_eq]; simp
    have hup : (∑ x : Fin q, if i.1 + 1 = x.1 then (a (n₀ + 1 + (i.1 : ℤ)) : ℂ) * v.ofLp x
        else 0) = (a (n₀ + 1 + (i.1 : ℤ)) : ℂ) * embedBox q n₀ v (n₀ + 1 + (i.1 : ℤ) + 1) := by
      by_cases hi : i.1 + 1 < q
      · let j₁ : Fin q := ⟨i.1 + 1, hi⟩
        rw [Finset.sum_eq_single j₁]
        · have hidx : n₀ + 1 + (i.1 : ℤ) + 1 = n₀ + 1 + (j₁.1 : ℤ) := by dsimp only [j₁]; omega
          rw [hidx, embedBox_apply_box]; simp [j₁]
        · intro x _ hxj
          simp [show i.1 + 1 ≠ x.1 from fun heq ↦ hxj (Fin.ext heq.symm)]
        · exact fun hj ↦ absurd (Finset.mem_univ j₁) hj
      · have hsum0 : (∑ x : Fin q, if i.1 + 1 = x.1 then
            (a (n₀ + 1 + (i.1 : ℤ)) : ℂ) * v.ofLp x else 0) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp [show i.1 + 1 ≠ x.1 by have := x.2; omega]
        have hout : n₀ + 1 + (i.1 : ℤ) + 1 ∉ Set.Icc (n₀ + 1) (n₀ + (q : ℤ)) := by
          simp only [Set.mem_Icc, not_and_or, not_le]; right; have := i.2; omega
        rw [hsum0, embedBox_apply_of_notMem q n₀ v hout, mul_zero]
    have hlow : (∑ x : Fin q, if x.1 + 1 = i.1 then (a (n₀ + 1 + (x.1 : ℤ)) : ℂ) * v.ofLp x
        else 0) = (a (n₀ + 1 + (i.1 : ℤ) - 1) : ℂ) *
          embedBox q n₀ v (n₀ + 1 + (i.1 : ℤ) - 1) := by
      by_cases hi0 : 0 < i.1
      · let j₂ : Fin q := ⟨i.1 - 1, by omega⟩
        rw [Finset.sum_eq_single j₂]
        · have hidx : n₀ + 1 + (i.1 : ℤ) - 1 = n₀ + 1 + (j₂.1 : ℤ) := by dsimp only [j₂]; omega
          have hj₂ : j₂.1 + 1 = i.1 := by dsimp only [j₂]; omega
          rw [hidx, embedBox_apply_box]; simp [hj₂]
        · intro x _ hxj
          have hne : x.1 + 1 ≠ i.1 := fun heq ↦ hxj (Fin.ext (by dsimp only [j₂]; omega))
          simp [hne]
        · exact fun hj ↦ absurd (Finset.mem_univ j₂) hj
      · have hsum0 : (∑ x : Fin q, if x.1 + 1 = i.1 then
            (a (n₀ + 1 + (x.1 : ℤ)) : ℂ) * v.ofLp x else 0) = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by simp [show x.1 + 1 ≠ i.1 by omega]
        have hout : n₀ + 1 + (i.1 : ℤ) - 1 ∉ Set.Icc (n₀ + 1) (n₀ + (q : ℤ)) := by
          simp only [Set.mem_Icc, not_and_or, not_le]; left; omega
        rw [hsum0, embedBox_apply_of_notMem q n₀ v hout, mul_zero]
    rw [hdiag, hup, hlow]; ring
  · rw [embedBox_apply_of_notMem q n₀ _ hn, JacobiOperator.jacobiOperator_apply,
      embedBox_apply_of_notMem q n₀ v hn, mul_zero, add_zero]
    have h1 : (a n : ℂ) * embedBox q n₀ v (n + 1) = 0 := by
      by_cases hn0 : n = n₀
      · subst hn0; simp [ha0]
      · have hout : n + 1 ∉ Set.Icc (n₀ + 1) (n₀ + (q : ℤ)) := by
          simp only [Set.mem_Icc] at hn ⊢; omega
        rw [embedBox_apply_of_notMem q n₀ v hout, mul_zero]
    have h2 : (a (n - 1) : ℂ) * embedBox q n₀ v (n - 1) = 0 := by
      by_cases hnq : n = n₀ + (q : ℤ) + 1
      · subst hnq
        rw [show n₀ + (q : ℤ) + 1 - 1 = n₀ + (q : ℤ) by ring, haq]; simp
      · have hout : n - 1 ∉ Set.Icc (n₀ + 1) (n₀ + (q : ℤ)) := by
          simp only [Set.mem_Icc] at hn ⊢; omega
        rw [embedBox_apply_of_notMem q n₀ v hout, mul_zero]
    rw [h1, h2, add_zero]

private lemma schrodingerPropagator_apply_of_eigenstate (T : L2Z →L[ℂ] L2Z) {ϕ : L2Z} {E : ℝ}
    (heig : T ϕ = (E : ℂ) • ϕ) (t : ℝ) :
    schrodingerPropagator T t ϕ =
      Complex.exp (-(Complex.I * (t : ℂ) * (E : ℂ))) • ϕ := by
  let z : ℂ := -(Complex.I * (t : ℂ))
  have hzE : -(Complex.I * (t : ℂ) * (E : ℂ)) = z * (E : ℂ) := by
    dsimp only [z]
    ring
  have hpow : ∀ k : ℕ, ((z • T) ^ k) ϕ = (z * (E : ℂ)) ^ k • ϕ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        smul_apply, map_smul, heig, smul_smul, smul_smul, pow_succ']
      congr 1
      ring
  rw [schrodingerPropagator_def, hzE]
  change NormedSpace.exp (z • T) ϕ = Complex.exp (z * (E : ℂ)) • ϕ
  rw [Complex.exp_eq_exp_ℂ]
  let evϕ : (L2Z →L[ℂ] L2Z) →L[ℂ] L2Z := ContinuousLinearMap.apply ℂ L2Z ϕ
  let smulϕ : ℂ →L[ℂ] L2Z := (ContinuousLinearMap.id ℂ ℂ).smulRight ϕ
  have hsumT : Summable (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (z • T) ^ k) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) (z • T)
  have hsumC : Summable (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹) • (z * (E : ℂ)) ^ k) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) (z * (E : ℂ))
  change evϕ (NormedSpace.exp (z • T)) = smulϕ (NormedSpace.exp (z * (E : ℂ)))
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), NormedSpace.exp_eq_tsum (𝕂 := ℂ),
    evϕ.map_tsum hsumT, smulϕ.map_tsum hsumC]
  refine tsum_congr fun k ↦ ?_
  simp only [evϕ, smulϕ, ContinuousLinearMap.apply_apply, smul_apply, hpow k,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_smul, smul_eq_mul]

private lemma transportExp_eq_zero_of_eigenstate (T : L2Z →L[ℂ] L2Z) {ϕ : L2Z} {E : ℝ}
    (heig : T ϕ = (E : ℂ) • ϕ) {p : ℝ} (hp : 0 < p) :
    upperTransportExp T p ϕ = 0 ∧ lowerTransportExp T p ϕ = 0 := by
  have hmom : ∀ t : ℝ, positionMoment T p ϕ t = positionMoment T p ϕ 0 := by
    intro t
    simp only [positionMoment_def]
    refine tsum_congr fun n ↦ ?_
    rw [schrodingerPropagator_apply_of_eigenstate T heig t,
      schrodingerPropagator_apply_of_eigenstate T heig 0]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
    have h1 : -(Complex.I * (t : ℂ) * (E : ℂ)) = ((-t * E : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have h0 : -(Complex.I * ((0 : ℝ) : ℂ) * (E : ℂ)) = 0 := by simp
    rw [h1, Complex.norm_exp_ofReal_mul_I, h0, Complex.exp_zero, norm_one]
  have hlim : Tendsto (fun t : ℝ ↦ Real.log (positionMoment T p ϕ t) / (p * Real.log t))
      atTop (𝓝 0) := by
    simp_rw [hmom]
    exact tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop hp Real.tendsto_log_atTop)
  rw [upperTransportExp_def, lowerTransportExp_def]
  exact ⟨hlim.limsup_eq, hlim.liminf_eq⟩

/-- When a $q$-periodic Jacobi matrix has $a_{n_0} = 0$ at some site $n_0$, it admits a nonzero
eigenstate $\phi \in \mathcal{S}(\mathbb{Z}) \cap \mathfrak{D}(X)$ supported in the finite box
$[n_0 + 1, n_0 + q]$ whose Schrödinger evolution is stationary up to a scalar phase and whose
upper and lower quantum transport exponents vanish for every $p > 0$. -/
theorem exists_localized_eigenstate_of_periodic_zero {q : ℕ} {a b : LInftyReal}
    (hp : isPeriodic q a b) {n₀ : ℤ} (ha0 : a n₀ = 0) :
    ∃ (ϕ : L2Z) (E : ℝ),
      ϕ ≠ 0 ∧
      (∀ n : ℤ, n ∉ Set.Icc (n₀ + 1) (n₀ + (q : ℤ)) → ϕ n = 0) ∧
      inDiscreteSchwartz ϕ ∧
      inPositionDomain ϕ ∧
      JacobiOperator.jacobiOperator a b ϕ = (E : ℂ) • ϕ ∧
      (∀ t : ℝ,
        schrodingerPropagator (JacobiOperator.jacobiOperator a b) t ϕ =
          Complex.exp (-(Complex.I * (t : ℂ) * (E : ℂ))) • ϕ) ∧
      (∀ p : ℝ, 0 < p →
        upperTransportExp (JacobiOperator.jacobiOperator a b) p ϕ = 0 ∧
          lowerTransportExp (JacobiOperator.jacobiOperator a b) p ϕ = 0) := by
  let hM := isHermitian_boxJacobiMatrix q a b n₀
  let j₀ : Fin q := ⟨0, hp.1⟩
  let v : EuclideanSpace ℂ (Fin q) := hM.eigenvectorBasis j₀
  let E : ℝ := hM.eigenvalues j₀
  let ϕ : L2Z := embedBox q n₀ v
  have hv_norm : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 j₀
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, norm_zero] at hv_norm
    norm_num at hv_norm
  have hϕ_ne : ϕ ≠ 0 := by
    intro hϕ0
    apply hv_ne
    ext k
    have hk := congrArg (fun ψ : L2Z ↦ ψ (n₀ + 1 + (k.1 : ℤ))) hϕ0
    simpa [ϕ, embedBox_apply_box] using hk
  have hsupp : ∀ n : ℤ, n ∉ Set.Icc (n₀ + 1) (n₀ + (q : ℤ)) → ϕ n = 0 :=
    fun _ hn ↦ embedBox_apply_of_notMem q n₀ v hn
  have hschwartz : inDiscreteSchwartz ϕ := by
    rw [inDiscreteSchwartz_iff]
    intro p _
    refine summable_of_ne_finset_zero (s := Finset.Icc (n₀ + 1) (n₀ + (q : ℤ))) fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [hsupp n hn, norm_zero, mul_zero]
  have hpos : inPositionDomain ϕ := by
    rw [inPositionDomain_iff]
    refine memℓp_gen ?_
    refine summable_of_ne_finset_zero (s := Finset.Icc (n₀ + 1) (n₀ + (q : ℤ))) fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    simp [hsupp n hn]
  have heig : JacobiOperator.jacobiOperator a b ϕ = (E : ℂ) • ϕ := by
    dsimp only [ϕ]
    rw [jacobiOperator_embedBox hp ha0 v]
    have hmul : WithLp.toLp 2 (boxJacobiMatrix q a b n₀ *ᵥ v.ofLp) = (E : ℂ) • v := by
      ext k
      have hm := congrFun (hM.mulVec_eigenvectorBasis j₀) k
      simpa [v, E, Algebra.smul_def] using hm
    rw [hmul, embedBox_smul]
  refine ⟨ϕ, E, hϕ_ne, hsupp, hschwartz, hpos, heig,
    schrodingerPropagator_apply_of_eigenstate _ heig,
    fun p hp_pos ↦ transportExp_eq_zero_of_eigenstate _ heig hp_pos⟩

/-! ### Torus Distance, Quasi-Periodic Schrödinger Operators, and Liouville Box Bounds -/

/-- Characterization of `ProbabilityTheory.torusDist x` as $\inf_{m \in \mathbb{Z}} |x - m|$. -/
theorem torusDist_eq_ciInf (x : ℝ) :
    ProbabilityTheory.torusDist x = ⨅ m : ℤ, |x - (m : ℝ)| := by
  have hbdd : BddBelow (Set.range fun m : ℤ ↦ |x - (m : ℝ)|) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩
  exact le_antisymm (le_ciInf (ProbabilityTheory.torusDist_le_abs_sub_int x))
    (by simpa [ProbabilityTheory.torusDist_def] using ciInf_le hbdd (round x))

/-- `ProbabilityTheory.torusDist` is $1$-periodic on $\mathbb{R}$. -/
lemma periodic_torusDist : Function.Periodic ProbabilityTheory.torusDist 1 := by
  intro x
  simpa using ProbabilityTheory.torusDist_add_int x 1

/-- Submultiplicative bound $\|j x\|_{\mathbb{T}} \le |j| \, \|x\|_{\mathbb{T}}$ for
$j \in \mathbb{Z}$. -/
lemma torusDist_int_mul_le (j : ℤ) (x : ℝ) :
    ProbabilityTheory.torusDist ((j : ℝ) * x) ≤
      |(j : ℝ)| * ProbabilityTheory.torusDist x := by
  calc ProbabilityTheory.torusDist ((j : ℝ) * x)
      ≤ |(j : ℝ) * x - ((j * round x : ℤ) : ℝ)| :=
        ProbabilityTheory.torusDist_le_abs_sub_int _ (j * round x)
    _ = |(j : ℝ) * (x - (round x : ℝ))| := by
        push_cast
        ring_nf
    _ = |(j : ℝ)| * ProbabilityTheory.torusDist x := by
        rw [abs_mul, ProbabilityTheory.torusDist_def]

/-- $\|x\|_{\mathbb{T}} \le B$ if and only if $|x - p| \le B$ for some integer $p \in \mathbb{Z}$.
-/
theorem torusDist_le_iff_exists_int (x B : ℝ) :
    ProbabilityTheory.torusDist x ≤ B ↔ ∃ p : ℤ, |x - (p : ℝ)| ≤ B := by
  constructor
  · intro h
    exact ⟨round x, by rwa [← ProbabilityTheory.torusDist_def]⟩
  · rintro ⟨p, hp⟩
    exact (ProbabilityTheory.torusDist_le_abs_sub_int x p).trans hp

private lemma memℓp_quasiPeriodicPotential {v : ℝ → ℝ} (hv_per : Function.Periodic v 1)
    (hv_cont : Continuous v) (ω θ : ℝ) :
    Memℓp (fun n : ℤ ↦ v (θ + (n : ℝ) * ω)) ⊤ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image (s := Set.Icc (0 : ℝ) 1) hv_cont.norm).bddAbove
  refine memℓp_infty ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  let x := θ + (n : ℝ) * ω
  have hx_eq : v (θ + (n : ℝ) * ω) = v (Int.fract x) := by
    calc v x = v (Int.fract x + (⌊x⌋ : ℝ) * 1) := by simp [Int.fract_add_floor]
      _ = v (Int.fract x) := hv_per.int_mul ⌊x⌋ (Int.fract x)
  rw [hx_eq]
  exact hM ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, rfl⟩

/-- Bounded $\ell^\infty(\mathbb{Z}; \mathbb{R})$ potential $n \mapsto v(\theta + n\omega)$
associated with a continuous $1$-periodic hull function $v : \mathbb{R} \to \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def quasiPeriodicPotential (v : ℝ → ℝ) (hv_per : Function.Periodic v 1) (hv_cont : Continuous v)
    (ω θ : ℝ) : LInftyReal :=
  ⟨fun n : ℤ ↦ v (θ + (n : ℝ) * ω), memℓp_quasiPeriodicPotential hv_per hv_cont ω θ⟩

/-- Evaluation of `quasiPeriodicPotential` at site `n : ℤ`. -/
@[simp, grind =]
lemma quasiPeriodicPotential_apply (v : ℝ → ℝ) (hv_per : Function.Periodic v 1)
    (hv_cont : Continuous v) (ω θ : ℝ) (n : ℤ) :
    quasiPeriodicPotential v hv_per hv_cont ω θ n = v (θ + (n : ℝ) * ω) := by rfl

/-- Bounded quasi-periodic discrete Schrödinger operator
$(H_{\omega,\theta}\psi)_n = \psi_{n+1} + v(\theta + n\omega)\psi_n + \psi_{n-1}$ on
$\ell^2(\mathbb{Z}; \mathbb{C})$. -/
@[nolint defsWithUnderscore]
def quasiPeriodicSchrodinger (v : ℝ → ℝ) (hv_per : Function.Periodic v 1) (hv_cont : Continuous v)
    (ω θ : ℝ) : L2Z →L[ℂ] L2Z :=
  JacobiOperator.discreteSchrodinger (quasiPeriodicPotential v hv_per hv_cont ω θ)

/-- Definitional formula for `quasiPeriodicSchrodinger`. -/
lemma quasiPeriodicSchrodinger_def (v : ℝ → ℝ) (hv_per : Function.Periodic v 1)
    (hv_cont : Continuous v) (ω θ : ℝ) :
    quasiPeriodicSchrodinger v hv_per hv_cont ω θ =
      JacobiOperator.discreteSchrodinger (quasiPeriodicPotential v hv_per hv_cont ω θ) := by rfl

/-- Sitewise evaluation of `quasiPeriodicSchrodinger`. -/
@[simp, grind =]
lemma quasiPeriodicSchrodinger_apply (v : ℝ → ℝ) (hv_per : Function.Periodic v 1)
    (hv_cont : Continuous v) (ω θ : ℝ) (ψ : L2Z) (n : ℤ) :
    quasiPeriodicSchrodinger v hv_per hv_cont ω θ ψ n =
      ψ (n + 1) + (v (θ + (n : ℝ) * ω) : ℂ) * ψ n + ψ (n - 1) := by
  simp [quasiPeriodicSchrodinger_def]

/-- At a rational frequency $\omega = p / q$ ($q > 0$), the coefficient pair
$(1, v(\theta + n p / q))$ is $q$-periodic. -/
theorem isPeriodic_quasiPeriodicPotential (v : ℝ → ℝ) (hv_per : Function.Periodic v 1)
    (hv_cont : Continuous v) {q : ℕ} (hq : 0 < q) (p : ℤ) (θ : ℝ) :
    isPeriodic q 1 (quasiPeriodicPotential v hv_per hv_cont ((p : ℝ) / (q : ℝ)) θ) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  refine ⟨hq, fun n ↦ ⟨rfl, ?_⟩⟩
  simp only [quasiPeriodicPotential_apply, Int.cast_add, Int.cast_natCast]
  have hshift : θ + ((n : ℝ) + (q : ℝ)) * ((p : ℝ) / (q : ℝ)) =
      (θ + (n : ℝ) * ((p : ℝ) / (q : ℝ))) + (p : ℝ) * 1 := by
    field_simp [hq0]
    ring
  rw [hshift, hv_per.int_mul p]

private def boxIndicator (L : ℝ) : LInftyReal :=
  ⟨fun n : ℤ ↦ if |(n : ℝ)| ≤ L then 1 else 0,
    memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      split_ifs <;> norm_num⟩⟩

@[simp]
private lemma boxIndicator_apply (L : ℝ) (n : ℤ) :
    boxIndicator L n = if |(n : ℝ)| ≤ L then 1 else 0 := rfl

/-- Orthogonal cutoff projection onto the finite discrete box $\{n \in \mathbb{Z} : |n| \le L\}$
in $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
@[nolint defsWithUnderscore]
def boxCutoff (L : ℝ) : L2Z →L[ℂ] L2Z :=
  diagMulL2 (boxIndicator L)

/-- Sitewise evaluation of `boxCutoff L ψ` at `n : ℤ`. -/
@[simp, grind =]
lemma boxCutoff_apply (L : ℝ) (ψ : L2Z) (n : ℤ) :
    boxCutoff L ψ n = if |(n : ℝ)| ≤ L then ψ n else 0 := by
  simp only [boxCutoff, diagMulL2_apply, boxIndicator_apply]
  split_ifs <;> simp

/-- For a Lipschitz $1$-periodic hull $v$ and a rational approximation $p / q$ satisfying
$|q\omega - p| \le e^{-\beta q}$, the difference $H_{\omega,\theta} - H_{p/q,\theta}$ restricted
to the box $[-e^{\beta q / 2}, e^{\beta q / 2}]$ has operator norm bounded by
$K e^{-\beta q / 2} / q \le K e^{-\beta q / 2}$. -/
theorem norm_quasiPeriodicSchrodinger_sub_boxCutoff_le {v : ℝ → ℝ}
    (hv_per : Function.Periodic v 1) (hv_cont : Continuous v) {K : ℝ} (hK : 0 ≤ K)
    (hv_lip : ∀ x y : ℝ, |v x - v y| ≤ K * ProbabilityTheory.torusDist (x - y)) {β : ℝ}
    {q : ℕ} (hq : 0 < q) (p : ℤ) (ω θ : ℝ)
    (hliouv : |(q : ℝ) * ω - (p : ℝ)| ≤ Real.exp (-β * (q : ℝ))) :
    ‖(quasiPeriodicSchrodinger v hv_per hv_cont ω θ -
        quasiPeriodicSchrodinger v hv_per hv_cont ((p : ℝ) / (q : ℝ)) θ) ∘L
          boxCutoff (Real.exp (β * (q : ℝ) / 2))‖ ≤
        K * Real.exp (-β * (q : ℝ) / 2) / (q : ℝ) ∧
    ‖(quasiPeriodicSchrodinger v hv_per hv_cont ω θ -
        quasiPeriodicSchrodinger v hv_per hv_cont ((p : ℝ) / (q : ℝ)) θ) ∘L
          boxCutoff (Real.exp (β * (q : ℝ) / 2))‖ ≤
        K * Real.exp (-β * (q : ℝ) / 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let L : ℝ := Real.exp (β * (q : ℝ) / 2)
  let B : ℝ := K * Real.exp (-β * (q : ℝ) / 2) / (q : ℝ)
  have hB_nonneg : 0 ≤ B := by positivity
  have hpointwise : ∀ j : ℤ, |(j : ℝ)| ≤ L →
      |v (θ + (j : ℝ) * ω) - v (θ + (j : ℝ) * ((p : ℝ) / (q : ℝ)))| ≤ B := by
    intro j hj
    have hdiff : (θ + (j : ℝ) * ω) - (θ + (j : ℝ) * ((p : ℝ) / (q : ℝ))) =
        (j : ℝ) * (ω - (p : ℝ) / (q : ℝ)) := by ring
    have hrat : |ω - (p : ℝ) / (q : ℝ)| = |(q : ℝ) * ω - (p : ℝ)| / (q : ℝ) := by
      have h1 : ω - (p : ℝ) / (q : ℝ) = ((q : ℝ) * ω - (p : ℝ)) / (q : ℝ) := by
        field_simp [hq_pos.ne']
      rw [h1, abs_div, abs_of_pos hq_pos]
    have hexp : L * Real.exp (-β * (q : ℝ)) = Real.exp (-β * (q : ℝ) / 2) := by
      dsimp only [L]
      rw [← Real.exp_add]
      congr 1
      ring
    calc |v (θ + (j : ℝ) * ω) - v (θ + (j : ℝ) * ((p : ℝ) / (q : ℝ)))|
        ≤ K * ProbabilityTheory.torusDist
            ((θ + (j : ℝ) * ω) - (θ + (j : ℝ) * ((p : ℝ) / (q : ℝ)))) :=
          hv_lip _ _
      _ = K * ProbabilityTheory.torusDist ((j : ℝ) * (ω - (p : ℝ) / (q : ℝ))) := by rw [hdiff]
      _ ≤ K * (|(j : ℝ)| * ProbabilityTheory.torusDist (ω - (p : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_left (torusDist_int_mul_le j _) hK
      _ ≤ K * (|(j : ℝ)| * |ω - (p : ℝ) / (q : ℝ)|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (ProbabilityTheory.torusDist_le_abs _) (abs_nonneg _)) hK
      _ = K * (|(j : ℝ)| * |(q : ℝ) * ω - (p : ℝ)| / (q : ℝ)) := by
          rw [hrat, mul_div_assoc]
      _ ≤ K * (L * Real.exp (-β * (q : ℝ)) / (q : ℝ)) := by
          gcongr
      _ = B := by
          dsimp only [B]
          rw [hexp]
          ring
  let d : lp (fun _ : ℤ ↦ ℂ) ⊤ :=
    ⟨fun j : ℤ ↦ if |(j : ℝ)| ≤ L then
        ((v (θ + (j : ℝ) * ω) - v (θ + (j : ℝ) * ((p : ℝ) / (q : ℝ)))) : ℂ)
      else 0,
      memℓp_infty ⟨B, by
        rintro _ ⟨j, rfl⟩
        dsimp only
        split_ifs with hj
        · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact hpointwise j hj
        · simpa using hB_nonneg⟩⟩
  have hop_eq : (quasiPeriodicSchrodinger v hv_per hv_cont ω θ -
      quasiPeriodicSchrodinger v hv_per hv_cont ((p : ℝ) / (q : ℝ)) θ) ∘L boxCutoff L =
        lp.diagonalCLM (p := 2) d := by
    ext ψ j
    let ψ' : L2Z := boxCutoff L ψ
    have hsub : (quasiPeriodicSchrodinger v hv_per hv_cont ω θ ψ' j) -
        (quasiPeriodicSchrodinger v hv_per hv_cont ((p : ℝ) / (q : ℝ)) θ ψ' j) =
        ((v (θ + (j : ℝ) * ω) - v (θ + (j : ℝ) * ((p : ℝ) / (q : ℝ)))) : ℂ) * ψ' j := by
      simp only [quasiPeriodicSchrodinger_apply]
      ring
    simp only [ContinuousLinearMap.comp_apply, sub_apply,
      lp.coeFn_sub, Pi.sub_apply, lp.diagonalCLM_apply]
    change quasiPeriodicSchrodinger v hv_per hv_cont ω θ ψ' j -
        quasiPeriodicSchrodinger v hv_per hv_cont ((p : ℝ) / (q : ℝ)) θ ψ' j = d j * ψ j
    rw [hsub]
    dsimp only [ψ', d]
    rw [boxCutoff_apply]
    change ((v (θ + (j : ℝ) * ω) - v (θ + (j : ℝ) * ((p : ℝ) / (q : ℝ)))) : ℂ) *
        (if |(j : ℝ)| ≤ L then ψ j else 0) =
      (if |(j : ℝ)| ≤ L then
        ((v (θ + (j : ℝ) * ω) - v (θ + (j : ℝ) * ((p : ℝ) / (q : ℝ)))) : ℂ)
      else 0) * ψ j
    split_ifs <;> ring
  have h1 : ‖(quasiPeriodicSchrodinger v hv_per hv_cont ω θ -
      quasiPeriodicSchrodinger v hv_per hv_cont ((p : ℝ) / (q : ℝ)) θ) ∘L boxCutoff L‖ ≤ B := by
    rw [hop_eq, lp.norm_diagonalCLM]
    refine lp.norm_le_of_forall_le hB_nonneg fun j ↦ ?_
    change ‖if |(j : ℝ)| ≤ L then
        ((v (θ + (j : ℝ) * ω) - v (θ + (j : ℝ) * ((p : ℝ) / (q : ℝ)))) : ℂ)
      else 0‖ ≤ B
    split_ifs with hj
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hpointwise j hj
    · simpa using hB_nonneg
  have h2 : B ≤ K * Real.exp (-β * (q : ℝ) / 2) :=
    div_le_self (by positivity) hq_one
  exact ⟨h1, h1.trans h2⟩

/-- When $\|q\omega\|_{\mathbb{T}} \le e^{-\beta q}$ with $\beta > 0$ and $q > 0$, there exists an
integer numerator $p \in \mathbb{Z}$ such that $H_{p/q,\theta}$ has $q$-periodic coefficients and
approximates $H_{\omega,\theta}$ exponentially closely on the box
$[-e^{\beta q / 2}, e^{\beta q / 2}]$ of radius $e^{\beta q / 2} > 1$. -/
theorem exists_periodic_approx_of_torusDist_le {v : ℝ → ℝ}
    (hv_per : Function.Periodic v 1) (hv_cont : Continuous v) {K : ℝ} (hK : 0 ≤ K)
    (hv_lip : ∀ x y : ℝ, |v x - v y| ≤ K * ProbabilityTheory.torusDist (x - y)) {β : ℝ}
    (hβ : 0 < β) {q : ℕ} (hq : 0 < q) (ω θ : ℝ)
    (hliouv : ProbabilityTheory.torusDist ((q : ℝ) * ω) ≤ Real.exp (-β * (q : ℝ))) :
    ∃ p : ℤ,
      isPeriodic q 1 (quasiPeriodicPotential v hv_per hv_cont ((p : ℝ) / (q : ℝ)) θ) ∧
      1 < Real.exp (β * (q : ℝ) / 2) ∧
      Real.exp (-β * (q : ℝ) / 2) < 1 ∧
      ‖(quasiPeriodicSchrodinger v hv_per hv_cont ω θ -
          quasiPeriodicSchrodinger v hv_per hv_cont ((p : ℝ) / (q : ℝ)) θ) ∘L
            boxCutoff (Real.exp (β * (q : ℝ) / 2))‖ ≤
          K * Real.exp (-β * (q : ℝ) / 2) / (q : ℝ) ∧
      ‖(quasiPeriodicSchrodinger v hv_per hv_cont ω θ -
          quasiPeriodicSchrodinger v hv_per hv_cont ((p : ℝ) / (q : ℝ)) θ) ∘L
            boxCutoff (Real.exp (β * (q : ℝ) / 2))‖ ≤
          K * Real.exp (-β * (q : ℝ) / 2) := by
  obtain ⟨p, hp⟩ :=
    (torusDist_le_iff_exists_int ((q : ℝ) * ω) (Real.exp (-β * (q : ℝ)))).mp hliouv
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hbox : 1 < Real.exp (β * (q : ℝ) / 2) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  have hdecay : Real.exp (-β * (q : ℝ) / 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have hbounds :=
    norm_quasiPeriodicSchrodinger_sub_boxCutoff_le hv_per hv_cont hK hv_lip hq p ω θ hp
  exact ⟨p, isPeriodic_quasiPeriodicPotential v hv_per hv_cont hq p θ, hbox, hdecay,
    hbounds.1, hbounds.2⟩

end Papers.arxiv_2509_16787
