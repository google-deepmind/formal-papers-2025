module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Vargas-Montoya, "On the Algebraic
   Independence of $E$- and $G$-Functions, I: A $p$-adic Criterion", arXiv:2502.00768,
   https://arxiv.org/abs/2502.00768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00768.Defs

import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.ArtinHasse
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Overconvergent Power Series, Lacunary Criteria, and Dwork's Exponential $E$-Function

Overconvergent membership criteria for $E_{0, K}$, lacunary non-analyticity criteria in $E_p$,
and Dwork's exponential $E$-function $\exp(\pi_p z) \in \mathcal{M}\mathcal{F}(\mathbb{Q}_p(\pi_p))$
with its overconvergent splitting series $\theta(z) = \exp(\pi_p(z - z^p))$.

## Main declarations

- `completeSpace_bot`, `completeSpace_adjoin_dworkConstant`, `e0kOfTendstoCoeffZero`,
  `exists_E0K_of_tendsto_coeff_zero`, `psToAmiceP`, `mem_range_e0kToPS_iff_psToAmiceP_mem_Ep`,
  `not_mem_closure_ofRatFunc_of_lacunary_gaps`: metric completeness of $\mathbb{Q}_p$ and
  $\mathbb{Q}_p(\pi_p)$, open-disc analyticity of formal power series with coefficients tending to
  zero, equivalence between $E_{0, K}$ and $E_p$ membership for bounded power series over finite
  extensions $K / \mathbb{Q}_p$, and a lacunary non-analyticity criterion in $E_p$.
- `dworkConstElem`, `dworkExpSeries`, `inOneAddZInt_dworkExpSeries`, `psEulerDeriv_dworkExpSeries`,
  `iterate_derivative_dworkExpSeries_ne_zero`, `dworkSplittingElem`, `dworkExpSeries_memMF`,
  `dworkExpSeries_pow_prime_mem_range_e0kToPS`, `dworkExpSeries_notMem_Ep`,
  `dworkExpSeries_notMem_range_e0kToPS`: Dwork's exponential $E$-function $\exp(\pi_p z)$ in
  $\mathcal{M}\mathcal{F}(\mathbb{Q}_p(\pi_p))$, its Frobenius splitting element in
  $E_{0, \mathbb{Q}_p(\pi_p)}^\times$, analyticity of $\exp(\pi_p z)^p$, and non-membership of
  $\exp(\pi_p z)$ (and its $m$-th powers for $1 \le m < p$) in $E_p$.

## Source correspondence

`arXiv:2502.00768v3`, Section 2.1 (`completeSpace_bot`, `completeSpace_adjoin_dworkConstant`)
and Section 2.4 (`sec_alg_ind_E_G`: `dworkExpSeries`, `dworkSplittingElem`,
`dworkExpSeries_memMF`, `dworkExpSeries_pow_prime_mem_range_e0kToPS`, `dworkExpSeries_notMem_Ep`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00768

open Filter LaurentSeries
open scoped Topology IntermediateField Polynomial PowerSeries Matrix

/-! ### 1. Completeness, overconvergent power series in $E_{0, K}$, and lacunary $E_p$ criteria -/

/-- Metric completeness of the base field $\mathbb{Q}_p$ viewed as
`⊥ : IntermediateField ℚ_[p] ℂ_[p]`. -/
theorem completeSpace_bot (p : ℕ) [Fact p.Prime] :
    CompleteSpace (⊥ : IntermediateField ℚ_[p] ℂ_[p]) :=
  completeSpace_of_finiteDimensional p ⊥

/-- Scoped metric completeness instance for finite extensions $K / \mathbb{Q}_p$ inside
$\mathbb{C}_p$. -/
scoped instance instCompleteSpaceOfFiniteDimensional {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K] : CompleteSpace K :=
  completeSpace_of_finiteDimensional p K

/-- Metric completeness of $\mathbb{Q}_p(\pi_p) \subseteq \mathbb{C}_p$ for any Dwork constant
$\pi_p$. -/
theorem completeSpace_adjoin_dworkConstant (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) : CompleteSpace ℚ_[p]⟮π_p⟯ := by
  have _ : FiniteDimensional ℚ_[p] ℚ_[p]⟮π_p⟯ :=
    ((isFrobeniusField_iff ℚ_[p]⟮π_p⟯).mp (isFrobeniusField_adjoin_dworkConstant p hπ)).1
  exact completeSpace_of_finiteDimensional p ℚ_[p]⟮π_p⟯

section OverconvergentAndLacunary

variable (p : ℕ) [Fact p.Prime]

private noncomputable def amiceOfTendstoCoeffZero (K : IntermediateField ℚ_[p] ℂ_[p]) (f : K⟦X⟧)
    (hf : Tendsto (fun n : ℕ ↦ ‖PowerSeries.coeff n f‖) atTop (𝓝 0)) : AmiceK p K where
  coeff n := if 0 ≤ n then f.coeff n.toNat else 0
  tendsto_neg_coeff := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [ite_eq_right_iff.mpr fun h ↦ (by omega : False).elim]
  bddAbove_norm_coeff := by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf 1 zero_lt_one
    let B : ℝ := 1 + ∑ m ∈ Finset.range N, ‖f.coeff m‖
    have h1B : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    refine ⟨B, Set.forall_mem_range.mpr fun n ↦ ?_⟩
    split_ifs with hn
    · by_cases hlt : n.toNat < N
      · exact le_add_of_nonneg_of_le zero_le_one
          (Finset.single_le_sum (fun m _ ↦ norm_nonneg (f.coeff m)) (Finset.mem_range.mpr hlt))
      · have hm := hN n.toNat (not_lt.mp hlt)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm
        exact hm.le.trans h1B
    · rw [norm_zero]; exact zero_le_one.trans h1B

private lemma amiceOfTendstoCoeffZero_mem_closure (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] (f : K⟦X⟧)
    (hf : Tendsto (fun n : ℕ ↦ ‖PowerSeries.coeff n f‖) atTop (𝓝 0)) :
    amiceOfTendstoCoeffZero p K f hf ∈ closure (Set.range (AmiceRing.ofRatFunc (K := K))) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf (ε / 2) (half_pos hε)
  let P : K[X] := ∑ i ∈ Finset.range N, Polynomial.monomial i (f.coeff i)
  have hP_coeff : ∀ k : ℕ, P.coeff k = if k < N then f.coeff k else 0 := fun k ↦ by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hk : k < N
    · rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
        (fun h ↦ (h (Finset.mem_range.mpr hk)).elim)]; simp [hk]
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        simp [show i ≠ k by have := Finset.mem_range.mp hi; omega]]; simp [hk]
  refine ⟨AmiceRing.ofRatFunc (algebraMap K[X] (RatFunc K) P), ⟨_, rfl⟩, ?_⟩
  rw [AmiceRing.ofRatFunc_algebraMap, dist_eq_norm]
  refine lt_of_le_of_lt (AmiceRing.norm_le_iff.mpr fun n ↦ ?_) (half_lt_self hε)
  have hcoeff : (amiceOfTendstoCoeffZero p K f hf).coeff n =
      if 0 ≤ n then f.coeff n.toNat else 0 := rfl
  rw [AmiceRing.coeff_sub, AmiceRing.coeff_ofPolynomial, hcoeff]
  split_ifs with hn
  · rw [hP_coeff]
    split_ifs with hlt
    · rw [sub_self, norm_zero]; exact (half_pos hε).le
    · rw [sub_zero]
      have hm := hN n.toNat (not_lt.mp hlt)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm
      exact hm.le
  · rw [sub_zero, norm_zero]; exact (half_pos hε).le

/-- Canonical open-disc analytic element in $E_{0, K}$ attached to a formal power series
$f \in K⟦X⟧$ whose coefficients tend to $0$ in norm. -/
noncomputable def e0kOfTendstoCoeffZero (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (f : K⟦X⟧) (hf : Tendsto (fun n : ℕ ↦ ‖PowerSeries.coeff n f‖) atTop (𝓝 0)) : E0K p K :=
  ⟨⟨amiceOfTendstoCoeffZero p K f hf, amiceOfTendstoCoeffZero_mem_closure p K f hf⟩,
    (mem_E0K_iff p K _).mpr fun n hn ↦ by
      change (if 0 ≤ n then f.coeff n.toNat else 0) = 0
      exact ite_eq_right_iff.mpr fun h ↦ (hn.not_ge h).elim⟩

@[simp] theorem e0kToPS_e0kOfTendstoCoeffZero (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (f : K⟦X⟧) (hf : Tendsto (fun n : ℕ ↦ ‖PowerSeries.coeff n f‖) atTop (𝓝 0)) :
    e0kToPS p K (e0kOfTendstoCoeffZero p K f hf) = f :=
  PowerSeries.ext fun m ↦ by
    rw [coeff_e0kToPS]
    change (if 0 ≤ (m : ℤ) then f.coeff (m : ℤ).toNat else 0) = f.coeff m
    simp

/-- Every formal power series $f \in K⟦X⟧$ whose coefficient norms tend to $0$ (in particular every
overconvergent power series) comes from a unique open-disc analytic element $g \in E_{0, K}$. -/
theorem exists_E0K_of_tendsto_coeff_zero (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    {f : K⟦X⟧} (hf : Tendsto (fun n : ℕ ↦ ‖PowerSeries.coeff n f‖) atTop (𝓝 0)) :
    ∃! g : E0K p K, e0kToPS p K g = f :=
  ⟨e0kOfTendstoCoeffZero p K f hf, e0kToPS_e0kOfTendstoCoeffZero p K f hf,
    fun _ hg ↦ e0kToPS_injective p K (hg.trans (e0kToPS_e0kOfTendstoCoeffZero p K f hf).symm)⟩

/-- Every formal power series $f \in K⟦X⟧$ with `‖coeff n f‖ → 0` lies in the range of
`e0kToPS p K`. -/
theorem mem_range_e0kToPS_of_tendsto_coeff_zero (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {f : K⟦X⟧}
    (hf : Tendsto (fun n : ℕ ↦ ‖PowerSeries.coeff n f‖) atTop (𝓝 0)) :
    f ∈ Set.range (e0kToPS p K) :=
  ⟨e0kOfTendstoCoeffZero p K f hf, e0kToPS_e0kOfTendstoCoeffZero p K f hf⟩

/-- Canonical Amice series in $\mathcal{A}_p$ attached to a formal power series $f \in K⟦X⟧$ with
coefficients in $\mathcal{O}_K$. -/
noncomputable def psToAmiceP {K : IntermediateField ℚ_[p] ℂ_[p]} (f : K⟦X⟧)
    (hf : ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1) : AmiceP p where
  coeff n := if 0 ≤ n then (f.coeff n.toNat : ℂ_[p]) else 0
  tendsto_neg_coeff := tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_gt_atTop 0] with m hm
    rw [ite_eq_right_iff.mpr fun h ↦ (by omega : False).elim]
  bddAbove_norm_coeff := ⟨1, Set.forall_mem_range.mpr fun n ↦ by
    split_ifs
    · rw [norm_coe_padicComplex]; exact hf n.toNat
    · simp⟩

@[simp] theorem coeff_psToAmiceP_natCast {K : IntermediateField ℚ_[p] ℂ_[p]} (f : K⟦X⟧)
    (hf : ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1) (m : ℕ) :
    (psToAmiceP p f hf).coeff m = (f.coeff m : ℂ_[p]) := by
  simp [psToAmiceP]

/-- Negative-degree Laurent coefficients of `psToAmiceP p f hf` vanish. -/
theorem coeff_psToAmiceP_of_neg {K : IntermediateField ℚ_[p] ℂ_[p]} (f : K⟦X⟧)
    (hf : ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1) {n : ℤ} (hn : n < 0) :
    (psToAmiceP p f hf).coeff n = 0 := by
  dsimp [psToAmiceP]
  exact ite_eq_right_iff.mpr fun h ↦ (hn.not_ge h).elim

/-- Over a finite extension $K / \mathbb{Q}_p$, an integral formal power series
$f \in \mathcal{O}_K⟦X⟧$ belongs to $E_{0, K}$ if and only if its canonical image in
$\mathcal{A}_p$ belongs to $E_p$. -/
theorem mem_range_e0kToPS_iff_psToAmiceP_mem_Ep (K : IntermediateField ℚ_[p] ℂ_[p])
    [FiniteDimensional ℚ_[p] K] [CompleteSpace K] {f : K⟦X⟧}
    (hf : ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1) :
    f ∈ Set.range (e0kToPS p K) ↔
      psToAmiceP p f hf ∈ Set.range (AnalyticElement.toAmice (K := ℂ_[p])) := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨ekToEp p K g.1, AmiceRing.ext fun n ↦ ?_⟩
    rw [AnalyticElement.toAmice_apply, coeff_val_ekToEp]
    by_cases hn : 0 ≤ n
    · rw [← Int.toNat_of_nonneg hn, coeff_psToAmiceP_natCast, coeff_e0kToPS]
    · rw [coeff_psToAmiceP_of_neg p _ hf (not_le.mp hn), ← AnalyticElement.toAmice_apply,
        (mem_E0K_iff p K g.1).mp g.2 n (not_le.mp hn), ZeroMemClass.coe_zero]
  · rintro ⟨gP, hgP⟩
    have hcoeffK : ∀ n : ℤ, gP.val.coeff n ∈ K := fun n ↦ by
      rw [← AnalyticElement.toAmice_apply, hgP]
      by_cases hn : 0 ≤ n
      · rw [← Int.toNat_of_nonneg hn, coeff_psToAmiceP_natCast]; exact (f.coeff n.toNat).2
      · rw [coeff_psToAmiceP_of_neg p f hf (not_le.mp hn)]; exact K.zero_mem
    obtain ⟨gK, hgK⟩ := (mem_range_ekToEp_iff p K gP).mpr hcoeffK
    have hgK_E0 : gK ∈ E0K p K := (ekToEp_mem_E0p_iff p K gK).mp <|
      (mem_discAnalyticElement_iff (fun _ ↦ rfl) (ekToEp p K gK)).mpr fun n hn ↦ by
        rw [hgK, hgP]; exact coeff_psToAmiceP_of_neg p f hf hn
    refine ⟨⟨gK, hgK_E0⟩, PowerSeries.ext fun m ↦ ?_⟩
    apply (algebraMap K ℂ_[p]).injective
    have hm := congrArg (fun x : AnalyticElement ℂ_[p] ↦ x.val.coeff m) hgK
    have hgp' : gP.val.coeff m = (psToAmiceP p f hf).coeff m :=
      congrArg (fun x : AmiceP p ↦ x.coeff m) hgP
    rw [coeff_val_ekToEp, hgp', coeff_psToAmiceP_natCast] at hm
    rwa [coeff_e0kToPS]

/-- Lacunary non-analyticity criterion in $E_p$: if $w \in \mathcal{A}_p$ has
$\Vert w_n \Vert \le 1$, unit peaks at $p^k$ ($k \ge 1$), and uniform decay $\le \rho < 1$ on
$(p^k - p^{k-1}, 2p^k) \setminus \{p^k\}$, then $w \notin E_p$. -/
theorem not_mem_closure_ofRatFunc_of_lacunary_gaps {w : AmiceP p} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (_ : ∀ n : ℤ, ‖w.coeff n‖ ≤ 1)
    (hpeak : ∀ k : ℕ, 1 ≤ k → ‖w.coeff (p ^ k : ℤ)‖ = 1)
    (hgap : ∀ k j : ℕ, 1 ≤ k → p ^ k - p ^ (k - 1) < j → j < 2 * p ^ k → j ≠ p ^ k →
      ‖w.coeff (j : ℤ)‖ ≤ ρ) :
    w ∉ closure (Set.range (AmiceRing.ofRatFunc (K := ℂ_[p]))) := by
  have hp : p.Prime := Fact.out
  intro hclos
  let δ : ℝ := (1 - ρ) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨_, ⟨r, rfl⟩, hr_dist⟩ := Metric.mem_closure_iff.mp hclos δ hδ_pos
  rw [dist_eq_norm] at hr_dist
  let P : ℂ_[p][X] := r.num
  let Q : ℂ_[p][X] := r.denom
  have hQ : Q ≠ 0 := r.denom_ne_zero
  let qA : AmiceP p := AmiceRing.ofPolynomial Q
  have hqA_ne : qA ≠ 0 := fun h0 ↦
    hQ (AmiceRing.ofPolynomial_injective (h0.trans (map_zero _).symm))
  let M : ℝ := ‖qA‖
  have hM_pos : 0 < M := norm_pos_iff.mpr hqA_ne
  obtain ⟨i₀, hi₀_eq⟩ := Polynomial.exists_eq_gaussNorm
    (NormMulClass.isAbsoluteValue_norm (α := ℂ_[p])).toAbsoluteValue 1 Q
  have hi₀_norm : ‖Q.coeff i₀‖ = M := by
    dsimp [M, qA]; rw [AmiceRing.norm_ofPolynomial, hi₀_eq]; simp
  have hi₀_le : i₀ ≤ Q.natDegree := by
    by_contra hgt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hgt), norm_zero] at hi₀_norm
    exact hM_pos.ne hi₀_norm
  let d : ℕ := Q.natDegree
  let k : ℕ := d + P.natDegree + 3
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hpow_gt : d + P.natDegree + 2 < p ^ (k - 1) := by
    have hlt := Nat.lt_pow_self hp.one_lt (n := k - 1)
    dsimp [k] at hlt ⊢; omega
  let n : ℕ := p ^ k + i₀
  have hpk_ge : p ^ (k - 1) ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
  have hprod_P : qA * AmiceRing.ofRatFunc r = AmiceRing.ofPolynomial P := by
    dsimp [qA]; conv_lhs => rhs; rw [← r.num_div_denom]
    exact AmiceRing.ofRatFunc_div_mul_ofPolynomial P hQ
  have hP_zero : (AmiceRing.ofPolynomial P).coeff (n : ℤ) = 0 := by
    rw [AmiceRing.coeff_ofPolynomial, ite_eq_left_iff.mpr fun h ↦ (h (Int.natCast_nonneg n)).elim,
      Int.toNat_natCast]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [n]; omega)
  have hprod_lt : ‖(qA * w).coeff (n : ℤ)‖ < M * δ := by
    have heq : (qA * w).coeff (n : ℤ) = (qA * (w - AmiceRing.ofRatFunc r)).coeff (n : ℤ) := by
      rw [mul_sub, AmiceRing.coeff_sub, hprod_P, hP_zero, sub_zero]
    rw [heq]
    exact (AmiceRing.norm_coeff_le_norm _ _).trans_lt <| by
      rw [norm_mul]; exact mul_lt_mul_of_pos_left hr_dist hM_pos
  have hconv : (qA * w).coeff (n : ℤ) =
      ∑ i ∈ Finset.range (d + 1), Q.coeff i * w.coeff ((n : ℤ) - (i : ℤ)) := by
    rw [AmiceRing.coeff_mul, tsum_eq_sum (s := (Finset.range (d + 1)).map
      ⟨Nat.cast, Nat.cast_injective⟩)]
    · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [qA]; rw [AmiceRing.coeff_ofPolynomial]; simp
    · intro z hz
      have h0 : qA.coeff z = 0 := by
        dsimp [qA]; rw [AmiceRing.coeff_ofPolynomial]
        split_ifs with hz0
        · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
          by_contra hle
          exact hz (Finset.mem_map.mpr ⟨z.toNat, Finset.mem_range.mpr (by dsimp [d]; omega),
            Int.toNat_of_nonneg hz0⟩)
        · rfl
      rw [h0, zero_mul]
  have hi₀_mem : i₀ ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by dsimp [d]; omega)
  have hrest_le : ‖∑ i ∈ (Finset.range (d + 1)).erase i₀,
      Q.coeff i * w.coeff ((n : ℤ) - (i : ℤ))‖ ≤ M * ρ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hM_pos.le hρ0)
      fun i hi ↦ ?_
    have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hi).2)
    have hQi : ‖Q.coeff i‖ ≤ M := by
      simpa [qA, M] using AmiceRing.norm_coeff_le_norm qA (i : ℤ)
    have hni_eq : (n : ℤ) - (i : ℤ) = ((n - i : ℕ) : ℤ) := by
      rw [Int.ofNat_sub (by dsimp [n]; omega)]
    have hgap_i : ‖w.coeff ((n : ℤ) - (i : ℤ))‖ ≤ ρ := by
      rw [hni_eq]
      have hpk_split : p ^ k = p * p ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
      have hp2 : 2 ≤ p := hp.two_le
      have hdiff_ge : p ^ (k - 1) ≤ p ^ k - p ^ (k - 1) := by
        refine Nat.le_sub_of_add_le ?_
        rw [← two_mul, hpk_split]
        exact Nat.mul_le_mul_right _ hp2
      refine hgap k (n - i) hk1 ?_ ?_ ?_
      · dsimp [n]; omega
      · dsimp [n]; omega
      · dsimp [n]; omega
    rw [norm_mul]
    exact mul_le_mul hQi hgap_i (norm_nonneg _) hM_pos.le
  have hmain_term : ‖Q.coeff i₀ * w.coeff ((n : ℤ) - (i₀ : ℤ))‖ = M := by
    have hsub : (n : ℤ) - (i₀ : ℤ) = (p ^ k : ℤ) := by dsimp [n]; ring
    rw [hsub, norm_mul, hi₀_norm, hpeak k hk1, mul_one]
  have hsplit : Q.coeff i₀ * w.coeff ((n : ℤ) - (i₀ : ℤ)) =
      (qA * w).coeff (n : ℤ) -
        ∑ i ∈ (Finset.range (d + 1)).erase i₀, Q.coeff i * w.coeff ((n : ℤ) - (i : ℤ)) := by
    rw [hconv, ← Finset.add_sum_erase _ _ hi₀_mem]; abel
  have hM_le : M ≤ max (M * δ) (M * ρ) := by
    calc M = ‖Q.coeff i₀ * w.coeff ((n : ℤ) - (i₀ : ℤ))‖ := hmain_term.symm
      _ = ‖(qA * w).coeff (n : ℤ) +
            (-∑ i ∈ (Finset.range (d + 1)).erase i₀, Q.coeff i * w.coeff ((n : ℤ) - (i : ℤ)))‖ := by
          rw [hsplit, sub_eq_add_neg]
      _ ≤ max ‖(qA * w).coeff (n : ℤ)‖
            ‖-∑ i ∈ (Finset.range (d + 1)).erase i₀, Q.coeff i * w.coeff ((n : ℤ) - (i : ℤ))‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max (M * δ) (M * ρ) :=
          max_le_max hprod_lt.le (by rw [norm_neg]; exact hrest_le)
  rcases le_max_iff.mp hM_le with h1 | h2
  · have hδ1 : 1 ≤ δ := le_of_mul_le_mul_left (by simpa using h1) hM_pos
    dsimp [δ] at hδ1; linarith
  · have hρ_ge : 1 ≤ ρ := le_of_mul_le_mul_left (by simpa using h2) hM_pos
    linarith

end OverconvergentAndLacunary

/-! ### 2. Dwork's exponential $E$-function $\exp(\pi_p z)$ in $\mathcal{M}\mathcal{F}$ -/

section DworkExponential

/-- The Dwork constant $\pi_p$ viewed as a generator inside $\mathbb{Q}_p(\pi_p)$. -/
@[expose] def dworkConstElem (p : ℕ) [Fact p.Prime] (π_p : ℂ_[p]) : ℚ_[p]⟮π_p⟯ :=
  ⟨π_p, IntermediateField.mem_adjoin_simple_self ℚ_[p] π_p⟩

@[simp] theorem coe_dworkConstElem (p : ℕ) [Fact p.Prime] (π_p : ℂ_[p]) :
    (dworkConstElem p π_p : ℂ_[p]) = π_p := rfl

@[simp] theorem norm_dworkConstElem (p : ℕ) [Fact p.Prime] (π_p : ℂ_[p]) :
    ‖dworkConstElem p π_p‖ = ‖π_p‖ := rfl

/-- If $\pi_p$ is a Dwork constant, then `(dworkConstElem p π_p) ^ (p - 1) = -p` in
$\mathbb{Q}_p(\pi_p)$. -/
theorem dworkConstElem_pow_sub_one {p : ℕ} [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    (dworkConstElem p π_p) ^ (p - 1) = -(p : ℚ_[p]⟮π_p⟯) :=
  Subtype.ext hπ.pow_eq_neg_natCast

/-- If $\pi_p$ is a Dwork constant, then `(dworkConstElem p π_p) ^ p` equals
`-p * dworkConstElem p π_p`. -/
theorem dworkConstElem_pow_prime {p : ℕ} [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    (dworkConstElem p π_p) ^ p = -(p : ℚ_[p]⟮π_p⟯) * dworkConstElem p π_p := by
  have hp : p.Prime := Fact.out
  have hpow : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  calc (dworkConstElem p π_p) ^ p = (dworkConstElem p π_p) ^ (p - 1 + 1) := by rw [hpow]
    _ = (dworkConstElem p π_p) ^ (p - 1) * dworkConstElem p π_p := pow_succ _ _
    _ = -(p : ℚ_[p]⟮π_p⟯) * dworkConstElem p π_p := by rw [dworkConstElem_pow_sub_one hπ]

/-- Dwork's exponential $E$-function $\exp(\pi_p z) = \sum_{n \ge 0} \frac{\pi_p^n}{n!} z^n$ in
$\mathbb{Q}_p(\pi_p)⟦X⟧$. -/
noncomputable def dworkExpSeries (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (_ : IsDworkConstant p π_p) : ℚ_[p]⟮π_p⟯⟦X⟧ :=
  PowerSeries.mk fun n ↦ (dworkConstElem p π_p) ^ n / (n.factorial : ℚ_[p]⟮π_p⟯)

@[simp] theorem coeff_dworkExpSeries (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) (n : ℕ) :
    (dworkExpSeries p hπ).coeff n =
      (dworkConstElem p π_p) ^ n / (n.factorial : ℚ_[p]⟮π_p⟯) :=
  PowerSeries.coeff_mk n _

@[simp] theorem constantCoeff_dworkExpSeries (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    PowerSeries.constantCoeff (dworkExpSeries p hπ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dworkExpSeries]
  simp

private lemma padicValNat_factorial_mul_pow_add {p : ℕ} [Fact p.Prime] {c m r : ℕ}
    (hc : c < p) (hr : r < p ^ m) :
    padicValNat p (c * p ^ m + r).factorial =
      c * padicValNat p (p ^ m).factorial + padicValNat p r.factorial := by
  have hp : p.Prime := Fact.out
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  have hdiv_top : (c * p ^ m + r) / p ^ m = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpm_pos, Nat.div_eq_of_lt hr, zero_add]
  have hc_val : padicValNat p c.factorial = 0 := by
    rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
    exact Or.inr (Or.inr fun hdvd ↦ not_le_of_gt hc (hp.dvd_factorial.mp hdvd))
  have h1 := TauCeti.padicValNat_factorial_eq_add_sum p (c * p ^ m + r) m
  have h2 := TauCeti.padicValNat_factorial_eq_add_sum p (p ^ m) m
  have h3 := TauCeti.padicValNat_factorial_eq_add_sum p r m
  have h1_0 : padicValNat p 1 = 0 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hp.not_dvd_one
  rw [hdiv_top, hc_val, zero_add] at h1
  rw [Nat.div_self hpm_pos, Nat.factorial_one, h1_0, zero_add] at h2
  rw [Nat.div_eq_of_lt hr, Nat.factorial_zero, h1_0, zero_add] at h3
  rw [h1, h2, h3, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i + 1 ≤ m := Finset.mem_range.mp hi
  have hdvd_pm : p ^ (i + 1) ∣ p ^ m := pow_dvd_pow p hi_le
  rw [Nat.add_div_of_dvd_right (dvd_mul_of_dvd_right hdvd_pm c),
    Nat.mul_div_assoc c hdvd_pm]

private lemma sub_one_mul_padicValNat_factorial_le_pred {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) : (p - 1) * padicValNat p n.factorial ≤ n - 1 := by
  have hp : p.Prime := Fact.out
  rw [Nat.padicValNat_def, Nat.Prime.sub_one_mul_multiplicity_factorial hp]
  have hne : p.digits n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hlast_pos : 0 < (p.digits n).getLast hne :=
    Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p (by omega))
  have hsum_pos : 1 ≤ (p.digits n).sum :=
    Nat.succ_le_of_lt (lt_of_lt_of_le hlast_pos (List.le_sum_of_mem (List.getLast_mem hne)))
  omega

private lemma sub_one_mul_padicValNat_factorial_le_sub_two_of_gap {p : ℕ} [Fact p.Prime]
    {k j : ℕ} (hk : 1 ≤ k) (hlo : p ^ k - p ^ (k - 1) < j) (hhi : j < 2 * p ^ k)
    (hne : j ≠ p ^ k) :
    (p - 1) * padicValNat p j.factorial ≤ j - 2 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpk_eq : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hbase : (p - 1) * p ^ (k - 1) = p ^ k - p ^ (k - 1) := by
      rw [Nat.sub_mul, one_mul, hpk_eq]
    let r : ℕ := j - (p - 1) * p ^ (k - 1)
    have hr_pos : 1 ≤ r := by dsimp [r]; omega
    have hr_lt : r < p ^ (k - 1) := by dsimp [r]; omega
    have hj_eq : j = (p - 1) * p ^ (k - 1) + r := by dsimp [r]; omega
    rw [hj_eq, padicValNat_factorial_mul_pow_add (Nat.sub_lt hp.pos zero_lt_one) hr_lt,
      mul_add, mul_left_comm, TauCeti.sub_one_mul_padicValNat_factorial_pow]
    have hr_val := sub_one_mul_padicValNat_factorial_le_pred (p := p) hr_pos
    have hpm1_pos : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos
    have hterm1 : (p - 1) * (p ^ (k - 1) - 1) = (p - 1) * p ^ (k - 1) - (p - 1) := by
      rw [Nat.mul_sub, mul_one]
    have hp_sub : 1 ≤ p - 1 := by omega
    have hle_prod : p - 1 ≤ (p - 1) * p ^ (k - 1) := Nat.le_mul_of_pos_right _ hpm1_pos
    omega
  · let r : ℕ := j - p ^ k
    have hr_pos : 1 ≤ r := by dsimp [r]; omega
    have hr_lt : r < p ^ k := by dsimp [r]; omega
    have hj_eq : j = 1 * p ^ k + r := by dsimp [r]; omega
    rw [hj_eq, padicValNat_factorial_mul_pow_add hp.one_lt hr_lt, one_mul, mul_add,
      TauCeti.sub_one_mul_padicValNat_factorial_pow]
    have hr_val := sub_one_mul_padicValNat_factorial_le_pred (p := p) hr_pos
    have hpk_pos : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
    omega

private lemma norm_natCast_padicComplex_eq (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℂ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) n, norm_algebraMap' ℂ_[p],
    Padic.norm_natCast_eq_zpow hn]

private lemma norm_natCast_subext_eq (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    {n : ℕ} (hn : n ≠ 0) :
    ‖(n : K)‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by
  rw [← map_natCast (algebraMap ℚ_[p] K) n, norm_algebraMap' K,
    Padic.norm_natCast_eq_zpow hn]

private lemma norm_dwork_pow_div_factorial_pow_sub_one (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) (n : ℕ) :
    ‖π_p ^ n / (n.factorial : ℂ_[p])‖ ^ (p - 1) =
      (p : ℝ) ^ ((((p - 1) * padicValNat p n.factorial : ℕ) : ℤ) - (n : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hnorm_fac : ‖(n.factorial : ℂ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n.factorial : ℤ)) :=
    norm_natCast_padicComplex_eq p (Nat.factorial_ne_zero n)
  rw [norm_div, norm_pow, div_pow, pow_right_comm ‖π_p‖ n (p - 1), hπ.norm_pow, hnorm_fac,
    inv_pow, ← zpow_natCast (p : ℝ) n, ← zpow_neg,
    ← zpow_natCast ((p : ℝ) ^ (-(padicValNat p n.factorial : ℤ))), ← zpow_mul, neg_mul,
    div_eq_mul_inv, ← zpow_neg, neg_neg, ← zpow_add₀ hp_ne]
  congr 1; push_cast; ring

private lemma norm_dwork_pow_div_factorial_le_norm (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) {n : ℕ} (hn : 1 ≤ n) :
    ‖π_p ^ n / (n.factorial : ℂ_[p])‖ ≤ ‖π_p‖ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  refine le_of_pow_le_pow_left₀ (Nat.sub_ne_zero_of_lt hp.one_lt) hπ.norm_pos.le ?_
  rw [norm_dwork_pow_div_factorial_pow_sub_one p hπ n, hπ.norm_pow, ← zpow_neg_one]
  refine zpow_le_zpow_right₀ hp1 ?_
  have hleg := sub_one_mul_padicValNat_factorial_le_pred (p := p) hn
  omega

/-- Dwork's exponential series $\exp(\pi_p z)$ has integral coefficients in
$1 + z \mathcal{O}_{\mathbb{Q}_p(\pi_p)}⟦z⟧$. -/
theorem inOneAddZInt_dworkExpSeries (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    InOneAddZInt ℚ_[p]⟮π_p⟯ (dworkExpSeries p hπ) := by
  rw [inOneAddZInt_def]
  refine ⟨constantCoeff_dworkExpSeries p hπ, fun m ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [coeff_dworkExpSeries, ← norm_coe_padicComplex p ℚ_[p]⟮π_p⟯]
    push_cast
    exact (norm_dwork_pow_div_factorial_le_norm p hπ (Nat.pos_of_ne_zero hm)).trans
      hπ.norm_lt_one.le

/-- Dwork's exponential series satisfies $\delta(\exp(\pi_p z)) = \pi_p z \exp(\pi_p z)$, i.e. it
is annihilated by $\delta - \pi_p z$. -/
theorem psEulerDeriv_dworkExpSeries (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    psEulerDeriv ℚ_[p]⟮π_p⟯ (dworkExpSeries p hπ) =
      (PowerSeries.C (dworkConstElem p π_p) * PowerSeries.X) * dworkExpSeries p hπ :=
  PowerSeries.ext fun n ↦ by
    rcases n with _ | m
    · simp
    · rw [coeff_psEulerDeriv, coeff_dworkExpSeries, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, coeff_dworkExpSeries, Nat.factorial_succ, pow_succ]
      have hm_ne : ((m + 1 : ℕ) : ℚ_[p]⟮π_p⟯) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac_ne : (m.factorial : ℚ_[p]⟮π_p⟯) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      push_cast
      field_simp [hm_ne, hfac_ne]

/-- The $r$-th formal derivative of $\exp(\pi_p z)$ equals $\pi_p^r \exp(\pi_p z)$. -/
theorem iterate_derivative_dworkExpSeries (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) (r : ℕ) :
    (PowerSeries.derivative^[r]) (dworkExpSeries p hπ) =
      PowerSeries.C (dworkConstElem p π_p ^ r) * dworkExpSeries p hπ := by
  have hstep : PowerSeries.derivative (dworkExpSeries p hπ) =
      PowerSeries.C (dworkConstElem p π_p) * dworkExpSeries p hπ :=
    PowerSeries.ext fun m ↦ by
      rw [PowerSeries.coeff_derivative, coeff_dworkExpSeries, PowerSeries.coeff_C_mul,
        coeff_dworkExpSeries, Nat.factorial_succ, pow_succ]
      have hm_ne : ((m + 1 : ℕ) : ℚ_[p]⟮π_p⟯) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac_ne : (m.factorial : ℚ_[p]⟮π_p⟯) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      push_cast; field_simp [hm_ne, hfac_ne]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, ← PowerSeries.smul_eq_C_mul, Derivation.map_smul,
      hstep, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, pow_succ]

/-- Every iterated formal derivative $\frac{d^r}{dz^r} \exp(\pi_p z)$ is nonzero. -/
theorem iterate_derivative_dworkExpSeries_ne_zero (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) (r : ℕ) :
    (PowerSeries.derivative^[r]) (dworkExpSeries p hπ) ≠ 0 := by
  intro h0
  have hc := congrArg PowerSeries.constantCoeff h0
  rw [iterate_derivative_dworkExpSeries, map_mul, PowerSeries.constantCoeff_C,
    constantCoeff_dworkExpSeries, mul_one, map_zero] at hc
  exact pow_ne_zero r hπ.ne_zero (by simpa using congrArg Subtype.val hc)

private lemma eq_of_psEulerDeriv_eq_mul {K : Type*} [Field K] [CharZero K] {f g A : K⟦X⟧}
    (hA0 : PowerSeries.constantCoeff A = 0)
    (hf : psEulerDeriv K f = A * f) (hg : psEulerDeriv K g = A * g)
    (hc0 : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) :
    f = g :=
  PowerSeries.ext fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc0
      · have hm_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have hfm := congrArg (PowerSeries.coeff (m + 1)) hf
        have hgm := congrArg (PowerSeries.coeff (m + 1)) hg
        rw [coeff_psEulerDeriv, PowerSeries.coeff_mul] at hfm hgm
        have hsum_eq : ∑ ij ∈ Finset.antidiagonal (m + 1), A.coeff ij.1 * f.coeff ij.2 =
            ∑ ij ∈ Finset.antidiagonal (m + 1), A.coeff ij.1 * g.coeff ij.2 := by
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          have hsum := Finset.mem_antidiagonal.mp hij
          rcases eq_or_ne ij.1 0 with h10 | h1ne
          · rw [h10, PowerSeries.coeff_zero_eq_constantCoeff_apply, hA0, zero_mul, zero_mul]
          · rw [ih ij.2 (by omega)]
        exact mul_left_cancel₀ hm_ne (hfm.trans (hsum_eq.trans hgm.symm))

private noncomputable def psExpOf {K : Type*} [Field K] (R : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk fun k ↦
    ∑ r ∈ Finset.range (k + 1), ((r.factorial : K))⁻¹ * (R ^ r).coeff k

private lemma constantCoeff_psExpOf {K : Type*} [Field K] (R : K⟦X⟧) :
    PowerSeries.constantCoeff (psExpOf R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, psExpOf, PowerSeries.coeff_mk]
  simp

private lemma coeff_pow_eq_zero_of_lt {K : Type*} [CommRing K] {R : K⟦X⟧}
    (hR0 : PowerSeries.constantCoeff R = 0) :
    ∀ {r m : ℕ}, m < r → (R ^ r).coeff m = 0 := by
  intro r
  induction r with
  | zero => intro m hm; omega
  | succ r ih =>
    intro m hm
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hij
    by_cases h2 : ij.2 = 0
    · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hR0, mul_zero]
    · rw [ih (by omega), zero_mul]

private lemma psEulerDeriv_psExpOf {K : Type*} [Field K] [CharZero K] {R : K⟦X⟧}
    (hR0 : PowerSeries.constantCoeff R = 0) :
    psEulerDeriv K (psExpOf R) = psEulerDeriv K R * psExpOf R :=
  PowerSeries.ext fun k ↦ by
    rcases k with _ | m
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    · let k : ℕ := m + 1
      rw [coeff_psEulerDeriv]
      conv_lhs => rw [psExpOf, PowerSeries.coeff_mk, Finset.mul_sum]
      have htail : (R ^ k * psEulerDeriv K R).coeff k = 0 := by
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ij hij ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hij
        by_cases hk1 : ij.1 < k
        · rw [coeff_pow_eq_zero_of_lt hR0 hk1, zero_mul]
        · have hj0 : ij.2 = 0 := by omega
          rw [hj0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
            constantCoeff_psEulerDeriv, mul_zero]
      have hlhs : ∑ r ∈ Finset.range (k + 1), (k : K) * (((r.factorial : K))⁻¹ * (R ^ r).coeff k) =
          ∑ r ∈ Finset.range (k + 1),
            ((r.factorial : K))⁻¹ * (R ^ r * psEulerDeriv K R).coeff k := by
        rw [Finset.sum_range_succ' _ k, Finset.sum_range_succ _ k, htail, mul_zero, add_zero]
        simp only [pow_zero, PowerSeries.coeff_one, k, Nat.succ_ne_zero, ↓reduceIte, mul_zero,
          add_zero]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hpow_d : ((k : K) * (R ^ (r + 1)).coeff k) =
            (psEulerDeriv K (R ^ (r + 1))).coeff k := (coeff_psEulerDeriv k _).symm
        rw [mul_left_comm, hpow_d, Derivation.leibniz_pow, map_nsmul, nsmul_eq_mul]
        change ((r + 1).factorial : K)⁻¹ *
            (((r + 1 : ℕ) : K) * (R ^ r * psEulerDeriv K R).coeff k) =
          ((r.factorial : K))⁻¹ * (R ^ r * psEulerDeriv K R).coeff k
        have hr1 : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        have hrf : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        rw [← mul_assoc]; congr 1
        rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hr1, hrf]
      rw [hlhs, PowerSeries.coeff_mul]
      have hrhs : ∑ ij ∈ Finset.antidiagonal k,
            (psEulerDeriv K R).coeff ij.1 * (psExpOf R).coeff ij.2 =
          ∑ ij ∈ Finset.antidiagonal k, ∑ r ∈ Finset.range (k + 1),
            (psEulerDeriv K R).coeff ij.1 * (((r.factorial : K))⁻¹ * (R ^ r).coeff ij.2) := by
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hij
        rw [psExpOf, PowerSeries.coeff_mk, Finset.mul_sum]
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦ ?_
        have hlt : ij.2 < r := by rw [Finset.mem_range, not_lt] at hr; exact hr
        rw [coeff_pow_eq_zero_of_lt hR0 hlt, mul_zero, mul_zero]
      rw [hrhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_comm (R ^ r), PowerSeries.coeff_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij _ ↦ by ring

private noncomputable def dworkExpSeriesMinus (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (_ : IsDworkConstant p π_p) : ℚ_[p]⟮π_p⟯⟦X⟧ :=
  PowerSeries.mk fun n ↦ (-dworkConstElem p π_p) ^ n / (n.factorial : ℚ_[p]⟮π_p⟯)

private lemma psEulerDeriv_dworkExpSeriesMinus (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    psEulerDeriv ℚ_[p]⟮π_p⟯ (dworkExpSeriesMinus p hπ) =
      -(PowerSeries.C (dworkConstElem p π_p) * PowerSeries.X) * dworkExpSeriesMinus p hπ :=
  PowerSeries.ext fun n ↦ by
    rcases n with _ | m
    · simp [dworkExpSeriesMinus]
    · rw [coeff_psEulerDeriv, neg_mul, map_neg, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, dworkExpSeriesMinus, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, Nat.factorial_succ, pow_succ]
      have hm_ne : ((m + 1 : ℕ) : ℚ_[p]⟮π_p⟯) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hfac_ne : (m.factorial : ℚ_[p]⟮π_p⟯) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      push_cast; field_simp [hm_ne, hfac_ne]

private noncomputable def dworkSplitSeries (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) : ℚ_[p]⟮π_p⟯⟦X⟧ :=
  dworkExpSeries p hπ * PowerSeries.expand p (Fact.out : p.Prime).ne_zero (dworkExpSeriesMinus p hπ)

private lemma constantCoeff_dworkSplitSeries (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    PowerSeries.constantCoeff (dworkSplitSeries p hπ) = 1 := by
  simp [dworkSplitSeries, dworkExpSeriesMinus]

private lemma psEulerDeriv_rescale {K : Type*} [CommRing K] (c : K) (f : K⟦X⟧) :
    psEulerDeriv K (PowerSeries.rescale c f) = PowerSeries.rescale c (psEulerDeriv K f) :=
  PowerSeries.ext fun n ↦ by simp [coeff_psEulerDeriv, PowerSeries.coeff_rescale]; ring

private lemma psEulerDeriv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : R⟦X⟧) :
    psEulerDeriv S (f.map φ) = (psEulerDeriv R f).map φ :=
  PowerSeries.ext fun n ↦ by simp [coeff_psEulerDeriv]

private noncomputable def ahTailSeries (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (_ : IsDworkConstant p π_p) : ℚ_[p]⟮π_p⟯⟦X⟧ :=
  PowerSeries.mk fun k ↦
    if k ≠ 0 ∧ p ^ (Nat.log p k) = k ∧ 2 ≤ Nat.log p k then
      (dworkConstElem p π_p) ^ k / (p : ℚ_[p]⟮π_p⟯) ^ (Nat.log p k)
    else 0

private lemma dworkSplitSeries_eq_ahRescaled_mul (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    let K := ℚ_[p]⟮π_p⟯
    let ahRescaled : K⟦X⟧ :=
      PowerSeries.rescale (dworkConstElem p π_p) ((Dwork.artinHasseSeries p).map (algebraMap ℚ K))
    dworkSplitSeries p hπ = ahRescaled * psExpOf (-ahTailSeries p hπ) := by
  have hp : p.Prime := Fact.out
  let K := ℚ_[p]⟮π_p⟯
  let πK : K := dworkConstElem p π_p
  let ahRescaled : K⟦X⟧ :=
    PowerSeries.rescale πK ((Dwork.artinHasseSeries p).map (algebraMap ℚ K))
  let primePowK : K⟦X⟧ :=
    PowerSeries.rescale πK ((Dwork.primePowIndicator p).map (algebraMap ℚ K))
  have hprime0 : PowerSeries.constantCoeff primePowK = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Dwork.constantCoeff_primePowIndicator, map_zero, mul_zero]
  have hd_ah : psEulerDeriv K ahRescaled = primePowK * ahRescaled := by
    dsimp [ahRescaled, primePowK]
    rw [psEulerDeriv_rescale, psEulerDeriv_map, psEulerDeriv_eq_X_mul_derivative,
      Dwork.X_mul_derivative_artinHasseSeries hp.one_lt, map_mul, map_mul]
  have hd_tail : psEulerDeriv K (ahTailSeries p hπ) +
      (PowerSeries.C πK * PowerSeries.X -
        PowerSeries.C ((p : K) * πK) * PowerSeries.X ^ p) = primePowK :=
    PowerSeries.ext fun k ↦ by
      rw [map_add, coeff_psEulerDeriv, ahTailSeries, PowerSeries.coeff_mk, map_sub,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      dsimp only [primePowK]
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, Dwork.coeff_primePowIndicator]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [hp.ne_zero.symm]
      · rcases eq_or_ne k 1 with rfl | hk1
        · have hlog1 : Nat.log p 1 = 0 := Nat.log_one_right p
          simp [hlog1, hp.ne_one.symm]
        · rcases eq_or_ne k p with hkp_eq | hkp
          · subst k
            have hlogp : Nat.log p p = 1 := by simpa using Nat.log_pow hp.one_lt 1
            have hpow := dworkConstElem_pow_prime hπ
            suffices hgoal : -((p : K) * πK) = πK ^ p by
              simpa [hp.ne_one, hp.ne_zero, hlogp] using hgoal
            dsimp [πK]; rw [hpow]; ring
          · have hk1' : ¬ k = 1 := hk1
            have hkp' : ¬ k = p := hkp
            simp only [hk1', hkp', ↓reduceIte, mul_zero, sub_zero, add_zero]
            by_cases heq : p ^ Nat.log p k = k
            · have hge2 : 2 ≤ Nat.log p k := by
                by_contra hlt
                have h01 : Nat.log p k = 0 ∨ Nat.log p k = 1 := by omega
                rcases h01 with h0 | h1
                · rw [h0, pow_zero] at heq; exact hk1 heq.symm
                · rw [h1, pow_one] at heq; exact hkp heq.symm
              have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr hk0
              simp only [hk0, ne_eq, not_false_eq_true, heq, hge2, and_self, ↓reduceIte, map_one,
                mul_one]
              have hpk_cast : (k : K) = (p : K) ^ Nat.log p k := by rw [← Nat.cast_pow, heq]
              rw [mul_div_assoc', ← hpk_cast, mul_div_cancel_left₀ _ hk_ne]
            · simp [heq]
  have hd_split : psEulerDeriv K (dworkSplitSeries p hπ) =
      (PowerSeries.C πK * PowerSeries.X - PowerSeries.C ((p : K) * πK) * PowerSeries.X ^ p) *
        dworkSplitSeries p hπ := by
    dsimp [dworkSplitSeries]
    rw [Derivation.leibniz, psEulerDeriv_dworkExpSeries, psEulerDeriv_expand,
      psEulerDeriv_dworkExpSeriesMinus, map_mul, smul_eq_mul, smul_eq_mul,
      Algebra.smul_def, PowerSeries.algebraMap_eq, map_neg, map_mul,
      PowerSeries.expand_C, PowerSeries.expand_X]
    simp only [πK, map_mul]
    ring
  have htail0 : PowerSeries.constantCoeff (ahTailSeries p hπ) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ahTailSeries, PowerSeries.coeff_mk]
    simp
  have hprod_eq : ahRescaled = dworkSplitSeries p hπ * psExpOf (ahTailSeries p hπ) := by
    refine eq_of_psEulerDeriv_eq_mul hprime0 hd_ah ?_ ?_
    · rw [Derivation.leibniz, hd_split, psEulerDeriv_psExpOf htail0, smul_eq_mul, smul_eq_mul]
      calc dworkSplitSeries p hπ *
              (psEulerDeriv K (ahTailSeries p hπ) * psExpOf (ahTailSeries p hπ)) +
            psExpOf (ahTailSeries p hπ) *
              ((PowerSeries.C πK * PowerSeries.X -
                PowerSeries.C ((p : K) * πK) * PowerSeries.X ^ p) * dworkSplitSeries p hπ)
          = (psEulerDeriv K (ahTailSeries p hπ) +
              (PowerSeries.C πK * PowerSeries.X -
                PowerSeries.C ((p : K) * πK) * PowerSeries.X ^ p)) *
              (dworkSplitSeries p hπ * psExpOf (ahTailSeries p hπ)) := by ring
        _ = primePowK * (dworkSplitSeries p hπ * psExpOf (ahTailSeries p hπ)) := by rw [hd_tail]
    · rw [map_mul, constantCoeff_psExpOf, mul_one, constantCoeff_dworkSplitSeries,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [ahRescaled, PowerSeries.coeff_rescale]
  have hexp_inv : psExpOf (ahTailSeries p hπ) * psExpOf (-ahTailSeries p hπ) = 1 := by
    refine eq_of_psEulerDeriv_eq_mul (A := 0) (by simp) ?_ (by simp) ?_
    · rw [Derivation.leibniz, psEulerDeriv_psExpOf htail0,
        psEulerDeriv_psExpOf (by simp [htail0]), map_neg, smul_eq_mul, smul_eq_mul]
      ring
    · simp [constantCoeff_psExpOf]
  dsimp only
  dsimp only [ahRescaled, πK, K] at hprod_eq
  rw [hprod_eq, mul_assoc, hexp_inv, mul_one]

private lemma two_mul_mul_sub_one_le_pow {p j : ℕ} (hp : 2 ≤ p) (hj : 2 ≤ j) :
    2 * j * (p - 1) ≤ p ^ j := by
  induction j, hj using Nat.le_induction with
  | base =>
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
    nlinarith
  | succ k hk ih =>
    have hpk : 2 ≤ p ^ k := by
      calc 2 ≤ p := hp
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ]
    nlinarith

private lemma norm_dworkSplitSeries_pow_le {p : ℕ} [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) (k : ℕ) :
    ‖(dworkSplitSeries p hπ).coeff k‖ ^ (4 * (p - 1)) ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have h4p : 0 < 4 * (p - 1) := by have := hp.two_le; omega
  let K := ℚ_[p]⟮π_p⟯
  let R : K⟦X⟧ := -ahTailSeries p hπ
  have hR_base : ∀ m : ℕ, (m < 4 → R.coeff m = 0) ∧
      ‖R.coeff m‖ ^ (4 * (p - 1)) ≤ (p : ℝ) ^ (-(2 * (m : ℤ))) := fun m ↦ by
    have hRc : R.coeff m = -((ahTailSeries p hπ).coeff m) := map_neg _ _
    rw [hRc, ahTailSeries, PowerSeries.coeff_mk]
    split_ifs with hm
    · obtain ⟨hm0, hlog_eq, hm2⟩ := hm
      have hp2 : 2 ≤ p := hp.two_le
      have h4m : 4 ≤ m := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
          _ ≤ p ^ Nat.log p m := Nat.pow_le_pow_right hp.pos hm2
          _ = m := hlog_eq
      refine ⟨fun hlt ↦ by omega, ?_⟩
      have hnorm_eq : ‖-(dworkConstElem p π_p ^ m / (p : K) ^ Nat.log p m)‖ =
          ‖π_p‖ ^ m / (‖(p : ℂ_[p])‖) ^ Nat.log p m := by
        rw [norm_neg, ← norm_coe_padicComplex p K]; push_cast
        rw [coe_dworkConstElem, norm_div, norm_pow, norm_pow]
      rw [hnorm_eq, div_pow, ← pow_mul, ← pow_mul, mul_comm m (4 * (p - 1)),
        show 4 * (p - 1) * m = (p - 1) * (4 * m) by ring, pow_mul, hπ.norm_pow,
        PadicComplex.norm_p, inv_pow, inv_pow,
        ← zpow_natCast (p : ℝ) (4 * m), ← zpow_neg,
        ← zpow_natCast (p : ℝ) (Nat.log p m * (4 * (p - 1))), ← zpow_neg,
        div_eq_mul_inv, ← zpow_neg, neg_neg, ← zpow_add₀ hp_ne]
      refine zpow_le_zpow_right₀ hp1 ?_
      have hineq := two_mul_mul_sub_one_le_pow hp2 hm2
      rw [hlog_eq] at hineq
      have hineq2 : Nat.log p m * (4 * (p - 1)) ≤ 2 * m := by nlinarith
      omega
    · refine ⟨fun _ ↦ neg_zero, ?_⟩
      rw [neg_zero, norm_zero, zero_pow h4p.ne']; positivity
  have hR_pow : ∀ r m : ℕ, (m < 4 * r → (R ^ r).coeff m = 0) ∧
      ‖(R ^ r).coeff m‖ ^ (4 * (p - 1)) ≤ (p : ℝ) ^ (-(2 * (m : ℤ))) := by
    intro r
    induction r with
    | zero =>
      intro m
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs with hm0
      · subst hm0; exact ⟨fun h ↦ by omega, by simp⟩
      · refine ⟨fun _ ↦ rfl, ?_⟩; rw [norm_zero, zero_pow h4p.ne']; positivity
    | succ r ih =>
      intro m
      rw [pow_succ, PowerSeries.coeff_mul]
      refine ⟨fun hm ↦ Finset.sum_eq_zero fun ij hij ↦ ?_, ?_⟩
      · have hsum := Finset.mem_antidiagonal.mp hij
        by_cases h1 : ij.1 < 4 * r
        · rw [(ih ij.1).1 h1, zero_mul]
        · rw [(hR_base ij.2).1 (by omega), mul_zero]
      · let B : ℝ := (p : ℝ) ^ (-(2 * (m : ℝ)) / ((4 * (p - 1) : ℕ) : ℝ))
        have hB0 : 0 ≤ B := by positivity
        have hBpow : B ^ (4 * (p - 1)) = (p : ℝ) ^ (-(2 * (m : ℤ))) := by
          dsimp [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
          have h4ne : ((4 * (p - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h4p.ne'
          rw [div_mul_cancel₀ _ h4ne, ← Real.rpow_intCast]
          congr 1; push_cast; ring
        rw [← hBpow]
        refine pow_le_pow_left₀ (norm_nonneg _)
          (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB0 fun ij hij ↦ ?_) _
        have hsum := Finset.mem_antidiagonal.mp hij
        rw [← pow_le_pow_iff_left₀ (by positivity) hB0 h4p.ne', hBpow, norm_mul, mul_pow]
        calc ‖(R ^ r).coeff ij.1‖ ^ (4 * (p - 1)) * ‖R.coeff ij.2‖ ^ (4 * (p - 1))
            ≤ (p : ℝ) ^ (-(2 * (ij.1 : ℤ))) * (p : ℝ) ^ (-(2 * (ij.2 : ℤ))) :=
              mul_le_mul (ih ij.1).2 (hR_base ij.2).2 (by positivity) (by positivity)
          _ = (p : ℝ) ^ (-(2 * (m : ℤ))) := by
              rw [← zpow_add₀ hp_ne]; congr 1; omega
  have hG_bd : ∀ j : ℕ, ‖(psExpOf R).coeff j‖ ^ (4 * (p - 1)) ≤ (p : ℝ) ^ (-(j : ℤ)) := by
    intro j
    let B : ℝ := (p : ℝ) ^ (-(j : ℝ) / ((4 * (p - 1) : ℕ) : ℝ))
    have hB0 : 0 ≤ B := by positivity
    have hBpow : B ^ (4 * (p - 1)) = (p : ℝ) ^ (-(j : ℤ)) := by
      dsimp [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h4p.ne'), ← Real.rpow_intCast]
      congr 1; push_cast; ring
    rw [psExpOf, PowerSeries.coeff_mk, ← hBpow]
    refine pow_le_pow_left₀ (norm_nonneg _)
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB0 fun r _ ↦ ?_) _
    rw [← pow_le_pow_iff_left₀ (by positivity) hB0 h4p.ne', hBpow, norm_mul, mul_pow]
    by_cases hlt : j < 4 * r
    · rw [(hR_pow r j).1 hlt, norm_zero, zero_pow h4p.ne', mul_zero]; positivity
    · have h4r_le : 4 * r ≤ j := not_lt.mp hlt
      have hfac_eq : ‖((r.factorial : K))⁻¹‖ ^ (4 * (p - 1)) =
          (p : ℝ) ^ (4 * (((p - 1) * padicValNat p r.factorial : ℕ) : ℤ)) := by
        rw [norm_inv, norm_natCast_subext_eq p K (Nat.factorial_ne_zero r), inv_pow,
          ← zpow_natCast ((p : ℝ) ^ _) (4 * (p - 1)), ← zpow_mul, ← zpow_neg,
          neg_mul, neg_neg]
        congr 1; push_cast; ring
      have hval_le : (p - 1) * padicValNat p r.factorial ≤ r := by
        rcases eq_or_ne r 0 with rfl | hr0
        · rw [Nat.factorial_zero, Nat.padicValNat_def]; simp
        · exact (sub_one_mul_padicValNat_factorial_le_pred (p := p) (Nat.pos_of_ne_zero hr0)).trans
            (Nat.sub_le r 1)
      have hfac_bd : ‖((r.factorial : K))⁻¹‖ ^ (4 * (p - 1)) ≤ (p : ℝ) ^ (4 * (r : ℤ)) := by
        rw [hfac_eq]; refine zpow_le_zpow_right₀ hp1 (by omega)
      calc ‖((r.factorial : K))⁻¹‖ ^ (4 * (p - 1)) * ‖(R ^ r).coeff j‖ ^ (4 * (p - 1))
          ≤ (p : ℝ) ^ (4 * (r : ℤ)) * (p : ℝ) ^ (-(2 * (j : ℤ))) :=
            mul_le_mul hfac_bd (hR_pow r j).2 (by positivity) (by positivity)
        _ = (p : ℝ) ^ (4 * (r : ℤ) + -(2 * (j : ℤ))) := (zpow_add₀ hp_ne _ _).symm
        _ ≤ (p : ℝ) ^ (-(j : ℤ)) := zpow_le_zpow_right₀ hp1 (by omega)
  have hF_bd : ∀ j : ℕ, ‖(PowerSeries.rescale (dworkConstElem p π_p)
      ((Dwork.artinHasseSeries p).map (algebraMap ℚ K))).coeff j‖ ^ (4 * (p - 1)) ≤
      (p : ℝ) ^ (-(j : ℤ)) := fun j ↦ by
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, Dwork.coeff_artinHasseSeries, norm_mul,
      norm_pow, norm_dworkConstElem, mul_pow, ← pow_mul, mul_comm j (4 * (p - 1)),
      show 4 * (p - 1) * j = (p - 1) * (4 * j) by ring, pow_mul, hπ.norm_pow, inv_pow,
      ← zpow_natCast, ← zpow_neg]
    have hah : ‖algebraMap ℚ K (Dwork.artinHasseCoeff p j)‖ ≤ 1 := by
      rw [← norm_coe_padicComplex p K]
      simpa using Dwork.norm_artinHasseCoeff_le_one (p := p) j
    have hah_pow : ‖algebraMap ℚ K (Dwork.artinHasseCoeff p j)‖ ^ (4 * (p - 1)) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) hah
    calc (p : ℝ) ^ (-((4 * j : ℕ) : ℤ)) *
            ‖algebraMap ℚ K (Dwork.artinHasseCoeff p j)‖ ^ (4 * (p - 1))
        ≤ (p : ℝ) ^ (-((4 * j : ℕ) : ℤ)) * 1 :=
          mul_le_mul_of_nonneg_left hah_pow (by positivity)
      _ = (p : ℝ) ^ (-((4 * j : ℕ) : ℤ)) := mul_one _
      _ ≤ (p : ℝ) ^ (-(j : ℤ)) := zpow_le_zpow_right₀ hp1 (by omega)
  rw [dworkSplitSeries_eq_ahRescaled_mul p hπ, PowerSeries.coeff_mul]
  let B : ℝ := (p : ℝ) ^ (-(k : ℝ) / ((4 * (p - 1) : ℕ) : ℝ))
  have hB0 : 0 ≤ B := by positivity
  have hBpow : B ^ (4 * (p - 1)) = (p : ℝ) ^ (-(k : ℤ)) := by
    dsimp [B]; rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h4p.ne'), ← Real.rpow_intCast]
    congr 1; push_cast; ring
  rw [← hBpow]
  refine pow_le_pow_left₀ (norm_nonneg _)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB0 fun ij hij ↦ ?_) _
  have hsum := Finset.mem_antidiagonal.mp hij
  rw [← pow_le_pow_iff_left₀ (by positivity) hB0 h4p.ne', hBpow, norm_mul, mul_pow]
  calc _ ≤ (p : ℝ) ^ (-(ij.1 : ℤ)) * (p : ℝ) ^ (-(ij.2 : ℤ)) :=
        mul_le_mul (hF_bd ij.1) (hG_bd ij.2) (by positivity) (by positivity)
    _ = (p : ℝ) ^ (-(k : ℤ)) := by rw [← zpow_add₀ hp_ne]; congr 1; omega

private lemma tendsto_norm_coeff_dworkSplitSeries (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    Tendsto (fun k : ℕ ↦ ‖(dworkSplitSeries p hπ).coeff k‖) atTop (𝓝 0) := by
  have hp : p.Prime := Fact.out
  have h4p : 0 < 4 * (p - 1) := by have := hp.two_le; omega
  rw [Metric.tendsto_atTop]; intro ε hε
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε ^ (4 * (p - 1))) (pow_pos hε _)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hpow : ‖(dworkSplitSeries p hπ).coeff k‖ ^ (4 * (p - 1)) < ε ^ (4 * (p - 1)) := by
    have hkN := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hkN
    refine (norm_dworkSplitSeries_pow_le hπ k).trans_lt ?_
    simpa [zpow_neg, inv_pow] using hkN
  exact lt_of_pow_lt_pow_left₀ (4 * (p - 1)) hε.le hpow

/-- Dwork's overconvergent splitting element $\theta(z) = \exp(\pi_p(z - z^p)) \in
E_{0, \mathbb{Q}_p(\pi_p)}^\times$ satisfying $\delta(\theta) = (\pi_p z - p \pi_p z^p)\theta$. -/
noncomputable def dworkSplittingElem (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    let _ := completeSpace_adjoin_dworkConstant p hπ
    E0K p ℚ_[p]⟮π_p⟯ :=
  let _ := completeSpace_adjoin_dworkConstant p hπ
  e0kOfTendstoCoeffZero p ℚ_[p]⟮π_p⟯ (dworkSplitSeries p hπ)
    (tendsto_norm_coeff_dworkSplitSeries p hπ)

/-- `dworkSplittingElem` is a nonzero unit of $E_{0, \mathbb{Q}_p(\pi_p)}$ of Gauss norm $1$. -/
theorem dworkSplittingElem_unit_and_norm (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    let _ := completeSpace_adjoin_dworkConstant p hπ
    ((dworkSplittingElem p hπ : E0K p ℚ_[p]⟮π_p⟯) : EK p ℚ_[p]⟮π_p⟯) ≠ 0 ∧
      ‖((dworkSplittingElem p hπ : E0K p ℚ_[p]⟮π_p⟯) : EK p ℚ_[p]⟮π_p⟯)‖ = 1 ∧
      ((dworkSplittingElem p hπ : E0K p ℚ_[p]⟮π_p⟯) : EK p ℚ_[p]⟮π_p⟯)⁻¹ ∈ E0K p ℚ_[p]⟮π_p⟯ := by
  let _ := completeSpace_adjoin_dworkConstant p hπ
  have hp : p.Prime := Fact.out
  have h4p : 0 < 4 * (p - 1) := by have := hp.two_le; omega
  refine inv_mem_E0K_of_norm_constantCoeff_eq_one p ?_ ?_
  · rw [norm_e0k_le_one_iff]
    intro m; rw [dworkSplittingElem, e0kToPS_e0kOfTendstoCoeffZero]
    refine le_of_pow_le_pow_left₀ h4p.ne' zero_le_one ?_
    rw [one_pow]
    exact (norm_dworkSplitSeries_pow_le hπ m).trans
      (zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.one_lt.le) (by omega))
  · rw [dworkSplittingElem, e0kToPS_e0kOfTendstoCoeffZero, constantCoeff_dworkSplitSeries,
      norm_one]

/-- Dwork's exponential $E$-function $\exp(\pi_p z)$ belongs to
$\mathcal{M}\mathcal{F}(\mathbb{Q}_p(\pi_p))$, annihilated by $\delta - \pi_p z$. -/
theorem dworkExpSeries_memMF (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    let _ := completeSpace_adjoin_dworkConstant p hπ
    MemMF p ℚ_[p]⟮π_p⟯ (dworkExpSeries p hπ) := by
  let _ := completeSpace_adjoin_dworkConstant p hπ
  have hp : p.Prime := Fact.out
  let negPiZ_poly : (ℚ_[p]⟮π_p⟯)[X] := -(Polynomial.C (dworkConstElem p π_p) * Polynomial.X)
  let negPiZ : E0K p ℚ_[p]⟮π_p⟯ :=
    ⟨AnalyticElement.ofRatFunc (algebraMap _ (RatFunc ℚ_[p]⟮π_p⟯) negPiZ_poly),
      ofRatFunc_mem_E0K p ⟨negPiZ_poly, 1, fun _ _ ↦ by simp, by simp⟩⟩
  have hnegPiZ_ps : e0kToPS p ℚ_[p]⟮π_p⟯ negPiZ =
      -(PowerSeries.C (dworkConstElem p π_p) * PowerSeries.X) :=
    PowerSeries.ext fun k ↦ by
      rw [coeff_e0kToPS]
      change (AmiceRing.ofRatFunc (algebraMap _ (RatFunc ℚ_[p]⟮π_p⟯) negPiZ_poly)).coeff k = _
      rw [AmiceRing.ofRatFunc_algebraMap, AmiceRing.coeff_ofPolynomial]
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, negPiZ_poly,
        Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      split_ifs <;> first | rfl | (exfalso; omega)
  have hnegPiZ_mom : IsMomAtZero (fun _ : Fin 1 ↦ e0kToPS p ℚ_[p]⟮π_p⟯ negPiZ) :=
    (isMomAtZero_iff (R := ℚ_[p]⟮π_p⟯)).mpr fun _ ↦ by rw [hnegPiZ_ps]; simp
  have hnegPiZ_norm : ‖(negPiZ : EK p ℚ_[p]⟮π_p⟯)‖ ≤ 1 :=
    (norm_e0k_le_one_iff p ℚ_[p]⟮π_p⟯ negPiZ).mpr fun m ↦ by
      rw [hnegPiZ_ps, map_neg, norm_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      split_ifs
      · simpa using hπ.norm_lt_one.le
      · simp
  let θ := dworkSplittingElem p hπ
  obtain ⟨hθ_ne, _, _⟩ := dworkSplittingElem_unit_and_norm p hπ
  let uθ : (EK p ℚ_[p]⟮π_p⟯)ˣ := Units.mk0 θ.1 hθ_ne
  rw [memMF_iff]
  refine ⟨(inOneAddZInt_dworkExpSeries p hπ).inOneAddZ, 1, inferInstance, fun _ ↦ negPiZ,
    1, zero_lt_one, hnegPiZ_mom, IsEKEquivalent.isEpEquivalent p ?_, fun _ ↦ hnegPiZ_norm, ?_⟩
  · refine (isEKEquivalent_iff p _ _).mpr ?_
    rw [isDifferentialEquiv_iff]
    refine ⟨⟨Matrix.of fun _ _ ↦ (uθ : EK p ℚ_[p]⟮π_p⟯),
        Matrix.of fun _ _ ↦ (↑uθ⁻¹ : EK p ℚ_[p]⟮π_p⟯),
        Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp [Matrix.mul_apply],
        Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp [Matrix.mul_apply]⟩, ?_⟩
    have hdθ_ps : psEulerDeriv ℚ_[p]⟮π_p⟯ (e0kToPS p ℚ_[p]⟮π_p⟯ θ) =
        -(e0kToPS p ℚ_[p]⟮π_p⟯ negPiZ) * e0kToPS p ℚ_[p]⟮π_p⟯ θ -
          ((p : ℚ_[p]⟮π_p⟯⟦X⟧) * e0kToPS p ℚ_[p]⟮π_p⟯ θ) *
            PowerSeries.expand p hp.ne_zero (-(e0kToPS p ℚ_[p]⟮π_p⟯ negPiZ)) := by
      dsimp only [θ]
      rw [dworkSplittingElem, e0kToPS_e0kOfTendstoCoeffZero, hnegPiZ_ps, neg_neg]
      dsimp [dworkSplitSeries]
      rw [Derivation.leibniz, psEulerDeriv_dworkExpSeries, psEulerDeriv_expand,
        psEulerDeriv_dworkExpSeriesMinus, map_mul, smul_eq_mul, smul_eq_mul,
        Algebra.smul_def, PowerSeries.algebraMap_eq, map_neg, map_mul,
        PowerSeries.expand_C, PowerSeries.expand_X, map_natCast]
      ring
    have hdθ_ek : AnalyticElement.eulerDeriv θ.1 =
        (-negPiZ.1) * θ.1 - ((p : EK p ℚ_[p]⟮π_p⟯) * θ.1) *
          AnalyticElement.expand p hp.ne_zero (-negPiZ.1) := by
      have he0k : (⟨AnalyticElement.eulerDeriv θ.1, eulerDeriv_mem_E0K p θ.2⟩ :
            E0K p ℚ_[p]⟮π_p⟯) =
          (-negPiZ) * θ - ((p : E0K p ℚ_[p]⟮π_p⟯) * θ) *
            (-⟨AnalyticElement.expand p hp.ne_zero negPiZ.1,
              expand_mem_E0K p p hp.ne_zero negPiZ.2⟩) := by
        apply e0kToPS_injective p ℚ_[p]⟮π_p⟯
        rw [e0kToPS_eulerDeriv]
        simp only [map_sub, map_mul, map_neg, map_natCast, e0kToPS_expand]
        simpa [map_neg] using hdθ_ps
      have hval := congrArg Subtype.val he0k
      simpa [map_neg, map_natCast] using hval
    refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_one, Fin.val_zero, eulerCompanion_apply, show ¬ (0 : ℕ) + 1 < 1 by omega,
      ↓reduceIte, pow_one, Matrix.smul_apply, smul_eq_mul, map_neg]
    change AnalyticElement.eulerDeriv θ.1 =
      (-negPiZ.1) * θ.1 -
        θ.1 * ((p : EK p ℚ_[p]⟮π_p⟯) * -(AnalyticElement.expand p hp.ne_zero negPiZ.1))
    rw [hdθ_ek, map_neg]; ring
  · rw [eulerDiffEval_def, Fin.sum_univ_one, Function.iterate_one, Fin.val_zero,
      Function.iterate_zero_apply, psEulerDeriv_dworkExpSeries, hnegPiZ_ps]
    ring

/-- The $p$-th power $\exp(\pi_p z)^p = \exp(p \pi_p z)$ belongs to
$E_{0, \mathbb{Q}_p(\pi_p)}$. -/
theorem dworkExpSeries_pow_prime_mem_range_e0kToPS (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    let _ := completeSpace_adjoin_dworkConstant p hπ
    (dworkExpSeries p hπ) ^ p ∈ Set.range (e0kToPS p ℚ_[p]⟮π_p⟯) := by
  let _ := completeSpace_adjoin_dworkConstant p hπ
  have hp : p.Prime := Fact.out
  let K := ℚ_[p]⟮π_p⟯
  let expP : K⟦X⟧ :=
    PowerSeries.mk fun n ↦ ((p : K) * dworkConstElem p π_p) ^ n / (n.factorial : K)
  have heq : (dworkExpSeries p hπ) ^ p = expP := by
    refine eq_of_psEulerDeriv_eq_mul (A := PowerSeries.C ((p : K) * dworkConstElem p π_p) *
        PowerSeries.X) (by simp) ?_ ?_ (by simp [expP])
    · rw [Derivation.leibniz_pow, psEulerDeriv_dworkExpSeries, smul_eq_mul, nsmul_eq_mul,
        ← map_natCast (PowerSeries.C (R := K)) p]
      have hpow : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      calc PowerSeries.C (p : K) *
              (dworkExpSeries p hπ ^ (p - 1) *
                (PowerSeries.C (dworkConstElem p π_p) * PowerSeries.X * dworkExpSeries p hπ))
          = PowerSeries.C ((p : K) * dworkConstElem p π_p) * PowerSeries.X *
              (dworkExpSeries p hπ ^ (p - 1) * dworkExpSeries p hπ) := by
            rw [map_mul]; ring
        _ = _ := by rw [← pow_succ, hpow]
    · exact PowerSeries.ext fun n ↦ by
        rcases n with _ | m
        · simp [expP]
        · simp only [coeff_psEulerDeriv, expP, PowerSeries.coeff_mk, Nat.factorial_succ, pow_succ]
          rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_mk]
          have hm_ne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hfac_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          push_cast; field_simp [hm_ne, hfac_ne]
  rw [heq]
  refine mem_range_e0kToPS_of_tendsto_coeff_zero p K ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpow_bd : ∀ n : ℕ, ‖expP.coeff n‖ ^ (p - 1) ≤ ((p : ℝ)⁻¹) ^ n := fun n ↦ by
    have hfac_norm : ‖(n.factorial : ℂ_[p])‖ = (p : ℝ) ^ (-(padicValNat p n.factorial : ℤ)) :=
      norm_natCast_padicComplex_eq p (Nat.factorial_ne_zero n)
    dsimp only [expP]
    rw [PowerSeries.coeff_mk, ← norm_coe_padicComplex p K]; push_cast
    rw [coe_dworkConstElem, norm_div, norm_pow, norm_mul,
      PadicComplex.norm_p, hfac_norm, div_pow, mul_pow, mul_pow,
      pow_right_comm ‖π_p‖ n (p - 1), hπ.norm_pow, inv_pow, ← zpow_natCast (p : ℝ) n, ← zpow_neg,
      ← zpow_natCast ((p : ℝ) ^ _) (p - 1), ← zpow_mul,
      ← zpow_natCast ((p : ℝ) ^ (-(padicValNat p n.factorial : ℤ))) (p - 1),
      ← zpow_mul, div_eq_mul_inv, ← zpow_neg]
    simp only [neg_mul, neg_neg]
    rw [← zpow_add₀ hp_ne, ← zpow_add₀ hp_ne]
    refine zpow_le_zpow_right₀ hp1 ?_
    have hval : (p - 1) * padicValNat p n.factorial ≤ n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [Nat.factorial_zero, Nat.padicValNat_def]; simp
      · exact (sub_one_mul_padicValNat_factorial_le_pred (p := p) (Nat.pos_of_ne_zero hn0)).trans
          (Nat.sub_le n 1)
    have hval_z : ((p - 1 : ℕ) : ℤ) * (padicValNat p n.factorial : ℤ) ≤ (n : ℤ) := by
      exact_mod_cast hval
    have hp1_z : (1 : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := by have := hp.two_le; omega
    have hn_z : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    nlinarith
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)))
    (ε ^ (p - 1)) (pow_pos hε _)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  exact lt_of_pow_lt_pow_left₀ (p - 1) hε.le ((hpow_bd n).trans_lt hlt)

/-- Coefficient-norm bound $\Vert [z^k]\exp(\pi_p z)^m \Vert \le 1$ for all $m, k \ge 0$. -/
theorem norm_coeff_dworkExpSeries_pow_le_one (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) (m k : ℕ) :
    ‖((dworkExpSeries p hπ) ^ m).coeff k‖ ≤ 1 := by
  have hm := ((inOneAddZInt_def _ _).mp (inOneAddZInt_dworkExpSeries p hπ)).2
  induction m generalizing k with
  | zero => rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ij _ ↦ by
      rw [norm_mul, ← mul_one (1 : ℝ)]
      exact mul_le_mul (ih ij.1) (hm ij.2) (norm_nonneg _) zero_le_one

/-- For every integer $1 \le m < p$, $\exp(\pi_p z)^m \notin E_p$. In particular,
$\exp(\pi_p z) \notin E_p$. -/
theorem dworkExpSeries_pow_notMem_Ep (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) {m : ℕ} (hm1 : 1 ≤ m) (hmp : m < p) :
    psToAmiceP p ((dworkExpSeries p hπ) ^ m) (norm_coeff_dworkExpSeries_pow_le_one p hπ m) ∉
      Set.range (AnalyticElement.toAmice (K := ℂ_[p])) := by
  have hp : p.Prime := Fact.out
  let K := ℚ_[p]⟮π_p⟯
  let mπ : K := (m : K) * dworkConstElem p π_p
  let expM : K⟦X⟧ := PowerSeries.mk fun n ↦ mπ ^ n / (n.factorial : K)
  have heq : (dworkExpSeries p hπ) ^ m = expM := by
    refine eq_of_psEulerDeriv_eq_mul (A := PowerSeries.C mπ * PowerSeries.X) (by simp) ?_ ?_
      (by simp [expM])
    · rw [Derivation.leibniz_pow, psEulerDeriv_dworkExpSeries, smul_eq_mul, nsmul_eq_mul,
        ← map_natCast (PowerSeries.C (R := K)) m]
      have hpow : m - 1 + 1 = m := Nat.sub_add_cancel hm1
      calc PowerSeries.C (m : K) *
              (dworkExpSeries p hπ ^ (m - 1) *
                (PowerSeries.C (dworkConstElem p π_p) * PowerSeries.X * dworkExpSeries p hπ))
          = PowerSeries.C mπ * PowerSeries.X *
              (dworkExpSeries p hπ ^ (m - 1) * dworkExpSeries p hπ) := by
            simp only [mπ, map_mul]; ring
        _ = _ := by rw [← pow_succ, hpow]
    · exact PowerSeries.ext fun n ↦ by
        rcases n with _ | n
        · simp [expM]
        · simp only [coeff_psEulerDeriv, expM, PowerSeries.coeff_mk, Nat.factorial_succ, pow_succ]
          rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_mk]
          have hn_ne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          have hf_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          push_cast; field_simp [hn_ne, hf_ne]
  intro hmem
  obtain ⟨gP, hgP⟩ := hmem
  have hm_norm : ‖(m : ℂ_[p])‖ = 1 := by
    have hnd : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt hm1 hmp
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) m, norm_algebraMap' ℂ_[p]]
    exact le_antisymm (Padic.norm_int_le_one m)
      (not_lt.mp ((Padic.norm_intCast_lt_one_iff (p := p) (k := (m : ℤ))).not.mpr
        (by exact_mod_cast hnd)))
  have hmπ_norm : ‖(m : ℂ_[p]) * π_p‖ = ‖π_p‖ := by rw [norm_mul, hm_norm, one_mul]
  let c : ℂ_[p] := ((m : ℂ_[p]) * π_p)⁻¹
  let w : AmiceP p :=
    c • (psToAmiceP p ((dworkExpSeries p hπ) ^ m) (norm_coeff_dworkExpSeries_pow_le_one p hπ m) - 1)
  have hw_ep : w ∈ Set.range (AnalyticElement.toAmice (K := ℂ_[p])) := by
    dsimp only [w]
    rw [← hgP]
    refine ⟨c • (gP - 1), by simp [AnalyticElement.toAmice_apply]⟩
  have hw_clos : w ∈ closure (Set.range (AmiceRing.ofRatFunc (K := ℂ_[p]))) := by
    obtain ⟨g, hg⟩ := hw_ep; rw [← hg]; exact g.2
  have hw_coeff_zero : ∀ k : ℕ, w.coeff (-(k + 1 : ℕ) : ℤ) = 0 := fun k ↦ by
    have hkneg : (-(k + 1 : ℕ) : ℤ) < 0 := by omega
    rw [show w = c • (psToAmiceP p ((dworkExpSeries p hπ) ^ m)
        (norm_coeff_dworkExpSeries_pow_le_one p hπ m) - 1) from rfl,
      AmiceRing.coeff_smul, AmiceRing.coeff_sub,
      coeff_psToAmiceP_of_neg p _ (norm_coeff_dworkExpSeries_pow_le_one p hπ m) hkneg,
      AmiceRing.coeff_one, ite_eq_right_iff.mpr fun h ↦ by omega, sub_zero, mul_zero]
  have hw_coeff : ∀ k : ℕ, w.coeff (k : ℤ) =
      if k = 0 then 0 else ((m : ℂ_[p]) * π_p) ^ (k - 1) / (k.factorial : ℂ_[p]) := fun k ↦ by
    simp only [w, AmiceRing.coeff_smul, AmiceRing.coeff_sub, coeff_psToAmiceP_natCast, heq,
      expM, PowerSeries.coeff_mk, AmiceRing.coeff_one]
    rcases k with _ | k
    · simp
    · simp only [Nat.cast_eq_zero, Nat.succ_ne_zero, ↓reduceIte, sub_zero, Nat.add_sub_cancel]
      have hmπ_ne : (m : ℂ_[p]) * π_p ≠ 0 := mul_ne_zero
        (norm_pos_iff.mp (by rw [hm_norm]; exact zero_lt_one)) hπ.ne_zero
      dsimp only [mπ, c]; push_cast
      rw [coe_dworkConstElem, pow_succ', ← mul_div_assoc, inv_mul_cancel_left₀ hmπ_ne]
  have hbd : ∀ n : ℤ, ‖w.coeff n‖ ≤ 1 := fun n ↦ by
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [hw_coeff]; split_ifs with hk0
      · simp
      · have hnorm_eq : ‖((m : ℂ_[p]) * π_p) ^ (k - 1) / (k.factorial : ℂ_[p])‖ =
            ‖π_p ^ (k - 1) / (k.factorial : ℂ_[p])‖ := by
          simp [norm_div, norm_pow, hmπ_norm]
        rw [hnorm_eq]
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hm1' : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
        refine le_of_pow_le_pow_left₀ hm1'.ne' zero_le_one ?_
        rw [one_pow, norm_div, norm_pow, div_pow, pow_right_comm ‖π_p‖ (k - 1) (p - 1),
          hπ.norm_pow, norm_natCast_padicComplex_eq p (Nat.factorial_ne_zero k), inv_pow,
          ← zpow_natCast (p : ℝ) (k - 1), ← zpow_neg,
          ← zpow_natCast ((p : ℝ) ^ _) (p - 1), ← zpow_mul,
          div_eq_mul_inv, ← zpow_neg, neg_mul, neg_neg,
          ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
        refine zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.one_lt.le) ?_
        have hval := sub_one_mul_padicValNat_factorial_le_pred (p := p) hk1
        rw [mul_comm (p - 1) _] at hval; omega
    · rcases k with _ | k
      · simpa using (by rw [hw_coeff 0]; simp : ‖w.coeff (0 : ℕ)‖ ≤ 1)
      · simpa using (by rw [hw_coeff_zero k]; simp : ‖w.coeff (-(k + 1 : ℕ) : ℤ)‖ ≤ 1)
  have hpeak : ∀ k : ℕ, 1 ≤ k → ‖w.coeff (p ^ k : ℤ)‖ = 1 := fun k hk ↦ by
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    have hpk_ne : p ^ k ≠ 0 := hpk_pos.ne'
    change ‖w.coeff ((p ^ k : ℕ) : ℤ)‖ = 1
    rw [hw_coeff (p ^ k), ite_eq_right_iff.mpr fun h ↦ (hpk_ne h).elim]
    simp only [norm_div, norm_pow, hmπ_norm]
    have hm1' : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    refine (pow_left_inj₀ (div_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
      zero_le_one hm1'.ne').mp ?_
    rw [one_pow, div_pow, pow_right_comm ‖π_p‖ _ (p - 1), hπ.norm_pow,
      norm_natCast_padicComplex_eq p (Nat.factorial_ne_zero (p ^ k)), inv_pow,
      ← zpow_natCast (p : ℝ) (p ^ k - 1), ← zpow_neg,
      ← zpow_natCast ((p : ℝ) ^ _) (p - 1), ← zpow_mul,
      div_eq_mul_inv, ← zpow_neg, neg_mul, neg_neg,
      ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.ne_zero), ← Nat.cast_mul,
      mul_comm (padicValNat p _) (p - 1), TauCeti.sub_one_mul_padicValNat_factorial_pow]
    have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    rw [show -((p ^ k - 1 : ℕ) : ℤ) + ((p ^ k - 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
  have hgap : ∀ k j : ℕ, 1 ≤ k → p ^ k - p ^ (k - 1) < j → j < 2 * p ^ k → j ≠ p ^ k →
      ‖w.coeff (j : ℤ)‖ ≤ ‖π_p‖ := fun k j hk hlo hhi hne ↦ by
    have hj0 : j ≠ 0 := by omega
    have hpk_sub : 1 ≤ p ^ k - p ^ (k - 1) := by
      have hpk_split : p ^ k = p * p ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      have hp2 := hp.two_le
      have h1 := Nat.one_le_pow (k - 1) p hp.pos
      have hle : p ^ (k - 1) + 1 ≤ p ^ k := by nlinarith
      omega
    have hj2 : 2 ≤ j := by omega
    rw [hw_coeff j, ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim]
    simp only [norm_div, norm_pow, hmπ_norm]
    have hm1' : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    refine le_of_pow_le_pow_left₀ hm1'.ne' hπ.norm_pos.le ?_
    rw [div_pow, pow_right_comm ‖π_p‖ (j - 1) (p - 1), hπ.norm_pow,
      norm_natCast_padicComplex_eq p (Nat.factorial_ne_zero j), inv_pow,
      ← zpow_natCast (p : ℝ) (j - 1), ← zpow_neg,
      ← zpow_natCast ((p : ℝ) ^ _) (p - 1), ← zpow_mul,
      div_eq_mul_inv, ← zpow_neg, neg_mul, neg_neg,
      ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.ne_zero), ← zpow_neg_one]
    refine zpow_le_zpow_right₀ (by exact_mod_cast hp.one_lt.le) ?_
    have hval := sub_one_mul_padicValNat_factorial_le_sub_two_of_gap (p := p) hk hlo hhi hne
    rw [mul_comm (p - 1) _] at hval; omega
  exact not_mem_closure_ofRatFunc_of_lacunary_gaps p hπ.norm_pos.le hπ.norm_lt_one hbd hpeak hgap
    hw_clos

/-- Dwork's exponential series $\exp(\pi_p z)$ does not belong to $E_p$. -/
theorem dworkExpSeries_notMem_Ep (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    psToAmiceP p (dworkExpSeries p hπ)
        (fun k ↦ by simpa using norm_coeff_dworkExpSeries_pow_le_one p hπ 1 k) ∉
      Set.range (AnalyticElement.toAmice (K := ℂ_[p])) := by
  have hp : p.Prime := Fact.out
  simpa using dworkExpSeries_pow_notMem_Ep p hπ (m := 1) le_rfl hp.one_lt

/-- Dwork's exponential series $\exp(\pi_p z)$ does not belong to $E_{0, \mathbb{Q}_p(\pi_p)}$. -/
theorem dworkExpSeries_notMem_range_e0kToPS (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) :
    let _ := completeSpace_adjoin_dworkConstant p hπ
    dworkExpSeries p hπ ∉ Set.range (e0kToPS p ℚ_[p]⟮π_p⟯) := by
  dsimp only
  let _ := completeSpace_adjoin_dworkConstant p hπ
  let _ : FiniteDimensional ℚ_[p] ℚ_[p]⟮π_p⟯ :=
    ((isFrobeniusField_iff ℚ_[p]⟮π_p⟯).mp (isFrobeniusField_adjoin_dworkConstant p hπ)).1
  rw [← (pow_one (dworkExpSeries p hπ))]
  have hp : p.Prime := Fact.out
  have hiff := mem_range_e0kToPS_iff_psToAmiceP_mem_Ep p ℚ_[p]⟮π_p⟯
    (norm_coeff_dworkExpSeries_pow_le_one p hπ 1)
  rw [hiff]
  exact dworkExpSeries_pow_notMem_Ep p hπ le_rfl hp.one_lt

end DworkExponential

end Papers.arxiv_2502_00768
