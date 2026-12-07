module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmoy Bera, E. Malavika, "Metric
   Poissonian pair correlation and additive energy", arXiv:2506.15274 (v2),
   https://arxiv.org/abs/2506.15274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15274.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Pair Correlation Variance Bound

This module establishes the Fourier-analytic variance upper bound in Section 4 of Bera–Malavika
(*Metric Poissonian pair correlation and additive energy*, `arXiv:2506.15274v2`), proved under
standard Lean axioms:

- **Variance–GCD upper bound** (`pairCorrelationVar_le_of_two_mul_lt`,
  `pairCorrelationVar_le_log`, `pairCorrelationVar_le_eventually`): using Fourier expansion and
  Parseval's identity on $\mathbb{R}/\mathbb{Z}$ (`tsum_sq_fourierCoeffOn`) together with an
  elementary tail-splitting and Cauchy–Schwarz estimate for sinc coefficients, we prove the
  Aistleitner–Larcher–Lewko variance bound
  $\mathrm{Var}(R_2(s, \cdot, N)) \le \frac{48 s}{N^3} S_{r_{A_N}\mathbf{1}_{>0}}(1/2)$,
  and deduce the logarithmic form $\ll \frac{\log N}{N^3} S_{r_{A_N}\mathbf{1}_{>0}}(1/2)$.

## Main declarations

- `Papers.arxiv_2506_15274.pairCorrelationVar_le_of_two_mul_lt`
- `Papers.arxiv_2506_15274.pairCorrelationVar_le_log`
- `Papers.arxiv_2506_15274.pairCorrelationVar_le_eventually`

## Source correspondence

- Section 4 (`MPPC_and_additive_energy.tex`, lines 361–367, Lemma 4.1):
  `pairCorrelationVar_le_of_two_mul_lt`, `pairCorrelationVar_le_log`,
  `pairCorrelationVar_le_eventually` (Aistleitner–Larcher–Lewko 2017, Lemma 3).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2506_15274

/-! ### 1. Combinatorial and Fourier Decomposition of the Centered Pair Correlation -/

section FourierVariance

private noncomputable def chi (ε x : ℝ) : ℝ := if Real.distInt x ≤ ε then 1 else 0
private noncomputable def psi (ε x : ℝ) : ℝ := chi ε x - 2 * ε
private noncomputable def fourierSinc (ε : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 0 else Real.sin (2 * Real.pi * (k : ℝ) * ε) / (Real.pi * (k : ℝ))

private lemma psi_add_intCast (ε x : ℝ) (z : ℤ) : psi ε (x + z) = psi ε x := by
  simp only [psi, chi, Real.distInt_add_intCast]

private lemma measurable_chi (ε : ℝ) : Measurable (chi ε) :=
  Measurable.ite (measurableSet_le Real.continuous_distInt.measurable measurable_const)
    measurable_const measurable_const

private lemma measurable_psi (ε : ℝ) : Measurable (psi ε) :=
  (measurable_chi ε).sub measurable_const

private lemma abs_chi_le_one (ε x : ℝ) : |chi ε x| ≤ 1 := by
  unfold chi; split_ifs <;> norm_num

private lemma abs_psi_le (ε x : ℝ) : |psi ε x| ≤ 1 + 2 * |ε| := by
  unfold psi
  calc |chi ε x - 2 * ε| ≤ |chi ε x| + |2 * ε| := abs_sub _ _
    _ ≤ 1 + 2 * |ε| := by
        gcongr
        · exact abs_chi_le_one ε x
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma chi_eq_indicator_on_Icc {ε x : ℝ} (hε : ε < 1 / 2)
    (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    chi ε x = if x ∈ Set.Icc (-ε) ε then 1 else 0 := by
  unfold chi
  refine if_congr ?_ rfl rfl
  rw [Set.mem_Icc, ← abs_le]
  refine ⟨fun hdist ↦ ?_, fun hxε ↦ (Real.distInt_le_abs x).trans hxε⟩
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  have hxabs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm_lt : |(m : ℝ)| < 1 := by
    calc |(m : ℝ)| = |x - (x - m)| := by ring_nf
      _ ≤ |x| + |x - m| := abs_sub _ _
      _ = |x| + Real.distInt x := by rw [hm]
      _ ≤ 1 / 2 + ε := add_le_add hxabs hdist
      _ < 1 := by linarith
  have hm0 : m = 0 := by
    by_contra hne
    have h1r : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  rw [hm0, Int.cast_zero, sub_zero] at hm
  rwa [← hm]

private lemma pairCorrelation_sub_mean_eq {a : ℕ → ℕ} (ha : StrictMono a) (s : ℝ)
    {N : ℕ} (hN : 0 < N) (α : ℝ) :
    pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N -
        2 * s * (((N : ℝ) - 1) / (N : ℝ)) =
      (2 / (N : ℝ)) *
        ∑ v ∈ Finset.Icc 1 ((prefixSet a N).sup id),
          (repFun (prefixSet a N) (v : ℤ) : ℝ) * psi (s / (N : ℝ)) ((v : ℝ) * α) := by
  set ε : ℝ := s / (N : ℝ)
  set A : Finset ℕ := prefixSet a N
  set M : ℕ := A.sup id
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcard_bij :
      ((Finset.Icc 1 N).offDiag.filter fun p ↦
          Real.distInt ((((a p.1 : ℤ) - (a p.2 : ℤ) : ℤ) : ℝ) * α) ≤ ε).card =
        (A.offDiag.filter fun q ↦
          Real.distInt ((((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) * α) ≤ ε).card := by
    refine Finset.card_bij (fun p _ ↦ (a p.1, a p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      exact ⟨⟨mem_prefixSet.mpr ⟨p.1, hp.1.1, rfl⟩,
        mem_prefixSet.mpr ⟨p.2, hp.1.2.1, rfl⟩, ha.injective.ne hp.1.2.2⟩, hp.2⟩
    · intro _ _ _ _ h
      exact Prod.ext (ha.injective (congrArg Prod.fst h)) (ha.injective (congrArg Prod.snd h))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hq
      obtain ⟨⟨hq1, hq2, hqne⟩, hdist⟩ := hq
      obtain ⟨n₁, hn₁, hq1'⟩ := mem_prefixSet.mp hq1
      obtain ⟨n₂, hn₂, hq2'⟩ := mem_prefixSet.mp hq2
      refine ⟨(n₁, n₂), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hn₁, hn₂, ?_⟩, ?_⟩,
        Prod.ext hq1' hq2'⟩
      · intro h; dsimp only at h; exact hqne (by rw [← hq1', ← hq2', h])
      · simpa [hq1', hq2'] using hdist
  have hsplit_half :
      (A.offDiag.filter fun q ↦
          Real.distInt ((((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) * α) ≤ ε).card =
        2 * ((A ×ˢ A).filter fun q ↦
          q.2 < q.1 ∧ Real.distInt ((((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) * α) ≤ ε).card := by
    set S_gt := (A ×ˢ A).filter fun q ↦
      q.2 < q.1 ∧ Real.distInt ((((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) * α) ≤ ε
    set S_lt := (A ×ˢ A).filter fun q ↦
      q.1 < q.2 ∧ Real.distInt ((((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) * α) ≤ ε
    have hunion :
        (A.offDiag.filter fun q ↦
          Real.distInt ((((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) * α) ≤ ε) = S_gt ∪ S_lt := by
      ext q
      simp only [S_gt, S_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_product]
      constructor
      · rintro ⟨⟨hq1, hq2, hne⟩, hd⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨⟨hq1, hq2⟩, hlt, hd⟩
        · exact Or.inl ⟨⟨hq1, hq2⟩, hgt, hd⟩
      · rintro (⟨⟨hq1, hq2⟩, hgt, hd⟩ | ⟨⟨hq1, hq2⟩, hlt, hd⟩)
        · exact ⟨⟨hq1, hq2, Nat.ne_of_gt hgt⟩, hd⟩
        · exact ⟨⟨hq1, hq2, Nat.ne_of_lt hlt⟩, hd⟩
    have hdisj : Disjoint S_gt S_lt := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      simp only [S_gt, S_lt, Finset.mem_filter] at h1 h2; omega
    have hswap : ∀ q : ℕ × ℕ,
        Real.distInt (((((q.2 : ℕ) : ℝ) - ((q.1 : ℕ) : ℝ))) * α) =
          Real.distInt (((((q.1 : ℕ) : ℝ) - ((q.2 : ℕ) : ℝ))) * α) := fun q ↦ by
      rw [show (((q.2 : ℝ) - (q.1 : ℝ)) * α) = -(((q.1 : ℝ) - (q.2 : ℝ)) * α) by ring,
        Real.distInt_neg]
    have heq_card : S_lt.card = S_gt.card := by
      refine Finset.card_bij (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_
      · intro q hq
        simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_product] at hq ⊢
        refine ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1, ?_⟩
        have hhd := hq.2.2; push_cast at hhd ⊢; rw [hswap q]; exact hhd
      · intro _ _ _ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        simp only [S_gt, Finset.mem_filter, Finset.mem_product] at hq
        refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩,
          hq.2.1, ?_⟩, rfl⟩
        have hhd := hq.2.2; push_cast at hhd ⊢; rw [hswap q]; exact hhd
    rw [hunion, Finset.card_union_of_disjoint hdisj, heq_card, two_mul]
  have hpart :
      ((A ×ˢ A).filter fun q ↦
          q.2 < q.1 ∧ Real.distInt ((((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) * α) ≤ ε).card =
        ∑ v ∈ Finset.Icc 1 M,
          repFun A (v : ℤ) * (if Real.distInt ((v : ℝ) * α) ≤ ε then 1 else 0) := by
    have hbi :
        ((A ×ˢ A).filter fun q ↦
            q.2 < q.1 ∧ Real.distInt ((((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) * α) ≤ ε) =
          (Finset.Icc 1 M).biUnion fun v ↦
            (A ×ˢ A).filter fun q ↦
              (q.1 : ℤ) - (q.2 : ℤ) = (v : ℤ) ∧ Real.distInt ((v : ℝ) * α) ≤ ε := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hq1, hq2⟩, hlt, hd⟩
        have hleM : q.1 ≤ M := Finset.le_sup (f := id) hq1
        refine ⟨q.1 - q.2, ⟨by omega, by omega⟩, ⟨hq1, hq2⟩, by omega, ?_⟩
        have hv : ((q.1 - q.2 : ℕ) : ℝ) = (((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) := by
          rw [Nat.cast_sub (Nat.le_of_lt hlt)]; push_cast; ring
        simpa [hv] using hd
      · rintro ⟨v, _, ⟨hq1, hq2⟩, hdiff, hd⟩
        have hvz : (((q.1 : ℤ) - (q.2 : ℤ) : ℤ) : ℝ) = (v : ℝ) := by exact_mod_cast hdiff
        exact ⟨⟨hq1, hq2⟩, by omega, by simpa [hvz] using hd⟩
    have hdisj_v :
        Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) fun v ↦
          (A ×ˢ A).filter fun q ↦
            (q.1 : ℤ) - (q.2 : ℤ) = (v : ℤ) ∧ Real.distInt ((v : ℝ) * α) ≤ ε :=
      fun u _ v _ huv ↦ Finset.disjoint_left.mpr fun q hqu hqv ↦ by
        simp only [Finset.mem_filter] at hqu hqv; exact huv (by omega)
    rw [hbi, Finset.card_biUnion hdisj_v]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hdv : Real.distInt ((v : ℝ) * α) ≤ ε
    · simp only [hdv, ↓reduceIte, mul_one, repFun_def]; congr 1; ext q; simp
    · simp [hdv]
  have hsum_chi :
      pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N =
        (2 / (N : ℝ)) *
          ∑ v ∈ Finset.Icc 1 M, (repFun A (v : ℤ) : ℝ) * chi ε ((v : ℝ) * α) := by
    rw [pairCorrelation_fract_mul, hcard_bij, hsplit_half, hpart]
    push_cast; simp only [chi]; ring
  have hsum_rep :
      ∑ v ∈ Finset.Icc 1 M, (repFun A (v : ℤ) : ℝ) = ((N : ℝ) * ((N : ℝ) - 1)) / 2 := by
    have hnat : ∑ v ∈ Finset.Icc 1 M, repFun A (v : ℤ) = N * (N - 1) / 2 := by
      simpa [A, M, card_prefixSet_of_strictMono ha N] using sum_pos_repFun_eq A
    have hdvd : 2 ∣ N * (N - 1) := by
      rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    have hmulR : 2 * ((∑ v ∈ Finset.Icc 1 M, repFun A (v : ℤ) : ℕ) : ℝ) =
        (N : ℝ) * ((N : ℝ) - 1) := by
      rw [hnat]
      have h1 : ((2 * (N * (N - 1) / 2) : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      push_cast at h1; rwa [Nat.cast_sub hN, Nat.cast_one] at h1
    push_cast at hmulR; linarith
  have hmean :
      (2 / (N : ℝ)) * ∑ v ∈ Finset.Icc 1 M, (repFun A (v : ℤ) : ℝ) * (2 * ε) =
        2 * s * (((N : ℝ) - 1) / (N : ℝ)) := by
    rw [← Finset.sum_mul, hsum_rep]; dsimp [ε]; field_simp [hNpos.ne']
  rw [hsum_chi, ← hmean]; simp_rw [psi, mul_sub, Finset.sum_sub_distrib]; ring

private lemma fourierSinc_neg (ε : ℝ) (k : ℤ) : fourierSinc ε (-k) = fourierSinc ε k := by
  unfold fourierSinc
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, neg_eq_zero, ↓reduceIte, Int.cast_neg]
    rw [show 2 * Real.pi * -(k : ℝ) * ε = -(2 * Real.pi * (k : ℝ) * ε) by ring, Real.sin_neg]
    ring

private lemma abs_fourierSinc_le {ε : ℝ} (hε : 0 ≤ ε) {k : ℤ} (hk : k ≠ 0) :
    |fourierSinc ε k| ≤ min (2 * ε) (1 / (k.natAbs : ℝ)) := by
  unfold fourierSinc
  simp only [hk, ↓reduceIte]
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos]
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hk_nat : (k.natAbs : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [le_min_iff]
  refine ⟨?_, ?_⟩
  · calc |Real.sin (2 * Real.pi * (k : ℝ) * ε)| / (Real.pi * |(k : ℝ)|)
        ≤ |2 * Real.pi * (k : ℝ) * ε| / (Real.pi * |(k : ℝ)|) :=
          div_le_div_of_nonneg_right Real.abs_sin_le_abs (by positivity)
      _ = 2 * ε := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos, abs_of_nonneg hε]
          field_simp [Real.pi_pos.ne', hk_pos.ne']
  · have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    calc |Real.sin (2 * Real.pi * (k : ℝ) * ε)| / (Real.pi * |(k : ℝ)|)
        ≤ 1 / (Real.pi * |(k : ℝ)|) :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
      _ ≤ 1 / (1 * |(k : ℝ)|) := by gcongr
      _ = 1 / (k.natAbs : ℝ) := by rw [one_mul, hk_nat]

private lemma intervalIntegrable_exp_mul_of_bdd (k : ℤ) {f : ℝ → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : ∀ x, |f x| ≤ B) (a b : ℝ) :
    IntervalIntegrable
      (fun α : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ))) * (f α : ℂ))
      volume a b := by
  have hm : AEStronglyMeasurable
      (fun α : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ))) * (f α : ℂ))
      (volume.restrict (Set.uIoc a b)) :=
    ((by fun_prop : Continuous fun α : ℝ ↦
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)))).measurable.mul
      (Complex.continuous_ofReal.measurable.comp hf)).aestronglyMeasurable
  refine (intervalIntegrable_const (c := B) (μ := volume) (a := a) (b := b)).mono_fun hm ?_
  filter_upwards with α
  have hexp : ‖Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)))‖ = 1 := by
    rw [show -(2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) =
      ((-(2 * Real.pi * (k : ℝ) * α) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hexp, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg ((abs_nonneg (f α)).trans (hB α))]
  exact hB α

private lemma intervalIntegral_exp_mul (k : ℤ) (a b : ℝ) :
    ∫ x in a..b, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then ((b - a : ℝ) : ℂ)
      else (Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (b : ℂ))) -
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (a : ℂ)))) /
        (-(2 * Real.pi * Complex.I * (k : ℂ))) := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    set c : ℂ := -(2 * Real.pi * Complex.I * (k : ℂ))
    have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hk]
    simp_rw [show ∀ x : ℝ, -(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) = c * (x : ℂ) from
      fun x ↦ by dsimp [c]; ring]
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using (hlin.cexp).div_const c
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) a b)).trans (sub_div _ _ _).symm

private lemma exp_neg_two_pi_periodic (k : ℤ) (x : ℝ) :
    Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) := by
  rw [show -(2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ)) =
    -(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) +
      ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma fourierCoeffOn_unit_eq (f : ℝ → ℂ) (k : ℤ) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) f k =
      ∫ α in (0 : ℝ)..1,
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ))) * f α := by
  rw [fourierCoeffOn_eq_integral, sub_zero, one_div_one, one_smul]
  refine intervalIntegral.integral_congr fun α _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply]; congr 2; push_cast; ring

private lemma fourierCoeffOn_psi {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (k : ℤ) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun α ↦ (psi ε α : ℂ)) k =
      (fourierSinc ε k : ℂ) := by
  rw [fourierCoeffOn_unit_eq]
  have hper : Function.Periodic
      (fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) *
        (psi ε x : ℂ)) 1 := fun x ↦ by
    dsimp only; rw [exp_neg_two_pi_periodic k x]
    have hp := psi_add_intCast ε x 1; rw [Int.cast_one] at hp; rw [hp]
  have hshift := hper.intervalIntegral_add_eq 0 (-1 / 2 : ℝ)
  rw [zero_add, show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at hshift
  rw [hshift]
  have hsplit :
      (fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) *
        (psi ε x : ℂ)) =
        (fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) *
            (chi ε x : ℂ) -
          (2 * ε : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)))) := by
    ext x; simp only [psi, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  have hint_chi : ∀ a b : ℝ, IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) *
        (chi ε x : ℂ)) volume a b :=
    intervalIntegrable_exp_mul_of_bdd k (measurable_chi ε) (abs_chi_le_one ε)
  rw [hsplit, intervalIntegral.integral_sub (hint_chi (-1 / 2) (1 / 2))
    ((Continuous.intervalIntegrable (by fun_prop) _ _).const_mul _),
    intervalIntegral.integral_const_mul]
  have hchi_int :
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (chi ε x : ℂ) =
        ∫ x in (-ε)..ε, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_chi (-1 / 2) (-ε)) (hint_chi (-ε) (1 / 2))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_chi (-ε) ε) (hint_chi ε (1 / 2))
    have hL :
        ∫ x in (-1 / 2 : ℝ)..(-ε),
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (chi ε x : ℂ) = 0 := by
      rw [← intervalIntegral.integral_zero (a := (-1 / 2 : ℝ)) (b := -ε) (E := ℂ)]
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun x hx ↦ ?_
      have hnot : x ∉ Set.Icc (-ε) ε := fun h ↦ by linarith [h.1, hx.2]
      rw [chi_eq_indicator_on_Icc hε1 ⟨hx.1.le, by linarith [hx.2, hε0, hε1]⟩]; simp [hnot]
    have hR :
        ∫ x in ε..(1 / 2 : ℝ),
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (chi ε x : ℂ) = 0 := by
      rw [← intervalIntegral.integral_zero (a := ε) (b := (1 / 2 : ℝ)) (E := ℂ)]
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun x hx ↦ ?_
      have hnot : x ∉ Set.Icc (-ε) ε := fun h ↦ by linarith [h.2, hx.1]
      rw [chi_eq_indicator_on_Icc hε1 ⟨by linarith [hx.1, hε0, hε1], hx.2.le⟩]; simp [hnot]
    have hM :
        ∫ x in (-ε)..ε,
            Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * (chi ε x : ℂ) =
          ∫ x in (-ε)..ε, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun x hx ↦ ?_
      have hmem : x ∈ Set.Icc (-ε) ε := ⟨hx.1.le, hx.2.le⟩
      rw [chi_eq_indicator_on_Icc hε1 ⟨by linarith [hx.1, hε1], by linarith [hx.2, hε1]⟩]
      simp [hmem]
    rw [← h1, ← h2, hL, hR, hM, zero_add, add_zero]
  rw [hchi_int, intervalIntegral_exp_mul k (-ε) ε, intervalIntegral_exp_mul k (-1 / 2) (1 / 2)]
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, fourierSinc, Complex.ofReal_zero]; push_cast; ring
  · simp only [hk, ↓reduceIte, fourierSinc]
    have hhalf :
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * ((1 / 2 : ℝ) : ℂ))) -
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * ((-1 / 2 : ℝ) : ℂ))) = 0 := by
      have := exp_neg_two_pi_periodic k (-1 / 2 : ℝ)
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at this; rw [this, sub_self]
    rw [hhalf, zero_div, mul_zero, sub_zero]
    have hsin :
        Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (ε : ℂ))) -
          Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * ((-ε : ℝ) : ℂ))) =
        -(2 * Complex.I * (Real.sin (2 * Real.pi * (k : ℝ) * ε) : ℂ)) := by
      rw [Complex.ofReal_sin, Complex.sin,
        show -(2 * Real.pi * Complex.I * (k : ℂ) * (ε : ℂ)) =
          -((2 * Real.pi * (k : ℝ) * ε : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -(2 * Real.pi * Complex.I * (k : ℂ) * ((-ε : ℝ) : ℂ)) =
          ((2 * Real.pi * (k : ℝ) * ε : ℝ) : ℂ) * Complex.I by push_cast; ring]
      field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hsin]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    push_cast; field_simp [hpi, hkC, Complex.I_ne_zero]

private lemma fourierCoeffOn_psi_mul {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {v : ℕ} (hv : 1 ≤ v) (m : ℤ) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun α ↦ (psi ε ((v : ℝ) * α) : ℂ)) m =
      if (v : ℤ) ∣ m then (fourierSinc ε (m / (v : ℤ)) : ℂ) else 0 := by
  rw [fourierCoeffOn_unit_eq]
  have hvpos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  by_cases hdvd : (v : ℤ) ∣ m
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Int.mul_ediv_cancel_left k (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hv))]
    let F : ℝ → ℂ := fun u ↦
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) * (psi ε u : ℂ)
    have hcomp :
        ∫ α in (0 : ℝ)..1,
            Complex.exp (-(2 * Real.pi * Complex.I * (((v : ℤ) * k : ℤ) : ℂ) * (α : ℂ))) *
              (psi ε ((v : ℝ) * α) : ℂ) =
          ∫ α in (0 : ℝ)..1, F ((v : ℝ) * α) :=
      intervalIntegral.integral_congr fun α _ ↦ by dsimp only [F]; congr 2; push_cast; ring
    rw [hcomp, intervalIntegral.integral_comp_mul_left F hvpos.ne', mul_zero, mul_one]
    have hper : Function.Periodic F 1 := fun u ↦ by
      dsimp only [F]; rw [exp_neg_two_pi_periodic k u]
      have hp := psi_add_intCast ε u 1; rw [Int.cast_one] at hp; rw [hp]
    have hns := hper.intervalIntegral_add_zsmul_eq (v : ℤ) 0
      (by simpa [F] using intervalIntegrable_exp_mul_of_bdd k (measurable_psi ε) (abs_psi_le ε))
    simp only [zero_add, zsmul_eq_mul, mul_one, Int.cast_natCast] at hns
    have hvC : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv)
    rw [hns, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc,
      inv_mul_cancel₀ hvC, one_mul, ← fourierCoeffOn_unit_eq]
    exact fourierCoeffOn_psi hε0 hε1 k
  · simp only [hdvd, ↓reduceIte]
    set H : ℝ → ℂ := fun α ↦
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) *
        (psi ε ((v : ℝ) * α) : ℂ)
    have hper : Function.Periodic H 1 := fun α ↦ by
      dsimp [H]
      rw [exp_neg_two_pi_periodic m α, mul_add, mul_one,
        show (v : ℝ) * α + (v : ℝ) = (v : ℝ) * α + ((v : ℤ) : ℝ) by norm_cast, psi_add_intCast]
    set ζ : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) / (v : ℂ)))
    have hshift : ∀ α : ℝ, H (α + 1 / (v : ℝ)) = ζ * H α := fun α ↦ by
      dsimp [H, ζ]
      rw [show -(2 * Real.pi * Complex.I * (m : ℂ) * ((α + 1 / (v : ℝ) : ℝ) : ℂ)) =
          -(2 * Real.pi * Complex.I * (m : ℂ) / (v : ℂ)) +
            -(2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)) by push_cast; ring,
        Complex.exp_add, mul_add, mul_one_div_cancel hvpos.ne',
        show (v : ℝ) * α + 1 = (v : ℝ) * α + ((1 : ℤ) : ℝ) by norm_num,
        psi_add_intCast, mul_assoc]
    have hI : (∫ α in (0 : ℝ)..1, H α) = ζ * ∫ α in (0 : ℝ)..1, H α := by
      calc (∫ α in (0 : ℝ)..1, H α)
          = ∫ α in (1 / (v : ℝ))..(1 / (v : ℝ) + 1), H α := by
            simpa [zero_add] using hper.intervalIntegral_add_eq 0 (1 / (v : ℝ))
        _ = ∫ α in (0 : ℝ)..1, H (α + 1 / (v : ℝ)) := by
            rw [intervalIntegral.integral_comp_add_right H (1 / (v : ℝ)), zero_add, add_comm 1 _]
        _ = ∫ α in (0 : ℝ)..1, ζ * H α := intervalIntegral.integral_congr fun α _ ↦ hshift α
        _ = ζ * ∫ α in (0 : ℝ)..1, H α := intervalIntegral.integral_const_mul ζ H
    have hζ : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hvC0 : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv)
      have h1' : -(m : ℂ) / (v : ℂ) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by convert hn using 1; ring
      have h2' : -(m : ℂ) / (v : ℂ) = (n : ℂ) :=
        mul_right_cancel₀ (by simp [hpi, Complex.I_ne_zero]) h1'
      have hmul : -(m : ℂ) = (n : ℂ) * (v : ℂ) := by
        calc -(m : ℂ) = (-(m : ℂ) / (v : ℂ)) * (v : ℂ) := (div_mul_cancel₀ _ hvC0).symm
          _ = (n : ℂ) * (v : ℂ) := by rw [h2']
      have hInt : -m = n * (v : ℤ) := by exact_mod_cast hmul
      exact hdvd ⟨-n, by linarith⟩
    have hzero : (1 - ζ) * (∫ α in (0 : ℝ)..1, H α) = 0 := by rw [sub_mul, one_mul, ← hI, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hζ.symm)

private lemma memLp_finset_sum_psi (A : Finset ℕ) (M : ℕ) (ε : ℝ) :
    MemLp
      (fun α : ℝ ↦ ((∑ v ∈ Finset.Icc 1 M,
        (repFun A (v : ℤ) : ℝ) * psi ε ((v : ℝ) * α) : ℝ) : ℂ))
      2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  set C : ℝ := ∑ v ∈ Finset.Icc 1 M, (repFun A (v : ℤ) : ℝ) * (1 + 2 * |ε|)
  have hm : AEStronglyMeasurable
      (fun α : ℝ ↦ ((∑ v ∈ Finset.Icc 1 M,
        (repFun A (v : ℤ) : ℝ) * psi ε ((v : ℝ) * α) : ℝ) : ℂ))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (Complex.continuous_ofReal.measurable.comp (Finset.measurable_sum _ fun v _ ↦
      Measurable.const_mul ((measurable_psi ε).comp (measurable_const.mul measurable_id))
        _)).aestronglyMeasurable
  have hbdd : ∀ᵐ α ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ‖((∑ v ∈ Finset.Icc 1 M, (repFun A (v : ℤ) : ℝ) * psi ε ((v : ℝ) * α) : ℝ) : ℂ)‖ ≤ C :=
    ae_of_all _ fun α ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun v _ ↦ by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (abs_psi_le ε ((v : ℝ) * α)) (Nat.cast_nonneg _)
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
        exact ENNReal.one_lt_top⟩
  exact MemLp.of_bound hm C hbdd

private lemma fourierCoeffOn_finset_sum_psi (A : Finset ℕ) (M : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (m : ℤ) :
    fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1)
        (fun α : ℝ ↦ ((∑ v ∈ Finset.Icc 1 M,
          (repFun A (v : ℤ) : ℝ) * psi ε ((v : ℝ) * α) : ℝ) : ℂ)) m =
      ∑ v ∈ Finset.Icc 1 M,
        (repFun A (v : ℤ) : ℂ) *
          (if (v : ℤ) ∣ m then (fourierSinc ε (m / (v : ℤ)) : ℂ) else 0) := by
  rw [fourierCoeffOn_unit_eq]
  have heq : ∀ α : ℝ,
      Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) *
          ((∑ v ∈ Finset.Icc 1 M,
            (repFun A (v : ℤ) : ℝ) * psi ε ((v : ℝ) * α) : ℝ) : ℂ) =
        ∑ v ∈ Finset.Icc 1 M,
          (repFun A (v : ℤ) : ℂ) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) *
              (psi ε ((v : ℝ) * α) : ℂ)) := fun α ↦ by
    push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  simp_rw [heq]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← fourierCoeffOn_unit_eq,
      fourierCoeffOn_psi_mul hε0 hε1 (Finset.mem_Icc.mp hv).1 m]
  · intro v _
    exact (intervalIntegrable_exp_mul_of_bdd m
      ((measurable_psi ε).comp (measurable_const.mul measurable_id))
      (fun α ↦ abs_psi_le ε ((v : ℝ) * α)) 0 1).const_mul _

end FourierVariance

/-! ### 2. Sinc Tail Estimates, Cauchy–Schwarz, and Lemma 4.1 -/

section TailBounds

private noncomputable def cNat (ε : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else min (2 * ε) (1 / (k : ℝ))

private lemma cNat_nonneg {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) : 0 ≤ cNat ε k := by
  unfold cNat; split_ifs
  · exact le_rfl
  · exact le_min (by linarith) (div_nonneg zero_le_one (Nat.cast_nonneg _))

private lemma abs_fourierSinc_natCast_le {ε : ℝ} (hε : 0 ≤ ε) {k : ℕ} (hk : 1 ≤ k) :
    |fourierSinc ε (k : ℤ)| ≤ cNat ε k := by
  have h1 := abs_fourierSinc_le hε (by omega : (k : ℤ) ≠ 0)
  simpa [cNat, show k ≠ 0 by omega, Int.natAbs_natCast] using h1

private lemma tsum_inv_add_sq_le {K₀ : ℕ} (hK₀ : 1 ≤ K₀) :
    Summable (fun j : ℕ ↦ 1 / ((j + K₀ + 1 : ℕ) : ℝ) ^ 2) ∧
      ∑' j : ℕ, (1 / ((j + K₀ + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (K₀ : ℝ) := by
  have hnn : ∀ j : ℕ, 0 ≤ 1 / ((j + K₀ + 1 : ℕ) : ℝ) ^ 2 := fun _ ↦ by positivity
  have hbound : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, (1 / ((j + K₀ + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (K₀ : ℝ) := fun n ↦ by
    have htele :
        ∑ j ∈ Finset.range n, (1 / ((j + K₀ + 1 : ℕ) : ℝ) ^ 2) ≤
          ∑ j ∈ Finset.range n,
            (1 / ((j + K₀ : ℕ) : ℝ) - 1 / ((j + K₀ + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj0 : (0 : ℝ) < ((j + K₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j + K₀)
      have hj1 : (0 : ℝ) < ((j + K₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < j + K₀ + 1)
      have hle : ((j + K₀ : ℕ) : ℝ) ≤ ((j + K₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j + K₀ ≤ j + K₀ + 1)
      have hdiff :
          1 / ((j + K₀ : ℕ) : ℝ) - 1 / ((j + K₀ + 1 : ℕ) : ℝ) =
            1 / (((j + K₀ : ℕ) : ℝ) * ((j + K₀ + 1 : ℕ) : ℝ)) := by
        rw [show ((j + K₀ + 1 : ℕ) : ℝ) = ((j + K₀ : ℕ) : ℝ) + 1 by push_cast; ring]
        field_simp [hj0.ne']; ring
      rw [hdiff]; gcongr; rw [sq]; exact mul_le_mul_of_nonneg_right hle hj1.le
    calc ∑ j ∈ Finset.range n, (1 / ((j + K₀ + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑ j ∈ Finset.range n,
            (1 / ((j + K₀ : ℕ) : ℝ) - 1 / ((j + K₀ + 1 : ℕ) : ℝ)) := htele
      _ = 1 / (K₀ : ℝ) - 1 / ((n + K₀ : ℕ) : ℝ) := by
          have hsub := Finset.sum_range_sub' (fun j : ℕ ↦ 1 / ((j + K₀ : ℕ) : ℝ)) n
          simpa [add_assoc, add_comm, add_left_comm, Nat.cast_add] using hsub
      _ ≤ 1 / (K₀ : ℝ) := sub_le_self _ (by positivity)
  exact ⟨summable_of_sum_range_le hnn hbound, Real.tsum_le_of_sum_range_le hnn hbound⟩

private lemma tsum_inv_succ_sq_le_two :
    Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ∧
      ∑' k : ℕ, (1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
  have h1 := tsum_inv_add_sq_le (K₀ := 1) le_rfl
  have hs : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    rw [← summable_nat_add_iff 1]; simpa [add_assoc] using h1.1
  have hle : ∑' k : ℕ, (1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
    rw [hs.tsum_eq_zero_add, show (1 / ((0 + 1 : ℕ) : ℝ) ^ 2) = 1 by norm_num]
    have htail : (∑' j : ℕ, 1 / ((j + 1 + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
      simpa [add_assoc] using h1.2
    linarith
  exact ⟨hs, hle⟩

private lemma cNat_mul_sq_le_inv {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ} (hu : 1 ≤ u) (k : ℕ) :
    cNat ε ((k + 1) * u) ^ 2 ≤ (1 / (u : ℝ) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  have hk_ne : (k + 1) * u ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero k) (Nat.ne_of_gt hu)
  have hc_le : cNat ε ((k + 1) * u) ≤ 1 / (((k + 1 : ℕ) : ℝ) * (u : ℝ)) := by
    simp only [cNat, hk_ne, ↓reduceIte]; push_cast; exact min_le_right _ _
  calc cNat ε ((k + 1) * u) ^ 2
      ≤ (1 / (((k + 1 : ℕ) : ℝ) * (u : ℝ))) ^ 2 := by gcongr; exact cNat_nonneg hε _
    _ = (1 / (u : ℝ) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring

private lemma summable_cNat_mul_sq {ε : ℝ} (hε : 0 ≤ ε) {u : ℕ} (hu : 1 ≤ u) :
    Summable (fun k : ℕ ↦ cNat ε ((k + 1) * u) ^ 2) :=
  Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (cNat_mul_sq_le_inv hε hu)
    (tsum_inv_succ_sq_le_two.1.mul_left _)

private lemma tsum_cNat_mul_sq_le {ε : ℝ} (hε : 0 < ε) {u : ℕ} (hu : 1 ≤ u) :
    ∑' k : ℕ, cNat ε ((k + 1) * u) ^ 2 ≤ 6 * ε / (u : ℝ) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hs := summable_cNat_mul_sq hε.le hu
  by_cases hcase : 1 ≤ 2 * ε * (u : ℝ)
  · have htsum_le := hs.tsum_le_tsum (cNat_mul_sq_le_inv hε.le hu)
      (tsum_inv_succ_sq_le_two.1.mul_left _)
    rw [tsum_mul_left] at htsum_le
    have hinv_le : 1 / (u : ℝ) ≤ 2 * ε := by rw [div_le_iff₀ hu_pos]; linarith
    calc ∑' k : ℕ, cNat ε ((k + 1) * u) ^ 2
        ≤ (1 / (u : ℝ) ^ 2) * ∑' k : ℕ, (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := htsum_le
      _ ≤ (1 / (u : ℝ) ^ 2) * 2 := by gcongr; exact tsum_inv_succ_sq_le_two.2
      _ = 2 * (1 / (u : ℝ)) * (1 / (u : ℝ)) := by ring
      _ ≤ 2 * (2 * ε) * (1 / (u : ℝ)) := by gcongr
      _ = 4 * ε / (u : ℝ) := by ring
      _ ≤ 6 * ε / (u : ℝ) := by gcongr; norm_num
  · push Not at hcase
    have hinv_gt : 1 < 1 / (2 * ε * (u : ℝ)) := (one_lt_div (by positivity)).mpr hcase
    set K₀ : ℕ := Nat.floor (1 / (2 * ε * (u : ℝ)))
    have hK₀_ge : 1 ≤ K₀ := Nat.le_floor (by exact_mod_cast hinv_gt.le)
    have hK₀_le : (K₀ : ℝ) ≤ 1 / (2 * ε * (u : ℝ)) := Nat.floor_le (by positivity)
    have hlt_K₀ : 1 / (2 * ε * (u : ℝ)) < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hhead : ∑ k ∈ Finset.range K₀, cNat ε ((k + 1) * u) ^ 2 ≤ 2 * ε / (u : ℝ) := by
      have hterm : ∀ k ∈ Finset.range K₀, cNat ε ((k + 1) * u) ^ 2 ≤ (2 * ε) ^ 2 := fun k _ ↦ by
        have hk_ne : (k + 1) * u ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero k) (Nat.ne_of_gt hu)
        have hc_le : cNat ε ((k + 1) * u) ≤ 2 * ε := by
          simp only [cNat, hk_ne, ↓reduceIte]; exact min_le_left _ _
        exact pow_le_pow_left₀ (cNat_nonneg hε.le _) hc_le 2
      calc ∑ k ∈ Finset.range K₀, cNat ε ((k + 1) * u) ^ 2
          ≤ ∑ _k ∈ Finset.range K₀, (2 * ε) ^ 2 := Finset.sum_le_sum hterm
        _ = (K₀ : ℝ) * (2 * ε) ^ 2 := by simp
        _ ≤ (1 / (2 * ε * (u : ℝ))) * (2 * ε) ^ 2 := by gcongr
        _ = 2 * ε / (u : ℝ) := by field_simp [hε.ne', hu_pos.ne']
    have htail_inv := tsum_inv_add_sq_le hK₀_ge
    have htail : ∑' j : ℕ, cNat ε ((j + K₀ + 1) * u) ^ 2 ≤ 4 * ε / (u : ℝ) := by
      have hs_tail : Summable (fun j : ℕ ↦ cNat ε ((j + K₀ + 1) * u) ^ 2) := by
        simpa [add_assoc] using (summable_nat_add_iff K₀).mpr hs
      have hts := hs_tail.tsum_le_tsum
        (fun j ↦ by simpa [add_assoc] using cNat_mul_sq_le_inv hε.le hu (j + K₀))
        (htail_inv.1.mul_left _)
      rw [tsum_mul_left] at hts
      have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_ge
      have hinvK₀ : 1 / (K₀ : ℝ) ≤ 4 * ε * (u : ℝ) := by
        have h1K : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀_ge
        have hlt2 : 1 / (2 * ε * (u : ℝ)) < 2 * (K₀ : ℝ) := hlt_K₀.trans_le (by linarith)
        rw [div_lt_iff₀ (by positivity)] at hlt2
        rw [div_le_iff₀ hK₀_pos]; linarith
      calc ∑' j : ℕ, cNat ε ((j + K₀ + 1) * u) ^ 2
          ≤ (1 / (u : ℝ) ^ 2) * ∑' j : ℕ, (1 / ((j + K₀ + 1 : ℕ) : ℝ) ^ 2) := by
            simpa [one_div] using hts
        _ ≤ (1 / (u : ℝ) ^ 2) * (1 / (K₀ : ℝ)) := by gcongr; exact htail_inv.2
        _ ≤ (1 / (u : ℝ) ^ 2) * (4 * ε * (u : ℝ)) := by gcongr
        _ = 4 * ε / (u : ℝ) := by field_simp [hu_pos.ne']
    rw [← hs.sum_add_tsum_nat_add K₀]
    have hring : 2 * ε / (u : ℝ) + 4 * ε / (u : ℝ) = 6 * ε / (u : ℝ) := by ring
    simpa [add_assoc, hring] using add_le_add hhead htail

private lemma tsum_mul_le_sqrt_mul_sqrt {f g : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k)
    (hf : Summable (fun k ↦ f k ^ 2)) (hg : Summable (fun k ↦ g k ^ 2)) :
    Summable (fun k ↦ f k * g k) ∧
      ∑' k : ℕ, f k * g k ≤ Real.sqrt (∑' k : ℕ, f k ^ 2) * Real.sqrt (∑' k : ℕ, g k ^ 2) := by
  have hnn : ∀ k : ℕ, 0 ≤ f k * g k := fun k ↦ mul_nonneg (hf0 k) (hg0 k)
  have hbound : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, f k * g k ≤
        Real.sqrt (∑' k : ℕ, f k ^ 2) * Real.sqrt (∑' k : ℕ, g k ^ 2) := fun n ↦
    (Real.sum_mul_le_sqrt_mul_sqrt (Finset.range n) f g).trans <| mul_le_mul
      (Real.sqrt_le_sqrt (hf.sum_le_tsum _ fun _ _ ↦ sq_nonneg _))
      (Real.sqrt_le_sqrt (hg.sum_le_tsum _ fun _ _ ↦ sq_nonneg _))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact ⟨summable_of_sum_range_le hnn hbound, Real.tsum_le_of_sum_range_le hnn hbound⟩

private lemma tsum_div_dvd_pair_le {ε : ℝ} (hε : 0 < ε) {v₁ v₂ : ℕ}
    (hv₁ : 1 ≤ v₁) (hv₂ : 1 ≤ v₂) :
    Summable (fun n : ℕ ↦
        if v₁ ∣ n + 1 ∧ v₂ ∣ n + 1 then
          cNat ε ((n + 1) / v₁) * cNat ε ((n + 1) / v₂)
        else 0) ∧
      ∑' n : ℕ,
          (if v₁ ∣ n + 1 ∧ v₂ ∣ n + 1 then
            cNat ε ((n + 1) / v₁) * cNat ε ((n + 1) / v₂)
          else 0) ≤
        6 * ε * ((Nat.gcd v₁ v₂ : ℝ) / Real.sqrt ((v₁ * v₂ : ℕ) : ℝ)) := by
  set d : ℕ := Nat.gcd v₁ v₂
  set u₁ : ℕ := v₁ / d
  set u₂ : ℕ := v₂ / d
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left v₂ hv₁
  have hv₁_eq : v₁ = d * u₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v₁ v₂)).symm
  have hv₂_eq : v₂ = d * u₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ v₂)).symm
  have hu₁_pos : 1 ≤ u₁ := Nat.div_pos (Nat.le_of_dvd hv₁ (Nat.gcd_dvd_left v₁ v₂)) hd_pos
  have hu₂_pos : 1 ≤ u₂ := Nat.div_pos (Nat.le_of_dvd hv₂ (Nat.gcd_dvd_right v₁ v₂)) hd_pos
  set L : ℕ := d * u₁ * u₂
  have hL_pos : 1 ≤ L := Nat.mul_pos (Nat.mul_pos hd_pos hu₁_pos) hu₂_pos
  have hL_eq_lcm : L = Nat.lcm v₁ v₂ := by
    have hdL : d * Nat.lcm v₁ v₂ = d * L := by
      calc d * Nat.lcm v₁ v₂ = v₁ * v₂ := Nat.gcd_mul_lcm v₁ v₂
        _ = (d * u₁) * (d * u₂) := by rw [← hv₁_eq, ← hv₂_eq]
        _ = d * (d * u₁ * u₂) := by ring
    exact (Nat.mul_left_cancel hd_pos hdL).symm
  have hdvd_iff : ∀ m : ℕ, (v₁ ∣ m ∧ v₂ ∣ m) ↔ L ∣ m := fun m ↦ by
    rw [hL_eq_lcm, Nat.lcm_dvd_iff]
  have hcs := tsum_mul_le_sqrt_mul_sqrt
    (fun k ↦ cNat_nonneg hε.le ((k + 1) * u₂))
    (fun k ↦ cNat_nonneg hε.le ((k + 1) * u₁))
    (summable_cNat_mul_sq hε.le hu₂_pos) (summable_cNat_mul_sq hε.le hu₁_pos)
  set F : ℕ → ℝ := fun n ↦
    if v₁ ∣ n + 1 ∧ v₂ ∣ n + 1 then cNat ε ((n + 1) / v₁) * cNat ε ((n + 1) / v₂) else 0
  set G : ℕ → ℝ := fun k ↦ cNat ε ((k + 1) * u₂) * cNat ε ((k + 1) * u₁)
  set φ : ℕ → ℕ := fun k ↦ (k + 1) * L - 1
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h ↦ by
    have h1 : 1 ≤ (k₁ + 1) * L := Nat.mul_pos (Nat.succ_pos k₁) hL_pos
    have h2 : 1 ≤ (k₂ + 1) * L := Nat.mul_pos (Nat.succ_pos k₂) hL_pos
    have hadd : (k₁ + 1) * L = (k₂ + 1) * L := by
      dsimp [φ] at h
      rw [← Nat.sub_add_cancel h1, ← Nat.sub_add_cancel h2, h]
    have hk : k₁ + 1 = k₂ + 1 := Nat.mul_right_cancel hL_pos hadd
    omega
  have hφ_eq : ∀ k : ℕ, F (φ k) = G k := fun k ↦ by
    have hsucc : φ k + 1 = (k + 1) * L :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos k) hL_pos)
    have hdvd : v₁ ∣ φ k + 1 ∧ v₂ ∣ φ k + 1 :=
      (hdvd_iff (φ k + 1)).mpr ⟨k + 1, by rw [hsucc, mul_comm]⟩
    have hq1 : (φ k + 1) / v₁ = (k + 1) * u₂ := by
      rw [hsucc, hv₁_eq, show (k + 1) * L = (d * u₁) * ((k + 1) * u₂) by dsimp [L]; ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos hd_pos hu₁_pos)]
    have hq2 : (φ k + 1) / v₂ = (k + 1) * u₁ := by
      rw [hsucc, hv₂_eq, show (k + 1) * L = (d * u₂) * ((k + 1) * u₁) by dsimp [L]; ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos hd_pos hu₂_pos)]
    simp only [F, G, hdvd, and_self, ↓reduceIte, hq1, hq2]
  have hF_supp : ∀ n : ℕ, n ∉ Set.range φ → F n = 0 := fun n hn ↦ by
    by_contra hne
    have hcond : v₁ ∣ n + 1 ∧ v₂ ∣ n + 1 := by
      by_contra hnot; exact hne (by simp [F, hnot])
    obtain ⟨q, hq⟩ := (hdvd_iff (n + 1)).mp hcond
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
    refine hn ⟨q - 1, ?_⟩
    dsimp [φ]; rw [Nat.sub_add_cancel hq_pos, mul_comm, ← hq]; omega
  have hF_summable : Summable F :=
    (Function.Injective.summable_iff hφ_inj hF_supp).mp
      (by simpa [Function.comp_def, hφ_eq] using hcs.1)
  have htsum_eq : ∑' n : ℕ, F n = ∑' k : ℕ, G k := by
    have hsupp : Function.support F ⊆ Set.range φ :=
      fun n hn ↦ by_contra fun hnot ↦ hn (hF_supp n hnot)
    rw [← Function.Injective.tsum_eq hφ_inj hsupp]
    exact tsum_congr hφ_eq
  have hbound : ∑' k : ℕ, G k ≤ 6 * ε * ((d : ℝ) / Real.sqrt ((v₁ * v₂ : ℕ) : ℝ)) := by
    have hsqrt_le := mul_le_mul (Real.sqrt_le_sqrt (tsum_cNat_mul_sq_le hε hu₂_pos))
      (Real.sqrt_le_sqrt (tsum_cNat_mul_sq_le hε hu₁_pos))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsqrt_eq :
        Real.sqrt (6 * ε / (u₂ : ℝ)) * Real.sqrt (6 * ε / (u₁ : ℝ)) =
          6 * ε * ((d : ℝ) / Real.sqrt ((v₁ * v₂ : ℕ) : ℝ)) := by
      have hu₁r : (0 : ℝ) < (u₁ : ℝ) := Nat.cast_pos.mpr hu₁_pos
      have hu₂r : (0 : ℝ) < (u₂ : ℝ) := Nat.cast_pos.mpr hu₂_pos
      have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      rw [← Real.sqrt_mul (by positivity),
        show (6 * ε / (u₂ : ℝ)) * (6 * ε / (u₁ : ℝ)) =
          (6 * ε) ^ 2 / ((u₁ : ℝ) * (u₂ : ℝ)) by ring,
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity),
        show ((v₁ * v₂ : ℕ) : ℝ) = (d : ℝ) ^ 2 * ((u₁ : ℝ) * (u₂ : ℝ)) by
          rw [hv₁_eq, hv₂_eq]; push_cast; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdr.le]
      field_simp [hdr.ne', (Real.sqrt_pos.mpr (mul_pos hu₁r hu₂r)).ne']
    exact hcs.2.trans (hsqrt_le.trans_eq hsqrt_eq)
  exact ⟨hF_summable, htsum_eq.symm ▸ hbound⟩

/-- Aistleitner–Larcher–Lewko variance bound in explicit sharp form: for any strictly increasing
sequence `a : ℕ → ℕ`, `s > 0`, and `N` with `2 * s < N`,
`pairCorrelationVar s a N ≤ (48 * s / N^3) * S_{r_{A_N} 1_{>0}}(1/2)`. -/
theorem pairCorrelationVar_le_of_two_mul_lt {a : ℕ → ℕ} (ha : StrictMono a)
    {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 2 * s < (N : ℝ)) :
    pairCorrelationVar s a N ≤
      (48 * s / (N : ℝ) ^ 3) *
        gcdSumReal (fun n ↦ if 0 < n then (repFun (prefixSet a N) (n : ℤ) : ℝ) else 0)
          (1 / 2) := by
  have hNposR : (0 : ℝ) < (N : ℝ) := by linarith
  have hNpos : 0 < N := by exact_mod_cast hNposR
  set ε : ℝ := s / (N : ℝ)
  have hε0 : 0 < ε := div_pos hs hNposR
  have hε1 : ε < 1 / 2 := (div_lt_div_iff₀ hNposR (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  set A : Finset ℕ := prefixSet a N
  set M : ℕ := A.sup id
  set g : ℝ → ℝ := fun α ↦ ∑ v ∈ Finset.Icc 1 M, (repFun A (v : ℤ) : ℝ) * psi ε ((v : ℝ) * α)
  have hvar_eq :
      pairCorrelationVar s a N = (4 / (N : ℝ) ^ 2) * ∫ α in (0 : ℝ)..1, (g α) ^ 2 := by
    rw [pairCorrelationVar_def]
    have hfun :
        (fun α : ℝ ↦ (pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N -
            2 * s * (((N : ℝ) - 1) / (N : ℝ))) ^ 2) =
          (fun α : ℝ ↦ (4 / (N : ℝ) ^ 2) * (g α) ^ 2) := by
      ext α; rw [pairCorrelation_sub_mean_eq ha s hNpos α]; dsimp [g, ε]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hparseval := hasSum_sq_fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1)
    (memLp_finset_sum_psi A M ε)
  simp only [sub_zero, inv_one, one_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hparseval
  set fc : ℤ → ℂ := fourierCoeffOn (zero_lt_one : (0 : ℝ) < 1) (fun α ↦ (g α : ℂ))
  have hfc0 : fc 0 = 0 := by
    dsimp [fc, g]; rw [fourierCoeffOn_finset_sum_psi A M hε0 hε1 0]; simp [fourierSinc]
  have hfc_even : Function.Even (fun m : ℤ ↦ ‖fc m‖ ^ 2) := fun m ↦ by
    have hneg_eq : fc (-m) = fc m := by
      dsimp [fc, g]
      rw [fourierCoeffOn_finset_sum_psi A M hε0 hε1 (-m),
        fourierCoeffOn_finset_sum_psi A M hε0 hε1 m]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hdvd : (v : ℤ) ∣ m
      · have hdvd_neg : (v : ℤ) ∣ -m := dvd_neg.mpr hdvd
        simp only [hdvd_neg, hdvd, ↓reduceIte, Int.neg_ediv_of_dvd hdvd, fourierSinc_neg]
      · have hdvd_neg : ¬((v : ℤ) ∣ -m) := fun h ↦ hdvd (dvd_neg.mp h)
        simp only [hdvd_neg, hdvd, ↓reduceIte]
    dsimp only; rw [hneg_eq]
  have htsum_Z := hparseval.tsum_eq
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hfc_even hparseval.summable, hfc0, norm_zero,
    zero_pow (by norm_num), zero_add, two_nsmul, ← two_mul] at htsum_Z
  have hpnat_eq : ∑' n : ℕ+, ‖fc (n : ℤ)‖ ^ 2 = ∑' n : ℕ, ‖fc ((n + 1 : ℕ) : ℤ)‖ ^ 2 := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ ‖fc (k : ℤ)‖ ^ 2))
  rw [hpnat_eq] at htsum_Z
  have hsq_bound : ∀ n : ℕ,
      ‖fc ((n + 1 : ℕ) : ℤ)‖ ^ 2 ≤
        ∑ v₁ ∈ Finset.Icc 1 M, ∑ v₂ ∈ Finset.Icc 1 M,
          (repFun A (v₁ : ℤ) : ℝ) * (repFun A (v₂ : ℤ) : ℝ) *
            (if v₁ ∣ n + 1 ∧ v₂ ∣ n + 1 then
              cNat ε ((n + 1) / v₁) * cNat ε ((n + 1) / v₂)
            else 0) := fun n ↦ by
    have hcoeff_eq :
        fc ((n + 1 : ℕ) : ℤ) =
          ((∑ v ∈ Finset.Icc 1 M, (repFun A (v : ℤ) : ℝ) *
            (if v ∣ n + 1 then fourierSinc ε (((n + 1) / v : ℕ) : ℤ) else 0) : ℝ) : ℂ) := by
      dsimp [fc, g]
      rw [fourierCoeffOn_finset_sum_psi A M hε0 hε1 ((n : ℤ) + 1), Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hdvd_iff : (v : ℤ) ∣ (n : ℤ) + 1 ↔ v ∣ n + 1 := by exact_mod_cast Int.ofNat_dvd
      have hdiv_eq : ((n : ℤ) + 1) / (v : ℤ) = (((n + 1) / v : ℕ) : ℤ) := by
        rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl]; norm_cast
      rw [Complex.ofReal_mul, Complex.ofReal_natCast]
      by_cases hdv : v ∣ n + 1
      · simp only [hdvd_iff.mpr hdv, hdv, ↓reduceIte, hdiv_eq]
      · simp only [show ¬((v : ℤ) ∣ (n : ℤ) + 1) from fun h ↦ hdv (hdvd_iff.mp h),
          hdv, ↓reduceIte, Complex.ofReal_zero]
    rw [hcoeff_eq, Complex.norm_real, Real.norm_eq_abs]
    have habs_le :
        |∑ v ∈ Finset.Icc 1 M, (repFun A (v : ℤ) : ℝ) *
            (if v ∣ n + 1 then fourierSinc ε (((n + 1) / v : ℕ) : ℤ) else 0)| ≤
          ∑ v ∈ Finset.Icc 1 M, (repFun A (v : ℤ) : ℝ) *
            (if v ∣ n + 1 then cNat ε ((n + 1) / v) else 0) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun v hv ↦ by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        by_cases hdv : v ∣ n + 1
        · simp only [hdv, ↓reduceIte]
          exact abs_fourierSinc_natCast_le hε0.le
            (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdv) (Finset.mem_Icc.mp hv).1)
        · simp [hdv]
    refine (pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans_eq ?_
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
    by_cases h1 : v₁ ∣ n + 1 <;> by_cases h2 : v₂ ∣ n + 1 <;> simp [h1, h2]; ring
  have hs_n : Summable (fun n : ℕ ↦ ‖fc ((n + 1 : ℕ) : ℤ)‖ ^ 2) := by
    rw [summable_nat_add_iff (f := fun n : ℕ ↦ ‖fc (n : ℤ)‖ ^ 2) 1]
    exact hparseval.summable.comp_injective Nat.cast_injective
  have hs_pair : ∀ v₁ ∈ Finset.Icc 1 M, ∀ v₂ ∈ Finset.Icc 1 M,
      Summable (fun n : ℕ ↦
        (repFun A (v₁ : ℤ) : ℝ) * (repFun A (v₂ : ℤ) : ℝ) *
          (if v₁ ∣ n + 1 ∧ v₂ ∣ n + 1 then
            cNat ε ((n + 1) / v₁) * cNat ε ((n + 1) / v₂)
          else 0)) := fun v₁ hv₁ v₂ hv₂ ↦
    (tsum_div_dvd_pair_le hε0 (Finset.mem_Icc.mp hv₁).1 (Finset.mem_Icc.mp hv₂).1).1.mul_left _
  have hs_rhs :
      Summable (fun n : ℕ ↦ ∑ v₁ ∈ Finset.Icc 1 M, ∑ v₂ ∈ Finset.Icc 1 M,
        (repFun A (v₁ : ℤ) : ℝ) * (repFun A (v₂ : ℤ) : ℝ) *
          (if v₁ ∣ n + 1 ∧ v₂ ∣ n + 1 then
            cNat ε ((n + 1) / v₁) * cNat ε ((n + 1) / v₂)
          else 0)) :=
    summable_sum fun v₁ hv₁ ↦ summable_sum fun v₂ hv₂ ↦ hs_pair v₁ hv₁ v₂ hv₂
  have htsum_bound :
      ∑' n : ℕ, ‖fc ((n + 1 : ℕ) : ℤ)‖ ^ 2 ≤
        ∑ v₁ ∈ Finset.Icc 1 M, ∑ v₂ ∈ Finset.Icc 1 M,
          (repFun A (v₁ : ℤ) : ℝ) * (repFun A (v₂ : ℤ) : ℝ) *
            (6 * ε * ((Nat.gcd v₁ v₂ : ℝ) / Real.sqrt ((v₁ * v₂ : ℕ) : ℝ))) := by
    calc ∑' n : ℕ, ‖fc ((n + 1 : ℕ) : ℤ)‖ ^ 2
        ≤ ∑' n : ℕ, ∑ v₁ ∈ Finset.Icc 1 M, ∑ v₂ ∈ Finset.Icc 1 M,
            (repFun A (v₁ : ℤ) : ℝ) * (repFun A (v₂ : ℤ) : ℝ) *
              (if v₁ ∣ n + 1 ∧ v₂ ∣ n + 1 then
                cNat ε ((n + 1) / v₁) * cNat ε ((n + 1) / v₂)
              else 0) := hs_n.tsum_le_tsum hsq_bound hs_rhs
      _ = ∑ v₁ ∈ Finset.Icc 1 M, ∑ v₂ ∈ Finset.Icc 1 M, ∑' n : ℕ,
            (repFun A (v₁ : ℤ) : ℝ) * (repFun A (v₂ : ℤ) : ℝ) *
              (if v₁ ∣ n + 1 ∧ v₂ ∣ n + 1 then
                cNat ε ((n + 1) / v₁) * cNat ε ((n + 1) / v₂)
              else 0) := by
          rw [Summable.tsum_finsetSum fun v₁ hv₁ ↦ summable_sum fun v₂ hv₂ ↦ hs_pair v₁ hv₁ v₂ hv₂]
          exact Finset.sum_congr rfl fun v₁ hv₁ ↦
            Summable.tsum_finsetSum fun v₂ hv₂ ↦ hs_pair v₁ hv₁ v₂ hv₂
      _ ≤ ∑ v₁ ∈ Finset.Icc 1 M, ∑ v₂ ∈ Finset.Icc 1 M,
            (repFun A (v₁ : ℤ) : ℝ) * (repFun A (v₂ : ℤ) : ℝ) *
              (6 * ε * ((Nat.gcd v₁ v₂ : ℝ) / Real.sqrt ((v₁ * v₂ : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun v₁ hv₁ ↦ Finset.sum_le_sum fun v₂ hv₂ ↦ ?_
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left
            (tsum_div_dvd_pair_le hε0 (Finset.mem_Icc.mp hv₁).1 (Finset.mem_Icc.mp hv₂).1).2
            (by positivity)
  set f : ℕ → ℝ := fun n ↦ if 0 < n then (repFun A (n : ℤ) : ℝ) else 0
  have hf_supp : ∀ n, f n ≠ 0 → n ∈ Finset.Icc 1 M := fun n hn ↦ by
    have hn_pos : 0 < n := by_contra fun h0 ↦ hn (by simp [f, h0])
    have hrep_ne : repFun A (n : ℤ) ≠ 0 := fun hz ↦ hn (by simp [f, hn_pos, hz])
    have hn_le : n ≤ M := by
      exact_mod_cast le_trans (le_abs_self _) (abs_le_sup_of_repFun_ne_zero hrep_ne)
    exact Finset.mem_Icc.mpr ⟨hn_pos, hn_le⟩
  have hgcd_eq :
      gcdSumReal f (1 / 2) =
        ∑ v₁ ∈ Finset.Icc 1 M, ∑ v₂ ∈ Finset.Icc 1 M,
          (repFun A (v₁ : ℤ) : ℝ) * (repFun A (v₂ : ℤ) : ℝ) *
            ((Nat.gcd v₁ v₂ : ℝ) / Real.sqrt ((v₁ * v₂ : ℕ) : ℝ)) := by
    rw [gcdSumReal_half_eq_sum hf_supp, Finset.erase_eq_of_notMem (by simp)]
    refine Finset.sum_congr rfl fun v₁ hv₁ ↦ Finset.sum_congr rfl fun v₂ hv₂ ↦ ?_
    have hv₁_pos : 0 < v₁ := (Finset.mem_Icc.mp hv₁).1
    have hv₂_pos : 0 < v₂ := (Finset.mem_Icc.mp hv₂).1
    simp only [f, hv₁_pos, hv₂_pos, ↓reduceIte]
  calc pairCorrelationVar s a N
      = (4 / (N : ℝ) ^ 2) * (2 * ∑' n : ℕ, ‖fc ((n + 1 : ℕ) : ℤ)‖ ^ 2) := by
        rw [hvar_eq, ← htsum_Z]
    _ ≤ (4 / (N : ℝ) ^ 2) *
          (2 * ∑ v₁ ∈ Finset.Icc 1 M, ∑ v₂ ∈ Finset.Icc 1 M,
            (repFun A (v₁ : ℤ) : ℝ) * (repFun A (v₂ : ℤ) : ℝ) *
              (6 * ε * ((Nat.gcd v₁ v₂ : ℝ) / Real.sqrt ((v₁ * v₂ : ℕ) : ℝ)))) := by
        gcongr
    _ = (48 * s / (N : ℝ) ^ 3) * gcdSumReal f (1 / 2) := by
        rw [hgcd_eq]
        have hpull :
            ∑ v₁ ∈ Finset.Icc 1 M, ∑ v₂ ∈ Finset.Icc 1 M,
                (repFun A (v₁ : ℤ) : ℝ) * (repFun A (v₂ : ℤ) : ℝ) *
                  (6 * ε * ((Nat.gcd v₁ v₂ : ℝ) / Real.sqrt ((v₁ * v₂ : ℕ) : ℝ))) =
              6 * ε * ∑ v₁ ∈ Finset.Icc 1 M, ∑ v₂ ∈ Finset.Icc 1 M,
                (repFun A (v₁ : ℤ) : ℝ) * (repFun A (v₂ : ℤ) : ℝ) *
                  ((Nat.gcd v₁ v₂ : ℝ) / Real.sqrt ((v₁ * v₂ : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v₂ _ ↦ by ring
        rw [hpull]; dsimp [ε]; ring

private lemma gcdSumReal_nonneg_of_nonneg (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (σ : ℝ) :
    0 ≤ gcdSumReal f σ := by
  rw [gcdSumReal_def]
  refine tsum_nonneg fun a ↦ tsum_nonneg fun b ↦ ?_
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (hf a) (hf b))
      (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Uniform logarithmic form of the Aistleitner–Larcher–Lewko variance bound for `0 < s ≤ S`
and `N ≥ 3` with `2 * s < N`. -/
theorem pairCorrelationVar_le_log {S : ℝ} (hS : 0 < S) :
    ∃ C > 0, ∀ {a : ℕ → ℕ}, StrictMono a → ∀ {s : ℝ}, 0 < s → s ≤ S →
      ∀ {N : ℕ}, 3 ≤ N → 2 * s < (N : ℝ) →
        pairCorrelationVar s a N ≤
          C * (Real.log (N : ℝ) / (N : ℝ) ^ 3) *
            gcdSumReal (fun n ↦ if 0 < n then (repFun (prefixSet a N) (n : ℤ) : ℝ) else 0)
              (1 / 2) := by
  refine ⟨48 * S, by linarith, fun {a} ha {s} hs hsS {N} hN3 hN2s ↦ ?_⟩
  have hbase := pairCorrelationVar_le_of_two_mul_lt ha hs hN2s
  have hlog_ge : 1 ≤ Real.log (N : ℝ) := by
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    exact ((Real.lt_log_iff_exp_lt (by linarith)).mpr
      (lt_trans Real.exp_one_lt_d9 (by linarith))).le
  have hgcd_nn :
      0 ≤ gcdSumReal (fun n ↦ if 0 < n then (repFun (prefixSet a N) (n : ℤ) : ℝ) else 0)
        (1 / 2) :=
    gcdSumReal_nonneg_of_nonneg _ (fun n ↦ by split_ifs <;> positivity) _
  have h48s : 48 * s ≤ 48 * S * Real.log (N : ℝ) := by
    calc 48 * s ≤ 48 * S := by linarith
      _ = 48 * S * 1 := (mul_one _).symm
      _ ≤ 48 * S * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left hlog_ge (by linarith)
  have hcoeff : 48 * s / (N : ℝ) ^ 3 ≤ 48 * S * (Real.log (N : ℝ) / (N : ℝ) ^ 3) := by
    calc 48 * s / (N : ℝ) ^ 3 ≤ (48 * S * Real.log (N : ℝ)) / (N : ℝ) ^ 3 := by gcongr
      _ = 48 * S * (Real.log (N : ℝ) / (N : ℝ) ^ 3) := by ring
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff hgcd_nn)

/-- Asymptotic fixed-`s` form of the Aistleitner–Larcher–Lewko variance bound. -/
theorem pairCorrelationVar_le_eventually {a : ℕ → ℕ} (ha : StrictMono a)
    {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      pairCorrelationVar s a N ≤
        C * (Real.log (N : ℝ) / (N : ℝ) ^ 3) *
          gcdSumReal (fun n ↦ if 0 < n then (repFun (prefixSet a N) (n : ℤ) : ℝ) else 0)
            (1 / 2) := by
  obtain ⟨C, hC, hbound⟩ := pairCorrelationVar_le_log hs
  refine ⟨C, hC, max 3 (Nat.ceil (2 * s) + 1), fun N hN ↦ ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hNceil : Nat.ceil (2 * s) + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN2s : 2 * s < (N : ℝ) := by
    have hceil : 2 * s ≤ (Nat.ceil (2 * s) : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil (2 * s) : ℝ) < (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (2 * s) < N)
    linarith
  exact hbound ha hs le_rfl hN3 hN2s

end TailBounds

end Papers.arxiv_2506_15274
