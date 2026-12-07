module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabia Bayer, Remco I. Leine, "Explicit
   error bounds and guaranteed convergence of the Koopman-Hill projection stability method for
   linear time-periodic dynamics", arXiv:2503.21318v2, https://arxiv.org/abs/2503.21318, DOI:
   https://doi.org/10.1007/s00332-026-10287-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21318.DirectErrorBound

/-!
# Subharmonic Koopman-Hill Projection, Series, and Convergence

Formalizes Section 4.1 (`\label{sec:subharmonics:formulation}`), Section 4.3
(`\label{thm:subh:error}`), and Section 5.3 (`\label{sec:proof:subh:Q}`) of `arXiv:2503.21318v2`:
subharmonic Fourier coefficients (`\label{eq:subh:J_subh}`), doubled Hill matrix and propagator
(`\label{eq:subh:Q_def}`), alternating projection (`\label{eq:subh:KoopHill}`), unconditional
series and absolute convergence (`\label{thm:subh:Q}`, `\label{thm:proof:Phsub}`), and doubled-rate
error bound (`\label{thm:subh:error}`, `\label{eq:subh:bound}`, `\label{eq:subh:Nmin}`).

## Main declarations

* **Coefficients & scaling**: `subhCoeff`, `subhCoeff_def`, `subhCoeff_two_mul`,
  `subhCoeff_two_mul_add_one`, `subhCoeff_eq_zero_of_odd`, `subhCoeff_decay_le`,
  `hasSum_subhCoeff`, `fourierProd_subhCoeff_two_mul`,
  `fourierProd_subhCoeff_eq_zero_of_exists_odd`, `scalarFactor_half_two_mul`.
* **Doubled Hill matrices & projection**: `OddBlockIdx`, `evenBlockIdx`, `oddBlockIdx`,
  `subhSplitEquiv`, `subhHillDiag`, `subhHillStack`, `subhHillMatrix`, `subhHillQ`, `subhExtract`,
  `subharmonicKoopmanHill`, `subhHillQ_eq_exp_subhHillDiag_mul`,
  `subharmonicKoopmanHill_eq_sum_colBlockEntry`.
* **Series expansions & eligible index sets (`\label{thm:subh:Q}`, `\label{thm:proof:Phsub}`)**:
  `colBlockEntry_subhHillQ_eq_tsum`, `colBlockEntry_subhHillQ_two_mul`,
  `colBlockEntry_subhHillQ_zero`, `eligibleSet_half_odd_eq_inter`,
  `summable_norm_subhHillQSeries`, `subhEligibleSet`, `iUnion_eligibleSet_eq_subhEligibleSet`,
  `summable_norm_subhSeries`, `subharmonicKoopmanHill_eq_tsum`.
* **Error bound, convergence & minimum order (`\label{thm:subh:error}`, `\label{eq:subh:bound}`,
  `\label{eq:subh:Nmin}`)**: `mem_subhEligibleSet_of_sum_natAbs_le`,
  `dysonSeriesLeft_sub_subharmonicKoopmanHill_eq_tsum`,
  `norm_lpOp_dysonSeriesLeft_sub_subh_le`, `tendsto_lpOp_dysonSeriesLeft_sub_subh`, `subhOrderMin`,
  `subhOrderMin_def`, `subhOrderMin_eq_div`,
  `norm_lpOp_dysonSeriesLeft_sub_subh_le_of_subhOrderMin_le`, `dysonSeriesLeft_sub_subh_zero`,
  `norm_lpOp_dysonSeriesLeft_sub_subh_zero_le`.

## Source correspondence

* `main.tex` (`arXiv:2503.21318v2`): Section 4.1 (L571--L756),
  Section 4.3 (L786--L834), and Section 5.3 (L1064--L1089).

## Formalization notes

* **Section 4.1 ($\tilde{\mathbf{D}}$ display)**: $\tilde{\mathbf{D}}$ writes $N - 1$ instead of
  $-N + 1$ (counterexample in `subhHillDiag_two_neg_two_erratum` in `SubharmonicDecoupling.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2503_21318

open Filter
open scoped Matrix Matrix.Norms.Operator Finset Topology ENNReal

/-! ### Subharmonic Fourier coefficients and scaling -/

section SubharmonicCoeff

/-- Subharmonic Fourier coefficients $\tilde{J}_{\tilde{k}}$, equal to `Jc (k / 2)` for even `k`
and `0` for odd `k`. -/
def subhCoeff {n : ℕ} (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (k : ℤ) :
    Matrix (Fin n) (Fin n) ℂ :=
  if k % 2 = 0 then Jc (k / 2) else 0

/-- Definitional unfolding of `subhCoeff`. -/
theorem subhCoeff_def {n : ℕ} (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (k : ℤ) :
    subhCoeff Jc k = if k % 2 = 0 then Jc (k / 2) else 0 := rfl

/-- Evaluation of `subhCoeff` at an even index `2 * k`. -/
@[simp, grind =] theorem subhCoeff_two_mul {n : ℕ} (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (k : ℤ) :
    subhCoeff Jc (2 * k) = Jc k := by rw [subhCoeff_def]; simp

/-- Evaluation of `subhCoeff` at an odd index `2 * k + 1`. -/
@[simp, grind =] theorem subhCoeff_two_mul_add_one {n : ℕ} (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (k : ℤ) : subhCoeff Jc (2 * k + 1) = 0 := by rw [subhCoeff_def, ite_eq_right_iff]; intro; omega

/-- Every odd subharmonic Fourier coefficient vanishes. -/
theorem subhCoeff_eq_zero_of_odd {n : ℕ} (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) {k : ℤ}
    (hk : Odd k) : subhCoeff Jc k = 0 := by
  rcases hk with ⟨j, rfl⟩; exact subhCoeff_two_mul_add_one Jc j

/-- Exponential decay of `subhCoeff Jc` at halved rate `b / 2`. -/
theorem subhCoeff_decay_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {a b : ℝ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|)) (k : ℤ) :
    ‖lpOp p (subhCoeff Jc k)‖ ≤ a * Real.exp (-(b / 2) * |(k : ℝ)|) := by
  have ha0 : 0 ≤ a := by
    have h0 := hdecay 0; simp only [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  rcases Int.even_or_odd k with ⟨j, hj⟩ | hk
  · rw [show k = 2 * j by omega, subhCoeff_two_mul, show -(b / 2) * |((2 * j : ℤ) : ℝ)| =
      -b * |(j : ℝ)| by push_cast; rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring]
    exact hdecay j
  · rw [subhCoeff_eq_zero_of_odd Jc hk, lpOp_zero, norm_zero]
    exact mul_nonneg ha0 (Real.exp_pos _).le

/-- Subharmonic Fourier series representation at halved frequency `ω / 2`. -/
theorem hasSum_subhCoeff {n : ℕ} (ω t : ℝ) {M : Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hJ : HasSum (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) M) :
    HasSum (fun k : ℤ ↦
      Complex.exp (Complex.I * (k : ℂ) * ((ω / 2 : ℝ) : ℂ) * (t : ℂ)) • subhCoeff Jc k) M := by
  let f : ℤ → Matrix (Fin n) (Fin n) ℂ := fun k ↦
    Complex.exp (Complex.I * (k : ℂ) * ((ω / 2 : ℝ) : ℂ) * (t : ℂ)) • subhCoeff Jc k
  have hinj : Function.Injective (fun j : ℤ ↦ 2 * j) := fun j₁ j₂ h ↦ by dsimp at h; omega
  have hvanish : ∀ k ∉ Set.range (fun j : ℤ ↦ 2 * j), f k = 0 := fun k hk ↦ by
    have hodd : Odd k := Int.not_even_iff_odd.1 fun ⟨j, hj⟩ ↦ hk ⟨j, by dsimp; omega⟩
    simp [f, subhCoeff_eq_zero_of_odd Jc hodd]
  refine (hinj.hasSum_iff hvanish).1 (hJ.congr_fun fun j ↦ ?_)
  dsimp [f]; rw [subhCoeff_two_mul]; congr 1; congr 1; push_cast; ring

/-- Evaluating `fourierProd (subhCoeff Jc)` at `2 * q` recovers `fourierProd Jc q`. -/
theorem fourierProd_subhCoeff_two_mul {n : ℕ} (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    {m : ℕ} (q : Fin m → ℤ) :
    fourierProd (subhCoeff Jc) (fun i ↦ 2 * q i) = fourierProd Jc q := by simp [fourierProd_def]

/-- If any entry of `q` is odd, `fourierProd (subhCoeff Jc) q = 0`. -/
theorem fourierProd_subhCoeff_eq_zero_of_exists_odd {n : ℕ}
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) {m : ℕ} {q : Fin m → ℤ} (hq : ∃ k : Fin m, Odd (q k)) :
    fourierProd (subhCoeff Jc) q = 0 := by
  rcases hq with ⟨k, hk⟩; rw [fourierProd_def]
  exact List.prod_eq_zero (List.mem_ofFn.2 ⟨k, subhCoeff_eq_zero_of_odd Jc hk⟩)

/-- Scaling invariance of `scalarFactor` under halving `ω` and doubling `q`. -/
theorem scalarFactor_half_two_mul (m : ℕ) (ω t : ℝ) (q : Fin m → ℤ) :
    scalarFactor m (ω / 2) t (fun i ↦ 2 * q i) = scalarFactor m ω t q := by
  rw [scalarFactor_def, scalarFactor_def]; refine tsum_congr fun α ↦ ?_
  have hps (k : Fin m) : partialSum (fun i ↦ 2 * q i) k = 2 * partialSum q k := by
    rw [partialSum_def, partialSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs <;> ring
  have hprod : (∏ k : Fin m, (partialSum (fun i ↦ 2 * q i) k : ℂ) ^ α k) =
      (2 : ℂ) ^ (∑ k, α k) * ∏ k : Fin m, (partialSum q k : ℂ) ^ α k := by
    calc (∏ k : Fin m, (partialSum (fun i ↦ 2 * q i) k : ℂ) ^ α k)
        = ∏ k : Fin m, ((2 : ℂ) ^ α k * (partialSum q k : ℂ) ^ α k) :=
          Finset.prod_congr rfl fun k _ ↦ by rw [hps k, Int.cast_mul, Int.cast_ofNat, mul_pow]
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [xiTerm_def, xiTerm_def, hprod]
  have h2 : (Complex.I * ((ω / 2 : ℝ) : ℂ)) ^ (∑ k, α k) * (2 : ℂ) ^ (∑ k, α k) =
      (Complex.I * (ω : ℂ)) ^ (∑ k, α k) := by rw [← mul_pow]; congr 1; push_cast; ring
  calc ((t : ℂ) ^ (m + ∑ k, α k) / ((m + ∑ k, α k).factorial : ℂ)) *
        (Complex.I * ((ω / 2 : ℝ) : ℂ)) ^ (∑ k, α k) *
        ((2 : ℂ) ^ (∑ k, α k) * ∏ k : Fin m, (partialSum q k : ℂ) ^ α k)
      = ((t : ℂ) ^ (m + ∑ k, α k) / ((m + ∑ k, α k).factorial : ℂ)) *
          ((Complex.I * ((ω / 2 : ℝ) : ℂ)) ^ (∑ k, α k) * (2 : ℂ) ^ (∑ k, α k)) *
          ∏ k : Fin m, (partialSum q k : ℂ) ^ α k := by ring
    _ = _ := by rw [h2]

end SubharmonicCoeff

/-! ### Index embeddings and subharmonic Hill matrices -/

section SubharmonicMatrices

/-- Odd-block index set `{-N, ..., N - 1}` of cardinality `2 * N`. -/
abbrev OddBlockIdx (N : ℕ) := Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)

/-- Embed `k : BlockIdx N` as `2 * k` in `BlockIdx (2 * N)`. -/
def evenBlockIdx {N : ℕ} (k : BlockIdx N) : BlockIdx (2 * N) :=
  ⟨2 * k.1, Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 k.2).1; omega,
    by have := (Finset.mem_Icc.1 k.2).2; omega⟩⟩

/-- Definitional unfolding of `evenBlockIdx`. -/
theorem evenBlockIdx_def {N : ℕ} (k : BlockIdx N) : evenBlockIdx k = ⟨2 * k.1,
    Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 k.2).1; omega,
      by have := (Finset.mem_Icc.1 k.2).2; omega⟩⟩ := rfl

/-- Underlying integer of `evenBlockIdx k` is `2 * k.1`. -/
@[simp, grind =] theorem coe_evenBlockIdx {N : ℕ} (k : BlockIdx N) :
    ((evenBlockIdx k : BlockIdx (2 * N)) : ℤ) = 2 * k.1 := rfl

/-- Embed `k : OddBlockIdx N` as `2 * k + 1` in `BlockIdx (2 * N)`. -/
def oddBlockIdx {N : ℕ} (k : OddBlockIdx N) : BlockIdx (2 * N) :=
  ⟨2 * k.1 + 1, Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 k.2).1; omega,
    by have := (Finset.mem_Icc.1 k.2).2; omega⟩⟩

/-- Definitional unfolding of `oddBlockIdx`. -/
theorem oddBlockIdx_def {N : ℕ} (k : OddBlockIdx N) : oddBlockIdx k = ⟨2 * k.1 + 1,
    Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 k.2).1; omega,
      by have := (Finset.mem_Icc.1 k.2).2; omega⟩⟩ := rfl

/-- Underlying integer of `oddBlockIdx k` is `2 * k.1 + 1`. -/
@[simp, grind =] theorem coe_oddBlockIdx {N : ℕ} (k : OddBlockIdx N) :
    ((oddBlockIdx k : BlockIdx (2 * N)) : ℤ) = 2 * k.1 + 1 := rfl

/-- Equivalence splitting `BlockIdx (2 * N)` into even `BlockIdx N` and odd `OddBlockIdx N`. -/
def subhSplitEquiv (N : ℕ) : BlockIdx (2 * N) ≃ BlockIdx N ⊕ OddBlockIdx N where
  toFun j := if _ : j.1 % 2 = 0 then
    Sum.inl ⟨j.1 / 2, Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 j.2).1; omega,
      by have := (Finset.mem_Icc.1 j.2).2; omega⟩⟩
  else Sum.inr ⟨(j.1 - 1) / 2, Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 j.2).1; omega,
      by have := (Finset.mem_Icc.1 j.2).2; omega⟩⟩
  invFun := Sum.elim evenBlockIdx oddBlockIdx
  left_inv j := by
    by_cases h : j.1 % 2 = 0
    · simp only [h, ↓reduceDIte, Sum.elim_inl, Subtype.ext_iff, coe_evenBlockIdx]; omega
    · simp only [h, ↓reduceDIte, Sum.elim_inr, Subtype.ext_iff, coe_oddBlockIdx]; omega
  right_inv x := by
    rcases x with k | k
    · simp only [Sum.elim_inl, coe_evenBlockIdx, show (2 * k.1) % 2 = 0 by omega, ↓reduceDIte,
        Sum.inl.injEq, Subtype.ext_iff]; omega
    · simp only [Sum.elim_inr, coe_oddBlockIdx, show ¬ (2 * k.1 + 1) % 2 = 0 by omega,
        ↓reduceDIte, Sum.inr.injEq, Subtype.ext_iff]; omega

/-- Image of `evenBlockIdx k` under `subhSplitEquiv N`. -/
@[simp] theorem subhSplitEquiv_evenBlockIdx {N : ℕ} (k : BlockIdx N) :
    subhSplitEquiv N (evenBlockIdx k) = Sum.inl k := (subhSplitEquiv N).apply_symm_apply (Sum.inl k)

/-- Image of `oddBlockIdx k` under `subhSplitEquiv N`. -/
@[simp] theorem subhSplitEquiv_oddBlockIdx {N : ℕ} (k : OddBlockIdx N) :
    subhSplitEquiv N (oddBlockIdx k) = Sum.inr k := (subhSplitEquiv N).apply_symm_apply (Sum.inr k)

/-- Inverse of `subhSplitEquiv N` on `Sum.inl k`. -/
@[simp] theorem subhSplitEquiv_symm_inl {N : ℕ} (k : BlockIdx N) :
    (subhSplitEquiv N).symm (Sum.inl k) = evenBlockIdx k := rfl

/-- Inverse of `subhSplitEquiv N` on `Sum.inr k`. -/
@[simp] theorem subhSplitEquiv_symm_inr {N : ℕ} (k : OddBlockIdx N) :
    (subhSplitEquiv N).symm (Sum.inr k) = oddBlockIdx k := rfl

/-- Subharmonic diagonal matrix $\tilde{D} = \frac{1}{2} D_{2N}$. -/
noncomputable def subhHillDiag (N n : ℕ) :
    Matrix (BlockIdx (2 * N) × Fin n) (BlockIdx (2 * N) × Fin n) ℂ :=
  (1 / 2 : ℂ) • hillDiag (2 * N) n

/-- Definitional unfolding of `subhHillDiag`. -/
theorem subhHillDiag_def (N n : ℕ) : subhHillDiag N n = (1 / 2 : ℂ) • hillDiag (2 * N) n := rfl

/-- Block entry evaluation of `subhHillDiag`. -/
@[simp, grind =] theorem blockEntry_subhHillDiag (N n : ℕ) (j k : BlockIdx (2 * N)) :
    blockEntry (subhHillDiag N n) j k = if j = k then (((j.1 : ℤ) : ℂ) / 2) • 1 else 0 := by
  rw [subhHillDiag_def, blockEntry_smul, blockEntry_hillDiag]
  by_cases hjk : j = k <;> simp [*, smul_smul, div_eq_inv_mul]

/-- Subharmonic vertical identity stack $\tilde{W}$ of $4N + 1$ identity blocks. -/
def subhHillStack (N n : ℕ) : Matrix (BlockIdx (2 * N) × Fin n) (Fin n) ℂ := hillStack (2 * N) n

/-- Definitional unfolding of `subhHillStack`. -/
theorem subhHillStack_def (N n : ℕ) : subhHillStack N n = hillStack (2 * N) n := rfl

/-- Column block entry evaluation of `subhHillStack`. -/
@[simp, grind =] theorem colBlockEntry_subhHillStack (N n : ℕ) (j : BlockIdx (2 * N)) :
    colBlockEntry (subhHillStack N n) j = 1 := by rw [subhHillStack_def, colBlockEntry_hillStack]

/-- Subharmonic Hill matrix $\tilde{H}$ of order $2N$ and frequency $\omega / 2$. -/
noncomputable def subhHillMatrix (N : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (BlockIdx (2 * N) × Fin n) (BlockIdx (2 * N) × Fin n) ℂ :=
  hillMatrix (2 * N) (ω / 2) (subhCoeff Jc)

/-- Definitional unfolding of `subhHillMatrix`. -/
theorem subhHillMatrix_def (N : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    subhHillMatrix N ω Jc = hillMatrix (2 * N) (ω / 2) (subhCoeff Jc) := rfl

/-- Block entry evaluation of `subhHillMatrix`. -/
@[simp, grind =] theorem blockEntry_subhHillMatrix (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (j k : BlockIdx (2 * N)) :
    blockEntry (subhHillMatrix N ω Jc) j k = subhCoeff Jc (j.1 - k.1) -
      if j = k then (Complex.I * (ω : ℂ) * (((j.1 : ℤ) : ℂ) / 2)) • 1 else 0 := by
  rw [subhHillMatrix_def, blockEntry_hillMatrix]; by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, show Complex.I * ((ω / 2 : ℝ) : ℂ) * ((j.1 : ℤ) : ℂ) =
      Complex.I * (ω : ℂ) * (((j.1 : ℤ) : ℂ) / 2) by push_cast; ring]
  · simp [hjk]

/-- Subharmonic lifted propagator
$\tilde{Q}(t) = \mathrm{hillQ}\,(2N)\,(\omega/2)\,(\tilde{J})\,t$. -/
noncomputable def subhHillQ (N : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) : Matrix (BlockIdx (2 * N) × Fin n) (Fin n) ℂ :=
  hillQ (2 * N) (ω / 2) (subhCoeff Jc) t

/-- Definitional unfolding of `subhHillQ`. -/
theorem subhHillQ_def (N : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    subhHillQ N ω Jc t = hillQ (2 * N) (ω / 2) (subhCoeff Jc) t := rfl

/-- Initial value of `subhHillQ` at `t = 0`. -/
@[simp, grind =] theorem subhHillQ_zero (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) : subhHillQ N ω Jc 0 = subhHillStack N n := by
  rw [subhHillQ_def, hillQ_zero, subhHillStack_def]

/-- Matrix-exponential product formula for `subhHillQ`. -/
theorem subhHillQ_eq_exp_subhHillDiag_mul (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : subhHillQ N ω Jc t =
      NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • subhHillDiag N n) *
        NormedSpace.exp ((t : ℝ) • subhHillMatrix N ω Jc) * subhHillStack N n := by
  rw [subhHillQ_def, hillQ_def, subhHillDiag_def, subhHillMatrix_def, subhHillStack_def, smul_smul,
    show Complex.I * ((ω / 2 : ℝ) : ℂ) * (t : ℂ) =
      Complex.I * (ω : ℂ) * (t : ℂ) * (1 / 2 : ℂ) by push_cast; ring]

/-- Alternating-sign block extractor $\tilde{C}_{\mathrm{subh}}$. -/
def subhExtract (N n : ℕ) : Matrix (Fin n) (BlockIdx (2 * N) × Fin n) ℂ :=
  ofRowBlocks fun j : BlockIdx (2 * N) ↦
    if j.1 % 2 = 0 then (1 : Matrix (Fin n) (Fin n) ℂ) else -1

/-- Definitional unfolding of `subhExtract`. -/
theorem subhExtract_def (N n : ℕ) : subhExtract N n = ofRowBlocks fun j : BlockIdx (2 * N) ↦
    if j.1 % 2 = 0 then (1 : Matrix (Fin n) (Fin n) ℂ) else -1 := rfl

/-- Row block entry evaluation of `subhExtract`. -/
@[simp, grind =] theorem rowBlockEntry_subhExtract (N n : ℕ) (j : BlockIdx (2 * N)) :
    rowBlockEntry (subhExtract N n) j =
      if j.1 % 2 = 0 then (1 : Matrix (Fin n) (Fin n) ℂ) else -1 := by
  rw [subhExtract_def, rowBlockEntry_ofRowBlocks]

/-- Subharmonic Koopman-Hill projection $\tilde{C}_{\mathrm{subh}} \tilde{Q}(t)$. -/
noncomputable def subharmonicKoopmanHill (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  subhExtract N n * subhHillQ N ω Jc t

/-- Definitional unfolding of `subharmonicKoopmanHill`. -/
theorem subharmonicKoopmanHill_def (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    subharmonicKoopmanHill N ω Jc t = subhExtract N n * subhHillQ N ω Jc t := rfl

private lemma neg_one_zpow_eq_ite (j : ℤ) :
    (-1 : ℂ) ^ j = if j % 2 = 0 then (1 : ℂ) else -1 := by
  rcases Int.even_or_odd j with hj | hj
  · rw [hj.neg_one_zpow]; simp [Int.even_iff.1 hj]
  · rw [hj.neg_one_zpow]; simp [show j % 2 ≠ 0 from by have := Int.odd_iff.1 hj; omega]

/-- Alternating block-sum expansion of `subharmonicKoopmanHill`. -/
theorem subharmonicKoopmanHill_eq_sum_colBlockEntry (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : subharmonicKoopmanHill N ω Jc t =
      ∑ j : BlockIdx (2 * N), (-1 : ℂ) ^ j.1 • colBlockEntry (subhHillQ N ω Jc t) j := by
  rw [subharmonicKoopmanHill_def, rowBlockEntry_mul_colBlocks]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rowBlockEntry_subhExtract, neg_one_zpow_eq_ite]; split_ifs <;> simp

private lemma sum_Icc_neg_one_zpow (N : ℕ) : (∑ j : BlockIdx (2 * N), (-1 : ℂ) ^ j.1) = 1 := by
  rw [Fintype.sum_equiv (subhSplitEquiv N) (fun j ↦ (-1 : ℂ) ^ j.1)
    (fun x ↦ Sum.elim (fun _ : BlockIdx N ↦ (1 : ℂ)) (fun _ : OddBlockIdx N ↦ (-1 : ℂ)) x)
    (fun j ↦ by
      rcases h : subhSplitEquiv N j with k | k
      · have hj := (subhSplitEquiv N).injective (h.trans (subhSplitEquiv_evenBlockIdx k).symm)
        subst hj; simp [neg_one_zpow_eq_ite]
      · have hj := (subhSplitEquiv N).injective (h.trans (subhSplitEquiv_oddBlockIdx k).symm)
        subst hj; simp [neg_one_zpow_eq_ite])]
  rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, Int.card_Icc, nsmul_eq_mul, mul_one, mul_neg_one]
  rw [show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega,
    show ((N : ℤ) - 1 + 1 - -(N : ℤ)).toNat = 2 * N by omega]; push_cast; ring

/-- Initial value of `subharmonicKoopmanHill` at `t = 0`. -/
@[simp, grind =] theorem subharmonicKoopmanHill_zero (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) : subharmonicKoopmanHill N ω Jc 0 = 1 := by
  rw [subharmonicKoopmanHill_eq_sum_colBlockEntry]; simp only [subhHillQ_zero,
    colBlockEntry_subhHillStack]; rw [← Finset.sum_smul, sum_Icc_neg_one_zpow, one_smul]

end SubharmonicMatrices

/-! ### Series expressions for `subhHillQ` and `subharmonicKoopmanHill` -/

section SubharmonicSeries

private lemma mem_eligibleSet_two_mul_iff {N m : ℕ} {j : ℤ} {q : Fin m → ℤ} :
    (fun i ↦ 2 * q i) ∈ eligibleSet (2 * N) (j : ℝ) m ↔ q ∈ eligibleSet N ((j : ℝ) / 2) m := by
  rw [mem_eligibleSet, mem_eligibleSet]; refine forall_congr' fun w ↦ ?_
  have hps : (partialSum (fun i ↦ 2 * q i) w : ℝ) = 2 * (partialSum q w : ℝ) := by
    rw [partialSum_def, partialSum_def]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; split_ifs <;> ring
  rw [hps, show (j : ℝ) - 2 * (partialSum q w : ℝ) = 2 * ((j : ℝ) / 2 - (partialSum q w : ℝ)) by
    ring, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2),
    show ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) by push_cast; ring]
  exact mul_le_mul_iff_right₀ two_pos

private lemma eligibleSet_half_subset_eligibleSet_two_mul_zero {N m : ℕ} (j : BlockIdx (2 * N)) :
    eligibleSet N ((j.1 : ℝ) / 2) m ⊆ eligibleSet (2 * N) (0 : ℝ) m := by
  intro q hq; rw [mem_eligibleSet] at hq ⊢; intro w; have hj_mem := Finset.mem_Icc.1 j.2
  have hj_lo : -2 * (N : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hj_mem.1
  have hj_hi : (j.1 : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hj_mem.2
  have hj_abs : |(j.1 : ℝ) / 2| ≤ (N : ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
  rw [zero_sub, abs_neg]; calc |(partialSum q w : ℝ)|
      = |(j.1 : ℝ) / 2 - ((j.1 : ℝ) / 2 - (partialSum q w : ℝ))| := by ring_nf
    _ ≤ |(j.1 : ℝ) / 2| + |(j.1 : ℝ) / 2 - (partialSum q w : ℝ)| := abs_sub _ _
    _ ≤ ((2 * N : ℕ) : ℝ) := by push_cast; linarith [hq w]

/-- Unconditional absolute convergence of the block series for `subhHillQ`. -/
theorem summable_norm_subhHillQSeries {N n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (j : BlockIdx (2 * N)) :
    Summable fun x : (m : ℕ+) × ↥(eligibleSet N ((j.1 : ℝ) / 2) m) ↦
      ‖scalarFactor x.1 ω t x.2.1 • fourierProd Jc x.2.1‖ := by
  let emb : ((m : ℕ+) × ↥(eligibleSet N ((j.1 : ℝ) / 2) m)) →
      ((m : ℕ+) × ↥(eligibleSet (2 * N) ((zeroBlockIdx (2 * N)).1 : ℝ) m)) :=
    fun x ↦ ⟨x.1, ⟨x.2.1, by
      rw [coe_zeroBlockIdx, Int.cast_zero]
      exact eligibleSet_half_subset_eligibleSet_two_mul_zero j x.2.2⟩⟩
  have hemb : Function.Injective emb := by
    rintro ⟨m₁, ⟨q₁, hq₁⟩⟩ ⟨m₂, ⟨q₂, hq₂⟩⟩ h; obtain rfl : m₁ = m₂ := congrArg Sigma.fst h
    have hval := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2); subst hval; rfl
  have hcomp := (summable_norm_hillQSeries (N := 2 * N) ω Jc t
    (zeroBlockIdx (2 * N))).comp_injective hemb
  simpa only [Function.comp_def, emb] using hcomp

/-- **Series expression for all blocks of `subhHillQ`**: holds unconditionally on `Jc`. -/
theorem colBlockEntry_subhHillQ_eq_tsum {N n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (j : BlockIdx (2 * N)) :
    colBlockEntry (subhHillQ N ω Jc t) j =
      1 + ∑' m : ℕ+, ∑' q : ↥(eligibleSet N ((j.1 : ℝ) / 2) m),
        scalarFactor m ω t q.1 • fourierProd Jc q.1 := by
  rw [subhHillQ_def, colBlockEntry_hillQ_eq_tsum]; congr 1; refine tsum_congr fun m ↦ ?_
  let f : ↥(eligibleSet N ((j.1 : ℝ) / 2) m) → ↥(eligibleSet (2 * N) (j.1 : ℝ) m) :=
    fun q ↦ ⟨fun i ↦ 2 * q.1 i, mem_eligibleSet_two_mul_iff.2 q.2⟩
  have hf_inj : Function.Injective f := fun q₁ q₂ h ↦ by
    ext i; have hi := congr_fun (congrArg Subtype.val h) i; dsimp [f] at hi; omega
  have hvanish : Function.support (fun p : ↥(eligibleSet (2 * N) (j.1 : ℝ) m) ↦
      scalarFactor m (ω / 2) t p.1 • fourierProd (subhCoeff Jc) p.1) ⊆ Set.range f := by
    rintro ⟨p, hp⟩ hsupp; by_contra hnot
    have hex : ∃ k : Fin m, Odd (p k) := by
      by_contra hall; push Not at hall
      have heven : ∀ k : Fin m, ∃ r : ℤ, 2 * r = p k := fun k ↦ by
        rcases hall k with ⟨r, hr⟩; exact ⟨r, by omega⟩
      choose r hr using heven
      exact hnot ⟨⟨r, mem_eligibleSet_two_mul_iff.1 (by rwa [funext hr])⟩,
        Subtype.ext (funext fun k ↦ by dsimp [f]; exact hr k)⟩
    exact hsupp (by dsimp only; rw [fourierProd_subhCoeff_eq_zero_of_exists_odd Jc hex, smul_zero])
  refine (hf_inj.tsum_eq hvanish).symm.trans (tsum_congr fun q ↦ ?_)
  dsimp [f]; rw [scalarFactor_half_two_mul, fourierProd_subhCoeff_two_mul]

/-- Every even block `evenBlockIdx j` of `subhHillQ` equals the `j`-th block of `hillQ`. -/
theorem colBlockEntry_subhHillQ_two_mul {N n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (j : BlockIdx N) :
    colBlockEntry (subhHillQ N ω Jc t) (evenBlockIdx j) = colBlockEntry (hillQ N ω Jc t) j := by
  rw [colBlockEntry_subhHillQ_eq_tsum, colBlockEntry_hillQ_eq_tsum,
    show (((evenBlockIdx j).1 : ℝ) / 2) = (j.1 : ℝ) by rw [coe_evenBlockIdx]; push_cast; ring]

/-- The central block `0` of `subhHillQ` equals `directKoopmanHill N ω Jc t`. -/
theorem colBlockEntry_subhHillQ_zero {N n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) :
    colBlockEntry (subhHillQ N ω Jc t) (zeroBlockIdx (2 * N)) = directKoopmanHill N ω Jc t := by
  have hz : zeroBlockIdx (2 * N) = evenBlockIdx (zeroBlockIdx N) := by
    ext; simp [zeroBlockIdx_def, evenBlockIdx_def]
  rw [hz, colBlockEntry_subhHillQ_two_mul, directKoopmanHill_eq_colBlockEntry_zero]

/-- For odd `j : ℤ`, `eligibleSet N ((j : ℝ) / 2) m` is the intersection of the two adjacent
integer eligible sets. -/
theorem eligibleSet_half_odd_eq_inter (N m : ℕ) {j : ℤ} (hj : Odd j) :
    eligibleSet N ((j : ℝ) / 2) m =
      eligibleSet N (((j + 1) / 2 : ℤ) : ℝ) m ∩ eligibleSet N (((j - 1) / 2 : ℤ) : ℝ) m := by
  rcases hj with ⟨k, rfl⟩
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 - 1) / 2 = k by omega]
  ext q; simp only [Set.mem_inter_iff, mem_eligibleSet, ← forall_and]
  refine forall_congr' fun w ↦ ?_; set s : ℤ := partialSum q w
  rw [show ((2 * k + 1 : ℤ) : ℝ) / 2 - (s : ℝ) = ((k - s : ℤ) : ℝ) + 1 / 2 by push_cast; ring,
    show (((k + 1 : ℤ) : ℝ) - (s : ℝ)) = ((k - s : ℤ) : ℝ) + 1 by push_cast; ring,
    show ((k : ℝ) - (s : ℝ)) = ((k - s : ℤ) : ℝ) by push_cast; ring]
  set d : ℤ := k - s; constructor
  · intro h; obtain ⟨hlo, hhi⟩ := abs_le.1 h
    have hd1 : -(N : ℤ) - 1 < d :=
      Int.cast_lt.1 (by push_cast; linarith : ((-(N : ℤ) - 1 : ℤ) : ℝ) < (d : ℝ))
    have hd2 : d + 1 < (N : ℤ) + 1 :=
      Int.cast_lt.1 (by push_cast; linarith : ((d + 1 : ℤ) : ℝ) < (((N : ℤ) + 1 : ℤ) : ℝ))
    exact ⟨abs_le.2 ⟨by exact_mod_cast (by omega : -(N : ℤ) ≤ d + 1),
      by exact_mod_cast (by omega : d + 1 ≤ (N : ℤ))⟩, abs_le.2 ⟨by exact_mod_cast
        (by omega : -(N : ℤ) ≤ d), by exact_mod_cast (by omega : d ≤ (N : ℤ))⟩⟩
  · rintro ⟨hA, hB⟩; exact abs_le.2 ⟨by linarith [(abs_le.1 hB).1], by linarith [(abs_le.1 hA).2]⟩

/-- Subharmonic eligible integer index set $\mathcal{P}_{\mathrm{subh}}^{(m)}$ of tuples whose
subinterval sums have absolute value at most `2 * N`. -/
def subhEligibleSet (N m : ℕ) : Set (Fin m → ℤ) :=
  { q | ∀ v w : Fin m, v ≤ w → |∑ l ∈ Finset.Icc v w, q l| ≤ 2 * (N : ℤ) }

/-- Definitional unfolding of `subhEligibleSet`. -/
theorem subhEligibleSet_def (N m : ℕ) : subhEligibleSet N m =
    { q | ∀ v w : Fin m, v ≤ w → |∑ l ∈ Finset.Icc v w, q l| ≤ 2 * (N : ℤ) } := rfl

/-- Membership characterization for `subhEligibleSet`. -/
@[simp, grind =] theorem mem_subhEligibleSet {N m : ℕ} {q : Fin m → ℤ} :
    q ∈ subhEligibleSet N m ↔
      ∀ v w : Fin m, v ≤ w → |∑ l ∈ Finset.Icc v w, q l| ≤ 2 * (N : ℤ) := Iff.rfl

/-- Equivalent unordered characterization of `subhEligibleSet N m`. -/
theorem mem_subhEligibleSet_iff_forall {N m : ℕ} {q : Fin m → ℤ} :
    q ∈ subhEligibleSet N m ↔ ∀ v w : Fin m, |∑ l ∈ Finset.Icc v w, q l| ≤ 2 * (N : ℤ) := by
  refine ⟨fun hq v w ↦ ?_, fun hq v w _ ↦ hq v w⟩
  by_cases hvw : v ≤ w
  · exact hq v w hvw
  · rw [Finset.Icc_eq_empty hvw, Finset.sum_empty, abs_zero]; omega

private lemma sum_Icc_eq_partialSum_of_val_zero {m : ℕ} (q : Fin m → ℤ) {v w : Fin m}
    (hv : v.1 = 0) : ∑ l ∈ Finset.Icc v w, q l = partialSum q w := by
  rw [partialSum_eq_sum_Iic]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext l; simp only [Finset.mem_Icc, Finset.mem_Iic, Fin.le_def]; omega

private lemma sum_Icc_succ_eq_partialSum_sub {m : ℕ} (q : Fin m → ℤ) {u w : Fin m} (huw : u < w) :
    ∑ l ∈ Finset.Icc ⟨u.1 + 1, by omega⟩ w, q l = partialSum q w - partialSum q u := by
  rw [partialSum_eq_sum_Iic, partialSum_eq_sum_Iic, eq_sub_iff_add_eq,
    ← Finset.sum_union (Finset.disjoint_left.2 fun x hx1 hx2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Iic, Fin.le_def] at hx1 hx2; omega)]
  exact Finset.sum_congr
    (by ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Iic, Fin.le_def]; omega)
    fun _ _ ↦ rfl

/-- Equality of $\bigcup_{j = -N}^N \mathcal{P}_j^{(m)}$ and $\mathcal{P}_{\mathrm{subh}}^{(m)}$. -/
theorem iUnion_eligibleSet_eq_subhEligibleSet (N m : ℕ) :
    (⋃ j : BlockIdx N, eligibleSet N (j.1 : ℝ) m) = subhEligibleSet N m := by
  ext q; rw [Set.mem_iUnion, mem_subhEligibleSet]; constructor
  · rintro ⟨j, hjq⟩ v w hvw; have hj_mem := Finset.mem_Icc.1 j.2
    have hj_abs : |(j.1 : ℝ)| ≤ (N : ℝ) :=
      abs_le.2 ⟨by exact_mod_cast hj_mem.1, by exact_mod_cast hj_mem.2⟩
    rcases Nat.eq_zero_or_pos v.1 with hv0 | hvpos
    · rw [sum_Icc_eq_partialSum_of_val_zero q hv0]
      have hr : |(partialSum q w : ℝ)| ≤ 2 * (N : ℝ) := by
        calc |(partialSum q w : ℝ)|
            = |(j.1 : ℝ) - ((j.1 : ℝ) - (partialSum q w : ℝ))| := by ring_nf
          _ ≤ |(j.1 : ℝ)| + |(j.1 : ℝ) - (partialSum q w : ℝ)| := abs_sub _ _
          _ ≤ 2 * (N : ℝ) := by linarith [mem_eligibleSet.1 hjq w]
      exact_mod_cast hr
    · let u : Fin m := ⟨v.1 - 1, lt_of_lt_of_le (Nat.sub_lt hvpos Nat.one_pos) v.isLt.le⟩
      have huw : u < w := lt_of_lt_of_le (show u.1 < v.1 by dsimp [u]; omega) hvw
      rw [show v = ⟨u.1 + 1, by dsimp [u]; omega⟩ from Fin.ext (by dsimp [u]; omega),
        sum_Icc_succ_eq_partialSum_sub q huw]
      have hr : |((partialSum q w - partialSum q u : ℤ) : ℝ)| ≤ 2 * (N : ℝ) := by
        calc |((partialSum q w - partialSum q u : ℤ) : ℝ)|
            = |((j.1 : ℝ) - (partialSum q u : ℝ)) - ((j.1 : ℝ) - (partialSum q w : ℝ))| := by
              push_cast; ring_nf
          _ ≤ |(j.1 : ℝ) - (partialSum q u : ℝ)| + |(j.1 : ℝ) - (partialSum q w : ℝ)| :=
            abs_sub _ _
          _ ≤ 2 * (N : ℝ) := by linarith [mem_eligibleSet.1 hjq u, mem_eligibleSet.1 hjq w]
      exact_mod_cast hr
  · intro hq; cases m with
    | zero => exact ⟨zeroBlockIdx N, by simp⟩
    | succ m' =>
      obtain ⟨w₀, _, hw₀⟩ := Finset.exists_min_image Finset.univ (partialSum q)
        (Finset.univ_nonempty (α := Fin (m' + 1)))
      by_cases hnonneg : 0 ≤ partialSum q w₀
      · refine ⟨⟨(N : ℤ), Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, mem_eligibleSet.2 fun w ↦ ?_⟩
        have h1 : 0 ≤ partialSum q w := hnonneg.trans (hw₀ w (Finset.mem_univ w))
        have h2 : partialSum q w ≤ 2 * (N : ℤ) := (le_abs_self _).trans (by
          rw [← sum_Icc_eq_partialSum_of_val_zero q (Fin.val_zero _)]; exact hq 0 w (Fin.zero_le w))
        exact abs_le.2 ⟨by exact_mod_cast (by omega : -(N : ℤ) ≤ (N : ℤ) - partialSum q w),
          by exact_mod_cast (by omega : (N : ℤ) - partialSum q w ≤ (N : ℤ))⟩
      · have hw₀_abs : |partialSum q w₀| ≤ 2 * (N : ℤ) := by
          rw [← sum_Icc_eq_partialSum_of_val_zero q (Fin.val_zero _)]
          exact hq 0 w₀ (Fin.zero_le w₀)
        have hw₀_le := abs_le.1 hw₀_abs; let jv : ℤ := (N : ℤ) + partialSum q w₀
        refine ⟨⟨jv, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, mem_eligibleSet.2 fun w ↦ ?_⟩
        have hmin : partialSum q w₀ ≤ partialSum q w := hw₀ w (Finset.mem_univ w)
        have hdiff_le : partialSum q w - partialSum q w₀ ≤ 2 * (N : ℤ) := by
          rcases lt_trichotomy w₀ w with hlt | rfl | hgt
          · rw [← sum_Icc_succ_eq_partialSum_sub q hlt]; exact (le_abs_self _).trans (hq _ w hlt)
          · omega
          · have hbound := hq ⟨w.1 + 1, by omega⟩ w₀ hgt
            rw [sum_Icc_succ_eq_partialSum_sub q hgt] at hbound; have := abs_le.1 hbound; omega
        exact abs_le.2 ⟨by exact_mod_cast (by dsimp [jv]; omega : -(N : ℤ) ≤ jv - partialSum q w),
          by exact_mod_cast (by dsimp [jv]; omega : jv - partialSum q w ≤ (N : ℤ))⟩

private lemma eligibleSet_half_subset_subhEligibleSet {N m : ℕ} (j : BlockIdx (2 * N)) :
    eligibleSet N ((j.1 : ℝ) / 2) m ⊆ subhEligibleSet N m := by
  rw [← iUnion_eligibleSet_eq_subhEligibleSet]; rcases Int.even_or_odd j.1 with ⟨k, hk⟩ | hk
  · have hk_mem := Finset.mem_Icc.1 j.2; exact Set.subset_iUnion_of_subset
      ⟨k, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩ (by simp [show j.1 = 2 * k by omega])
  · rw [eligibleSet_half_odd_eq_inter N m hk]; have hj_mem := Finset.mem_Icc.1 j.2
    rcases hk with ⟨k, hjk⟩; exact Set.inter_subset_right.trans (Set.subset_iUnion_of_subset
      ⟨(j.1 - 1) / 2, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩ (by rfl))

private lemma subhEligibleSet_subset_eligibleSet_two_mul_zero (N m : ℕ) :
    subhEligibleSet N m ⊆ eligibleSet (2 * N) (0 : ℝ) m := by
  intro q hq; rw [← iUnion_eligibleSet_eq_subhEligibleSet, Set.mem_iUnion] at hq
  rcases hq with ⟨j, hj⟩; exact eligibleSet_half_subset_eligibleSet_two_mul_zero
    (evenBlockIdx j) (by simpa [coe_evenBlockIdx] using hj)

/-- Unconditional absolute convergence of the subharmonic Koopman-Hill series. -/
theorem summable_norm_subhSeries {N n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) :
    Summable fun x : (m : ℕ+) × ↥(subhEligibleSet N m) ↦
      ‖scalarFactor x.1 ω t x.2.1 • fourierProd Jc x.2.1‖ := by
  let emb : ((m : ℕ+) × ↥(subhEligibleSet N m)) →
      ((m : ℕ+) × ↥(eligibleSet (2 * N) ((zeroBlockIdx (2 * N)).1 : ℝ) m)) :=
    fun x ↦ ⟨x.1, ⟨x.2.1, by
      rw [coe_zeroBlockIdx, Int.cast_zero]
      exact subhEligibleSet_subset_eligibleSet_two_mul_zero N x.1 x.2.2⟩⟩
  have hemb : Function.Injective emb := by
    rintro ⟨m₁, ⟨q₁, hq₁⟩⟩ ⟨m₂, ⟨q₂, hq₂⟩⟩ h; obtain rfl : m₁ = m₂ := congrArg Sigma.fst h
    have hval := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2); subst hval; rfl
  have hcomp := (summable_norm_hillQSeries (N := 2 * N) ω Jc t
    (zeroBlockIdx (2 * N))).comp_injective hemb
  simpa only [Function.comp_def, emb] using hcomp

private lemma summable_subhSeries_of_subset {N n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (S : ∀ m : ℕ+, Set (Fin m → ℤ))
    (hS : ∀ m : ℕ+, S m ⊆ eligibleSet (2 * N) (0 : ℝ) m) :
    Summable fun m : ℕ+ ↦ ∑' q : ↥(S m), scalarFactor m ω t q.1 • fourierProd Jc q.1 := by
  let emb : ((m : ℕ+) × ↥(S m)) →
      ((m : ℕ+) × ↥(eligibleSet (2 * N) ((zeroBlockIdx (2 * N)).1 : ℝ) m)) :=
    fun x ↦ ⟨x.1, ⟨x.2.1, by rw [coe_zeroBlockIdx, Int.cast_zero]; exact hS x.1 x.2.2⟩⟩
  have hemb : Function.Injective emb := by
    rintro ⟨m₁, ⟨q₁, hq₁⟩⟩ ⟨m₂, ⟨q₂, hq₂⟩⟩ h; obtain rfl : m₁ = m₂ := congrArg Sigma.fst h
    have hval := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2); subst hval; rfl
  exact ((summable_norm_hillQSeries (N := 2 * N) ω Jc t
    (zeroBlockIdx (2 * N))).comp_injective hemb).of_norm.sigma

private lemma sum_neg_one_zpow_eligibleSet_eq_one {N m : ℕ} {q : Fin m → ℤ}
    (hq : q ∈ subhEligibleSet N m) :
    (∑ j : BlockIdx (2 * N),
        (eligibleSet N ((j.1 : ℝ) / 2) m).indicator (fun _ ↦ (-1 : ℂ) ^ j.1) q) = 1 := by
  classical
  let S : Finset ℤ :=
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun k ↦ q ∈ eligibleSet N (k : ℝ) m
  have hS_ne : S.Nonempty := by
    rw [← iUnion_eligibleSet_eq_subhEligibleSet, Set.mem_iUnion] at hq
    rcases hq with ⟨k, hk⟩; exact ⟨k.1, Finset.mem_filter.2 ⟨k.2, hk⟩⟩
  have hmin_ge : -(N : ℤ) ≤ S.min' hS_ne :=
    (Finset.mem_Icc.1 (Finset.mem_filter.1 (S.min'_mem hS_ne)).1).1
  have hmax_le : S.max' hS_ne ≤ (N : ℤ) :=
    (Finset.mem_Icc.1 (Finset.mem_filter.1 (S.max'_mem hS_ne)).1).2
  obtain ⟨L, R, hLR, hL_ge, hR_le, hS_eq⟩ :
      ∃ L R : ℤ, L ≤ R ∧ -(N : ℤ) ≤ L ∧ R ≤ (N : ℤ) ∧ S = Finset.Icc L R := by
    refine ⟨S.min' hS_ne, S.max' hS_ne, S.min'_le _ (S.max'_mem hS_ne), hmin_ge, hmax_le, ?_⟩
    ext k; rw [Finset.mem_Icc]
    refine ⟨fun hk ↦ ⟨S.min'_le k hk, S.le_max' k hk⟩, fun ⟨hkL, hkR⟩ ↦ ?_⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, mem_eligibleSet.2 fun w ↦ ?_⟩
    have hLw := abs_le.1 (mem_eligibleSet.1 (Finset.mem_filter.1 (S.min'_mem hS_ne)).2 w)
    have hRw := abs_le.1 (mem_eligibleSet.1 (Finset.mem_filter.1 (S.max'_mem hS_ne)).2 w)
    have hkL_r : (S.min' hS_ne : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkL
    have hkR_r : (k : ℝ) ≤ (S.max' hS_ne : ℝ) := by exact_mod_cast hkR
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsplit : (∑ j : BlockIdx (2 * N),
        (eligibleSet N ((j.1 : ℝ) / 2) m).indicator (fun _ ↦ (-1 : ℂ) ^ j.1) q) =
      (∑ k : BlockIdx N, (eligibleSet N (k.1 : ℝ) m).indicator (fun _ ↦ (1 : ℂ)) q) +
        ∑ k : OddBlockIdx N,
          (eligibleSet N (((2 * k.1 + 1 : ℤ) : ℝ) / 2) m).indicator (fun _ ↦ (-1 : ℂ)) q := by
    rw [Fintype.sum_equiv (subhSplitEquiv N)
      (fun j ↦ (eligibleSet N ((j.1 : ℝ) / 2) m).indicator (fun _ ↦ (-1 : ℂ) ^ j.1) q)
      (fun x ↦ Sum.elim
        (fun k : BlockIdx N ↦ (eligibleSet N (k.1 : ℝ) m).indicator (fun _ ↦ (1 : ℂ)) q)
        (fun k : OddBlockIdx N ↦
          (eligibleSet N (((2 * k.1 + 1 : ℤ) : ℝ) / 2) m).indicator (fun _ ↦ (-1 : ℂ)) q) x)
      (fun j ↦ by
        rcases h : subhSplitEquiv N j with k | k
        · have hj := (subhSplitEquiv N).injective (h.trans (subhSplitEquiv_evenBlockIdx k).symm)
          subst hj; simp [neg_one_zpow_eq_ite]
        · have hj := (subhSplitEquiv N).injective (h.trans (subhSplitEquiv_oddBlockIdx k).symm)
          subst hj; simp [neg_one_zpow_eq_ite])]
    exact Fintype.sum_sum_type _
  have heven : (∑ k : BlockIdx N, (eligibleSet N (k.1 : ℝ) m).indicator (fun _ ↦ (1 : ℂ)) q) =
      (#(Finset.Icc L R) : ℂ) := by
    simp only [Set.indicator_apply]
    rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun k : ℤ ↦ if q ∈ eligibleSet N (k : ℝ) m then (1 : ℂ) else 0), ← Finset.sum_filter]
    change (∑ _k ∈ S, (1 : ℂ)) = _; rw [hS_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hodd : (∑ k : OddBlockIdx N,
        (eligibleSet N (((2 * k.1 + 1 : ℤ) : ℝ) / 2) m).indicator (fun _ ↦ (-1 : ℂ)) q) =
      -(#(Finset.Icc L (R - 1)) : ℂ) := by
    simp only [Set.indicator_apply]
    rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1))
        (fun k : ℤ ↦ if q ∈ eligibleSet N (((2 * k + 1 : ℤ) : ℝ) / 2) m then (-1 : ℂ) else 0),
      ← Finset.sum_filter]
    have hfilt : ((Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)).filter fun k : ℤ ↦
        q ∈ eligibleSet N (((2 * k + 1 : ℤ) : ℝ) / 2) m) = Finset.Icc L (R - 1) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
      rw [eligibleSet_half_odd_eq_inter N m ⟨k, rfl⟩,
        show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1 - 1) / 2 = k by omega,
        Set.mem_inter_iff]; constructor
      · rintro ⟨⟨hk1, hk2⟩, ⟨hk1_mem, hk_mem⟩⟩
        have h1 : k ∈ Finset.Icc L R := by
          rw [← hS_eq, Finset.mem_filter]; exact ⟨Finset.mem_Icc.2 ⟨hk1, by omega⟩, hk_mem⟩
        have h2 : k + 1 ∈ Finset.Icc L R := by
          rw [← hS_eq, Finset.mem_filter]; exact ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hk1_mem⟩
        rw [Finset.mem_Icc] at h1 h2; omega
      · rintro ⟨hkL, hkR⟩
        have hk_mem : k ∈ S := by rw [hS_eq, Finset.mem_Icc]; exact ⟨hkL, by omega⟩
        have hk1_mem : k + 1 ∈ S := by rw [hS_eq, Finset.mem_Icc]; exact ⟨by omega, by omega⟩
        exact ⟨⟨by omega, by omega⟩,
          ⟨(Finset.mem_filter.1 hk1_mem).2, (Finset.mem_filter.1 hk_mem).2⟩⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [hsplit, heven, hodd, Int.card_Icc, Int.card_Icc]
  have hdiff : ((R + 1 - L).toNat : ℤ) + -((R - 1 + 1 - L).toNat : ℤ) = 1 := by
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; ring
  exact_mod_cast hdiff

/-- **Series expression for the subharmonic Koopman-Hill projection**: holds unconditionally on
`Jc` with no decay hypothesis. -/
theorem subharmonicKoopmanHill_eq_tsum {N n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) : subharmonicKoopmanHill N ω Jc t = 1 + ∑' m : ℕ+, ∑' q : ↥(subhEligibleSet N m),
      scalarFactor m ω t q.1 • fourierProd Jc q.1 := by
  rw [subharmonicKoopmanHill_eq_sum_colBlockEntry]
  simp_rw [colBlockEntry_subhHillQ_eq_tsum, smul_add, Finset.sum_add_distrib]
  have hconst : (∑ j : BlockIdx (2 * N), (-1 : ℂ) ^ j.1 • (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 := by
    rw [← Finset.sum_smul, sum_Icc_neg_one_zpow, one_smul]
  rw [hconst]; congr 1
  have hsum_j (j : BlockIdx (2 * N)) :=
    summable_subhSeries_of_subset ω Jc t (fun m ↦ eligibleSet N ((j.1 : ℝ) / 2) m)
      (fun m ↦ eligibleSet_half_subset_eligibleSet_two_mul_zero j)
  have hsmul_tsum (j : BlockIdx (2 * N)) :
      (-1 : ℂ) ^ j.1 • (∑' m : ℕ+, ∑' q : ↥(eligibleSet N ((j.1 : ℝ) / 2) m),
          scalarFactor m ω t q.1 • fourierProd Jc q.1) =
        ∑' m : ℕ+, (-1 : ℂ) ^ j.1 • ∑' q : ↥(eligibleSet N ((j.1 : ℝ) / 2) m),
          scalarFactor m ω t q.1 • fourierProd Jc q.1 :=
    (Summable.tsum_const_smul ((-1 : ℂ) ^ j.1) (hsum_j j)).symm
  simp_rw [hsmul_tsum]; rw [← Summable.tsum_finsetSum fun j _ ↦ (hsum_j j).const_smul _]
  refine tsum_congr fun m ↦ ?_; classical
  have hfin_subh : Finite ↥(subhEligibleSet N m) := ((finite_eligibleSet (2 * N) 0 m).subset
    (subhEligibleSet_subset_eligibleSet_two_mul_zero N m)).to_subtype
  cases nonempty_fintype ↥(subhEligibleSet N m)
  have hrew (j : BlockIdx (2 * N)) :
      ∑' q : ↥(eligibleSet N ((j.1 : ℝ) / 2) m), scalarFactor m ω t q.1 • fourierProd Jc q.1 =
        ∑ q : ↥(subhEligibleSet N m), if q.1 ∈ eligibleSet N ((j.1 : ℝ) / 2) m then
          scalarFactor m ω t q.1 • fourierProd Jc q.1 else 0 := by
    let ι : ↥(eligibleSet N ((j.1 : ℝ) / 2) m) → ↥(subhEligibleSet N m) :=
      fun q ↦ ⟨q.1, eligibleSet_half_subset_subhEligibleSet j q.2⟩
    have hinj : Function.Injective ι :=
      fun q₁ q₂ h ↦ Subtype.ext (by simpa [ι] using congrArg Subtype.val h)
    have hvan : Function.support (fun q : ↥(subhEligibleSet N m) ↦
        if q.1 ∈ eligibleSet N ((j.1 : ℝ) / 2) m then
          scalarFactor m ω t q.1 • fourierProd Jc q.1 else 0) ⊆ Set.range ι := by
      intro q hq; by_contra hnot
      exact hq (by rw [ite_eq_right_iff]; intro hm; exact absurd ⟨⟨q.1, hm⟩, Subtype.ext rfl⟩ hnot)
    exact ((tsum_congr fun q ↦ by dsimp [ι]; simp [q.2]).trans (hinj.tsum_eq hvan)).trans
      (tsum_fintype _)
  simp_rw [hrew, Finset.smul_sum]; rw [Finset.sum_comm, tsum_fintype]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hite (j : BlockIdx (2 * N)) : (-1 : ℂ) ^ j.1 •
      (if q.1 ∈ eligibleSet N ((j.1 : ℝ) / 2) m then
        scalarFactor m ω t q.1 • fourierProd Jc q.1 else 0) =
      ((eligibleSet N ((j.1 : ℝ) / 2) m).indicator (fun _ ↦ (-1 : ℂ) ^ j.1) q.1) •
        (scalarFactor m ω t q.1 • fourierProd Jc q.1) := by
    simp only [Set.indicator_apply]; split_ifs <;> simp
  simp_rw [hite, ← Finset.sum_smul, sum_neg_one_zpow_eligibleSet_eq_one q.2, one_smul]

end SubharmonicSeries

/-! ### Subharmonic error bound, convergence, and minimum truncation order -/

section SubharmonicErrorBound

/-- Every `q : Fin m → ℤ` with $\ell^1$-norm at most `2 * N` lies in `subhEligibleSet N m`. -/
theorem mem_subhEligibleSet_of_sum_natAbs_le {N m : ℕ} {q : Fin m → ℤ}
    (h : ∑ k : Fin m, (q k).natAbs ≤ 2 * N) : q ∈ subhEligibleSet N m := by
  rw [mem_subhEligibleSet]; intro v w _
  calc |∑ l ∈ Finset.Icc v w, q l| ≤ ∑ l ∈ Finset.Icc v w, |q l| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin m, |q l| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ abs_nonneg _)
    _ = ((∑ l : Fin m, (q l).natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun l _ ↦ Int.abs_eq_natAbs (q l)
    _ ≤ 2 * (N : ℤ) := by exact_mod_cast h

/-- Complement-series representation of the subharmonic Koopman-Hill truncation error. -/
theorem dysonSeriesLeft_sub_subharmonicKoopmanHill_eq_tsum (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {ω a b : ℝ} (ha : 0 < a) (hb : 0 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum (fun k : ℤ ↦
      Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t)) (N : ℕ) (t : ℝ) :
    TauCeti.dysonSeriesLeft J t - subharmonicKoopmanHill N ω Jc t =
      ∑' m : ℕ+, ∑' q : ↥(subhEligibleSet N m)ᶜ, scalarFactor m ω t q.1 • fourierProd Jc q.1 := by
  rw [subharmonicKoopmanHill_eq_tsum]
  exact dysonSeriesLeft_sub_tsum_subtype p ha hb hdecay hJ (fun m ↦ subhEligibleSet N m) t

/-- **Subharmonic Koopman-Hill error bound**: for `Real.log 2 < b`, the induced $p$-norm error is
at most `(2 * Real.exp (-b)) ^ (2 * N) * (Real.exp |4 * a * t| - 1)`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_subh_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {ω a b : ℝ} (ha : 0 < a) (hb : Real.log 2 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum (fun k : ℤ ↦
      Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t)) (N : ℕ) (t : ℝ) :
    ‖lpOp p (TauCeti.dysonSeriesLeft J t - subharmonicKoopmanHill N ω Jc t)‖ ≤
      (2 * Real.exp (-b)) ^ (2 * N) * (Real.exp |4 * a * t| - 1) := by
  have hb0 : 0 < b := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans hb
  rw [dysonSeriesLeft_sub_subharmonicKoopmanHill_eq_tsum p ha hb0 hdecay hJ N t]
  exact tsum_compl_rhombus_lpOp_le p ha hb hdecay (fun _ _ ↦ mem_subhEligibleSet_of_sum_natAbs_le) t

/-- **Convergence of the subharmonic Koopman-Hill projection** to `TauCeti.dysonSeriesLeft J t` as
`N → ∞` when `Real.log 2 < b`. -/
theorem tendsto_lpOp_dysonSeriesLeft_sub_subh (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {ω a b : ℝ} (ha : 0 < a) (hb : Real.log 2 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum (fun k : ℤ ↦
      Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t)) (t : ℝ) :
    Tendsto
      (fun N : ℕ ↦ lpOp p (TauCeti.dysonSeriesLeft J t - subharmonicKoopmanHill N ω Jc t))
      atTop (𝓝 0) := by
  have hr0 : 0 ≤ 2 * Real.exp (-b) := by positivity
  have hxb : 2 < Real.exp b := by simpa [Real.exp_log two_pos] using Real.exp_lt_exp.mpr hb
  have hr1 : 2 * Real.exp (-b) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos b)]; exact hxb
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop.2 fun K ↦ ⟨K, fun n hn ↦ by omega⟩
  have hlim : Tendsto (fun N : ℕ ↦ (2 * Real.exp (-b)) ^ (2 * N) * (Real.exp |4 * a * t| - 1))
      atTop (𝓝 0) := by simpa only [zero_mul, Function.comp_def] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp h2N).mul_const (Real.exp |4 * a * t| - 1)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun N ↦ norm_lpOp_dysonSeriesLeft_sub_subh_le p ha hb hdecay hJ N t) hlim)

/-- Minimum subharmonic truncation order $\tilde{N}^* = N^* / 2$. -/
noncomputable def subhOrderMin (a b t E_des : ℝ) : ℝ := directOrderMin a b t E_des / 2

/-- Definitional unfolding of `subhOrderMin`. -/
theorem subhOrderMin_def (a b t E_des : ℝ) :
    subhOrderMin a b t E_des = directOrderMin a b t E_des / 2 := rfl

/-- Explicit fractional form of `subhOrderMin`. -/
theorem subhOrderMin_eq_div (a b t E_des : ℝ) : subhOrderMin a b t E_des =
    (|4 * a * t| + Real.log (1 - Real.exp (-|4 * a * t|)) - Real.log E_des) /
      (2 * (b - Real.log 2)) := by
  rw [subhOrderMin_def, directOrderMin_def, div_div, mul_comm (b - Real.log 2) 2]

/-- **Guarded minimum truncation order guarantee**: for `t ≠ 0`, `0 < E_des`, and
`subhOrderMin a b t E_des ≤ N`, the subharmonic Koopman-Hill error is at most `E_des`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_subh_le_of_subhOrderMin_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {ω a b : ℝ} (ha : 0 < a) (hb : Real.log 2 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum (fun k : ℤ ↦
      Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t))
    {N : ℕ} {t E_des : ℝ} (ht : t ≠ 0) (hE : 0 < E_des)
    (hN : subhOrderMin a b t E_des ≤ (N : ℝ)) :
    ‖lpOp p (TauCeti.dysonSeriesLeft J t - subharmonicKoopmanHill N ω Jc t)‖ ≤ E_des := by
  have h2N : directOrderMin a b t E_des ≤ ((2 * N : ℕ) : ℝ) := by
    rw [subhOrderMin_def, div_le_iff₀ two_pos] at hN; push_cast; linarith
  exact (norm_lpOp_dysonSeriesLeft_sub_subh_le p ha hb hdecay hJ N t).trans
    (rhombus_bound_le_of_directOrderMin_le ha hb ht hE h2N)

/-- At `t = 0`, the subharmonic Koopman-Hill truncation error vanishes identically. -/
theorem dysonSeriesLeft_sub_subh_zero {n : ℕ} (N : ℕ) (ω : ℝ)
    (J : ℝ → Matrix (Fin n) (Fin n) ℂ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.dysonSeriesLeft J 0 - subharmonicKoopmanHill N ω Jc 0 = 0 := by
  rw [TauCeti.dysonSeriesLeft_zero, subharmonicKoopmanHill_zero, sub_self]

/-- At `t = 0`, any `0 ≤ E_des` holds for every truncation order `N : ℕ`. -/
theorem norm_lpOp_dysonSeriesLeft_sub_subh_zero_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (N : ℕ) (ω : ℝ) (J : ℝ → Matrix (Fin n) (Fin n) ℂ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    {E_des : ℝ} (hE : 0 ≤ E_des) :
    ‖lpOp p (TauCeti.dysonSeriesLeft J 0 - subharmonicKoopmanHill N ω Jc 0)‖ ≤ E_des := by
  rw [dysonSeriesLeft_sub_subh_zero, lpOp_zero, norm_zero]; exact hE

end SubharmonicErrorBound

end Papers.arxiv_2503_21318
