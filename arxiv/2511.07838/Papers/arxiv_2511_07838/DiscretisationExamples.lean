module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.LowRegularityScheme
public import Papers.arxiv_2511_07838.DominantExamples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic NLS Discretisation Examples (`discretisation_int`)

Formalizes Section 5 Example `discretisation_int` (`arXiv:2511.07838`) under standard Lean axioms,
covering both the order-1 cubic NLS corolla $T_1$ and the order-2 cubic NLS tree $T_3$ at scheme
order $r = 2$, together with a genuine-carrier counterexample documenting the off-by-one mismatch
between the printed threshold `\eqref{cond_split}` in Definition `adaptative_splitting` and the
$r_{T_3} = 0$ computations of Part 2.

## Main declarations

- `nlsDiscT1`, `treeOrd_nlsCorolla`, `reducedDeltaBCK_nlsCorolla`: order and reduced BCK coproduct
  of the cubic NLS corolla.
- `adaptApproxTreeOsc_nlsDiscT1_eq_sum`, `adaptPsiVal_nlsDiscT1_two_zero`,
  `adaptApproxTreeOsc_nlsDiscT1_closed`, `adaptLocalErrConst_nlsDiscT1`,
  `norm_treeOsc_sub_adaptApproxTreeOsc_nlsDiscT1_le`,
  `norm_treeOsc_sub_adaptApproxTreeOsc_nlsDiscT1_le_sharp`: Part 1 of Example `discretisation_int`
  (closed-form low-regularity scheme and local error bound for $T_1$ at $n = 2, r = 2$).
- `treeOrd_nlsExT1`, `treeOrd_nlsExT2`, `treeOrd_nlsExT3`, `reducedDeltaBCK_nlsExT3`,
  `freqDeg_treePhase_nlsExT1`, `freqDeg_treePhase_nlsExT2`: combinatorial invariants, reduced
  coproduct, and phase degrees for $T_1, T_2, T_3$ in Part 2.
- `discretisation_int_printed_cond_split_counterexample`: genuine-carrier counterexample showing
  that under the printed threshold `(r + ℓ + 1 - m_ℓ) deg ≤ n` at `(n, r) = (2, 0)`, the dominant
  phases of $T_1, T_2$ do not vanish and `adaptApproxTreeOsc 2 0 ... 2 nlsExT3` differs from
  $-t^2/2$, and that for $m = 0$ on $T_2 T_1$ the threshold fails even with remainder order
  `r + ℓ - m_ℓ`.
- `adaptWordDom_nlsExT1_remOrder`, `adaptWordDom_nlsExT2_remOrder`,
  `adaptWordDom_nlsExT2T1_remOrder`, `approxTreeOsc_nlsExT3_two_remOrder`: Part 2 under the true
  Taylor-remainder threshold `(r + ℓ - m_ℓ) deg ≤ 2` (`adaptWordDom 2 (r - 1) 0`), recovering
  $(\Pi^{2,2} T_3)(t) = -t^2 / 2$.
- `adaptWordDom_nlsExT1_four`, `adaptWordDom_nlsExT2_four`, `adaptWordDom_nlsExT2T1_four`,
  `adaptApproxTreeOsc_nlsExT3_two_four`: Part 2 under the literal `adaptApproxTreeOsc` at its
  exact full-Taylor threshold $n = 4$, likewise recovering $(\Pi^{4,2} T_3)(t) = -t^2 / 2$.

## Source correspondence

- Example `discretisation_int`, Part 1 (`arXiv:2511.07838`, Section 5): `nlsDiscT1`,
  `treeOrd_nlsCorolla`, `reducedDeltaBCK_nlsCorolla`, `adaptApproxTreeOsc_nlsDiscT1_eq_sum`,
  `adaptPsiVal_nlsDiscT1_two_zero`, `adaptApproxTreeOsc_nlsDiscT1_closed`,
  `adaptLocalErrConst_nlsDiscT1`, `norm_treeOsc_sub_adaptApproxTreeOsc_nlsDiscT1_le`,
  `norm_treeOsc_sub_adaptApproxTreeOsc_nlsDiscT1_le_sharp`. Part 1 prints
  $\tilde{\Delta}_{\mathrm{BCK}} T_1 = T_1 \otimes \mathbf{1}$ (repeating the Corollary
  `main_corollary` typo), whereas the subsequent step uses $\mathbf{1} \otimes T_1$.
- Example `discretisation_int`, Part 2 (`arXiv:2511.07838`, Section 5): `treeOrd_nlsExT3`,
  `reducedDeltaBCK_nlsExT3`, `freqDeg_treePhase_nlsExT1`, `freqDeg_treePhase_nlsExT2`,
  `discretisation_int_printed_cond_split_counterexample`, `approxTreeOsc_nlsExT3_two_remOrder`,
  `adaptApproxTreeOsc_nlsExT3_two_four`. Part 2 asserts
  $\mathscr{F}^{2,0}_{\mathrm{dom}}(T_1, 0) = \mathscr{F}^{2,0}_{\mathrm{dom}}(T_2, 0) = 0$
  citing $\deg(\mathscr{F}(T_i)) = 2 \le 2$, which uses the Taylor-remainder factor
  $r + \ell - m_\ell$ (giving $1 \cdot 2 \le 2$) rather than the printed factor
  $r + \ell + 1 - m_\ell$ in `\eqref{cond_split}` (giving $2 \cdot 2 = 4 > 2$). Moreover, for
  $m = 0$ on $T_2 T_1$, both factors exceed $n = 2$ (only $m \in \{1, 2\}$ satisfies the
  remainder-order bound, and only $m = 1$ enters the state of $\Psi^{n,0}$); the same line also
  prints $+\mathscr{F}^{2,0}_{\mathrm{low}}(T_1, 0)$ in place of
  $+\mathscr{F}^{2,0}_{\mathrm{dom}}(T_1, 0)$. See `Papers/arxiv_2511_07838/README.md`
  (`## Formalization Notes`) for full documentation of both discrepancies.
-/

public section

namespace Papers.arxiv_2511_07838

open scoped TensorProduct

/-! ### 0. Local helpers for `ExpPoly` kernel, `psiExpPoly`, and `symFreqDot` -/

private lemma expPoly_coeff_derivExpPoly (f : ExpPoly) (m : ℕ) (ω : ℝ) :
    (derivExpPoly f).coeff (m, ω) =
      f.coeff (m, ω) * (Complex.I * (ω : ℂ)) + f.coeff (m + 1, ω) * ((m + 1 : ℕ) : ℂ) := by
  classical
  have hf : f = ∑ p ∈ f.coeff.support, AddMonoidAlgebra.single p (f.coeff p) := by
    apply AddMonoidAlgebra.coeff_injective
    rw [AddMonoidAlgebra.coeff_sum]
    conv_lhs => rw [← Finsupp.sum_single f.coeff]
    simp [Finsupp.sum]
  conv_lhs => rw [hf]
  rw [map_sum, AddMonoidAlgebra.coeff_sum]
  change (Finsupp.applyAddHom (m, ω)) _ = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply]
  have hterm : ∀ p : ℕ × ℝ,
      (derivExpPoly (AddMonoidAlgebra.single p (f.coeff p))).coeff (m, ω) =
        (if p = (m, ω) then f.coeff p * (Complex.I * (ω : ℂ)) else 0) +
        (if p = (m + 1, ω) then f.coeff p * ((m + 1 : ℕ) : ℂ) else 0) := by
    rintro ⟨k, ω'⟩
    cases k with
    | zero =>
      rw [derivExpPoly_single_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right (by simp : ((0 : ℕ), ω') ≠ (m + 1, ω)), add_zero]
      by_cases h : (0, ω') = (m, ω)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · rw [ite_eq_right h, ite_eq_right h]
    | succ k =>
      rw [derivExpPoly_single_succ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, Finsupp.single_apply, add_comm]
      congr 1
      · by_cases h : (k + 1, ω') = (m, ω)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
        · rw [ite_eq_right h, ite_eq_right h]
      · by_cases h : (k + 1, ω') = (m + 1, ω)
        · rcases Prod.mk.inj h with ⟨hk, rfl⟩
          have hk' : k = m := Nat.succ.inj hk
          subst hk'; simp
        · have h' : (k, ω') ≠ (m, ω) := fun heq ↦ h <| by
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
          rw [ite_eq_right h', ite_eq_right h]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · by_cases hm : (m, ω) ∈ f.coeff.support
    · rw [Finset.sum_ite_eq' _ (m, ω), ite_eq_left hm]
    · rw [Finset.sum_ite_eq' _ (m, ω), ite_eq_right hm,
        Finsupp.notMem_support_iff.mp hm, zero_mul]
  · by_cases hm : (m + 1, ω) ∈ f.coeff.support
    · rw [Finset.sum_ite_eq' _ (m + 1, ω), ite_eq_left hm]
    · rw [Finset.sum_ite_eq' _ (m + 1, ω), ite_eq_right hm,
        Finsupp.notMem_support_iff.mp hm, zero_mul]

private lemma eq_smul_expBasis_zero_of_derivExpPoly_eq_zero {f : ExpPoly}
    (hf : derivExpPoly f = 0) : f = (evalExpPoly 0 f) • expBasis 0 0 := by
  classical
  have hzero : ∀ p : ℕ × ℝ, p ≠ (0, 0) → f.coeff p = 0 := by
    rintro ⟨m, ω⟩ hp
    by_cases hω : ω = 0
    · subst hω
      cases m with
      | zero => exact absurd rfl hp
      | succ m =>
        have hc := congrArg (fun g : ExpPoly ↦ g.coeff (m, 0)) hf
        rw [expPoly_coeff_derivExpPoly] at hc
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
          Complex.ofReal_zero, mul_zero, zero_add, mul_eq_zero] at hc
        exact hc.resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
    · have hdesc : ∀ k : ℕ, (∀ j, k ≤ j → f.coeff (j, ω) = 0) →
          ∀ j, j ≤ k → f.coeff (j, ω) = 0 := fun k ↦ by
        induction k with
        | zero => intro h j hj; exact h j (Nat.zero_le j)
        | succ k ih =>
          intro h j hj
          have hk : f.coeff (k, ω) = 0 := by
            have hc := congrArg (fun g : ExpPoly ↦ g.coeff (k, ω)) hf
            rw [expPoly_coeff_derivExpPoly, h (k + 1) le_rfl, zero_mul, add_zero] at hc
            have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
              mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
            simpa [hIω] using hc
          rcases eq_or_lt_of_le hj with rfl | hlt
          · exact h (k + 1) le_rfl
          · exact ih (fun i hi ↦ (eq_or_lt_of_le hi).elim (fun e ↦ e ▸ hk) (h i)) j
              (Nat.lt_succ_iff.mp hlt)
      let M := f.coeff.support.sup Prod.fst + 1
      have hhi : ∀ j, M ≤ j → f.coeff (j, ω) = 0 := fun j hj ↦
        Finsupp.notMem_support_iff.mp fun hmem ↦ by
          have := Finset.le_sup (f := Prod.fst) hmem; omega
      exact (le_total m M).elim (hdesc M hhi m) (hhi m)
  have hf_eq : f = (f.coeff (0, 0)) • expBasis 0 0 := by
    apply AddMonoidAlgebra.coeff_injective; ext p
    rw [expBasis_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hp : p = (0, 0)
    · subst hp; simp
    · rw [ite_eq_right (Ne.symm hp), hzero p hp]
  have hev : evalExpPoly 0 f = f.coeff (0, 0) := by conv_lhs => rw [hf_eq]; simp
  rw [hev]; exact hf_eq

private lemma psiExpPoly_zero_true_eq_sub {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (μ : EdgeParity → SymFreq ι → ℂ)
    (r : ℕ) (w : Word ι) :
    psiExpPoly domSplit lowSplit μ r 0 true w =
      psiExpPoly domSplit lowSplit μ r 0 false w -
        (psiVal domSplit lowSplit μ r 0 false w 0) • expBasis 0 0 := by
  have h := eq_smul_expBasis_zero_of_derivExpPoly_eq_zero (by
    rw [map_sub, derivExpPoly_psiExpPoly_indep_a, sub_self] :
      derivExpPoly (psiExpPoly domSplit lowSplit μ r 0 true w -
        psiExpPoly domSplit lowSplit μ r 0 false w) = 0)
  rw [map_sub, ← psiVal_def, ← psiVal_def, psiVal_zero_true_at_zero, zero_sub, neg_smul] at h
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    congrArg (· + psiExpPoly domSplit lowSplit μ r 0 false w) h

private lemma psiExpPoly_cons_false_unit {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) (hdomNil : domSplit [] [] = 0)
    (r m : ℕ) (T : DecTree ι) (w : Word ι) :
    psiExpPoly domSplit lowSplit (fun _ _ ↦ 1) r m false (T :: w) =
      psiStateToExpPoly domSplit (T :: w) m false
        (psiState domSplit lowSplit (fun _ _ ↦ 1) r (T :: w)) := by
  have h := (psiIntermExpPoly_cons_cons (fun _ ↦ 0) domSplit lowSplit (fun _ _ ↦ 1) r m T T w
    ).symm.trans (psiIntermExpPoly_cons_eq (fun _ ↦ 0) domSplit lowSplit (fun _ _ ↦ 1)
      hdomNil r m T (T :: w))
  simp only [mul_one, expBasis_zero_zero, one_mul] at h
  simpa only [inv_smul_smul₀ Complex.I_ne_zero] using congrArg (Complex.I⁻¹ • ·) h

private lemma fin3_eq_vec {α : Type*} (κ : Fin 3 → α) : ![κ 0, κ 1, κ 2] = κ := by
  ext i; fin_cases i <;> rfl

private lemma symFreqDot_neg_left {ι : Type*} (d : ℕ) (ℓ₁ ℓ₂ : SymFreq ι) :
    symFreqDot d (-ℓ₁) ℓ₂ = -symFreqDot d ℓ₁ ℓ₂ := by
  simp [symFreqDot_def, Finset.sum_neg_distrib]

private lemma symFreqDot_neg_right {ι : Type*} (d : ℕ) (ℓ₁ ℓ₂ : SymFreq ι) :
    symFreqDot d ℓ₁ (-ℓ₂) = -symFreqDot d ℓ₁ ℓ₂ := by
  rw [symFreqDot_comm, symFreqDot_neg_left, symFreqDot_comm]

private lemma nls_phase_identity_gen {ι : Type*} (d : ℕ) (a b c : SymFreq ι) :
    symFreqPow d 2 (-a + b + c) + symFreqPow d 2 a - symFreqPow d 2 b - symFreqPow d 2 c =
      MvPolynomial.C 2 * symFreqPow d 2 a +
        (-MvPolynomial.C 2 * symFreqDot d a (b + c) + MvPolynomial.C 2 * symFreqDot d b c) := by
  simp only [symFreqPow_def, symFreqDot_def, symFreqCoord_add, symFreqCoord_neg,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_ofNat]; ring

/-! ### 1. Part 1: Cubic NLS corolla $T_1$ with $n = 2$, $r = 2$ -/

/-- Order-1 cubic NLS corolla $T_1$ on `Fin 3` from Part 1 of Example `discretisation_int`. -/
noncomputable def nlsDiscT1 : DecTree (Fin 3) :=
  nlsCorolla (symVar 0) (symVar 1) (symVar 2)

theorem nlsDiscT1_def : nlsDiscT1 = nlsCorolla (symVar 0) (symVar 1) (symVar 2) := by rfl

/-- Any cubic NLS corolla has tree order $1$ ($|T_1|_{\mathrm{ord}} = 1$). -/
theorem treeOrd_nlsCorolla {ι : Type*} (k₁ k₂ k₃ : SymFreq ι) :
    treeOrd (nlsCorolla k₁ k₂ k₃) = 1 :=
  (isLetter_nlsCorolla k₁ k₂ k₃).treeOrd_eq_one

/-- Corrected reduced BCK coproduct on any cubic NLS corolla:
$\tilde{\Delta}_{\mathrm{BCK}} T_1 = \mathbf{1} \otimes T_1$.
(Line 4008 of `arXiv:2511.07838` prints $T_1 \otimes \mathbf{1}$, repeating the Corollary
`main_corollary` typo, while line 4012 uses $\mathbf{1} \otimes T_1$.) -/
theorem reducedDeltaBCK_nlsCorolla {ι : Type*} (k₁ k₂ k₃ : SymFreq ι) :
    reducedDeltaBCK (treeBasis (nlsCorolla k₁ k₂ k₃)) =
      (1 : ForestAlg ι) ⊗ₜ[ℂ] treeBasis (nlsCorolla k₁ k₂ k₃) := by
  rw [reducedDeltaBCK_apply, deltaBCK_nlsCorolla]; abel

/-- Unconditional normal-form expansion of $(\Pi^{2,2} T_1)(t)$ matching Example
`discretisation_int` (lines 4014–4015):
$(\Pi^{2,2} T_1)(t) = \Psi^{2,1}_{0,1}([T_1])(t) + \Psi^{2,1}_{1,0}([T_1])(t) +
\Psi^{2,1}_{2,0}([T_1])(t)$. -/
theorem adaptApproxTreeOsc_nlsDiscT1_eq_sum {d : ℕ} (κ : Fin 3 → Fin d → ℤ) (t : ℝ) :
    adaptApproxTreeOsc 2 0 (dispBasePoly (nlsDispersion d)) κ (fun _ _ ↦ 1) 2 nlsDiscT1 t =
      adaptPsiVal 2 1 0 (dispBasePoly (nlsDispersion d)) κ (fun _ _ ↦ 1) 0 true [nlsDiscT1] t +
        adaptPsiVal 2 1 0 (dispBasePoly (nlsDispersion d)) κ (fun _ _ ↦ 1) 1 false [nlsDiscT1] t +
        adaptPsiVal 2 1 0 (dispBasePoly (nlsDispersion d)) κ (fun _ _ ↦ 1) 2 false
          [nlsDiscT1] t := by
  have ht2 : nlsDiscT1.rootLabel.1 = .t2 := by simp [nlsDiscT1_def, nlsCorolla_def, plantT2_def]
  have hord : treeOrd nlsDiscT1 = 1 := by rw [nlsDiscT1_def]; exact treeOrd_nlsCorolla _ _ _
  have harbo : arbo (treeBasis nlsDiscT1) = wordBasis [nlsDiscT1] := by
    rw [nlsDiscT1_def]; exact arbo_nlsCorolla _ _ _
  have hred : reducedDeltaBCK (treeBasis nlsDiscT1) =
      (1 : ForestAlg (Fin 3)) ⊗ₜ[ℂ] treeBasis nlsDiscT1 := by
    rw [nlsDiscT1_def]; exact reducedDeltaBCK_nlsCorolla _ _ _
  rw [adaptApproxTreeOsc_def, approxTreeOsc_t2_eq _ _ _ _ ht2 (by omega)]
  simp only [hord, Nat.reduceSub, Nat.cast_one, harbo, hred, LinearMap.lTensor_tmul,
    psiValLin_wordBasis, ← forestBasis_zero, evalForestWordPair_tmul, liftForestLin_forestBasis,
    approxForestOscExp_zero, ← expBasis_zero_zero, truncExpPoly_expBasis, Nat.zero_le, ↓reduceIte,
    evalExpPoly_expBasis, pow_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one,
    one_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, adaptPsiVal_def]
  ring

private lemma adaptWordDom_nlsDiscT1_one {d : ℕ} (hd : 0 < d) :
    adaptWordDom 2 1 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsDiscT1] [0] =
      MvPolynomial.C 2 * symFreqPow d 2 (symVar 0) := by
  classical
  have hph : treePhase (dispBasePoly (nlsDispersion d)) nlsDiscT1 = nlsCorollaPhase d := by
    rw [nlsDiscT1_def, treePhase_nlsCorolla, nlsCorollaPhase_def]
  rw [adaptWordDom_cons, ite_eq_right (by
    rw [adaptSplitCond_singleton_iff, hph, freqDeg_nlsCorollaPhase hd]; norm_num),
    List.tail_cons, adaptWordDom_nil, add_zero, hph, projDom_nlsCorollaPhase hd]

private lemma adaptiveDomEval_nlsDiscT1_one {d : ℕ} (hd : 0 < d) (κ : Fin 3 → Fin d → ℤ) :
    adaptiveDomEval 2 1 0 (dispBasePoly (nlsDispersion d)) κ [nlsDiscT1] [0] =
      nlsDomPhase (κ 0) := by
  rw [adaptiveDomEval_def, adaptWordDom_nlsDiscT1_one hd, ← nlsCorollaDomPhase_def]
  conv_lhs => rw [← fin3_eq_vec κ]
  exact evalFreqPoly_nlsCorollaDomPhase (κ 0) (κ 1) (κ 2)

private lemma adaptiveLowEval_nlsDiscT1_one {d : ℕ} (hd : 0 < d) (κ : Fin 3 → Fin d → ℤ) :
    adaptiveLowEval 2 1 0 (dispBasePoly (nlsDispersion d)) κ [nlsDiscT1] [0] =
      nlsLowPhase (κ 0) (κ 1) (κ 2) := by
  have hsum := adaptiveDomEval_add_adaptiveLowEval 2 1 0 (dispBasePoly (nlsDispersion d))
    κ nlsDiscT1 [] 0 []
  have hph : evalFreqPoly κ (treePhase (dispBasePoly (nlsDispersion d)) nlsDiscT1) =
      nlsDomPhase (κ 0) + nlsLowPhase (κ 0) (κ 1) (κ 2) := by
    rw [nlsDiscT1_def, treePhase_nlsCorolla, ← nlsCorollaPhase_def]
    conv_lhs => rw [← fin3_eq_vec κ]
    rw [evalFreqPoly_nlsCorollaPhase, nlsPhase_eq_dom_add_low]
  rw [adaptiveDomEval_nil, add_zero, adaptiveDomEval_nlsDiscT1_one hd, hph] at hsum
  linarith

/-- Vanishing of the degree-2 term $\Psi^{2,1}_{2,0}([T_1])(t) = 0$ in Example `discretisation_int`
(line 4030) whenever $d > 0$ and the dominant phase $2 k_1^2$ is nonzero. -/
theorem adaptPsiVal_nlsDiscT1_two_zero {d : ℕ} (hd : 0 < d) {κ : Fin 3 → Fin d → ℤ}
    (hdom : 2 * freqVecPow 2 (κ 0) ≠ 0) (t : ℝ) :
    adaptPsiVal 2 1 0 (dispBasePoly (nlsDispersion d)) κ (fun _ _ ↦ 1) 2 false [nlsDiscT1] t =
      0 := by
  have hd_ne : adaptiveDomEval 2 1 0 (dispBasePoly (nlsDispersion d)) κ [nlsDiscT1] [0] ≠ 0 := by
    rw [adaptiveDomEval_nlsDiscT1_one hd κ, nlsDomPhase_def]; exact hdom
  rw [adaptPsiVal_def, Nat.cast_one, psiVal_def,
    psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil 2 1 0 _ _ []), psiState_cons, psiState_nil,
    Finsupp.sum_single_index (by simp),
    psiStepBasis_of_le _ _ _ (by simp : 0 ≤ 1 + ([] : Word (Fin 3)).length)]
  simp only [List.length_nil, add_zero, Nat.sub_zero, Nat.reduceAdd, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  rw [ite_eq_right hd_ne, ite_eq_right hd_ne]
  simp [psiStateToExpPoly_single]

/-- Closed-form low-regularity approximation $(\Pi^{2,2} T_1)(t)$ in Example `discretisation_int`
(lines 4025–4026) under nonzero dominant phase $2 k_1^2 \neq 0$. -/
theorem adaptApproxTreeOsc_nlsDiscT1_closed {d : ℕ} (hd : 0 < d) {κ : Fin 3 → Fin d → ℤ}
    (hdom : 2 * freqVecPow 2 (κ 0) ≠ 0) (t : ℝ) :
    adaptApproxTreeOsc 2 0 (dispBasePoly (nlsDispersion d)) κ (fun _ _ ↦ 1) 2 nlsDiscT1 t =
      (-Complex.I * (1 / (Complex.I * (nlsDomPhase (κ 0) : ℂ)) -
        (Complex.I * (nlsLowPhase (κ 0) (κ 1) (κ 2) : ℂ)) /
          (Complex.I ^ 2 * (nlsDomPhase (κ 0) : ℂ) ^ 2))) *
        (Complex.exp (Complex.I * (t : ℂ) * (nlsDomPhase (κ 0) : ℂ)) - 1) +
      -Complex.I ^ 2 * (t : ℂ) *
        ((nlsLowPhase (κ 0) (κ 1) (κ 2) : ℂ) / (Complex.I * (nlsDomPhase (κ 0) : ℂ))) *
        Complex.exp (Complex.I * (t : ℂ) * (nlsDomPhase (κ 0) : ℂ)) := by
  have hdom' : nlsDomPhase (κ 0) ≠ 0 := by rwa [nlsDomPhase_def]
  rw [adaptApproxTreeOsc_nlsDiscT1_eq_sum, adaptPsiVal_nlsDiscT1_two_zero hd hdom, add_zero]
  conv_lhs => rw [← fin3_eq_vec κ, nlsDiscT1_def]
  exact congrArg₂ (· + ·)
    (ex_psi_zero_one hd (by norm_num : 2 < 6) hdom' t)
    (ex_psi_one_zero hd (by norm_num : 2 < 6) hdom' t)

/-- Exact evaluation of the Theorem `main_theorem` local-error constant on $T_1$ at
$(n, r) = (2, 2)$: $E^{2,2}(T_1) = \tfrac{1}{2} |\mathscr{F}^{2,1}_{\mathrm{low}}(T_1, 0)|^2$
(matching line 4039). -/
theorem adaptLocalErrConst_nlsDiscT1 {d : ℕ} (hd : 0 < d) (κ : Fin 3 → Fin d → ℤ) (Tmax : ℝ) :
    adaptLocalErrConst 2 0 (dispBasePoly (nlsDispersion d)) κ (fun _ _ ↦ 1) Tmax 2 nlsDiscT1 =
      |nlsLowPhase (κ 0) (κ 1) (κ 2)| ^ 2 / 2 := by
  have ht2 : nlsDiscT1.rootLabel.1 = .t2 := by simp [nlsDiscT1_def, nlsCorolla_def, plantT2_def]
  have hord : treeOrd nlsDiscT1 = 1 := by rw [nlsDiscT1_def]; exact treeOrd_nlsCorolla _ _ _
  have hlow := adaptiveLowEval_nlsDiscT1_one hd κ
  have harbo1 : arboOrd 1 (treeBasis nlsDiscT1) = wordBasis [nlsDiscT1] := by
    rw [treeBasis_def, arboOrd_eq_ite, forestOrd_singleton, hord, ite_eq_left rfl, ← treeBasis_def,
      nlsDiscT1_def, arbo_nlsCorolla]
  have harbo1_one : arboOrd 1 (1 : ForestAlg (Fin 3)) = 0 := by
    rw [← forestBasis_zero, arboOrd_eq_ite, forestOrd_zero, ite_eq_right (by omega)]
  have hd1 : LinearMap.lTensor (ForestAlg (Fin 3)) (arboOrd 1) (deltaBCK (treeBasis nlsDiscT1)) =
      forestBasis (0 : Forest (Fin 3)) ⊗ₜ[ℂ] wordBasis [nlsDiscT1] := by
    rw [nlsDiscT1_def, deltaBCK_nlsCorolla, map_add, LinearMap.lTensor_tmul,
      LinearMap.lTensor_tmul, ← nlsDiscT1_def, harbo1_one, harbo1, TensorProduct.tmul_zero,
      zero_add, forestBasis_zero]
  have hred : LinearMap.lTensor (ForestAlg (Fin 3)) arbo (reducedDeltaBCK (treeBasis nlsDiscT1)) =
      forestBasis (0 : Forest (Fin 3)) ⊗ₜ[ℂ] wordBasis [nlsDiscT1] := by
    rw [nlsDiscT1_def, reducedDeltaBCK_nlsCorolla, LinearMap.lTensor_tmul, arbo_nlsCorolla,
      forestBasis_zero]
  have hIco : Finset.Ico 1 (1 + 1) = ({1} : Finset ℕ) := by decide
  have htail : ∀ m : ℕ, truncTailNormOn Tmax (2 - m) (1 : ExpPoly) = 0 := fun m ↦ by
    rw [truncTailNormOn_def, ← expBasis_zero_zero, expBasis_def, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)]
    simp
  rw [adaptLocalErrConst_def, localErrConst_t2_eq _ _ _ _ Tmax ht2 (by omega), hord, hIco,
    Finset.sum_singleton, taylorPhiStepRemBound_def, hd1, hred, forestWordToFinsupp_tmul,
    Finsupp.sum_single_index (by simp)]
  have hsum0 :
      (∑ m ∈ Finset.range 3,
        (Finsupp.single ((0 : Forest (Fin 3)), [nlsDiscT1]) (1 : ℂ)).sum fun q c ↦
          ‖c‖ * (localErrConstForest (fun o k ↦ evalFreqPoly κ (edgePoly
              (dispBasePoly (nlsDispersion d)) o k))
            (fun r' ↦ adaptiveDomEval 2 (r' : ℤ) 0 (dispBasePoly (nlsDispersion d)) κ)
            (fun r' ↦ adaptiveLowEval 2 (r' : ℤ) 0 (dispBasePoly (nlsDispersion d)) κ)
            (fun _ _ ↦ 1) Tmax (2 - m) q.1 +
          truncTailNormOn Tmax (2 - m)
            (approxForestOscExp (fun o k ↦ evalFreqPoly κ (edgePoly
              (dispBasePoly (nlsDispersion d)) o k))
              (fun r' ↦ adaptiveDomEval 2 (r' : ℤ) 0 (dispBasePoly (nlsDispersion d)) κ)
              (fun r' ↦ adaptiveLowEval 2 (r' : ℤ) 0 (dispBasePoly (nlsDispersion d)) κ)
              (fun _ _ ↦ 1) (2 - m) q.1)) *
          psiValCoeffBound (adaptiveDomEval 2 ((2 - 1 : ℕ) : ℤ) 0
              (dispBasePoly (nlsDispersion d)) κ)
            (adaptiveLowEval 2 ((2 - 1 : ℕ) : ℤ) 0 (dispBasePoly (nlsDispersion d)) κ)
            (fun _ _ ↦ 1) (2 - 1) m q.2) = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      rw [Finsupp.sum_single_index (by simp), localErrConstForest_def, approxForestOscExp_zero,
        htail m]
      simp
  rw [hsum0, add_zero, show (2 - 1 : ℕ) = 1 from rfl, Nat.cast_one, norm_one, one_mul,
    forestDAlpha_zero, one_mul, psiRemBoundWord_cons, psiRemBound_nil, hlow]
  simp [Nat.factorial]

/-- Local error bound for $T_1$ from Theorem `main_theorem`
(`norm_treeOsc_sub_adaptApproxTreeOsc_le`), matching line 4039 of `arXiv:2511.07838`. -/
theorem norm_treeOsc_sub_adaptApproxTreeOsc_nlsDiscT1_le {d : ℕ} (hd : 0 < d)
    (κ : Fin 3 → Fin d → ℤ) (t : ℝ) :
    ‖treeOsc (fun o k ↦ evalFreqPoly κ (edgePoly (dispBasePoly (nlsDispersion d)) o k))
        (fun _ _ ↦ 1) nlsDiscT1 t -
      adaptApproxTreeOsc 2 0 (dispBasePoly (nlsDispersion d)) κ (fun _ _ ↦ 1) 2 nlsDiscT1 t‖ ≤
      |t| ^ 3 * (|nlsLowPhase (κ 0) (κ 1) (κ 2)| ^ 2 / 2) := by
  have halt : IsAlternatingTree nlsDiscT1 := (isLetter_nlsCorolla _ _ _).isAlternatingTree
  have h := norm_treeOsc_sub_adaptApproxTreeOsc_le 2 0 (dispBasePoly (nlsDispersion d)) κ
    (fun _ _ ↦ 1) (abs_nonneg t) 2 halt (le_refl |t|)
  rwa [adaptLocalErrConst_nlsDiscT1 hd κ |t|] at h

/-- Sharp local error bound for $T_1$ combining `adaptApproxTreeOsc_nlsDiscT1_eq_sum` with
`ex_psi_approx_bound`:
$\|(\Pi T_1)(t) - (\Pi^{2,2} T_1)(t)\| \le
\tfrac{|t|^3}{6} |\mathscr{F}^{2,1}_{\mathrm{low}}(T_1, 0)|^2$. -/
theorem norm_treeOsc_sub_adaptApproxTreeOsc_nlsDiscT1_le_sharp {d : ℕ} (hd : 0 < d)
    {κ : Fin 3 → Fin d → ℤ} (hdom : 2 * freqVecPow 2 (κ 0) ≠ 0) (t : ℝ) :
    ‖treeOsc (fun o k ↦ evalFreqPoly κ (edgePoly (dispBasePoly (nlsDispersion d)) o k))
        (fun _ _ ↦ 1) nlsDiscT1 t -
      adaptApproxTreeOsc 2 0 (dispBasePoly (nlsDispersion d)) κ (fun _ _ ↦ 1) 2 nlsDiscT1 t‖ ≤
      |t| ^ 3 / 6 * |nlsLowPhase (κ 0) (κ 1) (κ 2)| ^ 2 := by
  have hdom' : nlsDomPhase (κ 0) ≠ 0 := by rwa [nlsDomPhase_def]
  rw [adaptApproxTreeOsc_nlsDiscT1_eq_sum, adaptPsiVal_nlsDiscT1_two_zero hd hdom, add_zero]
  conv_lhs => rw [← fin3_eq_vec κ, nlsDiscT1_def]
  exact ex_psi_approx_bound hd (by norm_num : 2 < 6) hdom' t

/-! ### 2. Part 2: Order-2 cubic NLS tree $T_3$ (`nlsExT1`, `nlsExT2`, `nlsExT3`) -/

/-- The root corolla $T_1$ of Part 2 has order $1$. -/
theorem treeOrd_nlsExT1 : treeOrd nlsExT1 = 1 := by
  rw [nlsExT1_def]; exact treeOrd_nlsCorolla _ _ _

/-- The inner corolla $T_2$ of Part 2 has order $1$. -/
theorem treeOrd_nlsExT2 : treeOrd nlsExT2 = 1 := by
  rw [nlsExT2_def]; exact treeOrd_nlsCorolla _ _ _

/-- The depth-2 tree $T_3$ of Part 2 has order $2$ ($r_{T_3} = 2 - |T_3|_{\mathrm{ord}} = 0$). -/
theorem treeOrd_nlsExT3 : treeOrd nlsExT3 = 2 := by
  rw [nlsExT3_def, plantT2_def, treeOrd_plant, forestOrd_def]
  simp [Multiset.insert_eq_cons, treeOrd_leaf, plantT1_def, treeOrd_plant, forestOrd_def,
    treeOrd_nlsExT2]

/-- Reduced BCK coproduct of $T_3$ matching Example `discretisation_int` (lines 4109–4110):
$\tilde{\Delta}_{\mathrm{BCK}} T_3 = \mathbf{1} \otimes T_3 + T_2 \otimes T_1$. -/
theorem reducedDeltaBCK_nlsExT3 :
    reducedDeltaBCK (treeBasis nlsExT3) =
      (1 : ForestAlg (Fin 5)) ⊗ₜ[ℂ] treeBasis nlsExT3 +
        treeBasis nlsExT2 ⊗ₜ[ℂ] treeBasis nlsExT1 := by
  rw [reducedDeltaBCK_apply]
  have h := deltaBCK_nlsT2Inner (symVar (0 : Fin 5)) (symVar 1) (symVar 2) (symVar 3) (symVar 4)
  dsimp only at h
  rw [← nlsExT2_def, ← nlsExT1_def, ← nlsExT3_def] at h
  rw [h]; abel

private lemma treePhase_nlsCorolla_gen {ι : Type*} (d : ℕ) (a b c : SymFreq ι) :
    treePhase (dispBasePoly (nlsDispersion d)) (nlsCorolla a b c) =
      MvPolynomial.C 2 * symFreqPow d 2 a +
        (-MvPolynomial.C 2 * symFreqDot d a (b + c) + MvPolynomial.C 2 * symFreqDot d b c) := by
  rw [nlsCorolla_def, plantT2_def, treePhase_plant, forestPhase_def,
    Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_singleton,
    leaf_def, leaf_def, leaf_def, treePhase_plant, treePhase_plant, treePhase_plant,
    forestPhase_zero, add_zero, add_zero, add_zero, edgePoly_def, edgePoly_def, edgePoly_def,
    edgePoly_def]
  simp only [dispBasePoly_t2, dispBasePoly_t1, EdgeParity.sign_pos, EdgeParity.sign_conj,
    one_zsmul, neg_one_zsmul, Int.cast_one, Int.cast_neg, map_one, map_neg, one_mul, neg_mul,
    neg_neg, DispersionSymbol.evalSym_eq, nlsDispersion_lowerPart, map_zero, add_zero,
    symFreqPow_neg_two]
  linear_combination nls_phase_identity_gen d a b c

private lemma treePhase_nlsExT2_eq (d : ℕ) :
    treePhase (dispBasePoly (nlsDispersion d)) nlsExT2 =
      MvPolynomial.C 2 * symFreqPow d 2 (symVar (0 : Fin 5)) +
        (-MvPolynomial.C 2 * symFreqDot d (symVar 0) (symVar 1 + symVar 2) +
          MvPolynomial.C 2 * symFreqDot d (symVar 1) (symVar 2)) := by
  rw [nlsExT2_def]; exact treePhase_nlsCorolla_gen d _ _ _

private lemma treePhase_nlsExT1_eq (d : ℕ) :
    treePhase (dispBasePoly (nlsDispersion d)) nlsExT1 =
      MvPolynomial.C 2 * symFreqPow d 2 (symVar (3 : Fin 5)) +
        (-MvPolynomial.C 2 *
            symFreqDot d (symVar 3) ((-symVar 0 + symVar 1 + symVar 2) + symVar 4) +
          MvPolynomial.C 2 * symFreqDot d (-symVar 0 + symVar 1 + symVar 2) (symVar 4)) := by
  rw [nlsExT1_def]; exact treePhase_nlsCorolla_gen d _ _ _

private lemma freqDeg_nlsExT2_lower_le (d : ℕ) :
    freqDeg (-MvPolynomial.C 2 * symFreqDot d (symVar (0 : Fin 5)) (symVar 1 + symVar 2) +
      MvPolynomial.C 2 * symFreqDot d (symVar 1) (symVar 2)) ≤ 1 := by
  refine (freqDeg_add_le _ _).trans (max_le ?_ ?_)
  · rw [neg_mul, freqDeg_neg, symFreqDot_add_right]
    exact (freqDeg_C_mul_le _ _).trans ((freqDeg_add_le _ _).trans (max_le
      (freqDeg_symFreqDot_symVar_le_of_ne d (by decide))
      (freqDeg_symFreqDot_symVar_le_of_ne d (by decide))))
  · exact (freqDeg_C_mul_le _ _).trans (freqDeg_symFreqDot_symVar_le_of_ne d (by decide))

private lemma freqDeg_nlsExT1_lower_le (d : ℕ) :
    freqDeg (-MvPolynomial.C 2 *
        symFreqDot d (symVar (3 : Fin 5)) ((-symVar 0 + symVar 1 + symVar 2) + symVar 4) +
      MvPolynomial.C 2 * symFreqDot d (-symVar 0 + symVar 1 + symVar 2) (symVar 4)) ≤ 1 := by
  refine (freqDeg_add_le _ _).trans (max_le ?_ ?_)
  · rw [neg_mul, freqDeg_neg]
    refine (freqDeg_C_mul_le _ _).trans ?_
    simp only [symFreqDot_add_right, symFreqDot_neg_right]
    refine (freqDeg_add_le _ _).trans (max_le ((freqDeg_add_le _ _).trans (max_le
      ((freqDeg_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · rw [freqDeg_neg]; exact freqDeg_symFreqDot_symVar_le_of_ne d (by decide)
    · exact freqDeg_symFreqDot_symVar_le_of_ne d (by decide)
    · exact freqDeg_symFreqDot_symVar_le_of_ne d (by decide)
    · exact freqDeg_symFreqDot_symVar_le_of_ne d (by decide)
  · refine (freqDeg_C_mul_le _ _).trans ?_
    simp only [symFreqDot_add_left, symFreqDot_neg_left]
    refine (freqDeg_add_le _ _).trans (max_le ((freqDeg_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · rw [freqDeg_neg]; exact freqDeg_symFreqDot_symVar_le_of_ne d (by decide)
    · exact freqDeg_symFreqDot_symVar_le_of_ne d (by decide)
    · exact freqDeg_symFreqDot_symVar_le_of_ne d (by decide)

private lemma freqDeg_treePhase_nlsExT2_le (d : ℕ) :
    freqDeg (treePhase (dispBasePoly (nlsDispersion d)) nlsExT2) ≤ 2 := by
  rw [treePhase_nlsExT2_eq]
  exact (freqDeg_add_le _ _).trans (max_le
    ((freqDeg_C_mul_le _ _).trans (freqDeg_symFreqPow_le d 2 _))
    ((freqDeg_nlsExT2_lower_le d).trans (by omega)))

private lemma freqDeg_treePhase_nlsExT1_le (d : ℕ) :
    freqDeg (treePhase (dispBasePoly (nlsDispersion d)) nlsExT1) ≤ 2 := by
  rw [treePhase_nlsExT1_eq]
  exact (freqDeg_add_le _ _).trans (max_le
    ((freqDeg_C_mul_le _ _).trans (freqDeg_symFreqPow_le d 2 _))
    ((freqDeg_nlsExT1_lower_le d).trans (by omega)))

/-- Individual-frequency degree of $\mathscr{F}(T_2)$ in positive spatial dimension $d > 0$
(matching line 4133). -/
theorem freqDeg_treePhase_nlsExT2 {d : ℕ} (hd : 0 < d) :
    freqDeg (treePhase (dispBasePoly (nlsDispersion d)) nlsExT2) = 2 := by
  rw [treePhase_nlsExT2_eq]
  have hdom : freqDeg (MvPolynomial.C 2 * symFreqPow d 2 (symVar (0 : Fin 5))) = 2 := by
    rw [freqDeg_C_mul (by norm_num), freqDeg_symFreqPow_symVar hd 2 0]
  rw [freqDeg_add_eq_left_of_lt (hdom.symm ▸ (freqDeg_nlsExT2_lower_le d).trans_lt (by omega)),
    hdom]

/-- Individual-frequency degree of $\mathscr{F}(T_1)$ in positive spatial dimension $d > 0$
(matching line 4133). -/
theorem freqDeg_treePhase_nlsExT1 {d : ℕ} (hd : 0 < d) :
    freqDeg (treePhase (dispBasePoly (nlsDispersion d)) nlsExT1) = 2 := by
  rw [treePhase_nlsExT1_eq]
  have hdom : freqDeg (MvPolynomial.C 2 * symFreqPow d 2 (symVar (3 : Fin 5))) = 2 := by
    rw [freqDeg_C_mul (by norm_num), freqDeg_symFreqPow_symVar hd 2 3]
  rw [freqDeg_add_eq_left_of_lt (hdom.symm ▸ (freqDeg_nlsExT1_lower_le d).trans_lt (by omega)),
    hdom]

private lemma projDom_treePhase_nlsExT2 {d : ℕ} (hd : 0 < d) :
    projDom (treePhase (dispBasePoly (nlsDispersion d)) nlsExT2) =
      MvPolynomial.C 2 * symFreqPow d 2 (symVar (0 : Fin 5)) := by
  have h := projDom_of_purePow_add_lower (ι := Fin 5) (d := d) (p := 2) (by omega) hd
    (a := 2) (by decide) (S := {0}) (Finset.singleton_nonempty 0)
    ((freqDeg_nlsExT2_lower_le d).trans_lt (by norm_num))
  rw [Finset.sum_singleton, Finset.sum_singleton, Int.cast_ofNat] at h
  rwa [treePhase_nlsExT2_eq]

private lemma projDom_treePhase_nlsExT1 {d : ℕ} (hd : 0 < d) :
    projDom (treePhase (dispBasePoly (nlsDispersion d)) nlsExT1) =
      MvPolynomial.C 2 * symFreqPow d 2 (symVar (3 : Fin 5)) := by
  have h := projDom_of_purePow_add_lower (ι := Fin 5) (d := d) (p := 2) (by omega) hd
    (a := 2) (by decide) (S := {3}) (Finset.singleton_nonempty 3)
    ((freqDeg_nlsExT1_lower_le d).trans_lt (by norm_num))
  rw [Finset.sum_singleton, Finset.sum_singleton, Int.cast_ofNat] at h
  rwa [treePhase_nlsExT1_eq]

private lemma approxTreeOsc_nlsExT3_two_expand
    (ω : EdgeLabel → SymFreq (Fin 5) → ℝ)
    (domSplit lowSplit : ℕ → Word (Fin 5) → List ℕ → ℝ) (t : ℝ) :
    approxTreeOsc ω domSplit lowSplit (fun _ _ ↦ 1) 2 nlsExT3 t =
      psiVal (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 0 true [nlsExT2, nlsExT1] t +
        psiVal (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 1 false [nlsExT2, nlsExT1] t +
        psiVal (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 2 false [nlsExT2, nlsExT1] t +
        ∑ m ∈ Finset.range 3,
          evalExpPoly t
              (truncExpPoly (2 - m)
                (approxTreeOscExp ω domSplit lowSplit (fun _ _ ↦ 1) (2 - m) nlsExT2)) *
            psiVal (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 m false [nlsExT1] t := by
  have ht2 : nlsExT3.rootLabel.1 = .t2 := by simp [nlsExT3_def, plantT2_def]
  have harbo_T1 : arbo (treeBasis nlsExT1) = wordBasis [nlsExT1] := by
    rw [nlsExT1_def]; exact arbo_nlsCorolla _ _ _
  rw [approxTreeOsc_t2_eq _ _ _ _ ht2 (by rw [treeOrd_nlsExT3]), treeOrd_nlsExT3, Nat.sub_self,
    arbo_nls_ex_T3, reducedDeltaBCK_nlsExT3, map_add, LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul, arbo_nls_ex_T3, harbo_T1, psiValLin_wordBasis, psiValLin_wordBasis]
  simp only [map_add, ← forestBasis_zero, treeBasis_def, evalForestWordPair_tmul,
    liftForestLin_forestBasis, psiValLin_wordBasis, approxForestOscExp_zero,
    approxForestOscExp_singleton, ← expBasis_zero_zero, truncExpPoly_expBasis, Nat.zero_le,
    ↓reduceIte, evalExpPoly_expBasis, pow_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
    mul_one, one_mul, Finset.sum_add_distrib]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring

private lemma psiState_singleton_zero_of_dom_two {ι : Type*}
    (domSplit lowSplit : Word ι → List ℕ → ℝ) {T : DecTree ι} (hd : domSplit [T] [0] = 2) :
    psiState domSplit lowSplit (fun _ _ ↦ 1) 0 [T] = Finsupp.single (0, [0]) (-(1 / 2 : ℂ)) := by
  have hne : domSplit [T] [0] ≠ 0 := by rw [hd]; norm_num
  rw [psiState_cons, psiState_nil, Finsupp.sum_single_index (by simp),
    psiStepBasis_of_le _ _ _ (by simp : 0 ≤ 0 + ([] : Word ι).length)]
  simp only [List.length_nil, add_zero, Nat.sub_zero, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  rw [ite_eq_right hne]
  simp only [zero_add, psiStepFactor_of_dom_ne_zero _ _ _ hne, hd, Finsupp.smul_single, smul_eq_mul]
  congr 1; norm_num [zpow_neg_one]

/-! ### 3. Counterexample to the printed `\eqref{cond_split}` threshold in Part 2 -/

/-- **Counterexample to the printed threshold in Example `discretisation_int` Part 2**:
under the printed Definition `adaptative_splitting` (`\eqref{cond_split}`, factor
$r + \ell + 1 - m_\ell$) at $(n, r) = (2, 0)$ in dimension $d = 1$ with
$\kappa = (1, 0, 0, 1, 0)$ and $t = \pi$:
1. $\mathscr{F}^{2,0}_{\mathrm{dom}}(T_1, 0) = 2 k_4^2 \neq 0$ and
   $\mathscr{F}^{2,0}_{\mathrm{dom}}(T_2, 0) = 2 k_1^2 \neq 0$ (since $2 \cdot 2 = 4 > 2$),
2. $(\Pi^{2,1} T_2)(\pi) = 0 \neq -i \pi$ and
   $(\Pi^{2,2} T_3)(\pi) = \tfrac{i \pi}{4} \neq -\pi^2 / 2$,
3. even under the Taylor-remainder factor $r + \ell - m_\ell$ (`adaptWordDom 2 (-1) 0`), the $m = 0$
   entry of line 4127 satisfies $\mathscr{F}^{2,0}_{\mathrm{dom}}(T_2 T_1, 0\,0) = 2 k_1^2 \neq 0$
   (since $(0 + 2 - 0) \cdot 2 = 4 > 2$). -/
theorem discretisation_int_printed_cond_split_counterexample :
    let P := dispBasePoly (nlsDispersion 1)
    let κ : Fin 5 → Fin 1 → ℤ := ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0]
    adaptWordDom 2 0 0 (treePhase P) [nlsExT1] [0] =
        MvPolynomial.C 2 * symFreqPow 1 2 (symVar 3) ∧
      adaptWordDom 2 0 0 (treePhase P) [nlsExT1] [0] ≠ 0 ∧
      adaptWordDom 2 0 0 (treePhase P) [nlsExT2] [0] =
        MvPolynomial.C 2 * symFreqPow 1 2 (symVar 0) ∧
      adaptWordDom 2 0 0 (treePhase P) [nlsExT2] [0] ≠ 0 ∧
      adaptApproxTreeOsc 2 0 P κ (fun _ _ ↦ 1) 1 nlsExT2 Real.pi ≠
        -Complex.I * (Real.pi : ℂ) ∧
      adaptApproxTreeOsc 2 0 P κ (fun _ _ ↦ 1) 2 nlsExT3 Real.pi ≠
        -((Real.pi : ℂ) ^ 2) / 2 ∧
      adaptWordDom 2 (-1) 0 (treePhase P) [nlsExT2, nlsExT1] [0, 0] =
        MvPolynomial.C 2 * symFreqPow 1 2 (symVar 0) ∧
      adaptWordDom 2 (-1) 0 (treePhase P) [nlsExT2, nlsExT1] [0, 0] ≠ 0 := by
  classical
  intro P κ
  have hd : (0 : ℕ) < 1 := Nat.one_pos
  have harbo_T2 : arbo (treeBasis nlsExT2) = wordBasis [nlsExT2] := by
    rw [nlsExT2_def]; exact arbo_nlsCorolla _ _ _
  have hred_T2 : reducedDeltaBCK (treeBasis nlsExT2) =
      (1 : ForestAlg (Fin 5)) ⊗ₜ[ℂ] treeBasis nlsExT2 := by
    rw [nlsExT2_def]; exact reducedDeltaBCK_nlsCorolla _ _ _
  have hdomT1 : adaptWordDom 2 0 0 (treePhase P) [nlsExT1] [0] =
      MvPolynomial.C 2 * symFreqPow 1 2 (symVar 3) := by
    rw [adaptWordDom_cons, ite_eq_right (by
      rw [adaptSplitCond_singleton_iff, freqDeg_treePhase_nlsExT1 hd]; norm_num),
      List.tail_cons, adaptWordDom_nil, add_zero, projDom_treePhase_nlsExT1 hd]
  have hdomT2 : adaptWordDom 2 0 0 (treePhase P) [nlsExT2] [0] =
      MvPolynomial.C 2 * symFreqPow 1 2 (symVar 0) := by
    rw [adaptWordDom_cons, ite_eq_right (by
      rw [adaptSplitCond_singleton_iff, freqDeg_treePhase_nlsExT2 hd]; norm_num),
      List.tail_cons, adaptWordDom_nil, add_zero, projDom_treePhase_nlsExT2 hd]
  have hne3 : MvPolynomial.C (2 : ℝ) * symFreqPow 1 2 (symVar (3 : Fin 5)) ≠ 0 := fun h0 ↦ by
    have hv := congrArg (evalFreqPoly κ) h0; simp [κ, freqVecPow_def] at hv
  have hne0 : MvPolynomial.C (2 : ℝ) * symFreqPow 1 2 (symVar (0 : Fin 5)) ≠ 0 := fun h0 ↦ by
    have hv := congrArg (evalFreqPoly κ) h0; simp [κ, freqVecPow_def] at hv
  have hdomT1_neg1 : adaptWordDom 2 (-1) 0 (treePhase P) [nlsExT1] [0] = 0 := by
    rw [adaptWordDom_cons, ite_eq_left]
    rw [adaptSplitCond_singleton_iff, freqDeg_treePhase_nlsExT1 hd]; norm_num
  have hdomT2T1_m0 : adaptWordDom 2 (-1) 0 (treePhase P) [nlsExT2, nlsExT1] [0, 0] =
      MvPolynomial.C 2 * symFreqPow 1 2 (symVar 0) := by
    rw [adaptWordDom_cons, List.tail_cons, hdomT1_neg1, add_zero, ite_eq_right]
    · exact projDom_treePhase_nlsExT2 hd
    · rw [adaptSplitCond_cons, List.tail_cons, hdomT1_neg1, add_zero,
        freqDeg_treePhase_nlsExT2 hd]
      simp
  have hev_domT1 : adaptiveDomEval 2 0 0 P κ [nlsExT1] [0] = 2 := by
    rw [adaptiveDomEval_def, hdomT1]; simp [κ, freqVecPow_def]
  have hev_domT2_0 : adaptiveDomEval 2 0 0 P κ [nlsExT2] [0] = 2 := by
    rw [adaptiveDomEval_def, hdomT2]; simp [κ, freqVecPow_def]
  have hdomT2_1 : adaptWordDom 2 1 0 (treePhase P) [nlsExT2] [0] =
      MvPolynomial.C 2 * symFreqPow 1 2 (symVar 0) := by
    rw [adaptWordDom_cons, ite_eq_right (by
      rw [adaptSplitCond_singleton_iff, freqDeg_treePhase_nlsExT2 hd]; norm_num),
      List.tail_cons, adaptWordDom_nil, add_zero, projDom_treePhase_nlsExT2 hd]
  have hev_domT2_1 : adaptiveDomEval 2 1 0 P κ [nlsExT2] [0] = 2 := by
    rw [adaptiveDomEval_def, hdomT2_1]; simp [κ, freqVecPow_def]
  have hev_phT2 : evalFreqPoly κ (treePhase P nlsExT2) = 2 := by
    rw [treePhase_nlsExT2_eq]; simp [κ, freqVecPow_def, evalFreqPoly_symFreqDot, freqVecDot_def]
  have hev_lowT2_1 : adaptiveLowEval 2 1 0 P κ [nlsExT2] [0] = 0 := by
    have h := adaptiveDomEval_add_adaptiveLowEval 2 1 0 P κ nlsExT2 [] 0 []
    rw [adaptiveDomEval_nil, add_zero, hev_domT2_1, hev_phT2] at h; linarith
  have hcand_proj : projDom (treePhase P nlsExT2 +
      MvPolynomial.C 2 * symFreqPow 1 2 (symVar (3 : Fin 5))) =
      MvPolynomial.C 2 * symFreqPow 1 2 (symVar 0 + symVar 3) := by
    have h := projDom_of_purePow_add_lower (ι := Fin 5) (d := 1) (p := 2) (by omega) hd
      (a := 2) (by decide) (S := {0, 3}) (by simp)
      ((freqDeg_nlsExT2_lower_le 1).trans_lt (by norm_num))
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), mul_add] at h
    rw [treePhase_nlsExT2_eq]; simp only [Int.cast_ofNat] at h
    convert h using 1; congr 1; ring
  have hcand_deg : freqDeg (treePhase P nlsExT2 +
      MvPolynomial.C 2 * symFreqPow 1 2 (symVar (3 : Fin 5))) = 2 := by
    have hle : freqDeg (treePhase P nlsExT2 +
        MvPolynomial.C 2 * symFreqPow 1 2 (symVar (3 : Fin 5))) ≤ 2 :=
      (freqDeg_add_le _ _).trans (max_le (freqDeg_treePhase_nlsExT2_le 1)
        ((freqDeg_C_mul_le _ _).trans (freqDeg_symFreqPow_le 1 2 _)))
    have hge := freqDeg_projDom_le (treePhase P nlsExT2 +
      MvPolynomial.C 2 * symFreqPow 1 2 (symVar (3 : Fin 5)))
    rw [hcand_proj, freqDeg_C_mul (by norm_num)] at hge
    have hmem : Finsupp.single ((0 : Fin 5), (0 : Fin 1)) 2 ∈
        (symFreqPow 1 2 (symVar (0 : Fin 5) + symVar 3)).support := by
      have hexp : symFreqPow 1 2 (symVar (0 : Fin 5) + symVar 3) =
          symFreqPow 1 2 (symVar 0) + symFreqPow 1 2 (symVar 3) +
            MvPolynomial.C 2 * symFreqDot 1 (symVar 0) (symVar 3) := by
        simp only [symFreqPow_def, symFreqDot_def, Fin.sum_univ_one, symFreqCoord_add, map_ofNat]
        ring
      have hdot0 : (symFreqDot 1 (symVar (0 : Fin 5)) (symVar 3)).coeff
          (Finsupp.single ((0 : Fin 5), (0 : Fin 1)) 2) = 0 := by
        by_contra hc
        have hm := le_freqDeg_of_mem_support (MvPolynomial.mem_support_iff.mpr hc)
        have hlt := (freqDeg_symFreqDot_symVar_le_of_ne 1 (by decide : (0 : Fin 5) ≠ 3))
        simp only [monomFreqDeg_single] at hm; omega
      rw [hexp, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
        coeff_symFreqPow_symVar_single (by omega), coeff_symFreqPow_symVar_single (by omega),
        hdot0]
      simp
    have h2 := le_freqDeg_of_mem_support hmem
    simp only [monomFreqDeg_single] at h2; omega
  have hdomT2T1_00 : adaptWordDom 2 0 0 (treePhase P) [nlsExT2, nlsExT1] [0, 0] =
      MvPolynomial.C 2 * symFreqPow 1 2 (symVar 0 + symVar 3) := by
    rw [adaptWordDom_cons, List.tail_cons, hdomT1, ite_eq_right]
    · exact hcand_proj
    · rw [adaptSplitCond_cons, List.tail_cons, hdomT1, hcand_deg]; simp
  have hev_domT2T1_00 : adaptiveDomEval 2 0 0 P κ [nlsExT2, nlsExT1] [0, 0] = 8 := by
    rw [adaptiveDomEval_def, hdomT2T1_00]; simp [κ, freqVecPow_def]; norm_num
  have hev_lowT2T1_00 : adaptiveLowEval 2 0 0 P κ [nlsExT2, nlsExT1] [0, 0] = -4 := by
    have h := adaptiveDomEval_add_adaptiveLowEval 2 0 0 P κ nlsExT2 [nlsExT1] 0 [0]
    rw [hev_domT2T1_00, hev_phT2, hev_domT1] at h; linarith
  have hexp2pi : Complex.exp (Complex.I * (Real.pi : ℂ) * (2 : ℂ)) = 1 := by
    rw [show Complex.I * (Real.pi : ℂ) * (2 : ℂ) = 2 * Real.pi * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I
  have hexp8pi : Complex.exp (Complex.I * (Real.pi : ℂ) * (8 : ℂ)) = 1 := by
    have h2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 := Complex.exp_two_pi_mul_I
    rw [show Complex.I * (Real.pi : ℂ) * (8 : ℂ) =
      ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring, Complex.exp_nat_mul, h2,
      one_pow]
  have hd2_1_ne : adaptiveDomEval 2 1 0 P κ [nlsExT2] [0] ≠ 0 := by rw [hev_domT2_1]; norm_num
  have hd12_ne : adaptiveDomEval 2 0 0 P κ [nlsExT2, nlsExT1] [0, 0] ≠ 0 := by
    rw [hev_domT2T1_00]; norm_num
  have hst_T1 := psiState_singleton_zero_of_dom_two (adaptiveDomEval 2 0 0 P κ)
    (adaptiveLowEval 2 0 0 P κ) hev_domT1
  have hst_T2_0 := psiState_singleton_zero_of_dom_two (adaptiveDomEval 2 0 0 P κ)
    (adaptiveLowEval 2 0 0 P κ) hev_domT2_0
  have hst_T2_1 : psiState (adaptiveDomEval 2 1 0 P κ) (adaptiveLowEval 2 1 0 P κ)
      (fun _ _ ↦ 1) 1 [nlsExT2] = Finsupp.single (0, [0]) (-(1 / 2 : ℂ)) := by
    rw [psiState_cons, psiState_nil, Finsupp.sum_single_index (by simp),
      psiStepBasis_of_le _ _ _ (by simp : 0 ≤ 1 + ([] : Word (Fin 5)).length)]
    simp only [List.length_nil, add_zero, Nat.sub_zero, Nat.reduceAdd, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    rw [ite_eq_right hd2_1_ne, ite_eq_right hd2_1_ne]
    simp only [zero_add, Nat.sub_self, psiStepFactor_of_dom_ne_zero _ _ _ hd2_1_ne, hev_domT2_1,
      hev_lowT2_1, pow_one, Complex.ofReal_zero, zero_div, mul_zero, Finsupp.single_zero, add_zero,
      Finsupp.smul_single, smul_eq_mul]
    congr 1; norm_num [zpow_neg_one]
  have hst_T2T1 : psiState (adaptiveDomEval 2 0 0 P κ) (adaptiveLowEval 2 0 0 P κ)
      (fun _ _ ↦ 1) 0 [nlsExT2, nlsExT1] =
      Finsupp.single (0, [0, 0]) (-(3 / 32 : ℂ)) + Finsupp.single (1, [0, 0]) (Complex.I / 4) := by
    rw [psiState_cons, hst_T1, Finsupp.sum_single_index (by simp),
      psiStepBasis_of_le _ _ _ (by simp : 0 ≤ 0 + ([nlsExT1] : Word (Fin 5)).length)]
    simp only [List.length_singleton, zero_add, Nat.sub_zero, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    rw [ite_eq_right hd12_ne, ite_eq_right hd12_ne]
    simp only [zero_add, Nat.sub_self, psiStepFactor_of_dom_ne_zero _ _ _ hd12_ne, hev_domT2T1_00,
      hev_lowT2T1_00, smul_add, Finsupp.smul_single, smul_eq_mul, Int.toNat_zero, Int.toNat_one,
      pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, Nat.choose_self, mul_one, zero_sub,
      zpow_neg_one, Complex.inv_I]
    have hI0 : Complex.I ^ ((1 : ℤ) + 0 - 1) = 1 := by norm_num
    have hI1 : Complex.I ^ ((1 : ℤ) + 1 - 1) = Complex.I := by norm_num
    rw [hI0, hI1, ← add_assoc, add_right_comm (Finsupp.single (0, [0, 0]) _), ← Finsupp.single_add]
    congr 1
    · congr 1; simp only [Complex.ofReal_neg, Complex.ofReal_ofNat]; ring_nf
      simp only [Complex.I_sq]; ring
    · congr 1; simp only [Complex.ofReal_neg, Complex.ofReal_ofNat]; ring
  have hT2_1_pi : adaptApproxTreeOsc 2 0 P κ (fun _ _ ↦ 1) 1 nlsExT2 Real.pi = 0 := by
    have ht2 : nlsExT2.rootLabel.1 = .t2 := by simp [nlsExT2_def, nlsCorolla_def, plantT2_def]
    rw [adaptApproxTreeOsc_def, approxTreeOsc_t2_eq _ _ _ _ ht2 (by rw [treeOrd_nlsExT2])]
    simp only [treeOrd_nlsExT2, Nat.sub_self, Nat.cast_zero, harbo_T2, hred_T2,
      LinearMap.lTensor_tmul, psiValLin_wordBasis, ← forestBasis_zero, evalForestWordPair_tmul,
      liftForestLin_forestBasis, approxForestOscExp_zero, ← expBasis_zero_zero,
      truncExpPoly_expBasis, Nat.zero_le, ↓reduceIte, evalExpPoly_expBasis, pow_zero, mul_zero,
      Complex.ofReal_zero, Complex.exp_zero, mul_one, one_mul, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    rw [psiVal_zero_true_eq_sub, psiVal_def, psiVal_def, psiVal_def,
      psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil 2 0 0 _ _ []),
      psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil 2 0 0 _ _ []), hst_T2_0]
    simp [psiStateToExpPoly_single, hev_domT2_0, hexp2pi]
  have hT2_2_exp : adaptApproxTreeOscExp 2 0 P κ (fun _ _ ↦ 1) 2 nlsExT2 =
      (-(1 / 2 : ℂ)) • (expBasis 0 2 - expBasis 0 0) := by
    have ht2 : nlsExT2.rootLabel.1 = .t2 := by simp [nlsExT2_def, nlsCorolla_def, plantT2_def]
    rw [adaptApproxTreeOscExp_def, approxTreeOscExp_t2_eq _ _ _ _ ht2
      (by rw [treeOrd_nlsExT2]; omega)]
    simp only [treeOrd_nlsExT2, Nat.reduceSub, Nat.cast_one, harbo_T2, hred_T2,
      LinearMap.lTensor_tmul, psiExpPolyLin_wordBasis, ← forestBasis_zero,
      evalForestWordExpPoly_tmul, liftForestLin_forestBasis, approxForestOscExp_zero,
      ← expBasis_zero_zero, truncExpPoly_expBasis, Nat.zero_le, ↓reduceIte,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [psiExpPoly_zero_true_eq_sub, psiVal_def,
      psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil 2 1 0 _ _ []),
      psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil 2 1 0 _ _ []),
      psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil 2 1 0 _ _ []), hst_T2_1]
    simp only [psiStateToExpPoly_single, hev_domT2_1, ite_true, ite_false, zero_ne_one,
      (by decide : (0 : ℕ) ≠ 2), Bool.false_eq_true, false_and, sub_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, map_smul, evalExpPoly_expBasis, pow_zero, Complex.ofReal_zero,
      mul_zero, zero_mul, Complex.exp_zero, mul_one, smul_eq_mul, add_zero, expBasis_zero_zero,
      one_mul]
    rw [smul_sub]; abel
  have hT3_2_pi : adaptApproxTreeOsc 2 0 P κ (fun _ _ ↦ 1) 2 nlsExT3 Real.pi =
      Complex.I / 4 * (Real.pi : ℂ) := by
    rw [adaptApproxTreeOsc_def, approxTreeOsc_nlsExT3_two_expand]
    simp only [Nat.cast_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero]
    have hT1_m : ∀ m : ℕ, m ≠ 0 →
        psiVal (adaptiveDomEval 2 0 0 P κ) (adaptiveLowEval 2 0 0 P κ)
          (fun _ _ ↦ 1) 0 m false [nlsExT1] Real.pi = 0 := fun m hm ↦ by
      rw [psiVal_def, psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil 2 0 0 _ _ []), hst_T1,
        psiStateToExpPoly_single, ite_eq_right hm.symm, map_zero]
    have hT2T1_0t : psiVal (adaptiveDomEval 2 0 0 P κ) (adaptiveLowEval 2 0 0 P κ)
        (fun _ _ ↦ 1) 0 0 true [nlsExT2, nlsExT1] Real.pi = 0 := by
      rw [psiVal_zero_true_eq_sub, psiVal_def, psiVal_def,
        psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil 2 0 0 _ _ []), hst_T2T1]
      simp [psiStateToExpPoly_single, hev_domT2T1_00, hexp8pi]
    have hT2T1_1 : psiVal (adaptiveDomEval 2 0 0 P κ) (adaptiveLowEval 2 0 0 P κ)
        (fun _ _ ↦ 1) 0 1 false [nlsExT2, nlsExT1] Real.pi = Complex.I / 4 * (Real.pi : ℂ) := by
      rw [psiVal_def, psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil 2 0 0 _ _ []), hst_T2T1]
      simp [psiStateToExpPoly_single, hev_domT2T1_00, hexp8pi]
    have hT2T1_2 : psiVal (adaptiveDomEval 2 0 0 P κ) (adaptiveLowEval 2 0 0 P κ)
        (fun _ _ ↦ 1) 0 2 false [nlsExT2, nlsExT1] Real.pi = 0 := by
      rw [psiVal_def, psiExpPoly_cons_false_unit _ _ (adaptiveDomEval_nil 2 0 0 _ _ []), hst_T2T1]
      simp [psiStateToExpPoly_single]
    have htr2 : evalExpPoly Real.pi (truncExpPoly 2
        (approxTreeOscExp (fun o k ↦ evalFreqPoly κ (edgePoly P o k))
          (fun r' ↦ adaptiveDomEval 2 (r' : ℤ) 0 P κ)
          (fun r' ↦ adaptiveLowEval 2 (r' : ℤ) 0 P κ) (fun _ _ ↦ 1) 2 nlsExT2)) = 0 := by
      rw [← adaptApproxTreeOscExp_def, hT2_2_exp, map_smul, map_sub, truncExpPoly_expBasis,
        truncExpPoly_expBasis, ite_eq_left (by omega), ite_eq_left (by omega), map_smul, map_sub,
        evalExpPoly_expBasis, evalExpPoly_expBasis]
      simp [hexp2pi]
    rw [hT1_m 1 (by omega), hT1_m 2 (by omega), hT2T1_0t, hT2T1_1, hT2T1_2, htr2]
    ring
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨hdomT1, hdomT1.symm ▸ hne3, hdomT2, hdomT2.symm ▸ hne0, ?_, ?_, hdomT2T1_m0,
    hdomT2T1_m0.symm ▸ hne0⟩
  · rw [hT2_1_pi]; exact Ne.symm (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hpi_ne)
  · rw [hT3_2_pi]; intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.I_re, zero_div, Complex.ofReal_re,
      zero_mul, Complex.div_ofNat_im, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.neg_re, sq] at hre
    nlinarith [Real.pi_pos]

/-! ### 4. Unified Part 2 evaluation for any zero-dominant splitting at $r' = 0$ -/

private lemma part2_eval_of_dom_zero
    (ω : EdgeLabel → SymFreq (Fin 5) → ℝ)
    (domSplit lowSplit : ℕ → Word (Fin 5) → List ℕ → ℝ)
    (hdomNil : domSplit 0 [] [] = 0)
    (hd1 : domSplit 0 [nlsExT1] [0] = 0)
    (hd2 : domSplit 0 [nlsExT2] [0] = 0)
    (hd12 : domSplit 0 [nlsExT2, nlsExT1] [1, 0] = 0) (t : ℝ) :
    (∀ m : ℕ, psiVal (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 m false [nlsExT1] t =
        if m = 1 then -Complex.I * (t : ℂ) else 0) ∧
      approxTreeOsc ω domSplit lowSplit (fun _ _ ↦ 1) 1 nlsExT2 t = -Complex.I * (t : ℂ) ∧
      psiVal (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 0 true [nlsExT2, nlsExT1] t = 0 ∧
      psiVal (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 1 false [nlsExT2, nlsExT1] t = 0 ∧
      psiVal (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 2 false [nlsExT2, nlsExT1] t =
        -(Complex.I ^ 2) * (t : ℂ) ^ 2 / 2 ∧
      approxTreeOsc ω domSplit lowSplit (fun _ _ ↦ 1) 2 nlsExT3 t = -((t : ℂ) ^ 2) / 2 := by
  have harbo_T2 : arbo (treeBasis nlsExT2) = wordBasis [nlsExT2] := by
    rw [nlsExT2_def]; exact arbo_nlsCorolla _ _ _
  have hred_T2 : reducedDeltaBCK (treeBasis nlsExT2) =
      (1 : ForestAlg (Fin 5)) ⊗ₜ[ℂ] treeBasis nlsExT2 := by
    rw [nlsExT2_def]; exact reducedDeltaBCK_nlsCorolla _ _ _
  have hst_T1 : psiState (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 [nlsExT1] =
      Finsupp.single (1, [0]) (-Complex.I) := by
    rw [psiState_cons, psiState_nil, Finsupp.sum_single_index (by simp),
      psiStepBasis_of_le _ _ _ (by simp : 0 ≤ 0 + ([] : Word (Fin 5)).length)]
    simp [hd1, psiStepFactor_of_dom_eq_zero _ _ _ hd1]
  have hst_T2 : psiState (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 [nlsExT2] =
      Finsupp.single (1, [0]) (-Complex.I) := by
    rw [psiState_cons, psiState_nil, Finsupp.sum_single_index (by simp),
      psiStepBasis_of_le _ _ _ (by simp : 0 ≤ 0 + ([] : Word (Fin 5)).length)]
    simp [hd2, psiStepFactor_of_dom_eq_zero _ _ _ hd2]
  have hst_T2T1 : psiState (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 [nlsExT2, nlsExT1] =
      Finsupp.single (2, [1, 0]) (-(Complex.I ^ 2)) := by
    rw [psiState_cons, hst_T1, Finsupp.sum_single_index (by simp),
      psiStepBasis_of_le _ _ _ (by simp : 1 ≤ 0 + ([nlsExT1] : Word (Fin 5)).length)]
    simp only [List.length_singleton, zero_add, Nat.sub_self, Finset.sum_range_one,
      ite_eq_left hd12, psiStepFactor_of_dom_eq_zero _ _ _ hd12, Finsupp.smul_single, smul_eq_mul,
      add_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    congr 1; ring
  have hpsi_T1 : ∀ m : ℕ, psiVal (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 m false [nlsExT1] t =
      if m = 1 then -Complex.I * (t : ℂ) else 0 := fun m ↦ by
    rw [psiVal_def, psiExpPoly_cons_false_unit _ _ hdomNil, hst_T1, psiStateToExpPoly_single]
    by_cases hm : m = 1
    · subst hm; simp [hd1]
    · rw [ite_eq_right (Ne.symm hm), ite_eq_right hm, map_zero]
  have hT2_exp : approxTreeOscExp ω domSplit lowSplit (fun _ _ ↦ 1) 1 nlsExT2 =
      (-Complex.I) • expBasis 1 0 := by
    have ht2 : nlsExT2.rootLabel.1 = .t2 := by simp [nlsExT2_def, nlsCorolla_def, plantT2_def]
    rw [approxTreeOscExp_t2_eq _ _ _ _ ht2 (by rw [treeOrd_nlsExT2])]
    simp only [treeOrd_nlsExT2, Nat.sub_self, harbo_T2, hred_T2, LinearMap.lTensor_tmul,
      psiExpPolyLin_wordBasis, ← forestBasis_zero, evalForestWordExpPoly_tmul,
      liftForestLin_forestBasis, approxForestOscExp_zero, ← expBasis_zero_zero,
      truncExpPoly_expBasis, Nat.zero_le, ↓reduceIte, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    rw [psiExpPoly_zero_true_eq_sub, psiVal_def,
      psiExpPoly_cons_false_unit _ _ hdomNil, psiExpPoly_cons_false_unit _ _ hdomNil, hst_T2]
    simp [psiStateToExpPoly_single, hd2]
  have hT2_val : approxTreeOsc ω domSplit lowSplit (fun _ _ ↦ 1) 1 nlsExT2 t =
      -Complex.I * (t : ℂ) := by
    rw [approxTreeOsc_def, hT2_exp]; simp
  have hT2T1_0t : psiVal (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 0 true [nlsExT2, nlsExT1] t =
      0 := by
    rw [psiVal_zero_true_eq_sub, psiVal_def, psiVal_def, psiExpPoly_cons_false_unit _ _ hdomNil,
      hst_T2T1]
    simp [psiStateToExpPoly_single]
  have hT2T1_1 : psiVal (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 1 false [nlsExT2, nlsExT1] t =
      0 := by
    rw [psiVal_def, psiExpPoly_cons_false_unit _ _ hdomNil, hst_T2T1]
    simp [psiStateToExpPoly_single]
  have hT2T1_2 : psiVal (domSplit 0) (lowSplit 0) (fun _ _ ↦ 1) 0 2 false [nlsExT2, nlsExT1] t =
      -(Complex.I ^ 2) * (t : ℂ) ^ 2 / 2 := by
    rw [psiVal_def, psiExpPoly_cons_false_unit _ _ hdomNil, hst_T2T1]
    simp only [psiStateToExpPoly_single, hd12, ite_true, Bool.false_eq_true, false_and, ite_false,
      sub_zero, map_smul, evalExpPoly_expBasis, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, smul_eq_mul, Nat.factorial]
    norm_num; ring
  have hT3_val : approxTreeOsc ω domSplit lowSplit (fun _ _ ↦ 1) 2 nlsExT3 t =
      -((t : ℂ) ^ 2) / 2 := by
    rw [approxTreeOsc_nlsExT3_two_expand]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have htr1 : evalExpPoly t
        (truncExpPoly 1 (approxTreeOscExp ω domSplit lowSplit (fun _ _ ↦ 1) 1 nlsExT2)) =
        -Complex.I * (t : ℂ) := by
      rw [hT2_exp, map_smul, truncExpPoly_expBasis, ite_eq_left le_rfl]; simp
    rw [hT2T1_0t, hT2T1_1, hT2T1_2, hpsi_T1 0, hpsi_T1 1, hpsi_T1 2,
      show (2 - 1 : ℕ) = 1 from rfl, htr1]
    simp only [zero_ne_one, ite_false, ite_true, (by decide : (2 : ℕ) ≠ 1), mul_zero, add_zero,
      zero_add]
    ring_nf; simp only [Complex.I_sq]; ring
  exact ⟨hpsi_T1, hT2_val, hT2T1_0t, hT2T1_1, hT2T1_2, hT3_val⟩

private lemma adaptWordDom_singleton_zero_of_bound {d n : ℕ} {r : ℤ} {T : DecTree (Fin 5)}
    (hdeg : freqDeg (treePhase (dispBasePoly (nlsDispersion d)) T) ≤ 2)
    (hcond : ((r + 2 : ℤ) : ℝ) * 2 ≤ (n : ℝ)) (hr : (0 : ℝ) ≤ ((r + 2 : ℤ) : ℝ)) :
    adaptWordDom n r 0 (treePhase (dispBasePoly (nlsDispersion d))) [T] [0] = 0 ∧
      adaptWordLow n r 0 (treePhase (dispBasePoly (nlsDispersion d))) [T] [0] =
        treePhase (dispBasePoly (nlsDispersion d)) T := by
  classical
  have hdegR : (freqDeg (treePhase (dispBasePoly (nlsDispersion d)) T) : ℝ) ≤ 2 := by
    exact_mod_cast hdeg
  have hdom : adaptWordDom n r 0 (treePhase (dispBasePoly (nlsDispersion d))) [T] [0] = 0 := by
    rw [adaptWordDom_cons, ite_eq_left]
    rw [adaptSplitCond_singleton_iff, Nat.cast_zero, sub_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left hdegR hr).trans hcond
  have hsum := adaptWordDom_add_adaptWordLow_cons n r 0
    (treePhase (dispBasePoly (nlsDispersion d))) T [] 0 []
  simp only [hdom, zero_add, adaptWordDom_nil, add_zero] at hsum
  exact ⟨hdom, hsum⟩

private lemma adaptWordDom_nlsExT2T1_zero_of_bound {d n m : ℕ} {r : ℤ}
    (hd1 : adaptWordDom n r 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT1] [0] = 0)
    (hm : 1 ≤ m) (hcond : ((r + 2 : ℤ) : ℝ) * 2 ≤ (n : ℝ)) :
    adaptWordDom n r 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT2, nlsExT1] [m, 0] =
        0 ∧
      adaptWordLow n r 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT2, nlsExT1] [m, 0] =
        treePhase (dispBasePoly (nlsDispersion d)) nlsExT2 := by
  classical
  have hdeg : (freqDeg (treePhase (dispBasePoly (nlsDispersion d)) nlsExT2) : ℝ) ≤ 2 := by
    exact_mod_cast freqDeg_treePhase_nlsExT2_le d
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdom : adaptWordDom n r 0 (treePhase (dispBasePoly (nlsDispersion d)))
      [nlsExT2, nlsExT1] [m, 0] = 0 := by
    rw [adaptWordDom_cons, List.tail_cons, hd1, add_zero, ite_eq_left]
    rw [adaptSplitCond_cons, List.tail_cons, hd1, add_zero]
    simp only [List.length_singleton, Nat.reduceAdd, List.headD_cons, Finset.Icc_self,
      Finset.sum_singleton, Nat.sub_self, wordPrefix_zero, adaptWordDom_nil, freqDeg_zero,
      Nat.cast_zero, mul_zero, add_zero]
    push_cast at hcond ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ)
      (freqDeg (treePhase (dispBasePoly (nlsDispersion d)) nlsExT2))]
  have hsum := adaptWordDom_add_adaptWordLow_cons n r 0
    (treePhase (dispBasePoly (nlsDispersion d))) nlsExT2 [nlsExT1] m [0]
  rw [hdom, zero_add, hd1, add_zero] at hsum
  exact ⟨hdom, hsum⟩

/-! ### 5. Part 2 under the Taylor-remainder threshold `(r + ℓ - m_ℓ) deg ≤ 2` (`r' ↦ r' - 1`) -/

/-- Under the Taylor-remainder threshold `(r + ℓ - m_ℓ) deg ≤ 2` at `r = 0` (`adaptWordDom 2 (-1)`),
$\mathscr{F}_{\mathrm{dom}}(T_1, 0) = 0$ and $\mathscr{F}_{\mathrm{low}}(T_1, 0) = \mathscr{F}(T_1)$
(matching lines 4124–4125 and 4133). -/
theorem adaptWordDom_nlsExT1_remOrder (d : ℕ) :
    adaptWordDom 2 (-1) 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT1] [0] = 0 ∧
      adaptWordLow 2 (-1) 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT1] [0] =
        treePhase (dispBasePoly (nlsDispersion d)) nlsExT1 :=
  adaptWordDom_singleton_zero_of_bound (freqDeg_treePhase_nlsExT1_le d)
    (by norm_num) (by norm_num)

/-- Under the Taylor-remainder threshold `(r + ℓ - m_ℓ) deg ≤ 2` at `r = 0`,
$\mathscr{F}_{\mathrm{dom}}(T_2, 0) = 0$ and $\mathscr{F}_{\mathrm{low}}(T_2, 0) = \mathscr{F}(T_2)$
(matching lines 4124–4125 and 4133). -/
theorem adaptWordDom_nlsExT2_remOrder (d : ℕ) :
    adaptWordDom 2 (-1) 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT2] [0] = 0 ∧
      adaptWordLow 2 (-1) 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT2] [0] =
        treePhase (dispBasePoly (nlsDispersion d)) nlsExT2 :=
  adaptWordDom_singleton_zero_of_bound (freqDeg_treePhase_nlsExT2_le d)
    (by norm_num) (by norm_num)

/-- Under the Taylor-remainder threshold `(r + ℓ - m_ℓ) deg ≤ 2` at `r = 0`, for every weight
$m \ge 1$ (in particular $m \in \{1, 2\}$), $\mathscr{F}_{\mathrm{dom}}(T_2 T_1, m\,0) = 0$ and
$\mathscr{F}_{\mathrm{low}}(T_2 T_1, m\,0) = \mathscr{F}(T_2)$ (matching lines 4127–4129). -/
theorem adaptWordDom_nlsExT2T1_remOrder (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    adaptWordDom 2 (-1) 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT2, nlsExT1] [m, 0] =
        0 ∧
      adaptWordLow 2 (-1) 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT2, nlsExT1] [m, 0] =
        treePhase (dispBasePoly (nlsDispersion d)) nlsExT2 :=
  adaptWordDom_nlsExT2T1_zero_of_bound (adaptWordDom_nlsExT1_remOrder d).1 hm (by norm_num)

/-- Complete evaluation of Example `discretisation_int` Part 2 (lines 4137–4143) under the
Taylor-remainder adaptive splitting at $n = 2$ (`r' ↦ adaptiveDomEval 2 ((r' : ℤ) - 1) 0`):
$\Psi^{2,0}_{m,0}(T_1)(t) = -i t\,\mathbf{1}_{m=1}$, $(\Pi^{2,1} T_2)(t) = -i t$,
$\Psi^{2,0}_{0,1}(T_2 T_1)(t) = \Psi^{2,0}_{1,0}(T_2 T_1)(t) = 0$,
$\Psi^{2,0}_{2,0}(T_2 T_1)(t) = -i^2 t^2 / 2$, and $(\Pi^{2,2} T_3)(t) = -t^2 / 2$. -/
theorem approxTreeOsc_nlsExT3_two_remOrder {d : ℕ} (κ : Fin 5 → Fin d → ℤ) (t : ℝ) :
    let P := dispBasePoly (nlsDispersion d)
    let ω : EdgeLabel → SymFreq (Fin 5) → ℝ := fun o k ↦ evalFreqPoly κ (edgePoly P o k)
    let domS : ℕ → Word (Fin 5) → List ℕ → ℝ := fun r' ↦ adaptiveDomEval 2 ((r' : ℤ) - 1) 0 P κ
    let lowS : ℕ → Word (Fin 5) → List ℕ → ℝ := fun r' ↦ adaptiveLowEval 2 ((r' : ℤ) - 1) 0 P κ
    (∀ m : ℕ, psiVal (domS 0) (lowS 0) (fun _ _ ↦ 1) 0 m false [nlsExT1] t =
        if m = 1 then -Complex.I * (t : ℂ) else 0) ∧
      approxTreeOsc ω domS lowS (fun _ _ ↦ 1) 1 nlsExT2 t = -Complex.I * (t : ℂ) ∧
      psiVal (domS 0) (lowS 0) (fun _ _ ↦ 1) 0 0 true [nlsExT2, nlsExT1] t = 0 ∧
      psiVal (domS 0) (lowS 0) (fun _ _ ↦ 1) 0 1 false [nlsExT2, nlsExT1] t = 0 ∧
      psiVal (domS 0) (lowS 0) (fun _ _ ↦ 1) 0 2 false [nlsExT2, nlsExT1] t =
        -(Complex.I ^ 2) * (t : ℂ) ^ 2 / 2 ∧
      approxTreeOsc ω domS lowS (fun _ _ ↦ 1) 2 nlsExT3 t = -((t : ℂ) ^ 2) / 2 := by
  intro P ω domS lowS
  refine part2_eval_of_dom_zero ω domS lowS (adaptiveDomEval_nil 2 _ 0 P κ []) ?_ ?_ ?_ t
  · dsimp only [domS]
    rw [adaptiveDomEval_def, Nat.cast_zero, zero_sub, (adaptWordDom_nlsExT1_remOrder d).1, map_zero]
  · dsimp only [domS]
    rw [adaptiveDomEval_def, Nat.cast_zero, zero_sub, (adaptWordDom_nlsExT2_remOrder d).1, map_zero]
  · dsimp only [domS]
    rw [adaptiveDomEval_def, Nat.cast_zero, zero_sub,
      (adaptWordDom_nlsExT2T1_remOrder d le_rfl).1, map_zero]

/-! ### 6. Part 2 under the literal printed `adaptApproxTreeOsc` at threshold $n = 4$ -/

/-- Under the literal printed `\eqref{cond_split}` at its exact full-Taylor threshold $n = 4$
with $r = 0$, $\mathscr{F}^{4,0}_{\mathrm{dom}}(T_1, 0) = 0$ and
$\mathscr{F}^{4,0}_{\mathrm{low}}(T_1, 0) = \mathscr{F}(T_1)$. -/
theorem adaptWordDom_nlsExT1_four (d : ℕ) :
    adaptWordDom 4 0 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT1] [0] = 0 ∧
      adaptWordLow 4 0 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT1] [0] =
        treePhase (dispBasePoly (nlsDispersion d)) nlsExT1 :=
  adaptWordDom_singleton_zero_of_bound (freqDeg_treePhase_nlsExT1_le d)
    (by norm_num) (by norm_num)

/-- Under the literal printed `\eqref{cond_split}` at $n = 4, r = 0$,
$\mathscr{F}^{4,0}_{\mathrm{dom}}(T_2, 0) = 0$ and
$\mathscr{F}^{4,0}_{\mathrm{low}}(T_2, 0) = \mathscr{F}(T_2)$. -/
theorem adaptWordDom_nlsExT2_four (d : ℕ) :
    adaptWordDom 4 0 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT2] [0] = 0 ∧
      adaptWordLow 4 0 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT2] [0] =
        treePhase (dispBasePoly (nlsDispersion d)) nlsExT2 :=
  adaptWordDom_singleton_zero_of_bound (freqDeg_treePhase_nlsExT2_le d)
    (by norm_num) (by norm_num)

/-- Under the literal printed `\eqref{cond_split}` at $n = 4, r = 0$, for every $m \ge 1$
(in particular $m \in \{1, 2\}$), $\mathscr{F}^{4,0}_{\mathrm{dom}}(T_2 T_1, m\,0) = 0$ and
$\mathscr{F}^{4,0}_{\mathrm{low}}(T_2 T_1, m\,0) = \mathscr{F}(T_2)$. -/
theorem adaptWordDom_nlsExT2T1_four (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    adaptWordDom 4 0 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT2, nlsExT1] [m, 0] =
        0 ∧
      adaptWordLow 4 0 0 (treePhase (dispBasePoly (nlsDispersion d))) [nlsExT2, nlsExT1] [m, 0] =
        treePhase (dispBasePoly (nlsDispersion d)) nlsExT2 :=
  adaptWordDom_nlsExT2T1_zero_of_bound (adaptWordDom_nlsExT1_four d).1 hm (by norm_num)

/-- Complete evaluation of Example `discretisation_int` Part 2 under the literal
`adaptApproxTreeOsc` from `LowRegularityScheme` at its exact full-Taylor threshold $n = 4$:
$\Psi^{4,0}_{m,0}(T_1)(t) = -i t\,\mathbf{1}_{m=1}$, $(\Pi^{4,1} T_2)(t) = -i t$,
$\Psi^{4,0}_{0,1}(T_2 T_1)(t) = \Psi^{4,0}_{1,0}(T_2 T_1)(t) = 0$,
$\Psi^{4,0}_{2,0}(T_2 T_1)(t) = -i^2 t^2 / 2$, and $(\Pi^{4,2} T_3)(t) = -t^2 / 2$. -/
theorem adaptApproxTreeOsc_nlsExT3_two_four {d : ℕ} (κ : Fin 5 → Fin d → ℤ) (t : ℝ) :
    let P := dispBasePoly (nlsDispersion d)
    (∀ m : ℕ, adaptPsiVal 4 0 0 P κ (fun _ _ ↦ 1) m false [nlsExT1] t =
        if m = 1 then -Complex.I * (t : ℂ) else 0) ∧
      adaptApproxTreeOsc 4 0 P κ (fun _ _ ↦ 1) 1 nlsExT2 t = -Complex.I * (t : ℂ) ∧
      adaptPsiVal 4 0 0 P κ (fun _ _ ↦ 1) 0 true [nlsExT2, nlsExT1] t = 0 ∧
      adaptPsiVal 4 0 0 P κ (fun _ _ ↦ 1) 1 false [nlsExT2, nlsExT1] t = 0 ∧
      adaptPsiVal 4 0 0 P κ (fun _ _ ↦ 1) 2 false [nlsExT2, nlsExT1] t =
        -(Complex.I ^ 2) * (t : ℂ) ^ 2 / 2 ∧
      adaptApproxTreeOsc 4 0 P κ (fun _ _ ↦ 1) 2 nlsExT3 t = -((t : ℂ) ^ 2) / 2 := by
  intro P
  have h := part2_eval_of_dom_zero
    (fun o k ↦ evalFreqPoly κ (edgePoly P o k))
    (fun r' ↦ adaptiveDomEval 4 (r' : ℤ) 0 P κ)
    (fun r' ↦ adaptiveLowEval 4 (r' : ℤ) 0 P κ)
    (adaptiveDomEval_nil 4 0 0 P κ [])
    (by rw [adaptiveDomEval_def, Nat.cast_zero, (adaptWordDom_nlsExT1_four d).1, map_zero])
    (by rw [adaptiveDomEval_def, Nat.cast_zero, (adaptWordDom_nlsExT2_four d).1, map_zero])
    (by rw [adaptiveDomEval_def, Nat.cast_zero, (adaptWordDom_nlsExT2T1_four d le_rfl).1, map_zero])
    t
  simpa only [adaptPsiVal_def, adaptApproxTreeOsc_def, Nat.cast_zero] using h

end Papers.arxiv_2511_07838
