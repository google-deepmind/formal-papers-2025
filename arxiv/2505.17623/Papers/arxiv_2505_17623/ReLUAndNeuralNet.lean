module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Rahimi, Babak H. Khalaj, Mohammad Ali
   Maddah-Ali, "\texttt{Range-Arithmetic}: Verifiable Deep Learning Inference on an Untrusted
   Party", arXiv:2505.17623, https://arxiv.org/abs/2505.17623. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17623.MatrixMultiplication
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Verifiable ReLU Activation and Neural Network Layer Composition

Formalizes Section 3.2 (Equations (5)–(6)), the oracle-evaluation sum-check and algebraic
correctness core of Algorithms 7–8 (with full interactive protocols formalized in
`ReLUSumcheckProtocol.lean` and `ReLUProtocol.lean`), Section 3.3 (modular neural network
verification), and an unconditional concrete non-vacuity witness using the Section 4.1 fixed-point
format (`t = 6`, `s = 8`) over `ZMod 65537` for `arXiv:2505.17623`.

Directly reuses `Cslib.BitString.multilinearExtension` and `Cslib.Interactive.Sumcheck`
(`proof_complete`, `proof_sound`) from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2505_17623.intReLU`, `Papers.arxiv_2505_17623.matrixReLU`: integer and
  entrywise matrix ReLU `max 0 x = (x + |x|) / 2` (`main.tex:485`).
* `Papers.arxiv_2505_17623.idMatrixMLE`, `Papers.arxiv_2505_17623.idSlicePoly`: multilinear
  extension `Ĩ(s, x)` of the identity matrix and its `s`-slice (`main.tex:487-500`).
* `Papers.arxiv_2505_17623.reluEqPoly`, `Papers.arxiv_2505_17623.reluSumcheckPoly`: the
  Equation (5) multilinear polynomial and the degree-3 Equation (6) sum-check summand
  `f(x) = Ĩ(s, x) · (ã(x)^2 - ỹ(x)^2)` (`main.tex:487-500`, Algorithm 7).
* `Papers.arxiv_2505_17623.FixedPointNetwork`, `Papers.arxiv_2505_17623.evalNetwork`,
  `Papers.arxiv_2505_17623.VerifiedNetworkTrace`: sequential fixed-point neural networks
  composing matrix-multiplication-with-rounding and ReLU layers (Section 3.3, `main.tex:502-506`).

## Main results

* `Papers.arxiv_2505_17623.symField_abs_unique`,
  `Papers.arxiv_2505_17623.symField_relu_of_abs_and_double`: uniqueness of symmetric-field
  absolute value and ReLU from non-negativity, `a^2 = y^2`, and `2 * b = a + y`.
* `Papers.arxiv_2505_17623.eval_idMatrixMLE`,
  `Papers.arxiv_2505_17623.relu_sq_eq_iff_poly_zero`,
  `Papers.arxiv_2505_17623.relu_sq_eq_random_sound`: Equations (5)–(6) characterization and
  Schwartz–Zippel soundness bound `v / |F|`.
* `Papers.arxiv_2505_17623.relu_sumcheck_complete`,
  `Papers.arxiv_2505_17623.relu_sumcheck_sound`: completeness and `3 v / |F|` soundness of the
  oracle-evaluation ReLU sum-check core via `Cslib.Interactive.Sumcheck`.
* `Papers.arxiv_2505_17623.algorithm8_relu_correctness`: end-to-end correctness of Algorithm 8.
* `Papers.arxiv_2505_17623.network_verification_soundness`,
  `Papers.arxiv_2505_17623.network_verification_complete`: inductive soundness and completeness
  of modular layer-by-layer neural network verification (Section 3.3).
* `Papers.arxiv_2505_17623.nonvacuity_witness`: unconditional non-degenerate joint witness over
  `ZMod 65537` (`t = 6`, `s = 8`).
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.BitString Cslib.Interactive
open scoped ENNReal

/-! ### Section 3.2: ReLU and Symmetric Finite Field Characterization -/

/-- Integer ReLU activation `ReLU(x) = max 0 x` (`main.tex:485`). -/
@[expose] def intReLU (x : ℤ) : ℤ :=
  max 0 x

/-- Entrywise integer ReLU on matrices (`main.tex:485`). -/
@[expose] def matrixReLU {ι κ : Type*} (M : Matrix ι κ ℤ) : Matrix ι κ ℤ :=
  Matrix.of fun i j => intReLU (M i j)

/-- Definitional unfolding lemma for `intReLU`. -/
theorem intReLU_def (x : ℤ) : intReLU x = max 0 x := rfl

/-- Entrywise projection lemma for `matrixReLU`. -/
theorem matrixReLU_apply {ι κ : Type*} (M : Matrix ι κ ℤ) (i : ι) (j : κ) :
    matrixReLU M i j = intReLU (M i j) := rfl

/-- Exact identity `2 * ReLU(x) = x + |x|` (`main.tex:485`). -/
theorem two_mul_intReLU (x : ℤ) : 2 * intReLU x = x + |x| := by
  rw [intReLU]
  rcases le_total 0 x with h | h
  · rw [max_eq_right h, abs_of_nonneg h]; ring
  · rw [max_eq_left h, abs_of_nonpos h]; ring

/-- Exact identity `ReLU(x) = (x + |x|) / 2` (`main.tex:485`). -/
theorem intReLU_eq_add_abs_div_two (x : ℤ) : intReLU x = (x + |x|) / 2 := by
  rw [← two_mul_intReLU x, Int.mul_ediv_cancel_left _ (by decide)]

/-- If `x` lies in `symmetricResidueSet p`, then so does `intReLU x`. -/
theorem intReLU_mem_symmetricResidueSet {p : ℕ} {x : ℤ} (hx : x ∈ symmetricResidueSet p) :
    intReLU x ∈ symmetricResidueSet p := by
  rw [mem_symmetricResidueSet_iff] at hx ⊢
  rw [intReLU]
  rcases le_total 0 x with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private theorem prime_int_dvd_mul {p : ℕ} (hp : p.Prime) {u v : ℤ} (h : (p : ℤ) ∣ u * v) :
    (p : ℤ) ∣ u ∨ (p : ℤ) ∣ v := by
  have hnat : p ∣ u.natAbs * v.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.natCast_dvd.mp h
  rcases hp.dvd_mul.mp hnat with hu | hv
  · exact Or.inl (Int.natCast_dvd.mpr hu)
  · exact Or.inr (Int.natCast_dvd.mpr hv)

/-- In a symmetric prime field `ZMod p` (`p > 2`), a non-negative element `y` satisfying
`a^2 = y^2` must have symmetric representative equal to `|symRep a|` (`main.tex:485-492`). -/
theorem symField_abs_unique {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {a y : ZMod p}
    (hy_nonneg : 0 ≤ symRep y) (hsq : a ^ 2 = y ^ 2) :
    symRep y = |symRep a| := by
  have hfac : (y - a) * (y + a) = 0 := by
    linear_combination -hsq
  have hcoe : (((symRep y - symRep a) * (symRep y + symRep a) : ℤ) : ZMod p) = 0 := by
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_add, coe_symRep] using hfac
  have hdvd : (p : ℤ) ∣ (symRep y - symRep a) * (symRep y + symRep a) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcoe
  rcases prime_int_dvd_mul hp hdvd with hsub | hadd
  · have hya : y = a := by
      have h0 : ((symRep y - symRep a : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hsub
      rw [Int.cast_sub, coe_symRep, coe_symRep] at h0
      exact sub_eq_zero.mp h0
    subst hya
    exact (abs_of_nonneg hy_nonneg).symm
  · have hya : y = -a := by
      have h0 : ((symRep y + symRep a : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hadd
      rw [Int.cast_add, coe_symRep, coe_symRep] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [hya, symRep_neg hp hp2] at hy_nonneg ⊢
    have ha_nonpos : symRep a ≤ 0 := by omega
    exact (abs_of_nonpos ha_nonpos).symm

/-- In a symmetric prime field `ZMod p` (`p > 2`), if `0 ≤ symRep y`, `a^2 = y^2`, and
`2 * b = a + y`, then `symRep b = ReLU(symRep a)` and `b = (ReLU(symRep a) : ZMod p)`
(`main.tex:485`, Algorithm 8). -/
theorem symField_relu_of_abs_and_double {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {a y b : ZMod p}
    (hy_nonneg : 0 ≤ symRep y) (hsq : a ^ 2 = y ^ 2) (hdouble : 2 * b = a + y) :
    symRep b = intReLU (symRep a) ∧ b = (intReLU (symRep a) : ZMod p) := by
  have hy_abs : symRep y = |symRep a| := symField_abs_unique hp hp2 hy_nonneg hsq
  have hdiff : 2 * (b - (intReLU (symRep a) : ZMod p)) = 0 := by
    have ha_coe : (symRep a : ZMod p) = a := coe_symRep a
    have hy_coe : ((|symRep a| : ℤ) : ZMod p) = y := by
      rw [← hy_abs]
      exact coe_symRep y
    have h2r : ((2 * intReLU (symRep a) : ℤ) : ZMod p) =
        ((symRep a + |symRep a| : ℤ) : ZMod p) := congrArg Int.cast (two_mul_intReLU (symRep a))
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, ha_coe, hy_coe] at h2r
    linear_combination hdouble - h2r
  have hcoe : ((2 * (symRep b - intReLU (symRep a)) : ℤ) : ZMod p) = 0 := by
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, coe_symRep] using hdiff
  have hdvd : (p : ℤ) ∣ 2 * (symRep b - intReLU (symRep a)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcoe
  have hnot2 : ¬ (p : ℤ) ∣ 2 := by
    intro h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp h2)
    omega
  have hdvd_diff : (p : ℤ) ∣ symRep b - intReLU (symRep a) :=
    (prime_int_dvd_mul hp hdvd).resolve_left hnot2
  have hb_eq : b = (intReLU (symRep a) : ZMod p) := by
    have h0 : ((symRep b - intReLU (symRep a) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_diff
    rw [Int.cast_sub, coe_symRep] at h0
    exact sub_eq_zero.mp h0
  have hmem : intReLU (symRep a) ∈ symmetricResidueSet p :=
    intReLU_mem_symmetricResidueSet (symRep_mem_symmetricResidueSet hp hp2 a)
  refine ⟨?_, hb_eq⟩
  rw [hb_eq]
  exact symRep_intCast_of_mem hp hp2 hmem

/-- Homomorphic commitment check in Step 8 of Algorithm 8 (`main.tex:821`):
`2 • P_B = P_A + P_Y` holds whenever `2 * b i = a i + y i` coordinatewise. -/
theorem algorithm8_relu_commit_eq {ι F G : Type*} [Fintype ι] [Ring F] [AddCommGroup G]
    [Module F G] (g : ι → G) (a y b : ι → F) (h : ∀ i, 2 * b i = a i + y i) :
    (2 : F) • vectorCommit g b = vectorCommit g a + vectorCommit g y := by
  rw [← vectorCommit_smul, ← vectorCommit_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [h i]

/-! ### Equations (5)–(6) and Algorithm 7: Identity-Matrix MLE and ReLU Sum-Check -/

/-- Boolean-hypercube identity matrix function `I(x, y) = 1` iff `x = y` (`main.tex:489-492`). -/
@[expose] def idMatrixFunc (v : ℕ) {F : Type*} [CommRing F] : (Fin v ⊕ Fin v → Bool) → F :=
  fun x => if x ∘ Sum.inl = x ∘ Sum.inr then 1 else 0

/-- Multilinear extension `Ĩ : MvPolynomial (Fin v ⊕ Fin v) F` of the `2^v × 2^v` identity matrix
(`main.tex:489-492`). -/
noncomputable abbrev idMatrixMLE (v : ℕ) {F : Type*} [CommRing F] :
    MvPolynomial (Fin v ⊕ Fin v) F :=
  mle (idMatrixFunc v)

/-- Explicit closed form for `Ĩ(s, x) = ∏ i, (s i * x i + (1 - s i) * (1 - x i))`
(`main.tex:492`, `main.tex:784`). -/
theorem eval_idMatrixMLE {v : ℕ} {F : Type*} [CommRing F] (s x : Fin v → F) :
    MvPolynomial.eval (Sum.elim s x) (idMatrixMLE v) =
      ∏ i : Fin v, (s i * x i + (1 - s i) * (1 - x i)) := by
  rw [idMatrixMLE, eval_multilinearExtension_eq_sum]
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin v) (Fin v) Bool) _
    (fun p => idMatrixFunc v (Sum.elim p.1 p.2) *
      MvPolynomial.eval (Sum.elim s x) (indicatorPoly (Sum.elim p.1 p.2)))
    (fun f => by
      have hf : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by funext z; cases z <;> rfl
      simp [Equiv.sumArrowEquivProdArrow, hf])]
  rw [Fintype.sum_prod_type]
  have hdiag :
      (∑ b : Fin v → Bool, ∑ c : Fin v → Bool,
        idMatrixFunc (F := F) v (Sum.elim b c) *
          MvPolynomial.eval (Sum.elim s x) (indicatorPoly (Sum.elim b c))) =
      ∑ b : Fin v → Bool,
        ∏ i : Fin v, if b i then s i * x i else (1 - s i) * (1 - x i) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · simp only [idMatrixFunc, Sum.elim_comp_inl, Sum.elim_comp_inr, ↓reduceIte, one_mul]
      rw [eval_indicatorPoly_sum, eval_indicatorPoly_apply, eval_indicatorPoly_apply,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases b i <;> rfl
    · intro c _ hcb
      have hne : b ≠ c := hcb.symm
      simp [idMatrixFunc, hne]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hdiag]
  symm
  calc
    ∏ i : Fin v, (s i * x i + (1 - s i) * (1 - x i))
        = ∏ i : Fin v, ∑ c : Bool, if c then s i * x i else (1 - s i) * (1 - x i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [Fintype.sum_bool]
          simp
    _ = ∑ b : Fin v → Bool, ∏ i : Fin v, if b i then s i * x i else (1 - s i) * (1 - x i) :=
          Fintype.prod_sum _

/-- Symmetry `Ĩ(s, x) = Ĩ(x, s)` reconciling Equations (5) and (6) (`main.tex:489`, `main.tex:497`).
-/
theorem eval_idMatrixMLE_comm {v : ℕ} {F : Type*} [CommRing F] (s x : Fin v → F) :
    MvPolynomial.eval (Sum.elim s x) (idMatrixMLE v) =
      MvPolynomial.eval (Sum.elim x s) (idMatrixMLE v) := by
  rw [eval_idMatrixMLE, eval_idMatrixMLE]
  refine Finset.prod_congr rfl fun i _ => by ring

/-- Evaluating `Ĩ(s, bitPoint b)` equals `eval s (indicatorPoly b)`. -/
theorem eval_idMatrixMLE_right_bitPoint {v : ℕ} {F : Type*} [CommRing F]
    (s : Fin v → F) (b : Fin v → Bool) :
    MvPolynomial.eval (Sum.elim s (bitPoint b)) (idMatrixMLE v) =
      MvPolynomial.eval s (indicatorPoly b) := by
  rw [eval_idMatrixMLE, eval_indicatorPoly_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hb : b i <;> simp [bitPoint, bitVal, hb]

/-- The `s`-slice polynomial `x ↦ Ĩ(s, x)` as a multilinear polynomial in `x : Fin v → F`. -/
@[expose] noncomputable def idSlicePoly {v : ℕ} {F : Type*} [CommRing F] (s : Fin v → F) :
    MvPolynomial (Fin v) F :=
  ∏ i : Fin v, (C (s i) * X i + C (1 - s i) * (1 - X i))

/-- Evaluating `idSlicePoly s` at `x` equals `Ĩ(s, x)`. -/
theorem eval_idSlicePoly {v : ℕ} {F : Type*} [CommRing F] (s x : Fin v → F) :
    MvPolynomial.eval x (idSlicePoly s) = MvPolynomial.eval (Sum.elim s x) (idMatrixMLE v) := by
  rw [idSlicePoly, map_prod, eval_idMatrixMLE]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- `idSlicePoly s` is multilinear in all `v` variables. -/
theorem idSlicePoly_isMultilinear {v : ℕ} {F : Type*} [CommRing F] (s : Fin v → F) :
    IsMultilinear (idSlicePoly s) := by
  classical
  rw [isMultilinear_iff_degreeOf]
  intro j
  by_cases hnt : Nontrivial F
  · rw [idSlicePoly]
    refine (degreeOf_prod_le j _ _).trans ?_
    calc
      ∑ i : Fin v, (C (s i) * X i + C (1 - s i) * (1 - X i) : MvPolynomial (Fin v) F).degreeOf j
          ≤ ∑ i : Fin v, if j = i then 1 else 0 := Finset.sum_le_sum fun i _ => by
            have hX : (X i : MvPolynomial (Fin v) F).degreeOf j = if j = i then 1 else 0 :=
              degreeOf_X j i
            have h1 : (C (s i) * X i : MvPolynomial (Fin v) F).degreeOf j ≤
                if j = i then 1 else 0 := by
              refine (degreeOf_mul_le j _ _).trans ?_
              rw [degreeOf_C, zero_add, hX]
            have h2 : (C (1 - s i) * (1 - X i) : MvPolynomial (Fin v) F).degreeOf j ≤
                if j = i then 1 else 0 := by
              refine (degreeOf_mul_le j _ _).trans ?_
              rw [degreeOf_C, zero_add]
              refine (degreeOf_sub_le j _ _).trans (max_le ?_ ?_)
              · rw [← C_1, degreeOf_C]; exact Nat.zero_le _
              · rw [hX]
            exact (degreeOf_add_le j _ _).trans (max_le h1 h2)
      _ = 1 := by simp
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Subsingleton.elim (idSlicePoly s) 0, degreeOf_zero]
    exact Nat.zero_le 1

/-- The multilinear polynomial in Equation (5) (`main.tex:489`):
`Q(s) = ∑_{x ∈ {0,1}^v} Ĩ(s, x) · (ã(x)^2 - ỹ(x)^2)`. -/
@[expose] noncomputable def reluEqPoly {v : ℕ} {F : Type*} [CommRing F]
    (a y : (Fin v → Bool) → F) : MvPolynomial (Fin v) F :=
  mle fun b => a b ^ 2 - y b ^ 2

/-- Evaluating `reluEqPoly a y` at any point `s` gives the exact RHS of Equation (5) / (6)
(`main.tex:489, 497`). -/
theorem eval_reluEqPoly {v : ℕ} {F : Type*} [CommRing F]
    (a y : (Fin v → Bool) → F) (s : Fin v → F) :
    MvPolynomial.eval s (reluEqPoly a y) =
      ∑ x : Fin v → Bool,
        MvPolynomial.eval (Sum.elim s (bitPoint x)) (idMatrixMLE v) *
          (MvPolynomial.eval (bitPoint x) (mle a) ^ 2 -
            MvPolynomial.eval (bitPoint x) (mle y) ^ 2) := by
  rw [reluEqPoly, eval_multilinearExtension_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eval_idMatrixMLE_right_bitPoint, eval_multilinearExtension, eval_multilinearExtension,
    mul_comm]

/-- **Equation (5) characterization (`main.tex:489-493`)**: over any
integral domain `F`, coordinatewise square equality `∀ b, a b ^ 2 = y b ^ 2` holds iff the
multilinear polynomial `reluEqPoly a y` is identically zero. -/
theorem relu_sq_eq_iff_poly_zero {v : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    (a y : (Fin v → Bool) → F) :
    (∀ b : Fin v → Bool, a b ^ 2 = y b ^ 2) ↔ reluEqPoly a y = 0 := by
  constructor
  · intro h
    refine eq_zero_of_isMultilinear_of_eval_bitPoint_eq_zero
      (multilinearExtension_mem_restrictDegree _) fun b => ?_
    rw [reluEqPoly, eval_multilinearExtension, h b, sub_self]
  · intro h0 b
    have hev := congrArg (MvPolynomial.eval (bitPoint (R := F) b)) h0
    rw [reluEqPoly, eval_multilinearExtension, map_zero] at hev
    exact sub_eq_zero.mp hev

/-- **Schwartz–Zippel soundness for Equation (5) → Equation (6) (`main.tex:492-498`)**: if
`a b ^ 2 ≠ y b ^ 2` at some point `b ∈ {0, 1}^v`, then a uniformly random challenge `s ∈ F^v`
satisfies Equation (6) with probability at most `v / |F|`. -/
theorem relu_sq_eq_random_sound {v : ℕ} {F : Type*} [Field F] [Fintype F]
    (a y : (Fin v → Bool) → F) (hne : ∃ b : Fin v → Bool, a b ^ 2 ≠ y b ^ 2) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin v → F)).toOuterMeasure
        {s : Fin v → F |
          ∑ x : Fin v → Bool,
            MvPolynomial.eval (Sum.elim s (bitPoint x)) (idMatrixMLE v) *
              (MvPolynomial.eval (bitPoint x) (mle a) ^ 2 -
                MvPolynomial.eval (bitPoint x) (mle y) ^ 2) = 0} ≤
      (v : ℝ≥0∞) / Fintype.card F := by
  have hpoly : reluEqPoly a y ≠ 0 := by
    intro h0
    obtain ⟨b, hb⟩ := hne
    exact hb ((relu_sq_eq_iff_poly_zero a y).mpr h0 b)
  have h0_ml : IsMultilinear (0 : MvPolynomial (Fin v) F) := Submodule.zero_mem _
  have hsz := schwartz_zippel_multilinear hpoly
    (multilinearExtension_mem_restrictDegree _) h0_ml
  have hset :
      {s : Fin v → F |
        ∑ x : Fin v → Bool,
          MvPolynomial.eval (Sum.elim s (bitPoint x)) (idMatrixMLE v) *
            (MvPolynomial.eval (bitPoint x) (mle a) ^ 2 -
              MvPolynomial.eval (bitPoint x) (mle y) ^ 2) = 0} =
      {s : Fin v → F |
        MvPolynomial.eval s (reluEqPoly a y) = MvPolynomial.eval s 0} := by
    ext s
    simp only [Set.mem_ofPred_eq, map_zero, eval_reluEqPoly]
  rw [hset]
  exact hsz

/-- The degree-3 sum-check summand `f(x) = Ĩ(s, x) · (ã(x)^2 - ỹ(x)^2)` of Equation (6) and
Algorithm 7 (`main.tex:500, 755`). -/
@[expose] noncomputable def reluSumcheckPoly {v : ℕ} {F : Type*} [CommRing F]
    (a y : (Fin v → Bool) → F) (s : Fin v → F) : MvPolynomial (Fin v) F :=
  idSlicePoly s * (mle a ^ 2 - mle y ^ 2)

/-- Evaluation identity for `reluSumcheckPoly` (`main.tex:500`). -/
theorem eval_reluSumcheckPoly {v : ℕ} {F : Type*} [CommRing F]
    (a y : (Fin v → Bool) → F) (s x : Fin v → F) :
    MvPolynomial.eval x (reluSumcheckPoly a y s) =
      MvPolynomial.eval (Sum.elim s x) (idMatrixMLE v) *
        (MvPolynomial.eval x (mle a) ^ 2 - MvPolynomial.eval x (mle y) ^ 2) := by
  rw [reluSumcheckPoly, map_mul, eval_idSlicePoly, map_sub, map_pow, map_pow]

/-- Each variable has individual degree at most `3` in `reluSumcheckPoly a y s`. -/
theorem degreeOf_reluSumcheckPoly_le {v : ℕ} {F : Type*} [CommRing F]
    (a y : (Fin v → Bool) → F) (s : Fin v → F) (j : Fin v) :
    (reluSumcheckPoly a y s).degreeOf j ≤ 3 := by
  rw [reluSumcheckPoly]
  refine (degreeOf_mul_le j _ _).trans ?_
  have hI : (idSlicePoly s).degreeOf j ≤ 1 :=
    isMultilinear_iff_degreeOf.mp (idSlicePoly_isMultilinear s) j
  have ha : (mle a).degreeOf j ≤ 1 :=
    isMultilinear_iff_degreeOf.mp (multilinearExtension_mem_restrictDegree a) j
  have hy : (mle y).degreeOf j ≤ 1 :=
    isMultilinear_iff_degreeOf.mp (multilinearExtension_mem_restrictDegree y) j
  have ha2 : (mle a ^ 2).degreeOf j ≤ 2 := by
    rw [pow_two]
    exact (degreeOf_mul_le j _ _).trans (by omega)
  have hy2 : (mle y ^ 2).degreeOf j ≤ 2 := by
    rw [pow_two]
    exact (degreeOf_mul_le j _ _).trans (by omega)
  have hsub : (mle a ^ 2 - mle y ^ 2).degreeOf j ≤ 2 :=
    (degreeOf_sub_le j _ _).trans (max_le ha2 hy2)
  omega

/-- The round-0 sum-check partial sum of `reluSumcheckPoly a y s` equals `eval s (reluEqPoly a y)`.
-/
theorem partialSum_reluSumcheckPoly_eq {v : ℕ} {F : Type} [Field F]
    (a y : (Fin v → Bool) → F) (s : Fin v → F) :
    Sumcheck.partialSum (reluSumcheckPoly a y s) Fin.elim0 =
      MvPolynomial.eval s (reluEqPoly a y) := by
  rw [Sumcheck.partialSum, eval_reluEqPoly]
  refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ => Bool) (finCongr (Nat.sub_zero v))) _ _
    fun b => ?_
  rw [eval_reluSumcheckPoly]
  have hpt : Sumcheck.point (F := F) (n := v) Fin.elim0 b =
      bitPoint (Equiv.piCongrLeft' (fun _ => Bool) (finCongr (Nat.sub_zero v)) b) := by
    funext j
    simp only [Sumcheck.point, Nat.not_lt_zero, ↓reduceDIte, bitPoint, bitVal,
      Equiv.piCongrLeft'_apply, finCongr_symm]
    congr 2
  rw [hpt]

/-- **Completeness of the oracle-evaluation ReLU sum-check core** (`main.tex:497-500`),
instantiated from `Cslib.Interactive.Sumcheck.proof_complete` (the full dual-PolyCommit
Algorithm 7 is formalized in `ReLUSumcheckProtocol.lean`). -/
theorem relu_sumcheck_complete {v : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (a y : (Fin v → Bool) → F) (s : Fin v → F) :
    (Sumcheck.proof 3 (reluSumcheckPoly a y s)).Complete World.plain
      (Sumcheck.rel (reluSumcheckPoly a y s) 0) Accept 0 :=
  Sumcheck.proof_complete 3 (reluSumcheckPoly a y s) (degreeOf_reluSumcheckPoly_le a y s)

/-- **Soundness of the oracle-evaluation ReLU sum-check core** (`main.tex:497-500`): a false
sum-check claim is accepted with probability at most `v * (3 / |F|)` (the full dual-PolyCommit
Algorithm 7 is formalized in `ReLUSumcheckProtocol.lean`). -/
theorem relu_sumcheck_sound {v : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (a y : (Fin v → Bool) → F) (s : Fin v → F) :
    (Sumcheck.proof 3 (reluSumcheckPoly a y s)).verifier.Sound
      (oP := Cslib.OracleSpec.empty) World.plain
      (language (Sumcheck.rel (reluSumcheckPoly a y s) 0)) Set.univ
      (v * ((3 : ℝ≥0∞) / Fintype.card F)) :=
  Sumcheck.proof_sound 3 (reluSumcheckPoly a y s) (degreeOf_reluSumcheckPoly_le a y s)

/-- **End-to-end correctness of Algorithm 8 (`main.tex:793-827`)**:
for an odd prime `p > 2` and range bit-width `r` with `2^r - 1 ≤ (p - 1)/2`, if `Y_int` has
entries in `[0, 2^r - 1]`, `A i j ^ 2 = (Y_int i j : ZMod p) ^ 2` (Step 7), and
`2 * B i j = A i j + (Y_int i j : ZMod p)` (Step 8), then `symRep (B i j) = ReLU(symRep (A i j))`
for every entry `(i, j)`. -/
theorem algorithm8_relu_correctness {ι κ : Type*} {p r : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    (A B : Matrix ι κ (ZMod p)) (Y_int : Matrix ι κ ℤ)
    (hY_range : ∀ i j, 0 ≤ Y_int i j ∧ Y_int i j < (2 : ℤ) ^ r)
    (hsq : ∀ i j, A i j ^ 2 = (Y_int i j : ZMod p) ^ 2)
    (hdouble : ∀ i j, 2 * B i j = A i j + (Y_int i j : ZMod p)) :
    ∀ i j, symRep (B i j) = intReLU (symRep (A i j)) := by
  intro i j
  have hY_mem : Y_int i j ∈ symmetricResidueSet p := by
    have ⟨hlo, hhi⟩ := hY_range i j
    have hpow : (2 : ℤ) ^ r - 1 ≤ (((p - 1) / 2 : ℕ) : ℤ) := by
      have hcast : ((2 ^ r - 1 : ℕ) : ℤ) ≤ (((p - 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hr
      rw [Nat.cast_sub (Nat.one_le_pow r 2 (by decide))] at hcast
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hcast
    rw [mem_symmetricResidueSet_iff]
    omega
  have hY_nonneg : 0 ≤ symRep (Y_int i j : ZMod p) := by
    rw [symRep_intCast_of_mem hp hp2 hY_mem]
    exact (hY_range i j).1
  exact (symField_relu_of_abs_and_double hp hp2 hY_nonneg (hsq i j) (hdouble i j)).1

/-! ### Section 3.3: Modular Neural Network Verification -/

/-- A sequential fixed-point neural network with fixed-point format `(t, s)` and batch size `batch`,
mapping `d_in × batch` matrices to `d_out × batch` matrices by composing matrix-multiplication +
rounding layers (Algorithm 1) and ReLU layers (Algorithm 8) (`main.tex:502-506`). -/
inductive FixedPointNetwork (t s batch : ℕ) : ℕ → ℕ → Type where
  /-- Empty (identity) network. -/
  | nil {d : ℕ} : FixedPointNetwork t s batch d d
  /-- Fully connected fixed-point linear layer `X ↦ R(W * X)` followed by `rest`. -/
  | consMatMul {d_in d_mid d_out : ℕ}
      (W : Matrix (Fin d_mid) (Fin d_in) ℤ)
      (rest : FixedPointNetwork t s batch d_mid d_out) :
      FixedPointNetwork t s batch d_in d_out
  /-- Element-wise ReLU activation layer `X ↦ ReLU(X)` followed by `rest`. -/
  | consReLU {d_in d_out : ℕ}
      (rest : FixedPointNetwork t s batch d_in d_out) :
      FixedPointNetwork t s batch d_in d_out

/-- Exact integer fixed-point forward pass of a `FixedPointNetwork`. -/
@[expose] def evalNetwork {t s batch : ℕ} :
    ∀ {d_in d_out : ℕ}, FixedPointNetwork t s batch d_in d_out →
      Matrix (Fin d_in) (Fin batch) ℤ → Matrix (Fin d_out) (Fin batch) ℤ
  | _, _, .nil, X => X
  | _, _, .consMatMul W rest, X => evalNetwork rest (matrixRoundOp s (W * X))
  | _, _, .consReLU rest, X => evalNetwork rest (matrixReLU X)

/-- Base case of `evalNetwork`. -/
theorem evalNetwork_nil {t s batch d : ℕ} (X : Matrix (Fin d) (Fin batch) ℤ) :
    evalNetwork (t := t) (s := s) .nil X = X := rfl

/-- Forward pass equation of `evalNetwork` at a `MatMul + Round` layer. -/
theorem evalNetwork_consMatMul {t s batch d_in d_mid d_out : ℕ}
    (W : Matrix (Fin d_mid) (Fin d_in) ℤ) (rest : FixedPointNetwork t s batch d_mid d_out)
    (X : Matrix (Fin d_in) (Fin batch) ℤ) :
    evalNetwork (.consMatMul W rest) X = evalNetwork rest (matrixRoundOp s (W * X)) := rfl

/-- Forward pass equation of `evalNetwork` at a `ReLU` layer. -/
theorem evalNetwork_consReLU {t s batch d_in d_out : ℕ}
    (rest : FixedPointNetwork t s batch d_in d_out) (X : Matrix (Fin d_in) (Fin batch) ℤ) :
    evalNetwork (.consReLU rest) X = evalNetwork rest (matrixReLU X) := rfl

/-- Inductive layer-by-layer verification predicate for a `FixedPointNetwork` over `ZMod p` with
range bit-width `r` for ReLU (`main.tex:502-506`): each layer's output becomes the next layer's
input and satisfies either the Algorithm 1 checks or the Algorithm 8 checks. -/
inductive VerifiedNetworkTrace (t s p r batch : ℕ) :
    ∀ {d_in d_out : ℕ}, FixedPointNetwork t s batch d_in d_out →
      Matrix (Fin d_in) (Fin batch) ℤ → Matrix (Fin d_out) (Fin batch) ℤ → Prop where
  /-- Base case: empty network verifies `X_out = X_in`. -/
  | nil {d : ℕ} (X : Matrix (Fin d) (Fin batch) ℤ) :
      VerifiedNetworkTrace t s p r batch .nil X X
  /-- Verified fixed-point matrix multiplication + rounding layer (Algorithm 1). -/
  | consMatMul {d_in d_mid d_out : ℕ}
      (W : Matrix (Fin d_mid) (Fin d_in) ℤ)
      (rest : FixedPointNetwork t s batch d_mid d_out)
      (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
      (X_next E_int : Matrix (Fin d_mid) (Fin batch) ℤ)
      (X_out : Matrix (Fin d_out) (Fin batch) ℤ)
      (hfp : ∀ i j, IsFixedPoint t s ((W * X_in) i j))
      (hdecomp : ∀ i j,
        (matrixIntCast p W * matrixIntCast p X_in) i j =
          (E_int i j : ZMod p) + ((2 : ℤ) ^ s : ZMod p) * (X_next i j : ZMod p))
      (hE_range : ∀ i j, 0 ≤ E_int i j + (2 : ℤ) ^ (s - 1) ∧
        E_int i j + (2 : ℤ) ^ (s - 1) < (2 : ℤ) ^ s)
      (hX_range : ∀ i j, 0 ≤ X_next i j + (2 : ℤ) ^ (t + 1) ∧
        X_next i j + (2 : ℤ) ^ (t + 1) < (2 : ℤ) ^ (t + 2))
      (hrest : VerifiedNetworkTrace t s p r batch rest X_next X_out) :
      VerifiedNetworkTrace t s p r batch (.consMatMul W rest) X_in X_out
  /-- Verified ReLU activation layer (Algorithm 8). -/
  | consReLU {d_in d_out : ℕ}
      (rest : FixedPointNetwork t s batch d_in d_out)
      (X_in X_next Y_int : Matrix (Fin d_in) (Fin batch) ℤ)
      (X_out : Matrix (Fin d_out) (Fin batch) ℤ)
      (hIn_sym : ∀ i j, X_in i j ∈ symmetricResidueSet p)
      (hNext_sym : ∀ i j, X_next i j ∈ symmetricResidueSet p)
      (hY_range : ∀ i j, 0 ≤ Y_int i j ∧ Y_int i j < (2 : ℤ) ^ r)
      (hsq : ∀ i j, (X_in i j : ZMod p) ^ 2 = (Y_int i j : ZMod p) ^ 2)
      (hdouble : ∀ i j, 2 * (X_next i j : ZMod p) = (X_in i j : ZMod p) + (Y_int i j : ZMod p))
      (hrest : VerifiedNetworkTrace t s p r batch rest X_next X_out) :
      VerifiedNetworkTrace t s p r batch (.consReLU rest) X_in X_out

/-- **Soundness of modular neural network verification (Section 3.3, `main.tex:502-506`)**:
if a prime `p > 2` has at least `t + s + 3` bits, `1 ≤ s`, and `2^r - 1 ≤ (p - 1)/2`, then any
verified layer-by-layer trace from `X_in` to `X_out` guarantees `X_out = evalNetwork net X_in`. -/
theorem network_verification_soundness {t s p r batch : ℕ} (hs : 1 ≤ s)
    (hp : p.Prime) (hp2 : 2 < p) (hbits : t + s + 3 ≤ p.size) (hr : 2 ^ r - 1 ≤ (p - 1) / 2)
    {d_in d_out : ℕ} {net : FixedPointNetwork t s batch d_in d_out}
    {X_in : Matrix (Fin d_in) (Fin batch) ℤ} {X_out : Matrix (Fin d_out) (Fin batch) ℤ}
    (htrace : VerifiedNetworkTrace t s p r batch net X_in X_out) :
    X_out = evalNetwork net X_in := by
  induction htrace with
  | nil _ => rfl
  | consMatMul W rest X_in X_next E_int X_out hfp hdecomp hE_range hX_range _ ih =>
    have hstep : X_next = matrixRoundOp s (W * X_in) :=
      algorithm1_matmul_rounding_correctness hs hbits W X_in X_next E_int hfp hdecomp
        hE_range hX_range
    rw [evalNetwork, ← hstep]
    exact ih
  | consReLU rest X_in X_next Y_int X_out hIn_sym hNext_sym hY_range hsq hdouble _ ih =>
    have hstep : X_next = matrixReLU X_in := by
      have halg := algorithm8_relu_correctness hp hp2 hr
        (matrixIntCast p X_in) (matrixIntCast p X_next) Y_int hY_range
        (fun i j => by rw [matrixIntCast_entry]; exact hsq i j)
        (fun i j => by rw [matrixIntCast_entry, matrixIntCast_entry]; exact hdouble i j)
      ext i j
      have hij := halg i j
      rw [matrixIntCast_entry, matrixIntCast_entry] at hij
      rw [symRep_intCast_of_mem hp hp2 (hNext_sym i j),
        symRep_intCast_of_mem hp hp2 (hIn_sym i j)] at hij
      exact hij
    rw [evalNetwork, ← hstep]
    exact ih

/-- Predicate expressing that every layer of `net` starting from `X_in` stays within the
fixed-point and symmetric-field range bounds required for honest verification over `ZMod p`. -/
@[expose] def HonestNetworkInRange (t s p r batch : ℕ) :
    ∀ {d_in d_out : ℕ}, FixedPointNetwork t s batch d_in d_out →
      Matrix (Fin d_in) (Fin batch) ℤ → Prop
  | _, _, .nil, _ => True
  | _, _, .consMatMul W rest, X =>
    (∀ i j, IsFixedPoint t s ((W * X) i j)) ∧
      HonestNetworkInRange t s p r batch rest (matrixRoundOp s (W * X))
  | _, _, .consReLU rest, X =>
    (∀ i j, X i j ∈ symmetricResidueSet p) ∧
      (∀ i j, |X i j| < (2 : ℤ) ^ r) ∧
      HonestNetworkInRange t s p r batch rest (matrixReLU X)

/-- **Completeness of modular neural network verification (Section 3.3, `main.tex:502-506`)**:
whenever every intermediate layer stays within `HonestNetworkInRange`, the honest prover's trace
satisfies `VerifiedNetworkTrace` for `evalNetwork net X_in`. -/
theorem network_verification_complete {t s p r batch : ℕ} (hs : 1 ≤ s)
    {d_in d_out : ℕ} (net : FixedPointNetwork t s batch d_in d_out)
    (X_in : Matrix (Fin d_in) (Fin batch) ℤ)
    (hvalid : HonestNetworkInRange t s p r batch net X_in) :
    VerifiedNetworkTrace t s p r batch net X_in (evalNetwork net X_in) := by
  induction net with
  | nil => exact .nil X_in
  | consMatMul W rest ih =>
    obtain ⟨hfp, hrest⟩ := hvalid
    set X_next := matrixRoundOp s (W * X_in)
    set E_int : Matrix _ _ ℤ := Matrix.of fun i j => roundErr s ((W * X_in) i j)
    refine .consMatMul W rest X_in X_next E_int (evalNetwork rest X_next) hfp ?_ ?_ ?_
      (ih X_next hrest)
    · intro i j
      have hcast := congrArg (fun M => M i j) (matrixIntCast_mul p W X_in)
      rw [← hcast]
      have hdec_z : (((W * X_in) i j : ℤ) : ZMod p) =
          ((roundErr s ((W * X_in) i j) +
            (2 : ℤ) ^ s * roundOp s ((W * X_in) i j) : ℤ) : ZMod p) :=
        congrArg Int.cast (roundOp_decomp s ((W * X_in) i j))
      simpa only [matrixIntCast_entry, X_next, E_int, matrixRoundOp_entry, Matrix.of_apply,
        Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hdec_z
    · intro i j
      have hb := roundErr_bounds hs ((W * X_in) i j)
      have hs1 : s - 1 + 1 = s := by omega
      have hsh := (range_shift_iff (s - 1) (roundErr s ((W * X_in) i j))).mp hb
      rw [hs1] at hsh
      exact hsh
    · intro i j
      have hb := roundOp_bounds_of_isFixedPoint hs (hfp i j)
      exact (range_shift_iff (t + 1) (roundOp s ((W * X_in) i j))).mp hb
  | consReLU rest ih =>
    obtain ⟨hIn_sym, hAbs_lt, hrest⟩ := hvalid
    set X_next := matrixReLU X_in
    set Y_int : Matrix _ _ ℤ := Matrix.of fun i j => |X_in i j|
    refine .consReLU rest X_in X_next Y_int (evalNetwork rest X_next) hIn_sym
      (fun i j => intReLU_mem_symmetricResidueSet (hIn_sym i j))
      (fun i j => ⟨abs_nonneg _, hAbs_lt i j⟩) ?_ ?_ (ih X_next hrest)
    · intro i j
      have hsq_z : ((X_in i j ^ 2 : ℤ) : ZMod p) = ((|X_in i j| ^ 2 : ℤ) : ZMod p) :=
        congrArg Int.cast (sq_abs (X_in i j)).symm
      simpa only [Y_int, Matrix.of_apply, Int.cast_pow] using hsq_z
    · intro i j
      have h2_z : ((2 * intReLU (X_in i j) : ℤ) : ZMod p) =
          ((X_in i j + |X_in i j| : ℤ) : ZMod p) :=
        congrArg Int.cast (two_mul_intReLU (X_in i j))
      simpa only [X_next, Y_int, matrixReLU, Matrix.of_apply, Int.cast_mul, Int.cast_ofNat,
        Int.cast_add] using h2_z

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

private def sampleWeight : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 300
    | 0, 1 => -150
    | 1, 0 => -200
    | _, _ => 100

private def sampleInput : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 20
    | 0, 1 => -10
    | 1, 0 => 30
    | _, _ => 40

/-- **Unconditional non-degenerate joint-hypothesis witness** using the Section 4.1 fixed-point
parameters (`t = 6` integer bits, `s = 8` fractional bits) over the Fermat prime field
`ZMod 65537` (`p = 65537 = 2^16 + 1`, `r = 14`):
1. `p = 65537` is prime, `2 < p`, `t + s + 3 = 17 ≤ p.size`, and `2^14 - 1 ≤ (p - 1)/2`;
2. Concrete `2 × 2` matrices `W, X` with both positive and negative fixed-point entries satisfy
   `IsFixedPoint 6 8 ((W * X) i j)` with nonzero fractional rounding remainder, strictly positive
   and strictly negative entries, and verified 2-layer `MatMul+Round → ReLU` execution;
3. The aggregated range proof inner-product identity (Algorithm 6) holds over `ZMod 65537`. -/
theorem nonvacuity_witness :
    Nat.Prime 65537 ∧ 2 < 65537 ∧ 6 + 8 + 3 ≤ (65537 : ℕ).size ∧
    2 ^ 14 - 1 ≤ (65537 - 1) / 2 ∧
    (∃ (W X : Matrix (Fin 2) (Fin 2) ℤ),
      (∀ i j, IsFixedPoint 6 8 ((W * X) i j)) ∧
      roundErr 8 ((W * X) 0 0) ≠ 0 ∧
      (W * X) 0 1 < 0 ∧ 0 < (W * X) 0 0 ∧
      VerifiedNetworkTrace 6 8 65537 14 2 (.consMatMul W (.consReLU .nil)) X
        (evalNetwork (t := 6) (s := 8) (.consMatMul W (.consReLU .nil)) X)) ∧
    (∀ (y z : ZMod 65537),
      vecInner (rangeL (aggBitVec (n := 8) (![15, 200] : Fin 2 → ℕ)) z)
        (rangeR (aggBitComplement (aggBitVec (n := 8) (![15, 200] : Fin 2 → ℕ))) y z) =
      rangeT 8 y z (fun j => ((![15, 200] : Fin 2 → ℕ) j : ZMod 65537))) := by
  have hp : Nat.Prime 65537 := by norm_num
  have hp2 : 2 < 65537 := by decide
  have hbits : 6 + 8 + 3 ≤ (65537 : ℕ).size := by
    rw [bitLength_ge_iff (by decide : 1 ≤ 6 + 8 + 3)]
    norm_num
  have hr : 2 ^ 14 - 1 ≤ (65537 - 1) / 2 := by norm_num
  have hmul_vals :
      (sampleWeight * sampleInput) 0 0 = 1500 ∧ (sampleWeight * sampleInput) 0 1 = -9000 ∧
      (sampleWeight * sampleInput) 1 0 = -1000 ∧ (sampleWeight * sampleInput) 1 1 = 6000 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [sampleWeight, sampleInput, Matrix.mul_apply, Fin.sum_univ_two]
  have hfp : ∀ i j, IsFixedPoint 6 8 ((sampleWeight * sampleInput) i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [isFixedPoint_iff, Fin.zero_eta, Fin.mk_one, hmul_vals] <;> norm_num
  have herr_ne : roundErr 8 ((sampleWeight * sampleInput) 0 0) ≠ 0 := by
    rw [hmul_vals.1]
    decide
  have hneg : (sampleWeight * sampleInput) 0 1 < 0 := by omega
  have hpos : 0 < (sampleWeight * sampleInput) 0 0 := by omega
  have hvalid : HonestNetworkInRange 6 8 65537 14 2
      (.consMatMul sampleWeight (.consReLU .nil)) sampleInput := by
    refine ⟨hfp, ?_, ?_, trivial⟩
    · intro i j
      have hb := roundOp_bounds_of_isFixedPoint (by decide : 1 ≤ 8) (hfp i j)
      rw [matrixRoundOp_entry, mem_symmetricResidueSet_iff]
      omega
    · intro i j
      have hb := roundOp_bounds_of_isFixedPoint (by decide : 1 ≤ 8) (hfp i j)
      rw [matrixRoundOp_entry, abs_lt]
      constructor <;> omega
  have htrace := network_verification_complete (by decide : 1 ≤ 8)
    (.consMatMul sampleWeight (.consReLU .nil)) sampleInput hvalid
  have hrange : ∀ (y z : ZMod 65537),
      vecInner (rangeL (aggBitVec (n := 8) (![15, 200] : Fin 2 → ℕ)) z)
        (rangeR (aggBitComplement (aggBitVec (n := 8) (![15, 200] : Fin 2 → ℕ))) y z) =
      rangeT 8 y z (fun j => ((![15, 200] : Fin 2 → ℕ) j : ZMod 65537)) := fun y z =>
    rangeProof_inner_eq (n := 8) (![15, 200] : Fin 2 → ℕ)
      (fun j => by fin_cases j <;> decide) y z
  exact ⟨hp, hp2, hbits, hr, ⟨sampleWeight, sampleInput, hfp, herr_ne, hneg, hpos, htrace⟩, hrange⟩

end Papers.arxiv_2505_17623
