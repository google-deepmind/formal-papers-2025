module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Fredes, Jean-François Marckert, "A
   combinatorial perspective on the Kemeny constant and more", arXiv:2510.26207,
   https://arxiv.org/abs/2510.26207. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2510_26207.RecursionAndMoments
public import Papers.arxiv_2510_26207.TabooDeterminants

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Eigenvalue Representation of the Kemeny Constant (`arXiv:2510.26207`, Section 2.5)

Formalizes Section 2.5 (`\label{eigen}`, lines 644–705) of Luis Fredes and Jean-François Marckert,
*A combinatorial perspective on the Kemeny constant and more*
(`Main.tex`):

1. **Characteristic polynomial and simplicity of eigenvalue `1`**: factors
   $\det(t\mathrm{Id}_d - \mathsf{M}) = \prod_{i=0}^{d-1}(t - \lambda_i)$ and
   $\det(\mathrm{Id}_d - z\mathsf{M}) = \prod_{i=0}^{d-1}(1 - z\lambda_i)$ over $\mathbb{C}$,
   shows existence of an enumeration with $\lambda_0 = 1$ and $\lambda_i \ne 1$ for
   $1 \le i \le d - 1$ (`exists_eigenvalueEnum_zero_eq_one`), factors
   $\mathbf{K}^{\ge 0}(z) = \prod_{i=1}^{d-1}(1 - z\lambda_i)$, and establishes the partition-sum
   normalization `\label{normalisation}`:
   $\prod_{i=1}^{d-1}(1 - \lambda_i) = \mathbf{K}^{\ge 0}(1) = \mathbf{Z}$.
2. **Second derivative of $\det(\mathrm{Id}_d - x\mathsf{M})$ at $x = 1$**:
   differentiates Corollary `\label{cor:der:det}` at $x = 1$ and applies Kac's identity
   `\label{cor:hsg}` to prove
   $\frac{d^2}{dx^2}\det(\mathrm{Id}_d - x\mathsf{M})\big|_{x=1} = (1 - d)\mathbf{Z} -
   \sum_{v \in V}\pi_v^{(1)}(1)$.
3. **Logarithmic derivative identities and Proposition `\label{prop:eigKem}`**: defines
   $A(z) = -\sum_{i=1}^{d-1}\frac{\lambda_i}{1 - \lambda_i z}$, proves the derivative formulas for
   $\mathbf{K}^{\ge 1}(z) = z\mathbf{K}^{\ge 0}(z)$ and $\det(\mathrm{Id}_d - z\mathsf{M})$,
   evaluates at $z = 1$, and proves
   $\mathbf{Q}^{\ge 1} / \mathbf{Z} = 1 + \sum_{i=1}^{d-1} \frac{1}{1 - \lambda_i}$.

## Main declarations

* `IsEigenvalueEnum`, `exists_eigenvalueEnum_zero_eq_one`,
  `det_sub_smul_eq_prod_eigenvalues`, `det_one_sub_smul_eq_prod_eigenvalues`,
  `kemenyPoly_aeval_eq_prod_eigenvalues`, `eigenvalue_succ_ne_one`,
  `prod_one_sub_eigenvalue_eq_detPartitionSum`.
* `iteratedDeriv_two_det_one_sub_smul_complex_one_eq`,
  `iteratedDeriv_two_det_one_sub_smul_one_eq`.
* `eigenLogDeriv`, `eigenLogDeriv_def`,
  `hasDerivAt_kemenyPoly_aeval`, `deriv_id_mul_kemenyPoly_aeval_eq`,
  `deriv_det_one_sub_smul_eq_eigenLogDeriv`,
  `iteratedDeriv_two_det_one_sub_smul_eq_eigenLogDeriv`,
  `kemenyConstant_complex_eq_one_add_sum_inv_one_sub_eigenvalue`,
  `kemenyConstant_eq_one_add_sum_inv_one_sub_eigenvalue`,
  `stationaryHittingMean_one_eq_one_add_sum_inv_one_sub_eigenvalue`.

## Source correspondence

Corresponds to `Main.tex`, Section 2.5 (lines 644–705):
* Characteristic polynomial factorization and `\label{normalisation}` (lines 647–657):
  `IsEigenvalueEnum`, `exists_eigenvalueEnum_zero_eq_one`,
  `det_sub_smul_eq_prod_eigenvalues`, `det_one_sub_smul_eq_prod_eigenvalues`,
  `kemenyPoly_aeval_eq_prod_eigenvalues`, `prod_one_sub_eigenvalue_eq_detPartitionSum`.
* Lemma `\label{pro:secder}` (lines 667–681):
  `iteratedDeriv_two_det_one_sub_smul_complex_one_eq`,
  `iteratedDeriv_two_det_one_sub_smul_one_eq`.
* Log-derivative identities (lines 690–695) and Proposition `\label{prop:eigKem}` (lines 660–665):
  `eigenLogDeriv`, `deriv_id_mul_kemenyPoly_aeval_eq`,
  `deriv_det_one_sub_smul_eq_eigenLogDeriv`,
  `iteratedDeriv_two_det_one_sub_smul_eq_eigenLogDeriv`,
  `kemenyConstant_complex_eq_one_add_sum_inv_one_sub_eigenvalue`,
  `kemenyConstant_eq_one_add_sum_inv_one_sub_eigenvalue`,
  `stationaryHittingMean_one_eq_one_add_sum_inv_one_sub_eigenvalue`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2510_26207

private lemma re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma im_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma hasDerivAt_aeval_polynomial (p : Polynomial ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Polynomial.aeval w p) (Polynomial.aeval z p.derivative) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun w : ℂ ↦ Polynomial.aeval w (p + q)) =
        (fun w : ℂ ↦ Polynomial.aeval w p) + fun w : ℂ ↦ Polynomial.aeval w q :=
      funext fun w ↦ map_add _ _ _
    rw [hfun, Polynomial.derivative_add, map_add]
    exact hp.add hq
  | monomial n a =>
    have hfun : (fun w : ℂ ↦ Polynomial.aeval w (Polynomial.monomial n a)) =
        fun w : ℂ ↦ (a : ℂ) * w ^ n :=
      funext fun w ↦ by simp [Polynomial.aeval_monomial]
    rw [hfun, Polynomial.derivative_monomial, Polynomial.aeval_monomial]
    simpa [mul_assoc] using ((hasDerivAt_pow n z).const_mul (a : ℂ))

private lemma hasDerivAt_eval_polynomial_real (p : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ p.eval t) (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun t : ℝ ↦ (p + q).eval t) = (fun t : ℝ ↦ p.eval t) + fun t : ℝ ↦ q.eval t :=
      funext fun t ↦ Polynomial.eval_add
    rw [hfun, Polynomial.derivative_add, Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simpa only [Polynomial.eval_monomial, Polynomial.derivative_monomial, mul_assoc] using
      (hasDerivAt_pow n x).const_mul a

private lemma deriv_aeval_re_eq_deriv_eval (p : Polynomial ℝ) (x : ℝ) :
    (deriv (fun w : ℂ ↦ Polynomial.aeval w p) (x : ℂ)).re = deriv (fun t : ℝ ↦ p.eval t) x := by
  rw [(hasDerivAt_aeval_polynomial p (x : ℂ)).deriv,
    (hasDerivAt_eval_polynomial_real p x).deriv, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, re_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (((p.derivative.coeff i : ℂ) * (x : ℂ) ^ i)).re = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma deriv_aeval_im_eq_zero (p : Polynomial ℝ) (x : ℝ) :
    (deriv (fun w : ℂ ↦ Polynomial.aeval w p) (x : ℂ)).im = 0 := by
  rw [(hasDerivAt_aeval_polynomial p (x : ℂ)).deriv, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range, im_finset_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change (((p.derivative.coeff i : ℂ) * (x : ℂ) ^ i)).im = 0
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]

private lemma iteratedDeriv_two_aeval_re_eq_eval (p : Polynomial ℝ) (x : ℝ) :
    (iteratedDeriv 2 (fun w : ℂ ↦ Polynomial.aeval w p) (x : ℂ)).re =
      iteratedDeriv 2 (fun t : ℝ ↦ p.eval t) x := by
  have hc : deriv (fun w : ℂ ↦ Polynomial.aeval w p) =
      fun w : ℂ ↦ Polynomial.aeval w p.derivative :=
    funext fun w ↦ (hasDerivAt_aeval_polynomial p w).deriv
  have hr : deriv (fun t : ℝ ↦ p.eval t) = fun t : ℝ ↦ p.derivative.eval t :=
    funext fun t ↦ (hasDerivAt_eval_polynomial_real p t).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hc, hr]
  exact deriv_aeval_re_eq_deriv_eval p.derivative x

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℂ → ℂ) (g' : ι → ℂ) (z : ℂ) (hg : ∀ i ∈ s, HasDerivAt (g i) (g' i) z) :
    HasDerivAt (fun w : ℂ ↦ ∏ i ∈ s, g i w)
      (∑ i ∈ s, g' i * ∏ j ∈ s.erase i, g j z) z := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s ha ih =>
    have hfun : (fun w : ℂ ↦ ∏ i ∈ insert a s, g i w) =
        (fun w : ℂ ↦ g a w) * fun w : ℂ ↦ ∏ i ∈ s, g i w := by
      ext w; simp [Finset.prod_insert ha]
    rw [hfun]
    have h1 := (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have hsum : ∑ i ∈ insert a s, g' i * ∏ j ∈ (insert a s).erase i, g j z =
        g' a * ∏ j ∈ s, g j z +
          g a z * ∑ i ∈ s, g' i * ∏ j ∈ s.erase i, g j z := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha]), mul_left_comm]
    rwa [hsum]

/-! ### 1. Characteristic polynomial factorization and `\label{normalisation}` -/

section CharacteristicEigenvalues

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate asserting that `lam : Fin (Fintype.card V) → ℂ` enumerates the complex eigenvalues of
`M` counted with algebraic multiplicity, i.e. the complexified characteristic polynomial of `M`
factors as `∏ i, (X - C (lam i))`. -/
def IsEigenvalueEnum (M : Matrix V V ℝ) (lam : Fin (Fintype.card V) → ℂ) : Prop :=
  (M.charpoly).map (algebraMap ℝ ℂ) =
    ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam i))

/-- Unfolding formula for `IsEigenvalueEnum`. -/
theorem isEigenvalueEnum_def (M : Matrix V V ℝ) (lam : Fin (Fintype.card V) → ℂ) :
    IsEigenvalueEnum M lam ↔
      (M.charpoly).map (algebraMap ℝ ℂ) =
        ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam i)) :=
  Iff.rfl

/-- Characteristic determinant identity `det(t • Id - M) = ∏ i, (t - lam i)` over `ℂ`. -/
theorem det_sub_smul_eq_prod_eigenvalues {M : Matrix V V ℝ} {lam : Fin (Fintype.card V) → ℂ}
    (hlam : IsEigenvalueEnum M lam) (t : ℂ) :
    (t • (1 : Matrix V V ℂ) - M.map Complex.ofReal).det =
      ∏ i : Fin (Fintype.card V), (t - lam i) := by
  have hev := congrArg (Polynomial.eval t) hlam
  have hchar : (M.charpoly).map (algebraMap ℝ ℂ) = (M.map (algebraMap ℝ ℂ)).charpoly :=
    (Matrix.charpoly_map M (algebraMap ℝ ℂ)).symm
  rw [hchar, Matrix.eval_charpoly] at hev
  have hmat : t • (1 : Matrix V V ℂ) - M.map Complex.ofReal =
      Matrix.diagonal (fun _ : V ↦ t) - M.map (algebraMap ℝ ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hmat]
  simpa [Polynomial.eval_prod] using hev

/-- Reversed characteristic determinant identity `det(Id - z • M) = ∏ i, (1 - z * lam i)` for all
`z : ℂ` (extending line 650 of `Main.tex` from `z ≠ 0` to all `z ∈ ℂ`). -/
theorem det_one_sub_smul_eq_prod_eigenvalues {M : Matrix V V ℝ} {lam : Fin (Fintype.card V) → ℂ}
    (hlam : IsEigenvalueEnum M lam) (z : ℂ) :
    (1 - z • M.map Complex.ofReal).det = ∏ i : Fin (Fintype.card V), (1 - z * lam i) := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hmat : (1 : Matrix V V ℂ) - z • M.map Complex.ofReal =
        z • (z⁻¹ • (1 : Matrix V V ℂ) - M.map Complex.ofReal) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
    rw [hmat, Matrix.det_smul, det_sub_smul_eq_prod_eigenvalues hlam z⁻¹]
    have hpow : z ^ Fintype.card V = ∏ _ : Fin (Fintype.card V), z := by
      simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    calc
      z * (z⁻¹ - lam i) = z * z⁻¹ - z * lam i := by ring
      _ = 1 - z * lam i := by rw [mul_inv_cancel₀ hz]

/-- Every nonempty row-stochastic matrix `M` admits an eigenvalue enumeration `lam` over `ℂ` with
`lam 0 = 1`. -/
theorem exists_eigenvalueEnum_zero_eq_one [Nonempty V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) :
    ∃ lam : Fin (Fintype.card V) → ℂ, IsEigenvalueEnum M lam ∧ lam 0 = 1 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  let p : Polynomial ℂ := (M.charpoly).map (algebraMap ℝ ℂ)
  have hmon : p.Monic := M.charpoly_monic.map _
  have hdeg : p.natDegree = Fintype.card V := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      Polynomial.natDegree_eq_of_degree_eq_some (Matrix.charpoly_degree_eq_dim M)]
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = Fintype.card V := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, hdeg]
  let l : List ℂ := p.roots.toList
  have hl_len : l.length = Fintype.card V := by
    rw [Multiset.length_toList, hcard]
  let e : Fin l.length ≃ Fin (Fintype.card V) := Fin.castOrderIso hl_len |>.toEquiv
  let lam₀ : Fin (Fintype.card V) → ℂ := fun i ↦ l[(e.symm i).1]
  have hlam₀ : IsEigenvalueEnum M lam₀ := by
    rw [isEigenvalueEnum_def]
    calc
      p = (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
        hsplits.eq_prod_roots_of_monic hmon
      _ = (l.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
        simp [l]
      _ = (List.ofFn fun i : Fin l.length ↦ Polynomial.X - Polynomial.C l[i.1]).prod := by
        rw [show (fun i : Fin l.length ↦ Polynomial.X - Polynomial.C l[i.1]) =
          (fun a ↦ Polynomial.X - Polynomial.C a) ∘ fun i : Fin l.length ↦ l[i.1] from rfl,
          ← List.map_ofFn, List.ofFn_getElem]
      _ = ∏ i : Fin l.length, (Polynomial.X - Polynomial.C l[i.1]) :=
        Fin.prod_ofFn fun i : Fin l.length ↦ Polynomial.X - Polynomial.C l[i.1]
      _ = ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam₀ i)) :=
        (Equiv.prod_comp e.symm fun i : Fin l.length ↦ Polynomial.X - Polynomial.C l[i.1]).symm
  have hdet1 : (1 - (1 : ℂ) • M.map Complex.ofReal).det = 0 := by
    have h1 := detOneSubPoly_eval_one hM
    rw [detOneSubPoly_eval, one_smul] at h1
    have hmap : (1 : Matrix V V ℂ) - M.map Complex.ofReal =
        (algebraMap ℝ ℂ).mapMatrix ((1 : Matrix V V ℝ) - M) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [one_smul, hmap, ← RingHom.map_det (algebraMap ℝ ℂ), h1, map_zero]
  rw [det_one_sub_smul_eq_prod_eigenvalues hlam₀ 1, Finset.prod_eq_zero_iff] at hdet1
  obtain ⟨i₀, _, hi₀⟩ := hdet1
  have hlam_i₀ : lam₀ i₀ = 1 := by linear_combination -hi₀
  let idx0 : Fin (Fintype.card V) := ⟨0, hpos⟩
  let σ := Equiv.swap idx0 i₀
  refine ⟨lam₀ ∘ σ, ?_, ?_⟩
  · rw [isEigenvalueEnum_def, hlam₀]
    exact (Equiv.prod_comp σ fun i ↦ Polynomial.X - Polynomial.C (lam₀ i)).symm
  · change lam₀ (σ idx0) = 1
    simp [σ, hlam_i₀]

private lemma fin_prod_univ_succ_of_pos {n : ℕ} (hn : 0 < n) (f : Fin n → ℂ) :
    ∏ i : Fin n, f i = f ⟨0, hn⟩ * ∏ i : Fin (n - 1), f ⟨i.1 + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact Fin.prod_univ_succ f

/-- Factorization of `kemenyPoly M` over `ℂ`: for any eigenvalue enumeration `lam` with
`lam 0 = 1`, `Polynomial.aeval z (kemenyPoly M) = ∏ i : Fin (|V| - 1), (1 - z * lam (i + 1))`
for all `z : ℂ`. -/
theorem kemenyPoly_aeval_eq_prod_eigenvalues [Nonempty V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) {lam : Fin (Fintype.card V) → ℂ}
    (hlam : IsEigenvalueEnum M lam) (hlam0 : lam ⟨0, Fintype.card_pos⟩ = 1) (z : ℂ) :
    Polynomial.aeval z (kemenyPoly M) =
      ∏ i : Fin (Fintype.card V - 1), (1 - z * lam ⟨i.1 + 1, by omega⟩) := by
  let g : ℂ → ℂ := fun w ↦ ∏ i : Fin (Fintype.card V - 1), (1 - w * lam ⟨i.1 + 1, by omega⟩)
  have hne_z : ∀ w : ℂ, w ≠ 1 → Polynomial.aeval w (kemenyPoly M) = g w := fun w hw ↦ by
    have hdet := det_one_sub_smul_eq_prod_eigenvalues hlam w
    rw [fin_prod_univ_succ_of_pos Fintype.card_pos, hlam0, mul_one] at hdet
    rw [kemenyPoly_aeval_eq_div hM hw, hdet, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hw.symm)]
  have hcont_lhs : Continuous fun w : ℂ ↦ Polynomial.aeval w (kemenyPoly M) :=
    (kemenyPoly M).continuous_aeval
  have hcont_rhs : Continuous g := by
    have hprod_cont : ∀ s : Finset (Fin (Fintype.card V - 1)),
        Continuous fun w : ℂ ↦ ∏ i ∈ s, (1 - w * lam ⟨i.1 + 1, by omega⟩) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        have hfun : (fun w : ℂ ↦ ∏ i ∈ insert a s, (1 - w * lam ⟨i.1 + 1, by omega⟩)) =
            fun w : ℂ ↦ (1 - w * lam ⟨a.1 + 1, by omega⟩) *
              ∏ i ∈ s, (1 - w * lam ⟨i.1 + 1, by omega⟩) := by
          ext w; exact Finset.prod_insert ha
        rw [hfun]
        exact (continuous_const.sub (continuous_id.mul continuous_const)).mul ih
    exact hprod_cont Finset.univ
  have hev : (fun w : ℂ ↦ Polynomial.aeval w (kemenyPoly M)) =ᶠ[𝓝[{1}ᶜ] (1 : ℂ)] g := by
    rw [eventuallyEq_nhdsWithin_iff]
    exact Filter.Eventually.of_forall fun w hw ↦ hne_z w hw
  have hlim := Tendsto.congr' hev (hcont_lhs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  by_cases hz : z = 1
  · subst hz
    exact tendsto_nhds_unique hlim (hcont_rhs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  · exact hne_z z hz

/-- Equation `\label{normalisation}` (line 656):
`∏ i : Fin (|V| - 1), (1 - lam (i + 1)) = detPartitionSum M`. -/
theorem prod_one_sub_eigenvalue_eq_detPartitionSum [Nonempty V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) {lam : Fin (Fintype.card V) → ℂ}
    (hlam : IsEigenvalueEnum M lam) (hlam0 : lam ⟨0, Fintype.card_pos⟩ = 1) :
    ∏ i : Fin (Fintype.card V - 1), (1 - lam ⟨i.1 + 1, by omega⟩) = (detPartitionSum M : ℂ) := by
  have h := kemenyPoly_aeval_eq_prod_eigenvalues hM hlam hlam0 1
  simp only [one_mul] at h
  rw [← h, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, ← kemenyPoly_eval_one hM,
    Polynomial.eval_eq_sum_range, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Simplicity of eigenvalue `1` for an irreducible row-stochastic matrix `M`: every remaining
eigenvalue `lam (i + 1)` satisfies `lam (i + 1) ≠ 1`. -/
theorem eigenvalue_succ_ne_one [Nonempty V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) {lam : Fin (Fintype.card V) → ℂ}
    (hlam : IsEigenvalueEnum M lam) (hlam0 : lam ⟨0, Fintype.card_pos⟩ = 1)
    (i : Fin (Fintype.card V - 1)) :
    lam ⟨i.1 + 1, by omega⟩ ≠ 1 := by
  intro heq
  have hprod := prod_one_sub_eigenvalue_eq_detPartitionSum hM hlam hlam0
  have hzero : ∏ j : Fin (Fintype.card V - 1), (1 - lam ⟨j.1 + 1, by omega⟩) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [heq])
  rw [hzero] at hprod
  exact (detPartitionSum_pos hM hIrr).ne' (Complex.ofReal_eq_zero.mp hprod.symm)

end CharacteristicEigenvalues

/-! ### 2. Second derivative of `det(Id - xM)` at `x = 1` -/

section SecondDerivativeDeterminant

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma deriv_det_one_sub_smul_complex_one {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] :
    deriv (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).det) 1 = -(detPartitionSum M : ℂ) := by
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr) := by
    simpa [Metric.mem_ball, dist_zero_right] using one_lt_hittingOpenRadius hM hIrr
  have h := mul_deriv_det_one_sub_smul_eq hM hIrr h1_mem
  rw [one_mul] at h
  rw [h, detPartitionSum_def, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hittingPgf_one, one_mul, stationaryDetMeasure_def, minorDet_ofReal, Complex.ofReal_one]

/-- Complex second-derivative identity (`\label{pro:secder}`, lines 667–671):
`(d²/dz²) det(Id_d - z M)|_{z=1} = (1 - d) Z - ∑ v, π_v^{(1)}(1)`. -/
theorem iteratedDeriv_two_det_one_sub_smul_complex_one_eq {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) [Nonempty V] :
    iteratedDeriv 2 (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).det) 1 =
      (1 - (Fintype.card V : ℂ)) * (detPartitionSum M : ℂ) -
        ∑ v : V, deriv (minorDetC M v) 1 := by
  have hR1 : 1 < hittingOpenRadius hM hIrr := one_lt_hittingOpenRadius hM hIrr
  let f : ℂ → ℂ := fun z ↦ (1 - z • M.map Complex.ofReal).det
  let g : ℂ → ℂ := fun z ↦ -∑ v : V, hittingPgf hM 1 v v z * minorDetC M v z
  have hev : g =ᶠ[𝓝 (1 : ℂ)] fun z : ℂ ↦ z * deriv f z := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (sub_pos.mpr hR1)] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [show ‖z‖ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ by simpa using norm_add_le (z - 1) 1,
        norm_one (α := ℂ)]
    exact (mul_deriv_det_one_sub_smul_eq hM hIrr hz_ball).symm
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (hittingOpenRadius hM hIrr) := by
    simpa [Metric.mem_ball, dist_zero_right] using hR1
  have hg_has : HasDerivAt g
      (-∑ v : V, (deriv (hittingPgf hM 1 v v) 1 * minorDetC M v 1 +
        hittingPgf hM 1 v v 1 * deriv (minorDetC M v) 1)) 1 := by
    have hterm : ∀ v : V, HasDerivAt (fun z : ℂ ↦ hittingPgf hM 1 v v z * minorDetC M v z)
        (deriv (hittingPgf hM 1 v v) 1 * minorDetC M v 1 +
          hittingPgf hM 1 v v 1 * deriv (minorDetC M v) 1) 1 := fun v ↦ by
      have hp :=
        (analyticOnNhd_hittingPgf_hittingOpenRadius hM hIrr 1 v v 1 h1_mem).differentiableAt
      exact hp.hasDerivAt.mul (differentiable_minorDetC M v 1).hasDerivAt
    have hsum := (HasDerivAt.sum (u := Finset.univ) fun v _ ↦ hterm v).neg
    have hfun : (-(∑ i : V, fun z : ℂ ↦ hittingPgf hM 1 i i z * minorDetC M i z)) = g := by
      ext z; simp [g]
    rwa [hfun] at hsum
  have hderiv_f : deriv f = fun w : ℂ ↦ Polynomial.aeval w (detOneSubPoly M).derivative := by
    ext w
    have heq : f = fun z : ℂ ↦ Polynomial.aeval z (detOneSubPoly M) :=
      funext fun z ↦ (detOneSubPoly_aeval M z).symm
    rw [heq, (hasDerivAt_aeval_polynomial (detOneSubPoly M) w).deriv]
  have hderiv_f_has : HasDerivAt (deriv f) (deriv (deriv f) 1) 1 := by
    rw [hderiv_f]
    simpa [(hasDerivAt_aeval_polynomial (detOneSubPoly M).derivative 1).deriv] using
      hasDerivAt_aeval_polynomial (detOneSubPoly M).derivative 1
  have hlhs_has : HasDerivAt (fun z : ℂ ↦ z * deriv f z)
      (1 * deriv f 1 + 1 * deriv (deriv f) 1) 1 :=
    (hasDerivAt_id (1 : ℂ)).mul hderiv_f_has
  have hderiv_eq : deriv f 1 + iteratedDeriv 2 f 1 =
      -∑ v : V, (deriv (hittingPgf hM 1 v v) 1 * minorDetC M v 1 +
        hittingPgf hM 1 v v 1 * deriv (minorDetC M v) 1) := by
    have h1 := (hlhs_has.congr_of_eventuallyEq hev).deriv
    rw [hg_has.deriv, one_mul, one_mul, ← iteratedDeriv_one, ← iteratedDeriv_succ] at h1
    simpa [iteratedDeriv_one] using h1.symm
  have hterm_val : ∀ v : V,
      deriv (hittingPgf hM 1 v v) 1 * minorDetC M v 1 +
        hittingPgf hM 1 v v 1 * deriv (minorDetC M v) 1 =
      (detPartitionSum M : ℂ) + deriv (minorDetC M v) 1 := fun v ↦ by
    have hpgf_an : AnalyticAt ℂ (hittingPgf hM 1 v v) 1 :=
      analyticOnNhd_hittingPgf_hittingOpenRadius hM hIrr 1 v v 1 h1_mem
    have hpgf_d1 : deriv (hittingPgf hM 1 v v) 1 = (meanHittingTimeReal hM 1 v v : ℂ) := by
      have hfun : Combinatorics.Analytic.complexPgf (hittingLaw hM 1 v v) =
          hittingPgf hM 1 v v :=
        (funext (hittingPgf_def hM 1 v v)).symm
      have hc := Combinatorics.Analytic.deriv_complexPgf_one (μ := hittingLaw hM 1 v v)
        (hfun ▸ hpgf_an)
      exact Complex.ext (by rw [Complex.ofReal_re, meanHittingTimeReal_def, hc.2.1, hfun])
        (by rw [Complex.ofReal_im, ← hfun, hc.2.2])
    have hkac := stationaryDetProb_eq_inv_meanHittingTimeReal hM hIrr v
    have hpi_ne : stationaryDetMeasure M v ≠ 0 := (stationaryDetMeasure_pos hM hIrr v).ne'
    have hZ_ne : detPartitionSum M ≠ 0 := (detPartitionSum_pos hM hIrr).ne'
    have hprod_real : meanHittingTimeReal hM 1 v v * stationaryDetMeasure M v =
        detPartitionSum M := by
      rw [stationaryDetProb_def] at hkac
      have hmul := congrArg
        (fun r : ℝ ↦ r * (detPartitionSum M * meanHittingTimeReal hM 1 v v)) hkac
      have hm_ne : meanHittingTimeReal hM 1 v v ≠ 0 := by
        intro hm0; rw [hm0, inv_zero] at hkac; exact (stationaryDetProb_pos hM hIrr v).ne' hkac
      field_simp [hpi_ne, hZ_ne, hm_ne] at hmul
      linarith
    have hmv1 : minorDetC M v 1 = (stationaryDetMeasure M v : ℂ) := by
      rw [stationaryDetMeasure_def, minorDet_ofReal, Complex.ofReal_one]
    rw [hpgf_d1, hmv1, hittingPgf_one, one_mul, ← Complex.ofReal_mul, hprod_real]
  rw [deriv_det_one_sub_smul_complex_one hM hIrr,
    Finset.sum_congr rfl fun v _ ↦ hterm_val v, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hderiv_eq
  change -(detPartitionSum M : ℂ) + iteratedDeriv 2 f 1 =
    -((Fintype.card V : ℂ) * (detPartitionSum M : ℂ) + ∑ v : V, deriv (minorDetC M v) 1)
    at hderiv_eq
  linear_combination hderiv_eq

/-- Real second-derivative identity (`\label{pro:secder}`, lines 667–671):
`(d²/dx²) det(Id_d - x M)|_{x=1} = (1 - d) Z - ∑ v, π_v^{(1)}(1)`. -/
theorem iteratedDeriv_two_det_one_sub_smul_one_eq {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    (hIrr : M.IsIrreducible) [Nonempty V] :
    iteratedDeriv 2 (fun x : ℝ ↦ (1 - x • M).det) 1 =
      (1 - (Fintype.card V : ℝ)) * detPartitionSum M - ∑ v : V, deriv (minorDet M v) 1 := by
  have h1 : (fun x : ℝ ↦ (1 - x • M).det) = fun x : ℝ ↦ (detOneSubPoly M).eval x :=
    funext fun x ↦ (detOneSubPoly_eval M x).symm
  have h2 : (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).det) =
      fun z : ℂ ↦ Polynomial.aeval z (detOneSubPoly M) :=
    funext fun z ↦ (detOneSubPoly_aeval M z).symm
  have hminor_re : ∀ v : V, (deriv (minorDetC M v) 1).re = deriv (minorDet M v) 1 := fun v ↦ by
    have hm1 : minorDet M v = fun x : ℝ ↦ (minorDetPoly M v).eval x :=
      funext fun x ↦ (minorDetPoly_eval M v x).symm
    have hm2 : minorDetC M v = fun z : ℂ ↦ Polynomial.aeval z (minorDetPoly M v) :=
      funext fun z ↦ (minorDetPoly_aeval M v z).symm
    rw [hm1, hm2, ← Complex.ofReal_one]
    exact deriv_aeval_re_eq_deriv_eval (minorDetPoly M v) 1
  have hc := congrArg Complex.re (iteratedDeriv_two_det_one_sub_smul_complex_one_eq hM hIrr)
  rw [h2, ← Complex.ofReal_one, iteratedDeriv_two_aeval_re_eq_eval, ← h1, Complex.sub_re,
    Complex.mul_re, Complex.sub_re, Complex.ofReal_one, Complex.one_re, Complex.natCast_re,
    Complex.ofReal_re, Complex.sub_im, Complex.one_im, Complex.natCast_im, sub_self, zero_mul,
    sub_zero, re_finset_sum, Finset.sum_congr rfl fun v _ ↦ hminor_re v] at hc
  exact hc

end SecondDerivativeDeterminant

/-! ### 3. Log-derivative identities and Proposition `\label{prop:eigKem}` -/

section EigenvalueKemenyFormula

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The rational logarithmic-derivative sum
$A(z) = -\sum_{i=1}^{d-1} \frac{\lambda_i}{1 - \lambda_i z}$ from line 690 of `Main.tex`. -/
noncomputable def eigenLogDeriv {d : ℕ} (lam : Fin d → ℂ) (z : ℂ) : ℂ :=
  -∑ i : Fin (d - 1), lam ⟨i.1 + 1, by omega⟩ / (1 - lam ⟨i.1 + 1, by omega⟩ * z)

/-- Unfolding formula for `eigenLogDeriv`. -/
theorem eigenLogDeriv_def {d : ℕ} (lam : Fin d → ℂ) (z : ℂ) :
    eigenLogDeriv lam z =
      -∑ i : Fin (d - 1), lam ⟨i.1 + 1, by omega⟩ / (1 - lam ⟨i.1 + 1, by omega⟩ * z) :=
  rfl

private lemma hasDerivAt_prod_one_sub_mul {d : ℕ} (lam : Fin d → ℂ) {z : ℂ}
    (hz : ∀ i : Fin (d - 1), 1 - lam ⟨i.1 + 1, by omega⟩ * z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ ∏ i : Fin (d - 1), (1 - w * lam ⟨i.1 + 1, by omega⟩))
      (eigenLogDeriv lam z * ∏ i : Fin (d - 1), (1 - z * lam ⟨i.1 + 1, by omega⟩)) z := by
  let g : Fin (d - 1) → ℂ → ℂ := fun i w ↦ 1 - w * lam ⟨i.1 + 1, by omega⟩
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin (d - 1))),
      HasDerivAt (g i) (-lam ⟨i.1 + 1, by omega⟩) z := fun i _ ↦ by
    have h1 : HasDerivAt (fun _ : ℂ ↦ (1 : ℂ)) 0 z := hasDerivAt_const z (1 : ℂ)
    have h2 : HasDerivAt (fun w : ℂ ↦ w * lam ⟨i.1 + 1, by omega⟩)
        (1 * lam ⟨i.1 + 1, by omega⟩) z :=
      (hasDerivAt_id z).mul_const (lam ⟨i.1 + 1, by omega⟩)
    have h3 := h1.sub h2
    have hfun : ((fun _ : ℂ ↦ (1 : ℂ)) - fun w : ℂ ↦ w * lam ⟨i.1 + 1, by omega⟩) = g i := by
      ext w; rfl
    rw [hfun, zero_sub, one_mul] at h3
    exact h3
  have hprod := hasDerivAt_finset_prod Finset.univ g (fun i ↦ -lam ⟨i.1 + 1, by omega⟩) z hg
  have hrewrite :
      ∑ i : Fin (d - 1),
          (-lam ⟨i.1 + 1, by omega⟩) * ∏ j ∈ Finset.univ.erase i, g j z =
        eigenLogDeriv lam z * ∏ j : Fin (d - 1), g j z := by
    rw [eigenLogDeriv_def, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgi : g i z ≠ 0 := by
      simpa [g, mul_comm] using hz i
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ g j z) (Finset.mem_univ i)]
    have hgi' : 1 - lam ⟨i.1 + 1, by omega⟩ * z = g i z := by simp [g, mul_comm]
    rw [hgi']
    field_simp [hgi]
  change HasDerivAt (fun w : ℂ ↦ ∏ i ∈ Finset.univ, g i w)
    (eigenLogDeriv lam z * ∏ j ∈ Finset.univ, g j z) z
  rwa [hrewrite] at hprod

/-- Derivative of `Polynomial.aeval z (kemenyPoly M)` via `eigenLogDeriv` away from poles. -/
theorem hasDerivAt_kemenyPoly_aeval [Nonempty V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    {lam : Fin (Fintype.card V) → ℂ} (hlam : IsEigenvalueEnum M lam)
    (hlam0 : lam ⟨0, Fintype.card_pos⟩ = 1) {z : ℂ}
    (hz : ∀ i : Fin (Fintype.card V - 1), 1 - lam ⟨i.1 + 1, by omega⟩ * z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ Polynomial.aeval w (kemenyPoly M))
      (eigenLogDeriv lam z * Polynomial.aeval z (kemenyPoly M)) z := by
  have heq : (fun w : ℂ ↦ Polynomial.aeval w (kemenyPoly M)) =
      fun w : ℂ ↦ ∏ i : Fin (Fintype.card V - 1), (1 - w * lam ⟨i.1 + 1, by omega⟩) :=
    funext (kemenyPoly_aeval_eq_prod_eigenvalues hM hlam hlam0)
  rw [heq, kemenyPoly_aeval_eq_prod_eigenvalues hM hlam hlam0 z]
  exact hasDerivAt_prod_one_sub_mul lam hz

/-- Identity (2.23) (line 692): `d/dz (z * K^{≥ 0}(z)) = (1 + z * A(z)) * K^{≥ 0}(z)`. -/
theorem deriv_id_mul_kemenyPoly_aeval_eq [Nonempty V] {M : Matrix V V ℝ} (hM : IsStochasticMatrix M)
    {lam : Fin (Fintype.card V) → ℂ} (hlam : IsEigenvalueEnum M lam)
    (hlam0 : lam ⟨0, Fintype.card_pos⟩ = 1) {z : ℂ}
    (hz : ∀ i : Fin (Fintype.card V - 1), 1 - lam ⟨i.1 + 1, by omega⟩ * z ≠ 0) :
    deriv (fun w : ℂ ↦ w * Polynomial.aeval w (kemenyPoly M)) z =
      (1 + z * eigenLogDeriv lam z) * Polynomial.aeval z (kemenyPoly M) := by
  have h := (hasDerivAt_id z).mul (hasDerivAt_kemenyPoly_aeval hM hlam hlam0 hz)
  have hfun : (id * fun w : ℂ ↦ Polynomial.aeval w (kemenyPoly M)) =
      fun w : ℂ ↦ w * Polynomial.aeval w (kemenyPoly M) := rfl
  rw [← hfun, h.deriv]
  simp only [id_eq]
  ring

/-- Identity (2.24) (line 693): `d/dz det(Id - z M) = ((1 - z) * A(z) - 1) * K^{≥ 0}(z)`. -/
theorem deriv_det_one_sub_smul_eq_eigenLogDeriv [Nonempty V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) {lam : Fin (Fintype.card V) → ℂ}
    (hlam : IsEigenvalueEnum M lam) (hlam0 : lam ⟨0, Fintype.card_pos⟩ = 1) {z : ℂ}
    (hz : ∀ i : Fin (Fintype.card V - 1), 1 - lam ⟨i.1 + 1, by omega⟩ * z ≠ 0) :
    deriv (fun w : ℂ ↦ (1 - w • M.map Complex.ofReal).det) z =
      ((1 - z) * eigenLogDeriv lam z - 1) * Polynomial.aeval z (kemenyPoly M) := by
  have hfun : (fun w : ℂ ↦ (1 - w • M.map Complex.ofReal).det) =
      (fun w : ℂ ↦ 1 - w) * fun w : ℂ ↦ Polynomial.aeval w (kemenyPoly M) := by
    ext w
    rw [Pi.mul_apply, ← detOneSubPoly_aeval, ← one_sub_X_mul_kemenyPoly hM, map_mul, map_sub,
      map_one, Polynomial.aeval_X]
  rw [hfun]
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    have hsub := (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)
    have hfun1 : ((fun _ : ℂ ↦ (1 : ℂ)) - id) = fun w : ℂ ↦ 1 - w := by ext w; rfl
    rw [hfun1, zero_sub] at hsub
    exact hsub
  have h := h1.mul (hasDerivAt_kemenyPoly_aeval hM hlam hlam0 hz)
  rw [h.deriv]
  ring

private lemma hasDerivAt_eigenLogDeriv {d : ℕ} (lam : Fin d → ℂ) {z : ℂ}
    (hz : ∀ i : Fin (d - 1), 1 - lam ⟨i.1 + 1, by omega⟩ * z ≠ 0) :
    HasDerivAt (eigenLogDeriv lam)
      (-∑ i : Fin (d - 1),
        (lam ⟨i.1 + 1, by omega⟩) ^ 2 / (1 - lam ⟨i.1 + 1, by omega⟩ * z) ^ 2) z := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (d - 1))),
      HasDerivAt (fun w : ℂ ↦ lam ⟨i.1 + 1, by omega⟩ / (1 - lam ⟨i.1 + 1, by omega⟩ * w))
        ((lam ⟨i.1 + 1, by omega⟩) ^ 2 / (1 - lam ⟨i.1 + 1, by omega⟩ * z) ^ 2) z := fun i _ ↦ by
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - lam ⟨i.1 + 1, by omega⟩ * w)
        (-lam ⟨i.1 + 1, by omega⟩) z := by
      have hsub := (hasDerivAt_const z (1 : ℂ)).sub
        ((hasDerivAt_id z).const_mul (lam ⟨i.1 + 1, by omega⟩))
      have hfun1 : ((fun _ : ℂ ↦ (1 : ℂ)) - fun y : ℂ ↦ lam ⟨i.1 + 1, by omega⟩ * id y) =
          fun w : ℂ ↦ 1 - lam ⟨i.1 + 1, by omega⟩ * w := by
        ext w; rfl
      rw [hfun1, mul_one, zero_sub] at hsub
      exact hsub
    have hdiv := (hasDerivAt_const z (lam ⟨i.1 + 1, by omega⟩)).div hden (hz i)
    convert hdiv using 1
    ring
  have hsum := (HasDerivAt.sum (u := Finset.univ) hterm).neg
  have heq : (-(∑ i ∈ (Finset.univ : Finset (Fin (d - 1))),
      fun w : ℂ ↦ lam ⟨i.1 + 1, by omega⟩ / (1 - lam ⟨i.1 + 1, by omega⟩ * w))) =
      eigenLogDeriv lam := by
    ext w
    simp [eigenLogDeriv]
  rwa [heq] at hsum

/-- Identity (2.25) (line 694):
`d²/dz² det(Id - z M) = ((1 - z) * (d/dz A(z) + A(z)^2) - 2 * A(z)) * K^{≥ 0}(z)`. -/
theorem iteratedDeriv_two_det_one_sub_smul_eq_eigenLogDeriv [Nonempty V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) {lam : Fin (Fintype.card V) → ℂ}
    (hlam : IsEigenvalueEnum M lam) (hlam0 : lam ⟨0, Fintype.card_pos⟩ = 1) {z : ℂ}
    (hz : ∀ i : Fin (Fintype.card V - 1), 1 - lam ⟨i.1 + 1, by omega⟩ * z ≠ 0) :
    iteratedDeriv 2 (fun w : ℂ ↦ (1 - w • M.map Complex.ofReal).det) z =
      ((1 - z) * (deriv (eigenLogDeriv lam) z + (eigenLogDeriv lam z) ^ 2) -
        2 * eigenLogDeriv lam z) * Polynomial.aeval z (kemenyPoly M) := by
  let U : Set ℂ := ⋂ i : Fin (Fintype.card V - 1),
    {w : ℂ | 1 - lam ⟨i.1 + 1, by omega⟩ * w ≠ 0}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id))
  have hzU : z ∈ U := Set.mem_iInter.mpr hz
  have hev : deriv (fun w : ℂ ↦ (1 - w • M.map Complex.ofReal).det) =ᶠ[𝓝 z]
      ((fun w : ℂ ↦ 1 - w) * eigenLogDeriv lam - fun _ : ℂ ↦ (1 : ℂ)) *
        fun w : ℂ ↦ Polynomial.aeval w (kemenyPoly M) := by
    filter_upwards [hU_open.mem_nhds hzU] with w hw
    exact deriv_det_one_sub_smul_eq_eigenLogDeriv hM hlam hlam0 (Set.mem_iInter.mp hw)
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    have hsub := (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_id z)
    have hfun1 : ((fun _ : ℂ ↦ (1 : ℂ)) - id) = fun w : ℂ ↦ 1 - w := by ext w; rfl
    rw [hfun1, zero_sub] at hsub
    exact hsub
  have hA := hasDerivAt_eigenLogDeriv lam hz
  have hK := hasDerivAt_kemenyPoly_aeval hM hlam hlam0 hz
  have hprod := (((h1.mul hA).sub (hasDerivAt_const z (1 : ℂ))).mul hK)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hprod.deriv, hA.deriv]
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Complex eigenvalue formula for the Kemeny constant (`\label{prop:eigKem}`, lines 660–665):
`Q^{≥ 1} / Z = 1 + ∑_{i=1}^{d-1} 1 / (1 - λ_i)`. -/
theorem kemenyConstant_complex_eq_one_add_sum_inv_one_sub_eigenvalue [Nonempty V]
    {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u : V)
    {lam : Fin (Fintype.card V) → ℂ} (hlam : IsEigenvalueEnum M lam)
    (hlam0 : lam ⟨0, Fintype.card_pos⟩ = 1) :
    ((kemenyWeightedSum hM 1 u / detPartitionSum M : ℝ) : ℂ) =
      1 + ∑ i : Fin (Fintype.card V - 1), 1 / (1 - lam ⟨i.1 + 1, by omega⟩) := by
  have hne1 : ∀ i : Fin (Fintype.card V - 1), 1 - lam ⟨i.1 + 1, by omega⟩ * 1 ≠ 0 := fun i ↦ by
    rw [mul_one]
    exact sub_ne_zero.mpr (eigenvalue_succ_ne_one hM hIrr hlam hlam0 i).symm
  have hK1 : Polynomial.aeval (1 : ℂ) (kemenyPoly M) = (detPartitionSum M : ℂ) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, ← kemenyPoly_eval_one hM,
      Polynomial.eval_eq_sum_range, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hd1_re : deriv (fun t : ℝ ↦ t * (kemenyPoly M).eval t) 1 =
      (deriv (fun w : ℂ ↦ w * Polynomial.aeval w (kemenyPoly M)) 1).re := by
    have hR : (fun t : ℝ ↦ t * (kemenyPoly M).eval t) =
        fun t : ℝ ↦ (Polynomial.X * kemenyPoly M).eval t := by
      ext t; simp
    have hC : (fun w : ℂ ↦ w * Polynomial.aeval w (kemenyPoly M)) =
        fun w : ℂ ↦ Polynomial.aeval w (Polynomial.X * kemenyPoly M) := by
      ext w; simp
    rw [hR, hC, ← Complex.ofReal_one]
    exact (deriv_aeval_re_eq_deriv_eval (Polynomial.X * kemenyPoly M) 1).symm
  have hd1_val : deriv (fun t : ℝ ↦ t * (kemenyPoly M).eval t) 1 =
      (1 + (eigenLogDeriv lam 1).re) * detPartitionSum M := by
    rw [hd1_re, deriv_id_mul_kemenyPoly_aeval_eq hM hlam hlam0 hne1, hK1, Complex.mul_re,
      Complex.add_re, Complex.one_re, one_mul, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  have hd2_val : iteratedDeriv 2 (fun x : ℝ ↦ (1 - x • M).det) 1 =
      (-2 * (eigenLogDeriv lam 1).re) * detPartitionSum M := by
    have h1 : (fun x : ℝ ↦ (1 - x • M).det) = fun x : ℝ ↦ (detOneSubPoly M).eval x :=
      funext fun x ↦ (detOneSubPoly_eval M x).symm
    have h2 : (fun z : ℂ ↦ (1 - z • M.map Complex.ofReal).det) =
        fun z : ℂ ↦ Polynomial.aeval z (detOneSubPoly M) :=
      funext fun z ↦ (detOneSubPoly_aeval M z).symm
    have hc := congrArg Complex.re
      (iteratedDeriv_two_det_one_sub_smul_eq_eigenLogDeriv hM hlam hlam0 hne1)
    rw [h2, ← Complex.ofReal_one, iteratedDeriv_two_aeval_re_eq_eval, ← h1, Complex.ofReal_one,
      sub_self, zero_mul, zero_sub, hK1, Complex.mul_re, Complex.neg_re, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hc
    linarith
  have hQ_eq : kemenyWeightedSum hM 1 u =
      ((Fintype.card V : ℝ) - (eigenLogDeriv lam 1).re) * detPartitionSum M := by
    have hcor1 := deriv_id_mul_kemenyPoly_one_eq hM hIrr u
    have hsec := iteratedDeriv_two_det_one_sub_smul_one_eq hM hIrr
    linarith [hd1_val, hd2_val]
  have hZ_ne : detPartitionSum M ≠ 0 := (detPartitionSum_pos hM hIrr).ne'
  have hreal_div : kemenyWeightedSum hM 1 u / detPartitionSum M =
      (Fintype.card V : ℝ) - (eigenLogDeriv lam 1).re := by
    rw [hQ_eq, mul_div_cancel_right₀ _ hZ_ne]
  have hsum_id : (1 : ℂ) + ∑ i : Fin (Fintype.card V - 1), 1 / (1 - lam ⟨i.1 + 1, by omega⟩) =
      (Fintype.card V : ℂ) - eigenLogDeriv lam 1 := by
    have hterm : ∀ i : Fin (Fintype.card V - 1),
        1 / (1 - lam ⟨i.1 + 1, by omega⟩) =
          1 + lam ⟨i.1 + 1, by omega⟩ / (1 - lam ⟨i.1 + 1, by omega⟩ * 1) := fun i ↦ by
      have hi : 1 - lam ⟨i.1 + 1, by omega⟩ ≠ 0 := by simpa using hne1 i
      rw [mul_one]
      field_simp [hi]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, eigenLogDeriv_def, sub_neg_eq_add]
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hnat : (1 : ℂ) + ((Fintype.card V - 1 : ℕ) : ℂ) = (Fintype.card V : ℂ) := by
      exact_mod_cast (Nat.add_sub_cancel' hcard_pos)
    linear_combination hnat
  have him_zero : (eigenLogDeriv lam 1).im = 0 := by
    have hd_im : (deriv (fun w : ℂ ↦ w * Polynomial.aeval w (kemenyPoly M)) 1).im = 0 := by
      have hC : (fun w : ℂ ↦ w * Polynomial.aeval w (kemenyPoly M)) =
          fun w : ℂ ↦ Polynomial.aeval w (Polynomial.X * kemenyPoly M) := by
        ext w; simp
      rw [hC, ← Complex.ofReal_one]
      exact deriv_aeval_im_eq_zero (Polynomial.X * kemenyPoly M) 1
    have hd_eq := congrArg Complex.im (deriv_id_mul_kemenyPoly_aeval_eq hM hlam hlam0 hne1)
    rw [hd_im, hK1, Complex.mul_im, Complex.add_im, Complex.one_im, zero_add, one_mul,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at hd_eq
    exact (mul_eq_zero.mp hd_eq.symm).resolve_right hZ_ne
  apply Complex.ext
  · rw [Complex.ofReal_re, hreal_div]
    have hre := congrArg Complex.re hsum_id
    simpa using hre.symm
  · rw [Complex.ofReal_im]
    have him := congrArg Complex.im hsum_id
    rw [him, Complex.sub_im, Complex.natCast_im, him_zero, sub_zero]

/-- Real eigenvalue formula for the Kemeny constant (`\label{prop:eigKem}`, lines 660–665):
`Q^{≥ 1} / Z = 1 + Re(∑_{i=1}^{d-1} 1 / (1 - λ_i))`. -/
theorem kemenyConstant_eq_one_add_sum_inv_one_sub_eigenvalue [Nonempty V] {M : Matrix V V ℝ}
    (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u : V)
    {lam : Fin (Fintype.card V) → ℂ} (hlam : IsEigenvalueEnum M lam)
    (hlam0 : lam ⟨0, Fintype.card_pos⟩ = 1) :
    kemenyWeightedSum hM 1 u / detPartitionSum M =
      1 + (∑ i : Fin (Fintype.card V - 1), 1 / (1 - lam ⟨i.1 + 1, by omega⟩)).re := by
  have h := congrArg Complex.re
    (kemenyConstant_complex_eq_one_add_sum_inv_one_sub_eigenvalue hM hIrr u hlam hlam0)
  simpa using h

/-- Stationary hitting mean form of Proposition `\label{prop:eigKem}`:
`E_u[τ_X^{≥ 1}] = 1 + Re(∑_{i=1}^{d-1} 1 / (1 - λ_i))`. -/
theorem stationaryHittingMean_one_eq_one_add_sum_inv_one_sub_eigenvalue [Nonempty V]
    {M : Matrix V V ℝ} (hM : IsStochasticMatrix M) (hIrr : M.IsIrreducible) (u : V)
    {lam : Fin (Fintype.card V) → ℂ} (hlam : IsEigenvalueEnum M lam)
    (hlam0 : lam ⟨0, Fintype.card_pos⟩ = 1) :
    stationaryHittingMean hM 1 u =
      1 + (∑ i : Fin (Fintype.card V - 1), 1 / (1 - lam ⟨i.1 + 1, by omega⟩)).re := by
  have hZ : detPartitionSum M ≠ 0 := (detPartitionSum_pos hM hIrr).ne'
  rw [← kemenyConstant_eq_one_add_sum_inv_one_sub_eigenvalue hM hIrr u hlam hlam0,
    kemenyWeightedSum_eq_detPartitionSum_mul_stationaryHittingMean hM hIrr 1 u,
    mul_div_cancel_left₀ _ hZ]

end EigenvalueKemenyFormula

end Papers.arxiv_2510_26207
