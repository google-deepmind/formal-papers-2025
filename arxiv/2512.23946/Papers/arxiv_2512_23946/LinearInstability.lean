module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Tai Nguyen, "A nonlinear instability
   result to the Navier-Stokes equations with Navier slip boundary conditions",
   arXiv:2512.23946, https://arxiv.org/abs/2512.23946. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23946.Defs
public import Papers.arxiv_2512_23946.BilinearOperator
public import Papers.arxiv_2512_23946.ShiftedOperator
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import TauCeti.Analysis.Normed.Operator.Coercive

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

/-!
# Linear Instability Spectrum and $\lambda_1(k)$

Formalizes Theorem 2.1 (`\label{ThmSpectral}`, descending discrete spectrum and finite strictly
decreasing positive-eigenmode sequence `thmSpectral_finite_pos_eigenmodes`), 1D elliptic regularity
bootstrap (`weakEigenmode_isFourthOrderEigenSol`), subcritical positivity $0 < \lambda_0(k)$ for
$0 < \mu < \mu_c(|k|, \Xi)$, Proposition 3.3 (`\label{PropLambda1}`), and the positive-eigenmode
multiplicity bound (`not_exists_three_pos_eigenmodes`, `not_pos_lamSeq_two`), building on the
shifted operator and resolvent results in `Papers.arxiv_2512_23946.ShiftedOperator`.

## Main declarations

* `Papers.arxiv_2512_23946.dirichletNormSq`,
  `Papers.arxiv_2512_23946.fourthOrderRayleighQuotient`: Dirichlet quadratic form and
  fourth-order Rayleigh quotient.
* `Papers.arxiv_2512_23946.weakEigenmode_isFourthOrderEigenSol`,
  `Papers.arxiv_2512_23946.exists_spectral_eigenmodes`,
  `Papers.arxiv_2512_23946.isMaxOn_fourthOrderRayleighQuotient`,
  `Papers.arxiv_2512_23946.not_exists_three_pos_eigenmodes`,
  `Papers.arxiv_2512_23946.not_pos_lamSeq_two`,
  `Papers.arxiv_2512_23946.thmSpectral_finite_pos_eigenmodes`: elliptic regularity bootstrap,
  Rayleigh quotient maximization, and finite positive spectrum ($1 \le M \le 2$).

## Source correspondence

- `Navier-revision.tex` (`arXiv:2512.23946v2`):
  - Proposition 3.3 (`\label{PropLambda1}`, lines 418–422): `fourthOrderRayleighQuotient`,
    `isMaxOn_fourthOrderRayleighQuotient`.
  - Theorem 2.1 (`\label{ThmSpectral}`, lines 269–275): `exists_spectral_eigenmodes`,
    `not_exists_three_pos_eigenmodes`, `not_pos_lamSeq_two`, `thmSpectral_finite_pos_eigenmodes`.

## Formalization notes

- `not_exists_three_pos_eigenmodes` and `not_pos_lamSeq_two` sharpen Theorem 2.1's finiteness
  bound $M < \infty$ to $1 \le M \le 2$ positive eigenvalues at any fixed wavenumber $k$
  (`thmSpectral_finite_pos_eigenmodes`, matching $\lambda_1 > \dots > \lambda_M > 0$).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_23946

open Filter MeasureTheory Set Topology
open scoped Distributions InnerProductSpace Interval

/-! ### Dirichlet quadratic form and fourth-order Rayleigh quotient -/

/-- The $Q_k$-quadratic form $\int_{-1}^1 ((\phi'(x))^2 + k^2 (\phi(x))^2)\,dx$ on
$\tilde{H}^2((-1, 1))$. -/
def dirichletNormSq (k : ℝ) (ϕ : H2ZeroSlab) : ℝ :=
  ∫ x in (-1 : ℝ)..1, ((ϕ.deriv x) ^ 2 + k ^ 2 * (ϕ.val x) ^ 2)

/-- Definitional expansion of `dirichletNormSq`. -/
theorem dirichletNormSq_def (k : ℝ) (ϕ : H2ZeroSlab) :
    dirichletNormSq k ϕ =
      ∫ x in (-1 : ℝ)..1, ((ϕ.deriv x) ^ 2 + k ^ 2 * (ϕ.val x) ^ 2) := by rfl

/-- Identification of `dirichletNormSq` with the diagonal `dirichletForm`. -/
theorem dirichletNormSq_eq_dirichletForm (k : ℝ) (ϕ : H2ZeroSlab) :
    dirichletNormSq k ϕ = dirichletForm k ϕ ϕ := by
  rw [dirichletNormSq_def, dirichletForm_def]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Non-negativity of `dirichletNormSq`. -/
theorem dirichletNormSq_nonneg (k : ℝ) (ϕ : H2ZeroSlab) : 0 ≤ dirichletNormSq k ϕ :=
  dirichlet_quadratic_nonneg k ϕ

/-- Strict positivity of `dirichletNormSq` on nonzero elements of $\tilde{H}^2((-1, 1))$. -/
theorem dirichletNormSq_pos_of_ne_zero (k : ℝ) {ϕ : H2ZeroSlab} (hϕ : ϕ ≠ 0) :
    0 < dirichletNormSq k ϕ := by
  rw [dirichletNormSq_eq_dirichletForm]; exact dirichletForm_pos_of_ne_zero k hϕ

/-- The fourth-order Rayleigh quotient from Proposition 3.3 (`\label{PropLambda1}`):
$\mathcal{B}_k(\phi, \phi) / \langle Q_k\phi, \phi\rangle$. -/
def fourthOrderRayleighQuotient (k μ : ℝ) (Ξ : ℝ × ℝ) (ϕ : H2ZeroSlab) : ℝ :=
  navierBilinearForm k μ Ξ ϕ ϕ / dirichletNormSq k ϕ

/-- Definitional expansion of `fourthOrderRayleighQuotient`. -/
theorem fourthOrderRayleighQuotient_def (k μ : ℝ) (Ξ : ℝ × ℝ) (ϕ : H2ZeroSlab) :
    fourthOrderRayleighQuotient k μ Ξ ϕ =
      navierBilinearForm k μ Ξ ϕ ϕ / dirichletNormSq k ϕ := by rfl

/-! ### Private integration helpers on `[-1, 1]` -/

private lemma int_slab_eq_ii {f : ℝ → ℝ} :
    (∫ x, f x ∂slabMeasure1D) = ∫ x in (-1 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le neg_one_lt_one_slab.le, integral_Ioc_eq_integral_Ioo]
private lemma ii_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[slabMeasure1D] g) :
    ∫ x in (-1 : ℝ)..1, f x = ∫ x in (-1 : ℝ)..1, g x := by
  rw [← int_slab_eq_ii, ← int_slab_eq_ii]; exact integral_congr_ae h
private lemma ii_congr_ae_sub {f g : ℝ → ℝ} (h : f =ᵐ[slabMeasure1D] g)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : ∫ t in (-1 : ℝ)..x, f t = ∫ t in (-1 : ℝ)..x, g t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h, volume.ae_ne x] with t ht hne htI
  rw [uIoc_of_le hx.1] at htI; exact ht ⟨htI.1, (lt_of_le_of_ne htI.2 hne).trans_le hx.2⟩
private lemma l2_inner_eq_ii (u v : L2Slab1D) {f g : ℝ → ℝ}
    (hf : f =ᵐ[slabMeasure1D] (u : ℝ → ℝ)) (hg : g =ᵐ[slabMeasure1D] (v : ℝ → ℝ)) :
    ⟪u, v⟫_ℝ = ∫ x in (-1 : ℝ)..1, f x * g x := by
  rw [MeasureTheory.L2.inner_def, int_slab_eq_ii]; refine ii_congr_ae ?_
  filter_upwards [hf, hg] with x hxf hxg
  rw [RCLike.inner_apply, conj_trivial, hxf, hxg, mul_comm]
private lemma ii_mul {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun x ↦ f x * g x) volume (-1) 1 :=
  (hf.mul hg).intervalIntegrable_of_Icc neg_one_lt_one_slab.le
private lemma ii_lp_mul (u v : L2Slab1D) :
    IntervalIntegrable (fun x ↦ (u : ℝ → ℝ) x * (v : ℝ → ℝ) x) volume (-1) 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le neg_one_lt_one_slab.le).mpr
    (((Lp.memLp u).mul (Lp.memLp v)).integrable le_rfl)
private lemma ii_lp_sq_pos {u : L2Slab1D} (hu : u ≠ 0) :
    0 < ∫ x in (-1 : ℝ)..1, (u : ℝ → ℝ) x ^ 2 := by
  have hn := sq_pos_of_pos (norm_pos_iff.mpr hu)
  rw [← real_inner_self_eq_norm_sq, l2_inner_eq_ii _ _ .rfl .rfl] at hn; simpa only [sq] using hn
private lemma memLp_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    MemLp f 2 slabMeasure1D :=
  (memLp_two_iff_integrable_sq ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioo)).mpr ((hf.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
private lemma ii_congr_Icc {f g : ℝ → ℝ} (h : ∀ t ∈ Icc (-1 : ℝ) 1, f t = g t)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : ∫ t in (-1 : ℝ)..x, f t = ∫ t in (-1 : ℝ)..x, g t :=
  intervalIntegral.integral_congr fun t ht ↦
    h t (by rw [uIcc_of_le hx.1] at ht; exact ⟨ht.1, ht.2.trans hx.2⟩)
private lemma navierBilinearForm_split (k μ : ℝ) (Ξ : ℝ × ℝ) (ϕ θ : H2ZeroSlab) :
    navierBilinearForm k μ Ξ ϕ θ = Ξ.2 * ϕ.deriv 1 * θ.deriv 1 +
      Ξ.1 * ϕ.deriv (-1) * θ.deriv (-1) - μ * ((∫ x in (-1 : ℝ)..1,
        (ϕ.deriv2Lp : ℝ → ℝ) x * (θ.deriv2Lp : ℝ → ℝ) x) + 2 * k ^ 2 *
        (∫ x in (-1 : ℝ)..1, ϕ.deriv x * θ.deriv x) +
        k ^ 4 * (∫ x in (-1 : ℝ)..1, ϕ.val x * θ.val x)) := by
  have h1 := (ii_mul ϕ.continuousOn_deriv θ.continuousOn_deriv).const_mul (2 * k ^ 2)
  rw [navierBilinearForm_def]; congr 2
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ii_lp_mul ϕ.deriv2Lp θ.deriv2Lp) h1,
    ← intervalIntegral.integral_add ((ii_lp_mul ϕ.deriv2Lp θ.deriv2Lp).add h1)
      ((ii_mul ϕ.continuousOn_val θ.continuousOn_val).const_mul _)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring
private lemma dirichletForm_split (k : ℝ) (ϕ θ : H2ZeroSlab) :
    dirichletForm k ϕ θ = (∫ x in (-1 : ℝ)..1, ϕ.deriv x * θ.deriv x) +
      k ^ 2 * (∫ x in (-1 : ℝ)..1, ϕ.val x * θ.val x) := by
  rw [dirichletForm_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ii_mul ϕ.continuousOn_deriv θ.continuousOn_deriv)
      ((ii_mul ϕ.continuousOn_val θ.continuousOn_val).const_mul _)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-! ### Variational spectrum sequence -/

private lemma exists_variational_spectrum_seq (k μ : ℝ) (hμ : 0 < μ) (Ξ : ℝ × ℝ) :
    ∃ (lamSeq : ℕ → ℝ) (phiSeq : ℕ → H2ZeroSlab),
      Antitone lamSeq ∧ Tendsto lamSeq atTop atBot ∧ (∀ n, phiSeq n ≠ 0) ∧
      Orthonormal ℝ (fun n ↦ (⟨(phiSeq n).toH1⟩ : H1ZeroHilbert k)) ∧
      (∀ h : H1ZeroHilbert k, HasSum (fun n ↦ ⟪(⟨(phiSeq n).toH1⟩ : H1ZeroHilbert k), h⟫_ℝ •
        (⟨(phiSeq n).toH1⟩ : H1ZeroHilbert k)) h) ∧
      (∀ (n : ℕ) (θ : H2ZeroSlab),
        navierBilinearForm k μ Ξ (phiSeq n) θ = lamSeq n * dirichletForm k (phiSeq n) θ) ∧
      (∀ ϕ : H2ZeroSlab, navierBilinearForm k μ Ξ ϕ ϕ ≤ lamSeq 0 * dirichletForm k ϕ ϕ) := by
  classical
  let M := shiftedBilinearShift μ Ξ + 1; let B := shiftedBilinearCLM k μ Ξ M
  have hB : IsCoercive B := isCoercive_shiftedBilinearCLM hμ (by linarith)
  have hsymm (u v : H2ZeroHilbert) : B u v = B v u := by
    simp only [B, shiftedBilinearCLM_apply]; exact shiftedBilinearForm_symm k μ Ξ M _ _
  let J := embeddingH2ToH1 k
  obtain ⟨s, b, kappa, u, hb, hkappa, hune, hJu, heq, _⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner
      (isCompactOperator_embeddingH2ToH1 k) (denseRange_embeddingH2ToH1 k) hsymm
  have _ : Infinite s := (show s.Infinite from fun hf ↦ by
    let _ := hf.fintype; have _ := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
    exact not_finiteDimensional_H1ZeroHilbert k ‹_›).to_subtype
  have hTc := hB.isCompactOperator_formSolutionOperator (isCompactOperator_embeddingH2ToH1 k)
  let nu (x : s) : ℝ := (kappa x)⁻¹; have hnu_pos (x : s) : 0 < nu x := inv_pos.mpr (hkappa x)
  have hnorm_Tb (x : s) : ‖hB.formSolutionOperator J (b x)‖ = nu x := by
    have hsol : hB.formSolutionMap J (b x) = nu x • u x := (hB.eq_formSolutionMap J fun v ↦ by
      rw [map_smul, smul_apply, smul_eq_mul, heq x v, hb, hJu x, ← mul_assoc,
        inv_mul_cancel₀ (hkappa x).ne', one_mul]).symm
    rw [IsCoercive.formSolutionOperator_apply, hsol, map_smul, hJu x, ← hb, norm_smul,
      Real.norm_of_nonneg (hnu_pos x).le, b.orthonormal.norm_eq_one, mul_one]
  have hfin_above {r : ℝ} (hr : 0 < r) : {x : s | r ≤ nu x}.Finite := by
    simpa only [hnorm_Tb, J] using b.orthonormal.finite_setOf_le_norm_apply hTc hr
  have hnext (U : Finset s) : ∃ y : s, y ∉ U ∧ ∀ z ∉ U, nu z ≤ nu y := by
    obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset U
    let F := (hfin_above (hnu_pos x₀)).toFinset \ U
    have hmem {z : s} (hz : z ∉ U) (hle : nu x₀ ≤ nu z) : z ∈ F :=
      Finset.mem_sdiff.mpr ⟨(hfin_above (hnu_pos x₀)).mem_toFinset.mpr hle, hz⟩
    obtain ⟨y, hyF, hy_max⟩ := Finset.exists_max_image F nu ⟨x₀, hmem hx₀ le_rfl⟩
    exact ⟨y, (Finset.mem_sdiff.mp hyF).2, fun z hz ↦ (le_or_gt (nu x₀) (nu z)).elim
      (fun h ↦ hy_max z (hmem hz h)) (·.le.trans <| hy_max x₀ (hmem hx₀ le_rfl))⟩
  let aux : ℕ → Finset s := Nat.rec ∅ (fun _ S ↦ insert (hnext S).choose S)
  let seq (n : ℕ) : s := (hnext (aux n)).choose
  have haux_mono {m n : ℕ} (hmn : m ≤ n) : aux m ⊆ aux n := by
    induction hmn with | refl => rfl | @step _ _ ih => exact ih.trans (Finset.subset_insert _ _)
  have hseq_inj : Function.Injective seq := fun m n heq ↦ by
    wlog hlt : m < n generalizing m n
    · exact (eq_or_lt_of_le (not_lt.mp hlt)).elim (· ▸ rfl) fun h ↦ (this _ _ heq.symm h).symm
    have hmem : seq m ∈ aux n := haux_mono hlt (Finset.mem_insert_self _ _)
    rw [heq] at hmem; exact absurd hmem (hnext (aux n)).choose_spec.1
  have hnu_anti : Antitone (fun n ↦ nu (seq n)) := antitone_nat_of_succ_le fun n ↦
    (hnext (aux n)).choose_spec.2 (seq (n + 1)) fun hm ↦
      (hnext (aux (n + 1))).choose_spec.1 (Finset.mem_insert_of_mem hm)
  have htend_cof : Tendsto nu cofinite (𝓝 0) := by
    simpa only [hnorm_Tb, J] using b.orthonormal.tendsto_norm_apply_cofinite hTc
  have hnu_zero : Tendsto (fun n ↦ nu (seq n)) atTop (𝓝 0) :=
    htend_cof.comp (Nat.cofinite_eq_atTop ▸ hseq_inj.tendsto_cofinite)
  have hseq_surj : Function.Surjective seq := fun z ↦ by
    obtain ⟨N, hN⟩ := ((tendsto_order.mp hnu_zero).2 (nu z) (hnu_pos z)).exists
    have hz : z ∈ aux N := Classical.byContradiction fun hn ↦
      absurd ((hnext (aux N)).choose_spec.2 z hn) hN.not_ge
    clear hN; induction N with
    | zero => simp [aux] at hz
    | succ n ih => exact (Finset.mem_insert.mp hz).elim (fun h ↦ ⟨n, h.symm⟩) ih
  let seqEquiv : ℕ ≃ s := Equiv.ofBijective seq ⟨hseq_inj, hseq_surj⟩
  let lamSeq (n : ℕ) : ℝ := M - kappa (seq n)
  let phiSeq (n : ℕ) : H2ZeroSlab := (u (seq n)).toSlab
  have hJphi (n : ℕ) : (⟨(phiSeq n).toH1⟩ : H1ZeroHilbert k) = b (seq n) := by
    rw [hb, ← hJu (seq n)]; exact H1ZeroHilbert.ext (embeddingH2ToH1_apply k (u (seq n))).symm
  have hweak_n (n : ℕ) (θ : H2ZeroSlab) :
      navierBilinearForm k μ Ξ (phiSeq n) θ = lamSeq n * dirichletForm k (phiSeq n) θ := by
    have hB := heq (seq n) ⟨θ⟩; dsimp only [B] at hB
    rw [shiftedBilinearCLM_apply, shiftedBilinearForm_def, inner_embeddingH2ToH1] at hB
    dsimp [lamSeq, phiSeq] at hB ⊢; linarith
  have hray_ub (ϕ : H2ZeroSlab) :
      navierBilinearForm k μ Ξ ϕ ϕ ≤ lamSeq 0 * dirichletForm k ϕ ϕ := by
    let ψ : H2ZeroHilbert := ⟨ϕ⟩
    have hsum_le (F : Finset s) : ∑ x ∈ F, kappa (seq 0) * (b.repr (J ψ) x) ^ 2 ≤ B ψ ψ := by
      let w : H2ZeroHilbert := ∑ x ∈ F, b.repr (J ψ) x • u x
      have hJw : J w = ∑ x ∈ F, b.repr (J ψ) x • b x := by
        simp only [w, map_sum, map_smul]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [hJu x, ← congrFun hb x]
      have hBw (v : H2ZeroHilbert) (hv : ∀ x ∈ F, ⟪b x, J v⟫_ℝ = b.repr (J ψ) x) :
          B w v = ∑ x ∈ F, kappa x * (b.repr (J ψ) x) ^ 2 := by
        simp only [w, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun x hx ↦ by
          rw [heq x v, hJu x, ← congrFun hb x, hv x hx]; ring
      have hnn := hB.apply_self_nonneg (ψ - w)
      simp only [map_sub, sub_apply, hsymm ψ w,
        hBw ψ fun x _ ↦ (b.repr_apply_apply (J ψ) x).symm, hBw w fun x hx ↦ (by
          rw [hJw, inner_sum]; simp [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, hx])]
        at hnn
      exact (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ (hkappa x) (hkappa (seq 0))).mp ((hnext ∅).choose_spec.2 x (by simp)))
        (sq_nonneg _)).trans (by linarith)
    have hhas : HasSum (fun x : s ↦ (b.repr (J ψ) x) ^ 2) (‖J ψ‖ ^ 2) := by
      simpa only [b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
        b.hasSum_norm_sq_inner (J ψ)
    have hlim := le_of_tendsto (hhas.mul_left (kappa (seq 0))) (.of_forall hsum_le)
    dsimp only [B] at hlim
    rw [shiftedBilinearCLM_apply, ← real_inner_self_eq_norm_sq, inner_embeddingH2ToH1,
      shiftedBilinearForm_def] at hlim
    dsimp [lamSeq]; linarith
  exact ⟨lamSeq, phiSeq, fun m n hmn ↦ by
      have := (inv_le_inv₀ (hkappa (seq n)) (hkappa (seq m))).mp (hnu_anti hmn)
      dsimp [nu, lamSeq] at *; linarith,
    ((tendsto_const_nhds (x := M)).add_atBot <| tendsto_neg_atTop_atBot.comp <|
      (tendsto_inv_nhdsGT_zero.comp <| tendsto_nhdsWithin_iff.mpr
        ⟨hnu_zero, .of_forall fun n ↦ hnu_pos (seq n)⟩).congr fun n ↦ inv_inv _).congr
      fun n ↦ (sub_eq_add_neg M (kappa (seq n))).symm,
    fun n h0 ↦ hune (seq n) (H2ZeroHilbert.ext h0),
    by simp_rw [hJphi]; exact b.orthonormal.comp seqEquiv seqEquiv.injective,
    fun h ↦ by simp_rw [hJphi]; exact seqEquiv.hasSum_iff.mpr (by
      simpa only [b.repr_apply_apply] using b.hasSum_repr h), hweak_n, hray_ub⟩

/-! ### 1D elliptic regularity bootstrap from weak $\tilde{H}^2((-1, 1))$ eigenmodes -/

private lemma ac_ae_deriv {f f' : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hf' : ContinuousOn f' (Icc (-1 : ℝ) 1)) (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t) :
    AbsolutelyContinuousOnInterval f (-1) 1 ∧
      ∀ᵐ t, t ∈ uIoc (-1 : ℝ) 1 → HasDerivAt f (f' t) t :=
  ⟨ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (by rwa [uIcc_of_le neg_one_lt_one_slab.le]) countable_empty (fun t ht ↦ hd t <| by
        simpa [min_eq_left neg_one_lt_one_slab.le, max_eq_right neg_one_lt_one_slab.le]
          using ht.1) (hf'.intervalIntegrable_of_Icc neg_one_lt_one_slab.le), by
    filter_upwards [volume.ae_ne (1 : ℝ)] with t hne ht
    rw [uIoc_of_le neg_one_lt_one_slab.le] at ht; exact hd t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩⟩

private lemma ibp_deriv2_on (θ : H2ZeroSlab) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hf' : ContinuousOn f' (Icc (-1 : ℝ) 1))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t) :
    ∫ t in (-1 : ℝ)..1, f t * (θ.deriv2Lp : ℝ → ℝ) t =
      f 1 * θ.deriv 1 - f (-1) * θ.deriv (-1) - ∫ t in (-1 : ℝ)..1, f' t * θ.deriv t := by
  let w := TauCeti.Wkp.derivW1pL (-1) 1 2 θ.1
  have hrep {t} (ht : t ∈ Icc (-1 : ℝ) 1) : TauCeti.W1p.intervalRepresentativeL
      neg_one_lt_one_slab w (projIcc (-1) 1 neg_one_lt_one_slab.le t) = θ.deriv t := by
    rw [projIcc_of_mem neg_one_lt_one_slab.le ht, θ.deriv_of_mem ht]
  obtain ⟨hAC1, hD1⟩ := ac_ae_deriv hf hf' hd
  have hD2 : ∀ᵐ t, t ∈ uIoc (-1 : ℝ) 1 → HasDerivAt (fun s ↦ TauCeti.W1p.intervalRepresentativeL
      neg_one_lt_one_slab w (projIcc (-1) 1 neg_one_lt_one_slab.le s))
      ((θ.deriv2Lp : ℝ → ℝ) t) t := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL neg_one_lt_one_slab w]
      with t ht hm; rw [θ.deriv2Lp_def]; exact ht hm
  have hibp := hAC1.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL neg_one_lt_one_slab w)
    hD1 hD2
  rwa [ii_congr_Icc (x := 1) (fun t ht ↦ congrArg (f' t * ·) (hrep ht)) (by norm_num),
    hrep (t := 1) (by norm_num), hrep (t := -1) (by norm_num)] at hibp

private lemma ibp_vanish_right {f f' : ℝ → ℝ} (θ : H2ZeroSlab)
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) (hf' : ContinuousOn f' (Icc (-1 : ℝ) 1))
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t) :
    ∫ x in (-1 : ℝ)..1, f x * θ.deriv x = -∫ x in (-1 : ℝ)..1, f' x * θ.val x := by
  obtain ⟨hAC1, hD1⟩ := ac_ae_deriv hf hf' hd
  obtain ⟨hAC2, hD2⟩ :=
    ac_ae_deriv θ.continuousOn_val θ.continuousOn_deriv fun _ ↦ θ.hasDerivAt_val
  have hibp := hAC1.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hAC2 hD1 hD2
  rwa [θ.val_one, θ.val_neg_one, mul_zero, mul_zero, sub_zero, zero_sub] at hibp

private lemma integral_mul_deriv2_eq_deriv_add (θ : H2ZeroSlab) :
    ∫ x in (-1 : ℝ)..1, x * (θ.deriv2Lp : ℝ → ℝ) x = θ.deriv 1 + θ.deriv (-1) := by
  have hibp := ibp_deriv2_on θ continuousOn_id continuousOn_const fun t _ ↦ hasDerivAt_id t
  have h0 := ibp_vanish_right θ continuousOn_const continuousOn_const
    fun t _ ↦ hasDerivAt_const t 1
  simp only [id_eq, one_mul, zero_mul, intervalIntegral.integral_zero, neg_zero] at hibp h0
  linarith

private lemma continuous_val (ϕ : H2ZeroSlab) : Continuous ϕ.val := by
  have hL : ContinuousOn ϕ.val (Iic (-1 : ℝ)) := continuousOn_const.congr fun _ hx ↦
    hx.eq_or_lt.elim (· ▸ ϕ.val_neg_one) fun h ↦ ϕ.val_apply_of_not_mem (absurd ·.1 h.not_ge)
  have hR : ContinuousOn ϕ.val (Ici (1 : ℝ)) := continuousOn_const.congr fun _ hx ↦
    hx.eq_or_lt.elim (· ▸ ϕ.val_one) fun h ↦ ϕ.val_apply_of_not_mem (absurd ·.2 h.not_ge)
  refine continuousOn_univ.mp <|
    ((hL.union_of_isClosed ϕ.continuousOn_val isClosed_Iic isClosed_Icc).union_of_isClosed
      hR (isClosed_Iic.union isClosed_Icc) isClosed_Ici).mono fun x _ ↦ ?_
  simp only [mem_union, mem_Iic, mem_Icc, mem_Ici]; grind

private lemma cont_of_hd {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ (h x).continuousAt
private lemma prim_hd (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun t ↦ c + ∫ s in (-1 : ℝ)..t, f s) (f x) x :=
  (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (-1) x)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add c
private lemma prim0_hd {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in (-1 : ℝ)..t, f s) (f x) x := by simpa using prim_hd 0 hf x
private lemma contDiff_of_hasDerivAt {f f' : ℝ → ℝ} {n : ℕ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ContDiff ℝ n f') : ContDiff ℝ (n + 1 : ℕ) f := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  exact ⟨fun x ↦ (hf x).differentiableAt, fun h ↦ absurd h (by simp),
    by simpa only [show deriv f = f' from funext fun x ↦ (hf x).deriv] using hf'⟩

/-- **1D elliptic regularity bootstrap**: every weak eigenfunction $\phi \in \tilde{H}^2((-1, 1))$
of $\mathcal{B}_k(\phi, \theta) = \lambda \langle Q_k \phi, \theta \rangle$ ($\mu > 0$) extends to
a global $C^4(\mathbb{R})$ function solving `IsFourthOrderEigenSol` and agreeing with $\phi$ and
$\phi'$ on $[-1, 1]$. -/
theorem weakEigenmode_isFourthOrderEigenSol {k μ lam : ℝ} {Ξ : ℝ × ℝ} {ϕ : H2ZeroSlab}
    (hμ : 0 < μ)
    (hweak : ∀ θ : H2ZeroSlab, navierBilinearForm k μ Ξ ϕ θ = lam * dirichletForm k ϕ θ) :
    ∃ ϕExt : ℝ → ℝ, IsFourthOrderEigenSol k μ lam Ξ ϕExt ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, ϕExt x = ϕ.val x ∧ deriv ϕExt x = ϕ.deriv x) := by
  let c1 := 2 * μ * k ^ 2 + lam; let c0 := μ * k ^ 4 + lam * k ^ 2
  have hc_val := continuous_val ϕ
  let P₁ (x : ℝ) := ∫ t in (-1 : ℝ)..x, ϕ.val t
  have hP₁_d : ∀ x, HasDerivAt P₁ (ϕ.val x) x := prim0_hd hc_val
  let P₂ (x : ℝ) := ∫ s in (-1 : ℝ)..x, P₁ s
  have hP₂_d : ∀ x, HasDerivAt P₂ (P₁ x) x := prim0_hd (cont_of_hd hP₁_d)
  have hP₂_m1 : P₂ (-1) = 0 := by simp [P₂]
  have hibp1 (θ : H2ZeroSlab) : ∫ x in (-1 : ℝ)..1, ϕ.deriv x * θ.deriv x =
      -∫ x in (-1 : ℝ)..1, ϕ.val x * (θ.deriv2Lp : ℝ → ℝ) x := by
    have h := ibp_deriv2_on θ ϕ.continuousOn_val ϕ.continuousOn_deriv fun _ ↦ ϕ.hasDerivAt_val
    rw [ϕ.val_one, ϕ.val_neg_one] at h; linarith
  have hibp2 (θ : H2ZeroSlab) : ∫ x in (-1 : ℝ)..1, ϕ.val x * θ.val x =
      -P₂ 1 * θ.deriv 1 + ∫ x in (-1 : ℝ)..1, P₂ x * (θ.deriv2Lp : ℝ → ℝ) x := by
    have _ := ibp_vanish_right θ
      (cont_of_hd hP₁_d).continuousOn hc_val.continuousOn fun _ _ ↦ hP₁_d _
    have hB := ibp_deriv2_on θ
      (cont_of_hd hP₂_d).continuousOn (cont_of_hd hP₁_d).continuousOn fun _ _ ↦ hP₂_d _
    rw [hP₂_m1] at hB; linarith
  have hmem_one := memLp_Icc (continuousOn_const (c := (1 : ℝ)))
  have hmem_id := memLp_Icc continuousOn_id; have hmem_phi := memLp_Icc hc_val.continuousOn
  have hmem_P₂ := memLp_Icc (cont_of_hd hP₂_d).continuousOn
  let oneL2 := hmem_one.toLp _; let idL2 := hmem_id.toLp _
  let ϕL2 := hmem_phi.toLp _; let P₂L2 := hmem_P₂.toLp _
  let W := μ • ϕ.deriv2Lp - c1 • ϕL2 + c0 • P₂L2
  have hvar (θ : H2ZeroSlab) : ⟪W, θ.deriv2Lp⟫_ℝ =
      (Ξ.2 * ϕ.deriv 1 + c0 * P₂ 1) * θ.deriv 1 + Ξ.1 * ϕ.deriv (-1) * θ.deriv (-1) := by
    have hw := hweak θ; rw [navierBilinearForm_split, dirichletForm_split, hibp1 θ, hibp2 θ] at hw
    simp only [W, inner_add_left, inner_sub_left, inner_smul_left, starRingEnd_apply,
      star_trivial]
    rw [l2_inner_eq_ii _ _ .rfl .rfl, l2_inner_eq_ii _ _ hmem_phi.coeFn_toLp.symm .rfl,
      l2_inner_eq_ii _ _ hmem_P₂.coeFn_toLp.symm .rfl]; dsimp only [c1, c0] at *; linarith
  let S₀ : Submodule ℝ L2Slab1D := Submodule.span ℝ {oneL2, idL2}
  have hW_orth : W ∈ S₀ᗮᗮ := by
    rw [Submodule.mem_orthogonal]; intro g hg
    let θ := H2ZeroSlab.ofDeriv2Lp g; have hθ_d2 := H2ZeroSlab.deriv2Lp_ofDeriv2Lp g
    have hsub : θ.deriv 1 - θ.deriv (-1) = 0 := by
      rw [← θ.integral_deriv2_eq_deriv_sub (by norm_num) (by norm_num), hθ_d2]
      simpa using (l2_inner_eq_ii oneL2 g hmem_one.coeFn_toLp.symm .rfl).symm.trans
        (hg oneL2 (Submodule.subset_span (Set.mem_insert _ _)))
    have hadd : θ.deriv 1 + θ.deriv (-1) = 0 := by
      rw [← integral_mul_deriv2_eq_deriv_add θ, hθ_d2]
      simpa using (l2_inner_eq_ii idL2 g hmem_id.coeFn_toLp.symm .rfl).symm.trans
        (hg idL2 (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hw := hvar θ; rw [show θ.deriv 1 = 0 by linarith, show θ.deriv (-1) = 0 by linarith,
      hθ_d2, mul_zero, mul_zero, add_zero, real_inner_comm] at hw; exact hw
  have _ : FiniteDimensional ℝ S₀ := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (by
    rwa [Submodule.orthogonal_orthogonal_eq_closure,
      S₀.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq] at hW_orth : W ∈ S₀)
  have hd2_ae : (ϕ.deriv2Lp : ℝ → ℝ) =ᵐ[slabMeasure1D]
      fun x ↦ (a + b * x + c1 * ϕ.val x - c0 * P₂ x) / μ := by
    filter_upwards [Lp.ext_iff.mp hab.symm, Lp.coeFn_add (μ • ϕ.deriv2Lp - c1 • ϕL2)
        (c0 • P₂L2), Lp.coeFn_sub (μ • ϕ.deriv2Lp) (c1 • ϕL2), Lp.coeFn_smul μ ϕ.deriv2Lp,
      Lp.coeFn_smul c1 ϕL2, Lp.coeFn_smul c0 P₂L2, Lp.coeFn_add (a • oneL2) (b • idL2),
      Lp.coeFn_smul a oneL2, Lp.coeFn_smul b idL2, hmem_one.coeFn_toLp, hmem_id.coeFn_toLp,
      hmem_phi.coeFn_toLp, hmem_P₂.coeFn_toLp] with x hx h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    simp only [W, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      at hx h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, h2, h3, h4, h5, h11, h12, h6, h7, h8, h9, h10, id_eq] at hx
    exact (eq_div_iff hμ.ne').mpr (by linarith)
  let R (x : ℝ) := (a + b * x + c1 * ϕ.val x - c0 * P₂ x) / μ
  let d1 (x : ℝ) := ϕ.deriv (-1) + ∫ t in (-1 : ℝ)..x, R t
  have hd1_d : ∀ x, HasDerivAt d1 (R x) x := prim_hd (ϕ.deriv (-1)) (by dsimp [R]; fun_prop)
  have hd1_eq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : d1 x = ϕ.deriv x := by
    dsimp [d1]; rw [ii_congr_ae_sub hd2_ae.symm hx]
    rw [ϕ.integral_deriv2_eq_deriv_sub (by norm_num) hx]; ring
  let d0 (x : ℝ) := ∫ s in (-1 : ℝ)..x, d1 s
  have hd0_d : ∀ x, HasDerivAt d0 (d1 x) x := prim0_hd (cont_of_hd hd1_d)
  have hd0_eq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : d0 x = ϕ.val x := by
    dsimp [d0]; rw [ii_congr_Icc (fun _ ↦ hd1_eq) hx,
      ← ii_congr_ae_sub ϕ.deriv_ae_eq_derivLp.symm hx, ← H1ZeroSlab.val_apply_of_mem hx,
      H2ZeroSlab.val_def]
  let P₁_ext (x : ℝ) := ∫ t in (-1 : ℝ)..x, d0 t
  have hP₁_ext_d : ∀ x, HasDerivAt P₁_ext (d0 x) x := prim0_hd (cont_of_hd hd0_d)
  let P₂_ext (x : ℝ) := ∫ s in (-1 : ℝ)..x, P₁_ext s
  have hP₂_ext_d : ∀ x, HasDerivAt P₂_ext (P₁_ext x) x := prim0_hd (cont_of_hd hP₁_ext_d)
  let f2 (x : ℝ) := (a + b * x + c1 * d0 x - c0 * P₂_ext x) / μ
  let f3 (x : ℝ) := (b + c1 * d1 x - c0 * P₁_ext x) / μ
  let f4 (x : ℝ) := (c1 * R x - c0 * d0 x) / μ
  have hf2_d (x : ℝ) : HasDerivAt f2 (f3 x) x :=
    (((((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).add
      ((hd0_d x).const_mul _)).sub ((hP₂_ext_d x).const_mul _)).div_const μ).congr_deriv
      (by dsimp [f3]; ring)
  have hf3_d (x : ℝ) : HasDerivAt f3 (f4 x) x :=
    ((((hasDerivAt_const x b).add ((hd1_d x).const_mul _)).sub
      ((hP₁_ext_d x).const_mul _)).div_const μ).congr_deriv (by dsimp [f4]; ring)
  have hf2_eq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : f2 x = R x := by
    dsimp [f2, R]; rw [hd0_eq hx, show P₂_ext x = P₂ x from
      ii_congr_Icc (fun _ hy ↦ ii_congr_Icc (fun _ ↦ hd0_eq) hy) hx]
  let g1 (x : ℝ) := ϕ.deriv (-1) + ∫ t in (-1 : ℝ)..x, f2 t
  have hg1_d : ∀ x, HasDerivAt g1 (f2 x) x := prim_hd (ϕ.deriv (-1)) (cont_of_hd hf2_d)
  have hg1_eq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : g1 x = ϕ.deriv x := by
    dsimp [g1]; rw [ii_congr_Icc (fun _ ↦ hf2_eq) hx]; exact hd1_eq hx
  let ϕExt (x : ℝ) := ∫ t in (-1 : ℝ)..x, g1 t
  have hϕ_d : ∀ x, HasDerivAt ϕExt (g1 x) x := prim0_hd (cont_of_hd hg1_d)
  have hϕ_eq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : ϕExt x = ϕ.val x := by
    dsimp [ϕExt]; rw [ii_congr_Icc (fun _ hy ↦ (hg1_eq hy).trans (hd1_eq hy).symm) hx]
    exact hd0_eq hx
  have deq {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) : deriv f = f' :=
    funext fun x ↦ (h x).deriv
  have hC4 : ContDiff ℝ 4 ϕExt := contDiff_of_hasDerivAt hϕ_d <| contDiff_of_hasDerivAt hg1_d <|
    contDiff_of_hasDerivAt hf2_d <| contDiff_of_hasDerivAt hf3_d
      (contDiff_zero.mpr (by dsimp [f4]; fun_prop))
  have h_ode : ∀ y ∈ Icc (-1 : ℝ) 1, lam * (k ^ 2 * ϕExt y - deriv (deriv ϕExt) y) +
      μ * (deriv (deriv (deriv (deriv ϕExt))) y - 2 * k ^ 2 * deriv (deriv ϕExt) y +
        k ^ 4 * ϕExt y) = 0 := fun y hy ↦ by
    rw [deq hϕ_d, deq hg1_d, deq hf2_d, deq hf3_d, hϕ_eq hy, hf2_eq hy]
    dsimp [f4, c1, c0]; rw [hd0_eq hy]; field_simp [hμ.ne']; ring
  have h_bc_eq (θ : H2ZeroSlab) : (Ξ.2 * ϕ.deriv 1 - (a + b - c0 * P₂ 1)) * θ.deriv 1 +
      (Ξ.1 * ϕ.deriv (-1) - (b - a)) * θ.deriv (-1) = 0 := by
    have hW : ⟪W, θ.deriv2Lp⟫_ℝ =
        a * (θ.deriv 1 - θ.deriv (-1)) + b * (θ.deriv 1 + θ.deriv (-1)) := by
      rw [← hab, inner_add_left, inner_smul_left, inner_smul_left,
        l2_inner_eq_ii oneL2 _ hmem_one.coeFn_toLp.symm .rfl,
        l2_inner_eq_ii idL2 _ hmem_id.coeFn_toLp.symm .rfl]
      simp only [starRingEnd_apply, star_trivial, one_mul, id_eq,
        θ.integral_deriv2_eq_deriv_sub (s := -1) (x := 1) (by norm_num) (by norm_num),
        integral_mul_deriv2_eq_deriv_add θ]
    linarith [hvar θ]
  let q (r s x : ℝ) := (x - r) * (x - s) ^ 2
  have hq_cd (r s : ℝ) : ContDiff ℝ 2 (q r s) := by dsimp [q]; fun_prop
  have hderiv_q {r s x : ℝ} (hm1 : q r s (-1) = 0) (h1 : q r s 1 = 0)
      (hx : x ∈ Icc (-1 : ℝ) 1) : (H2ZeroSlab.ofContDiff2 (hq_cd r s) hm1 h1).deriv x =
        (x - s) ^ 2 + 2 * (x - r) * (x - s) := by
    have hd : HasDerivAt (q r s) ((x - s) ^ 2 + 2 * (x - r) * (x - s)) x :=
      (((hasDerivAt_id' x).sub_const r).mul
        (((hasDerivAt_id' x).sub_const s).pow 2)).congr_deriv (by simp [Pi.pow_apply]; ring)
    rw [H2ZeroSlab.deriv_ofContDiff2 (hq_cd r s) hm1 h1 hx, hd.deriv]
  have hbc1_lin :=
    h_bc_eq (H2ZeroSlab.ofContDiff2 (hq_cd 1 (-1)) (by norm_num [q]) (by norm_num [q]))
  have hbcm1_lin :=
    h_bc_eq (H2ZeroSlab.ofContDiff2 (hq_cd (-1) 1) (by norm_num [q]) (by norm_num [q]))
  rw [hderiv_q _ _ (by norm_num), hderiv_q _ _ (by norm_num)] at hbc1_lin hbcm1_lin
  have hbc1 : μ * deriv (deriv ϕExt) 1 = Ξ.2 * deriv ϕExt 1 := by
    rw [deq hϕ_d, deq hg1_d, hf2_eq (by norm_num), hg1_eq (by norm_num)]
    dsimp [R]; rw [ϕ.val_one, mul_div_cancel₀ _ hμ.ne']; linarith
  have hbcm1 : μ * deriv (deriv ϕExt) (-1) = -Ξ.1 * deriv ϕExt (-1) := by
    rw [deq hϕ_d, deq hg1_d, hf2_eq (by norm_num), hg1_eq (by norm_num)]
    dsimp [R]; rw [ϕ.val_neg_one, hP₂_m1, mul_div_cancel₀ _ hμ.ne']; linarith
  refine ⟨ϕExt, isFourthOrderEigenSol_iff.mpr ⟨hC4, h_ode, by rw [hϕ_eq (by norm_num), ϕ.val_one],
    by rw [hϕ_eq (by norm_num), ϕ.val_neg_one], hbc1, hbcm1⟩,
    fun x hx ↦ ⟨hϕ_eq hx, by rw [deq hϕ_d, hg1_eq hx]⟩⟩

/-! ### Exact Rayleigh quotient and bilinear identities on $H^4$ eigenfunctions -/

/-- Weak-form eigenrelation from a classical `IsFourthOrderEigenSol` solution. -/
theorem weakEigenmode_of_isFourthOrderEigenSol {k μ lam : ℝ} {Ξ : ℝ × ℝ} {ϕ : ℝ → ℝ}
    (hSol : IsFourthOrderEigenSol k μ lam Ξ ϕ) (θ : H2ZeroSlab) :
    let h := isFourthOrderEigenSol_iff.mp hSol
    let ϕH2 := H2ZeroSlab.ofContDiff2 (h.1.of_le (by decide)) h.2.2.2.1 h.2.2.1
    navierBilinearForm k μ Ξ ϕH2 θ = lam * dirichletForm k ϕH2 θ := by
  dsimp only; rcases isFourthOrderEigenSol_iff.mp hSol with ⟨hC4, hODE, h1, hm1, hbc1, hbcm1⟩
  have hC2 := hC4.of_le (by decide : (2 : WithTop ℕ∞) ≤ 4)
  let ϕH2 := H2ZeroSlab.ofContDiff2 hC2 hm1 h1
  have hd1C := hC4.deriv' (n := 3); have hd2C := hd1C.deriv' (n := 2)
  have hd3C := hd2C.deriv' (n := 1)
  have h_ibp_d2 : ∫ x in (-1 : ℝ)..1, (ϕH2.deriv2Lp : ℝ → ℝ) x * (θ.deriv2Lp : ℝ → ℝ) x =
      deriv (deriv ϕ) 1 * θ.deriv 1 - deriv (deriv ϕ) (-1) * θ.deriv (-1) +
        ∫ x in (-1 : ℝ)..1, deriv (deriv (deriv (deriv ϕ))) x * θ.val x := by
    rw [ii_congr_ae (H2ZeroSlab.deriv2Lp_ofContDiff2_ae hC2 hm1 h1 |>.mono fun _ h ↦ by rw [h]),
      ibp_deriv2_on θ hd2C.continuous.continuousOn hd3C.continuous.continuousOn
        fun t _ ↦ (hd2C.differentiable (by decide) t).hasDerivAt,
      ibp_vanish_right θ hd3C.continuous.continuousOn (hd3C.continuous_deriv le_rfl).continuousOn
        fun t _ ↦ (hd3C.differentiable one_ne_zero t).hasDerivAt]; ring
  have h_ibp_d1 : ∫ x in (-1 : ℝ)..1, ϕH2.deriv x * θ.deriv x =
      -∫ x in (-1 : ℝ)..1, deriv (deriv ϕ) x * θ.val x := by
    rw [ii_congr_Icc (fun x hx ↦ congrArg (· * θ.deriv x)
      (H2ZeroSlab.deriv_ofContDiff2 hC2 hm1 h1 hx)) (by norm_num)]
    exact ibp_vanish_right θ hd1C.continuous.continuousOn hd2C.continuous.continuousOn
      fun t _ ↦ (hd1C.differentiable (by decide) t).hasDerivAt
  have hzero : (lam * k ^ 2 + μ * k ^ 4) * (∫ x in (-1 : ℝ)..1, ϕ x * θ.val x) -
      (lam + 2 * μ * k ^ 2) * (∫ x in (-1 : ℝ)..1, deriv (deriv ϕ) x * θ.val x) +
      μ * (∫ x in (-1 : ℝ)..1, deriv (deriv (deriv (deriv ϕ))) x * θ.val x) = 0 := by
    have hi {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :=
      (ii_mul hg.continuousOn θ.continuousOn_val).const_mul c
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi hC4.continuous _) (hi hd2C.continuous _),
      ← intervalIntegral.integral_add ((hi hC4.continuous _).sub (hi hd2C.continuous _))
        (hi (hd3C.continuous_deriv le_rfl) _)]
    exact (ii_congr_Icc (fun x hx ↦ by linear_combination θ.val x * hODE x hx)
      (by norm_num)).trans intervalIntegral.integral_zero
  change navierBilinearForm k μ Ξ ϕH2 θ = lam * dirichletForm k ϕH2 θ
  rw [navierBilinearForm_split, dirichletForm_split, H2ZeroSlab.deriv_ofContDiff2 hC2 hm1 h1
      (by norm_num), H2ZeroSlab.deriv_ofContDiff2 hC2 hm1 h1 (by norm_num), h_ibp_d2, h_ibp_d1,
    ii_congr_Icc (fun x hx ↦ congrArg (· * θ.val x) (H2ZeroSlab.val_ofContDiff2 hC2 hm1 h1 hx))
      (by norm_num)]
  linear_combination -(θ.deriv 1) * hbc1 + θ.deriv (-1) * hbcm1 - hzero

/-- For any $H^4((-1, 1))$ solution $\phi$ of the fourth-order eigenvalue ODE
`\eqref{4thOrderEqPhi}`–`\eqref{BoundOde}` with eigenvalue $\lambda$,
$\mathcal{B}_k(\phi_{\tilde{H}^2}, \phi_{\tilde{H}^2}) =
\lambda \int_{-1}^1 ((\phi'(x))^2 + k^2 (\phi(x))^2)\,dx$. -/
theorem navierBilinearForm_eq_eigenvalue_mul_dirichletNormSq
    {k μ lam : ℝ} {Ξ : ℝ × ℝ} {ϕ : H4Slab} (hm1 : ϕ.val (-1) = 0) (h1 : ϕ.val 1 = 0)
    (h_ode_ae : ∀ᵐ x ∂slabMeasure1D, lam * (k ^ 2 * ϕ.val x - ϕ.d2 x) +
      μ * ((ϕ.d4Lp : ℝ → ℝ) x - 2 * k ^ 2 * ϕ.d2 x + k ^ 4 * ϕ.val x) = 0)
    (hbc1 : μ * ϕ.d2 1 = Ξ.2 * ϕ.d1 1) (hbcm1 : μ * ϕ.d2 (-1) = -Ξ.1 * ϕ.d1 (-1)) :
    navierBilinearForm k μ Ξ (ϕ.toH2Zero hm1 h1) (ϕ.toH2Zero hm1 h1) =
      lam * dirichletNormSq k (ϕ.toH2Zero hm1 h1) := by
  let ϕH2 := ϕ.toH2Zero hm1 h1
  rw [navierBilinearForm_eq_fourthOrder_of_bc hm1 h1 hbc1 hbcm1 ϕH2]
  have hq0 : IntervalIntegrable (fun x : ℝ ↦ k ^ 2 * ϕ.val x * ϕH2.val x) volume (-1) 1 := by
    simpa only [mul_assoc] using
      (ii_mul ϕ.continuousOn_val ϕH2.continuousOn_val).const_mul (k ^ 2)
  rw [ii_congr_ae (g := fun x ↦ lam * (-(ϕ.d2 x * ϕH2.val x) + k ^ 2 * ϕ.val x * ϕH2.val x))
      (by filter_upwards [h_ode_ae] with x hx; linear_combination -(ϕH2.val x) * hx),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (f := fun x : ℝ ↦ -(ϕ.d2 x * ϕH2.val x))
      (ii_mul ϕ.continuousOn_d2 ϕH2.continuousOn_val).neg hq0, intervalIntegral.integral_neg,
    ← ibp_vanish_right ϕH2 ϕ.continuousOn_d1 ϕ.continuousOn_d2 fun _ ht ↦ ϕ.hasDerivAt_d1 ht,
    ← intervalIntegral.integral_add (ii_mul ϕ.continuousOn_d1 ϕH2.continuousOn_deriv) hq0]
  exact congrArg (lam * ·) (ii_congr_Icc
    (fun x hx ↦ by rw [ϕ.deriv_toH2Zero hm1 h1 hx, ϕ.val_toH2Zero hm1 h1 hx]; ring) (by norm_num))

/-- The fourth-order Rayleigh quotient evaluated on any nontrivial `IsFourthOrderEigenSol`
eigenfunction $\phi$ equals its eigenvalue $\lambda$. -/
theorem fourthOrderRayleighQuotient_eq_of_isFourthOrderEigenSol
    {k μ lam : ℝ} {Ξ : ℝ × ℝ} {ϕ : ℝ → ℝ} (hSol : IsFourthOrderEigenSol k μ lam Ξ ϕ)
    (hne : H2ZeroSlab.ofContDiff2 ((isFourthOrderEigenSol_iff.mp hSol).1.of_le (by decide))
      (isFourthOrderEigenSol_iff.mp hSol).2.2.2.1
      (isFourthOrderEigenSol_iff.mp hSol).2.2.1 ≠ 0) :
    fourthOrderRayleighQuotient k μ Ξ
      (H2ZeroSlab.ofContDiff2 ((isFourthOrderEigenSol_iff.mp hSol).1.of_le (by decide))
        (isFourthOrderEigenSol_iff.mp hSol).2.2.2.1
        (isFourthOrderEigenSol_iff.mp hSol).2.2.1) = lam := by
  rw [fourthOrderRayleighQuotient_def, weakEigenmode_of_isFourthOrderEigenSol hSol _,
    ← dirichletNormSq_eq_dirichletForm,
    mul_div_cancel_right₀ lam (dirichletNormSq_pos_of_ne_zero k hne).ne']

/-- Evaluation of the fourth-order Rayleigh quotient on a nontrivial `H4Slab` eigenfunction. -/
theorem fourthOrderRayleighQuotient_eq_of_h4EigenSol
    {k μ lam : ℝ} {Ξ : ℝ × ℝ} {ϕ : H4Slab}
    (hm1 : ϕ.val (-1) = 0) (h1 : ϕ.val 1 = 0) (hne : ϕ.toH2Zero hm1 h1 ≠ 0)
    (h_ode_ae : ∀ᵐ x ∂slabMeasure1D, lam * (k ^ 2 * ϕ.val x - ϕ.d2 x) +
      μ * ((ϕ.d4Lp : ℝ → ℝ) x - 2 * k ^ 2 * ϕ.d2 x + k ^ 4 * ϕ.val x) = 0)
    (hbc1 : μ * ϕ.d2 1 = Ξ.2 * ϕ.d1 1) (hbcm1 : μ * ϕ.d2 (-1) = -Ξ.1 * ϕ.d1 (-1)) :
    fourthOrderRayleighQuotient k μ Ξ (ϕ.toH2Zero hm1 h1) = lam := by
  rw [fourthOrderRayleighQuotient_def,
    navierBilinearForm_eq_eigenvalue_mul_dirichletNormSq hm1 h1 h_ode_ae hbc1 hbcm1,
    mul_div_cancel_right₀ lam (dirichletNormSq_pos_of_ne_zero k hne).ne']

/-! ### Theorem 2.1, subcritical instability, Prop. 3.3, and positive-mode bound -/

private lemma navierBilinearForm_pos_of_lt_muCritK {k μ : ℝ} {Ξ : ℝ × ℝ}
    (hk : k ≠ 0) (hμ_lt : μ < muCritK |k| Ξ) :
    ∃ u : H2ZeroSlab, u ≠ 0 ∧ 0 < navierBilinearForm k μ Ξ u u := by
  obtain ⟨u, hu_ne, hu_eq⟩ := exists_extremal_muCritK (abs_pos.mpr hk) Ξ
  let E := ∫ x in (-1 : ℝ)..1,
    ((u.deriv2Lp : ℝ → ℝ) x ^ 2 + 2 * k ^ 2 * u.deriv x ^ 2 + k ^ 4 * u.val x ^ 2)
  have hii : IntervalIntegrable (fun x ↦ (u.deriv2Lp : ℝ → ℝ) x ^ 2) volume (-1) 1 := by
    simpa only [sq] using ii_lp_mul u.deriv2Lp u.deriv2Lp
  have hrem := ((ii_mul u.continuousOn_deriv u.continuousOn_deriv).const_mul (2 * k ^ 2)).add
    ((ii_mul u.continuousOn_val u.continuousOn_val).const_mul (k ^ 4))
  have hle := intervalIntegral.integral_mono neg_one_lt_one_slab.le hii (hii.add hrem) fun x ↦ by
    have : 0 ≤ 2 * k ^ 2 * (u.deriv x * u.deriv x) + k ^ 4 * (u.val x * u.val x) := by
      rw [← sq, ← sq]; positivity
    change (u.deriv2Lp : ℝ → ℝ) x ^ 2 ≤ _ + _; linarith
  have hE_pos : 0 < E := (ii_lp_sq_pos (H2ZeroSlab.deriv2Lp_ne_zero_iff.mpr hu_ne)).trans_le
    (hle.trans_eq (intervalIntegral.integral_congr fun _ _ ↦ by ring))
  have hB : navierBilinearForm k μ Ξ u u = (muCritK |k| Ξ - μ) * E := by
    rw [navierBilinearForm_def, intervalIntegral.integral_congr (g := fun x ↦
      (u.deriv2Lp : ℝ → ℝ) x ^ 2 + 2 * k ^ 2 * u.deriv x ^ 2 + k ^ 4 * u.val x ^ 2)
      (fun _ _ ↦ by ring), show Ξ.2 * u.deriv 1 * u.deriv 1 + Ξ.1 * u.deriv (-1) * u.deriv (-1) =
        Ξ.1 * u.deriv (-1) ^ 2 + Ξ.2 * u.deriv 1 ^ 2 by ring, hu_eq,
      show |k| ^ 4 = k ^ 4 by rw [show |k| ^ 4 = (|k| ^ 2) ^ 2 by ring, sq_abs]; ring, sq_abs]
    dsimp [E]; ring
  exact ⟨u, hu_ne, hB ▸ mul_pos (sub_pos.mpr hμ_lt) hE_pos⟩

private lemma navierBilinearForm_pos_of_lt_muCrit {μ : ℝ} {Ξ : ℝ × ℝ} (hμ_lt : μ < muCrit Ξ) :
    ∃ u : H2ZeroSlab, u ≠ 0 ∧ 0 < navierBilinearForm 0 μ Ξ u u := by
  obtain ⟨u, hu_ne, hu_eq⟩ := exists_extremal_muCrit Ξ; refine ⟨u, hu_ne, ?_⟩
  rw [navierBilinearForm_def, intervalIntegral.integral_congr (g := fun x ↦
      (u.deriv2Lp : ℝ → ℝ) x ^ 2) (fun _ _ ↦ by ring),
    show Ξ.2 * u.deriv 1 * u.deriv 1 + Ξ.1 * u.deriv (-1) * u.deriv (-1) =
      Ξ.1 * u.deriv (-1) ^ 2 + Ξ.2 * u.deriv 1 ^ 2 by ring, hu_eq]
  nlinarith [ii_lp_sq_pos (H2ZeroSlab.deriv2Lp_ne_zero_iff.mpr hu_ne)]

/-- **Theorem 2.1 (`\label{ThmSpectral}`)** and
**Proposition 3.3 (`\label{PropLambda1}`)**:
for any $k \in \mathbb{R}$, $\mu > 0$, and $\Xi \in \mathbb{R}^2$, there exists a descending
sequence $(\lambda_n, \phi_n)_{n \in \mathbb{N}}$ of classical $C^4(\mathbb{R})$ solutions to
`\eqref{4thOrderEqPhi}`–`\eqref{BoundOde}` orthonormal in $\tilde{H}^1((-1, 1))$ with
$\lambda_n \to -\infty$, such that $\lambda_0$ maximizes `fourthOrderRayleighQuotient` and
$\lambda_0 > 0$ when $0 < \mu < \mu_c(|k|, \Xi)$ ($k \ne 0$) or $0 < \mu < \mu_c(\Xi)$ ($k = 0$).
-/
theorem exists_spectral_eigenmodes (k μ : ℝ) (hμ : 0 < μ) (Ξ : ℝ × ℝ) :
    ∃ (lamSeq : ℕ → ℝ) (phiSeq : ℕ → H2ZeroSlab) (phiExt : ℕ → ℝ → ℝ),
      Antitone lamSeq ∧ Tendsto lamSeq atTop atBot ∧ (∀ n, phiSeq n ≠ 0) ∧
      Orthonormal ℝ (fun n ↦ (⟨(phiSeq n).toH1⟩ : H1ZeroHilbert k)) ∧
      (∀ m n, dirichletForm k (phiSeq m) (phiSeq n) = if m = n then 1 else 0) ∧
      (∀ h : H1ZeroHilbert k,
        HasSum (fun n ↦ ⟪(⟨(phiSeq n).toH1⟩ : H1ZeroHilbert k), h⟫_ℝ •
          (⟨(phiSeq n).toH1⟩ : H1ZeroHilbert k)) h) ∧
      (∀ (n : ℕ) (x : ℝ), x ∈ Icc (-1 : ℝ) 1 →
        phiExt n x = (phiSeq n).val x ∧ deriv (phiExt n) x = (phiSeq n).deriv x) ∧
      (∀ n, IsFourthOrderEigenSol k μ (lamSeq n) Ξ (phiExt n)) ∧
      (∀ (n : ℕ) (θ : H2ZeroSlab),
        navierBilinearForm k μ Ξ (phiSeq n) θ = lamSeq n * dirichletForm k (phiSeq n) θ) ∧
      (∀ ϕ : H2ZeroSlab, ϕ ≠ 0 → fourthOrderRayleighQuotient k μ Ξ ϕ ≤ lamSeq 0) ∧
      fourthOrderRayleighQuotient k μ Ξ (phiSeq 0) = lamSeq 0 ∧
      (k ≠ 0 → μ < muCritK |k| Ξ → 0 < lamSeq 0) ∧
      (k = 0 → μ < muCrit Ξ → 0 < lamSeq 0) := by
  obtain ⟨lamSeq, phiSeq, hanti, hbot, hne, horth, hhasSum, hweak, hray⟩ :=
    exists_variational_spectrum_seq k μ hμ Ξ
  have hreg (n : ℕ) := weakEigenmode_isFourthOrderEigenSol hμ (hweak n)
  have hdir (m n : ℕ) : dirichletForm k (phiSeq m) (phiSeq n) = if m = n then 1 else 0 := by
    have he (i : ℕ) : (⟨(phiSeq i).toH1⟩ : H1ZeroHilbert k) = embeddingH2ToH1 k ⟨phiSeq i⟩ :=
      H1ZeroHilbert.ext (embeddingH2ToH1_apply k ⟨phiSeq i⟩).symm
    simpa only [he, inner_embeddingH2ToH1] using orthonormal_iff_ite.mp horth m n
  refine ⟨lamSeq, phiSeq, fun n ↦ (hreg n).choose, hanti, hbot, hne, horth, hdir, hhasSum,
    fun n x hx ↦ (hreg n).choose_spec.2 x hx, fun n ↦ (hreg n).choose_spec.1, hweak,
    fun ϕ hϕ ↦ fourthOrderRayleighQuotient_def k μ Ξ ϕ ▸ dirichletNormSq_eq_dirichletForm k ϕ ▸
      (div_le_iff₀ (dirichletForm_pos_of_ne_zero k hϕ)).mpr (hray ϕ),
    by rw [fourthOrderRayleighQuotient_def, dirichletNormSq_eq_dirichletForm, hweak 0 (phiSeq 0),
        mul_div_cancel_right₀ _ (dirichletForm_pos_of_ne_zero k (hne 0)).ne'],
    fun hk hlt ↦ let ⟨_, hn, hp⟩ := navierBilinearForm_pos_of_lt_muCritK hk hlt
      pos_of_mul_pos_left (hp.trans_le (hray _)) (dirichletForm_pos_of_ne_zero k hn).le,
    fun hk hlt ↦ by
      subst hk; obtain ⟨_, hn, hp⟩ := navierBilinearForm_pos_of_lt_muCrit hlt
      exact pos_of_mul_pos_left (hp.trans_le (hray _)) (dirichletForm_pos_of_ne_zero 0 hn).le⟩

/-- **Proposition 3.3 (`\label{PropLambda1}`)**: the principal eigenvalue $\lambda_0(k)$ attains
the global maximum (and equals the supremum) of the fourth-order Rayleigh quotient over
$\tilde{H}^2((-1, 1)) \setminus \{0\}$. -/
theorem isMaxOn_fourthOrderRayleighQuotient {k μ : ℝ} (hμ : 0 < μ) (Ξ : ℝ × ℝ) :
    ∃ (lam₀ : ℝ) (ϕ₀ : H2ZeroSlab) (ϕ₀Ext : ℝ → ℝ),
      ϕ₀ ≠ 0 ∧ IsFourthOrderEigenSol k μ lam₀ Ξ ϕ₀Ext ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, ϕ₀Ext x = ϕ₀.val x ∧ deriv ϕ₀Ext x = ϕ₀.deriv x) ∧
      IsMaxOn (fourthOrderRayleighQuotient k μ Ξ) {ϕ : H2ZeroSlab | ϕ ≠ 0} ϕ₀ ∧
      sSup {r : ℝ | ∃ ϕ : H2ZeroSlab, ϕ ≠ 0 ∧ r = fourthOrderRayleighQuotient k μ Ξ ϕ} = lam₀ ∧
      (k ≠ 0 → μ < muCritK |k| Ξ → 0 < lam₀) := by
  obtain ⟨lamSeq, phiSeq, phiExt, _, _, hne, _, _, _, hext, hsol, _, hle, h0, hpos_k, _⟩ :=
    exists_spectral_eigenmodes k μ hμ Ξ
  exact ⟨lamSeq 0, phiSeq 0, phiExt 0, hne 0, hsol 0, hext 0, fun ϕ hϕ ↦ h0 ▸ hle ϕ hϕ,
    csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨lamSeq 0, phiSeq 0, hne 0, h0.symm⟩
      (fun _ ⟨ϕ, hϕ, hr⟩ ↦ hr ▸ hle ϕ hϕ) (fun w hw ↦ ⟨lamSeq 0, ⟨phiSeq 0, hne 0, h0.symm⟩, hw⟩),
    hpos_k⟩

private lemma bilin_linComb3_pos (B : H2ZeroSlab → H2ZeroSlab → ℝ)
    (hal : ∀ x y z, B (x + y) z = B x z + B y z) (hsl : ∀ c x y, B (c • x) y = c * B x y)
    {c0 c1 c2 : ℝ} (hc : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) {ϕ : Fin 3 → H2ZeroSlab} {k : ℝ}
    (horth : Pairwise fun i j ↦ dirichletForm k (ϕ i) (ϕ j) = 0) {w : Fin 3 → ℝ}
    (hw : ∀ i, 0 < w i) (hB : ∀ i θ, B (ϕ i) θ = w i * dirichletForm k (ϕ i) θ)
    (hq : ∀ i, 0 < dirichletForm k (ϕ i) (ϕ i)) :
    0 < B (c0 • ϕ 0 + c1 • ϕ 1 + c2 • ϕ 2) (c0 • ϕ 0 + c1 • ϕ 1 + c2 • ϕ 2) := by
  have hR (i : Fin 3) : B (ϕ i) (c0 • ϕ 0 + c1 • ϕ 1 + c2 • ϕ 2) = w i * (c0 *
      dirichletForm k (ϕ i) (ϕ 0) + c1 * dirichletForm k (ϕ i) (ϕ 1) +
      c2 * dirichletForm k (ϕ i) (ϕ 2)) := by
    rw [hB i, dirichletForm_add_right, dirichletForm_add_right, dirichletForm_smul_right,
      dirichletForm_smul_right, dirichletForm_smul_right]
  rw [hal, hal, hsl, hsl, hsl, hR 0, hR 1, hR 2]
  simp only [horth (by decide : (0 : Fin 3) ≠ 1), horth (by decide : (0 : Fin 3) ≠ 2),
    horth (by decide : (1 : Fin 3) ≠ 0), horth (by decide : (1 : Fin 3) ≠ 2),
    horth (by decide : (2 : Fin 3) ≠ 0), horth (by decide : (2 : Fin 3) ≠ 1),
    mul_zero, add_zero, zero_add]
  have hp (i : Fin 3) := mul_pos (hw i) (hq i)
  have hnn (c : ℝ) (i : Fin 3) : 0 ≤ c * (w i * (c * dirichletForm k (ϕ i) (ϕ i))) := by
    nlinarith [hp i, sq_nonneg c]
  have hpos {c : ℝ} (i : Fin 3) (h : c ≠ 0) :
      0 < c * (w i * (c * dirichletForm k (ϕ i) (ϕ i))) := by
    nlinarith [hp i, sq_pos_of_ne_zero h]
  rcases hc with h | h | h
  · linarith [hpos 0 h, hnn c1 1, hnn c2 2]
  · linarith [hpos 1 h, hnn c0 0, hnn c2 2]
  · linarith [hpos 2 h, hnn c0 0, hnn c1 1]

/-- **Positive-eigenmode multiplicity bound (sharpening Theorem 2.1, `\label{ThmSpectral}`)**:
for any $k \in \mathbb{R}$, $\mu > 0$, and $\Xi \in \mathbb{R}^2$, there cannot exist three
pairwise $Q_k$-orthogonal weak eigenmodes $\phi_0, \phi_1, \phi_2 \in \tilde{H}^2((-1, 1))
\setminus \{0\}$ with positive eigenvalues $\lambda_0, \lambda_1, \lambda_2 > 0$. -/
theorem not_exists_three_pos_eigenmodes {k μ : ℝ} {Ξ : ℝ × ℝ} (hμ : 0 < μ)
    {ϕ : Fin 3 → H2ZeroSlab} {lam : Fin 3 → ℝ} (hne : ∀ i, ϕ i ≠ 0)
    (horth : Pairwise fun i j ↦ dirichletForm k (ϕ i) (ϕ j) = 0) (hlam : ∀ i, 0 < lam i)
    (hweak : ∀ i (θ : H2ZeroSlab),
      navierBilinearForm k μ Ξ (ϕ i) θ = lam i * dirichletForm k (ϕ i) θ) : False := by
  let a (i : Fin 3) := (ϕ i).deriv (-1); let b (i : Fin 3) := (ϕ i).deriv 1
  let d0 := a 1 * b 2 - a 2 * b 1; let d1 := a 2 * b 0 - a 0 * b 2
  let d2 := a 0 * b 1 - a 1 * b 0
  obtain ⟨c0, c1, c2, hcnz, hca, hcb⟩ : ∃ c0 c1 c2 : ℝ, (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) ∧
      c0 * a 0 + c1 * a 1 + c2 * a 2 = 0 ∧ c0 * b 0 + c1 * b 1 + c2 * b 2 = 0 := by
    by_cases h0 : d0 ≠ 0 ∨ d1 ≠ 0 ∨ d2 ≠ 0
    · exact ⟨d0, d1, d2, h0, by dsimp [d0, d1, d2]; ring, by dsimp [d0, d1, d2]; ring⟩
    simp only [not_or, not_ne_iff] at h0
    by_cases ha0 : a 0 ≠ 0
    · exact ⟨-a 1, a 0, 0, Or.inr (Or.inl ha0), by ring, by linear_combination h0.2.2⟩
    by_cases hb0 : b 0 ≠ 0
    · exact ⟨-b 1, b 0, 0, Or.inr (Or.inl hb0), by linear_combination -h0.2.2, by ring⟩
    simp only [not_ne_iff] at ha0 hb0
    exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [ha0], by simp [hb0]⟩
  let ψ : H2ZeroSlab := c0 • ϕ 0 + c1 • ϕ 1 + c2 • ϕ 2
  have hψ_d (x : ℝ) : ψ.deriv x = c0 * (ϕ 0).deriv x + c1 * (ϕ 1).deriv x + c2 * (ϕ 2).deriv x :=
    by dsimp only [ψ]; rw [H2ZeroSlab.deriv_add, H2ZeroSlab.deriv_add,
      H2ZeroSlab.deriv_smul, H2ZeroSlab.deriv_smul, H2ZeroSlab.deriv_smul]
  have hq (i : Fin 3) := dirichletForm_pos_of_ne_zero k (hne i)
  have hqψ : 0 < dirichletForm k ψ ψ := bilin_linComb3_pos (dirichletForm k)
    (dirichletForm_add_left k) (fun c x y ↦ dirichletForm_smul_left k c x y) hcnz horth
    (w := fun _ ↦ 1) (fun _ ↦ one_pos) (fun _ _ ↦ (one_mul _).symm) hq
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    rw [h0] at hqψ; linarith [show dirichletForm k 0 0 = 0 by
      simpa using dirichletForm_smul_left k 0 0 0]
  have hBψ := bilin_linComb3_pos (navierBilinearForm k μ Ξ) (navierBilinearForm_add_left k μ Ξ)
    (fun c x y ↦ navierBilinearForm_smul_left k μ Ξ c x y) hcnz horth hlam hweak hq
  have hneg := neg_navierBilinearForm_ge_of_deriv_eq_zero (k := k) (Ξ := Ξ) hμ.le
    ((hψ_d (-1)).trans hca) ((hψ_d 1).trans hcb)
  have hpos2 : 0 < ∫ x in (-1 : ℝ)..1, ((ψ.deriv2Lp : ℝ → ℝ) x) ^ 2 :=
    ii_lp_sq_pos (H2ZeroSlab.deriv2Lp_ne_zero_iff.mpr hψ_ne)
  linarith [mul_pos hμ hpos2]

/-- **Sharp spectral finiteness bound (sharpening Theorem 2.1, `\label{ThmSpectral}`)**:
in any descending variational eigenvalue sequence from `exists_spectral_eigenmodes`, the third
eigenvalue satisfies `lamSeq 2 ≤ 0`, so at most $M \le 2 < \infty$ eigenvalues are positive at a
fixed wavenumber $k$. -/
theorem not_pos_lamSeq_two {k μ : ℝ} (hμ : 0 < μ) (Ξ : ℝ × ℝ)
    {lamSeq : ℕ → ℝ} {phiSeq : ℕ → H2ZeroSlab} (hanti : Antitone lamSeq) (hne : ∀ n, phiSeq n ≠ 0)
    (hdir : ∀ m n, dirichletForm k (phiSeq m) (phiSeq n) = if m = n then 1 else 0)
    (hweak : ∀ (n : ℕ) (θ : H2ZeroSlab),
      navierBilinearForm k μ Ξ (phiSeq n) θ = lamSeq n * dirichletForm k (phiSeq n) θ) :
    lamSeq 2 ≤ 0 := by
  by_contra hlt; push Not at hlt
  exact not_exists_three_pos_eigenmodes hμ (ϕ := fun i : Fin 3 ↦ phiSeq i.1)
    (lam := fun i : Fin 3 ↦ lamSeq i.1) (fun i ↦ hne i.1)
    (fun i j hij ↦ by dsimp only; rw [hdir]; simp [Fin.val_injective.ne hij])
    (fun i ↦ hlt.trans_le (hanti (Nat.le_of_lt_succ i.2))) (fun i θ ↦ hweak i.1 θ)

/-- **Theorem 2.1 (`\label{ThmSpectral}`)**: in the subcritical regime $0 < \mu < \mu_c(|k|, \Xi)$
($k \ne 0$) or $0 < \mu < \mu_c(\Xi)$ ($k = 0$), there exists a finite sequence of $M$ positive
characteristic values $\lambda_0 > \dots > \lambda_{M-1} > 0$ with $1 \le M \le 2 < \infty$
and nontrivial $Q_k$-orthonormal classical solutions $\phi_j$ to
`\eqref{4thOrderEqPhi}`–`\eqref{BoundOde}`. -/
theorem thmSpectral_finite_pos_eigenmodes (k μ : ℝ) (hμ : 0 < μ) (Ξ : ℝ × ℝ)
    (hk : k ≠ 0 → μ < muCritK |k| Ξ) (hk0 : k = 0 → μ < muCrit Ξ) :
    ∃ M : ℕ, 1 ≤ M ∧ M ≤ 2 ∧
      ∃ (lam : Fin M → ℝ) (phiSeq : Fin M → H2ZeroSlab) (phiExt : Fin M → ℝ → ℝ),
        StrictAnti lam ∧ (∀ j, 0 < lam j) ∧ (∀ j, phiSeq j ≠ 0) ∧
        (∀ j, ∃ x ∈ Ioo (-1 : ℝ) 1, phiExt j x ≠ 0) ∧
        (∀ (j : Fin M) (x : ℝ), x ∈ Icc (-1 : ℝ) 1 →
          phiExt j x = (phiSeq j).val x ∧ deriv (phiExt j) x = (phiSeq j).deriv x) ∧
        (∀ j, IsFourthOrderEigenSol k μ (lam j) Ξ (phiExt j)) ∧
        (∀ (j : Fin M) (θ : H2ZeroSlab),
          navierBilinearForm k μ Ξ (phiSeq j) θ = lam j * dirichletForm k (phiSeq j) θ) ∧
        (∀ m n, dirichletForm k (phiSeq m) (phiSeq n) = if m = n then 1 else 0) := by
  obtain ⟨lamSeq, phiSeq0, phiExt0, _, _, hne, _, hdir, _, hext, hsol, hweak, _, _, hpos_k,
    hpos_0⟩ :=
    exists_spectral_eigenmodes k μ hμ Ξ
  have hlam0 : 0 < lamSeq 0 := by
    by_cases hk' : k = 0
    · exact hpos_0 hk' (hk0 hk')
    · exact hpos_k hk' (hk hk')
  have hphiExt_ne_ioo (n : ℕ) : ∃ x ∈ Ioo (-1 : ℝ) 1, phiExt0 n x ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hval0 : ∀ x ∈ Ioo (-1 : ℝ) 1, (phiSeq0 n).val x = 0 := fun x hx ↦
      (hext n x (Ioo_subset_Icc_self hx)).1.symm.trans (hnone x hx)
    have hder0 : ∀ x ∈ Ioo (-1 : ℝ) 1, (phiSeq0 n).deriv x = 0 := fun x hx ↦ by
      have hev : (phiSeq0 n).val =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun z hz ↦ hval0 z hz
      simpa [hev.deriv_eq] using ((phiSeq0 n).hasDerivAt_val hx).deriv.symm
    have hdir0 : dirichletForm k (phiSeq0 n) (phiSeq0 n) = 0 := by
      rw [dirichletForm_def, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo]
      exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        simp [hval0 x hx, hder0 x hx])
    have hdir1 := hdir n n
    simp only [↓reduceIte, hdir0] at hdir1
    exact zero_ne_one hdir1
  by_cases hlam1 : 0 < lamSeq 1 ∧ lamSeq 1 < lamSeq 0
  · refine ⟨2, by decide, by decide, fun j ↦ lamSeq j.1, fun j ↦ phiSeq0 j.1,
      fun j ↦ phiExt0 j.1, fun m n hmn ↦ ?_, fun j ↦ ?_, fun j ↦ hne j.1,
      fun j ↦ hphiExt_ne_ioo j.1, fun j x hx ↦ hext j.1 x hx, fun j ↦ hsol j.1,
      fun j θ ↦ hweak j.1 θ, fun m n ↦ by simpa [Fin.ext_iff] using hdir m.1 n.1⟩
    · fin_cases m <;> fin_cases n <;> first | exact absurd hmn (by decide) | exact hlam1.2
    · fin_cases j
      · exact hlam0
      · exact hlam1.1
  · refine ⟨1, by decide, by decide, fun j ↦ lamSeq j.1, fun j ↦ phiSeq0 j.1,
      fun j ↦ phiExt0 j.1, fun m n hmn ↦ absurd hmn (by omega), fun j ↦ ?_, fun j ↦ hne j.1,
      fun j ↦ hphiExt_ne_ioo j.1, fun j x hx ↦ hext j.1 x hx, fun j ↦ hsol j.1,
      fun j θ ↦ hweak j.1 θ, fun m n ↦ by simpa [Fin.ext_iff] using hdir m.1 n.1⟩
    fin_cases j; exact hlam0

end Papers.arxiv_2512_23946
