module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "The three kinds of
   three-qubit entanglement", arXiv:2511.07617 (v3), https://arxiv.org/abs/2511.07617v3, DOI:
   https://doi.org/10.22331/q-2026-10-22-2242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07617.Defs

import Papers.arxiv_2511_07617.CanonicalForm
import Papers.arxiv_2511_07617.Ordering
import Papers.arxiv_2511_07617.ReducedInvariants
import Papers.arxiv_2511_07617.SLOCC
import Papers.arxiv_2511_07617.TensorActions
import Papers.arxiv_2511_07617.TensorInvariants

/-!
# Three-Qubit SLOCC Stratification Geometry and Non-LSL-Invariance

Formalizes the geometric stratification and non-$\mathrm{LSL}$-invariance results from
`3qbW.tex`:
- Non-$\mathrm{LSL}$-invariance of `wMeasure` and `concurrence`.
- Zero-limit of the $\mathrm{LSL}$-orbit of `psiW` (`zero_mem_closure_lsl_orbit_psiW`) and
  vanishing of continuous $\mathrm{LSL}$-invariants on the $W$ class
  (`continuous_lsl_invariant_eq_zero_on_wClass`).
- Topological closures of the SLOCC classes (`closure_ghzClass`, `closure_wClass`,
  `closure_bisep`, `closure_trisep`).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix Topology
open Filter

namespace Papers.arxiv_2511_07617

private lemma fin3_cases_strat (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp

private lemma psiW_apply_strat (i j k : Fin 2) :
    psiW.ofLp (idx₃ i j k) =
      if (i = 1 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 1 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 1)
      then ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ else 0 := by
  rw [psiW_def]; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
    ket₃_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [funext_iff, Fin.forall_fin_succ]

private lemma psiBisep_zero_apply_strat (i j k : Fin 2) :
    (psiBisep 0).ofLp (idx₃ i j k) =
      if i = 0 ∧ ((j = 0 ∧ k = 0) ∨ (j = 1 ∧ k = 1)) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  rw [psiBisep_zero_def]; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
    Pi.add_apply, ket₃_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [funext_iff, Fin.forall_fin_succ]

private lemma psiBisep_one_apply_strat (i j k : Fin 2) :
    (psiBisep 1).ofLp (idx₃ i j k) =
      if j = 0 ∧ ((i = 0 ∧ k = 0) ∨ (i = 1 ∧ k = 1)) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  rw [psiBisep_one_def]; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
    Pi.add_apply, ket₃_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [funext_iff, Fin.forall_fin_succ]

private lemma psiBisep_two_apply_strat (i j k : Fin 2) :
    (psiBisep 2).ofLp (idx₃ i j k) =
      if k = 0 ∧ ((i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1)) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0 := by
  rw [psiBisep_two_def]; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
    Pi.add_apply, ket₃_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [funext_iff, Fin.forall_fin_succ]

private lemma permAction_swap_two_psiBisep_strat (a : Fin 3) :
    permAction (Equiv.swap a 2) (psiBisep a) = psiBisep 2 := by
  refine PiLp.ext fun σ ↦ ?_; rw [permAction_apply, idx₃_eta σ]
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [psiBisep_zero_def, psiBisep_one_def, psiBisep_two_def, ket₃_apply,
      funext_iff, Fin.forall_fin_succ, Equiv.swap_apply_def]

private def unitGLStrat (M : Matrix (Fin 2) (Fin 2) ℂ) (hdet : M.det ≠ 0) : GL (Fin 2) ℂ :=
  ⟨M, M.det⁻¹ • Matrix.adjugate M,
    by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul],
    by rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet, one_smul]⟩

private def pauliXMatStrat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
private lemma pauliXMatStrat_det : pauliXMatStrat.det = -1 := by
  simp [pauliXMatStrat, Matrix.det_fin_two]
private def diagGLMatStrat (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![u, v]
private lemma diagGLMatStrat_det (u v : ℂ) : (diagGLMatStrat u v).det = u * v := by
  simp [diagGLMatStrat]

private lemma lglEquiv_of_matrices_strat {ψ φ : ThreeQubitVec}
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (hdet : ∀ a, (M a).det ≠ 0)
    (hact : localAction M ψ = φ) : LGLEquiv ψ φ := by
  refine lGLEquiv_equivalence.symm
    ((lGLEquiv_iff φ ψ).mpr ⟨fun a ↦ unitGLStrat (M a) (hdet a), ?_⟩)
  rw [← hact]; rfl

private lemma lslEquiv_two_smul_psiW :
    LSLEquiv ((2 : ℂ) • psiW) psiW := by
  let A : Fin 3 → Matrix.SpecialLinearGroup (Fin 2) ℂ := fun _ ↦
    ⟨Matrix.diagonal ![(2 : ℂ), (1 / 2 : ℂ)], by simp [Matrix.det_diagonal]⟩
  refine (lSLEquiv_iff ((2 : ℂ) • psiW) psiW).mpr ⟨A, ?_⟩
  refine PiLp.ext fun σ ↦ ?_; rw [idx₃_eta σ]
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  rw [localAction_idx₃]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [A, Fin.sum_univ_two, psiW_apply_strat]

/-- `wMeasure` is not invariant under `LSLEquiv`. -/
theorem not_wMeasure_lsl_invariant :
    ¬ ∀ ψ φ : ThreeQubitVec, LSLEquiv ψ φ → wMeasure ψ = wMeasure φ := by
  intro hall
  have heq := hall ((2 : ℂ) • psiW) psiW lslEquiv_two_smul_psiW
  rw [wMeasure_smul] at heq
  have hnorm2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [hnorm2] at heq
  have hw_pos : 0 < wMeasure psiW := by
    rw [wMeasure_psiW_eq_sqrt]; exact Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- For every split `a`, `concurrence a` is not invariant under `LSLEquiv`. -/
theorem not_concurrence_lsl_invariant (a : Fin 3) :
    ¬ ∀ ψ φ : ThreeQubitVec, LSLEquiv ψ φ → concurrence a ψ = concurrence a φ := by
  intro hall
  have heq := hall ((2 : ℂ) • psiW) psiW lslEquiv_two_smul_psiW
  rw [concurrence_smul] at heq
  have hnorm2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [hnorm2] at heq
  have hc_pos : 0 < concurrence a psiW := by
    rw [concurrence_psiW]; exact Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma lslEquiv_inv_nat_smul_psiW (c : ℂ) (n : ℕ) :
    LSLEquiv (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (c • psiW)) (c • psiW) := by
  have hn0 : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by positivity
  let A : Fin 3 → Matrix.SpecialLinearGroup (Fin 2) ℂ := fun _ ↦
    ⟨Matrix.diagonal ![((((n + 1 : ℕ) : ℝ) : ℂ)⁻¹), (((n + 1 : ℕ) : ℝ) : ℂ)], by
      rw [Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact inv_mul_cancel₀ hn0⟩
  refine (lSLEquiv_iff _ (c • psiW)).mpr ⟨A, ?_⟩
  refine PiLp.ext fun σ ↦ ?_; rw [idx₃_eta σ]
  generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
  rw [localAction_idx₃]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    (simp only [Fin.mk_zero, Fin.mk_one, A, Fin.sum_univ_two, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, psiW_apply_strat, Complex.ofReal_inv]
     norm_num) <;>
    (left; field_simp [hn0])

private lemma lglEquiv_inv_nat_smul (φ : ThreeQubitVec) (n : ℕ) :
    LGLEquiv (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • φ) φ :=
  (lGLEquiv_iff_exists_scalar_lSLEquiv _ φ).mpr
    ⟨((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ), by positivity, lSLEquiv_equivalence.refl _⟩

private lemma tendsto_inv_nat_smul (ψ : ThreeQubitVec) :
    Tendsto (fun n : ℕ ↦ (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • ψ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_inv_atTop_nhds_zero_nat
  have hc : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  simpa using hc.smul (tendsto_const_nhds (x := ψ))

/-- `(0 : ThreeQubitVec)` lies in the topological closure of the `LSL`-orbit of `psiW`. -/
theorem zero_mem_closure_lsl_orbit_psiW :
    (0 : ThreeQubitVec) ∈ closure {φ : ThreeQubitVec | LSLEquiv psiW φ} := by
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n ↦ (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • psiW), fun n ↦ ?_,
    tendsto_inv_nat_smul psiW⟩
  have h := lslEquiv_inv_nat_smul_psiW 1 n
  rw [one_smul] at h
  exact lSLEquiv_equivalence.symm h

/-- Every continuous `LSL`-invariant function `f : ThreeQubitVec → ℝ` with `f 0 = 0` vanishes on
every `W`-class vector. -/
theorem continuous_lsl_invariant_eq_zero_on_wClass {f : ThreeQubitVec → ℝ}
    (hf : Continuous f) (hf0 : f 0 = 0)
    (hlsl : ∀ ψ φ : ThreeQubitVec, LSLEquiv ψ φ → f ψ = f φ)
    {ψ : ThreeQubitVec} (hψ : InSLOCCClass .wClass ψ) : f ψ = 0 := by
  have hgl : LGLEquiv ψ psiW := by
    have h := (inSLOCCClass_iff .wClass ψ).mp hψ
    rwa [sloccRep_wClass] at h
  obtain ⟨c, _, hsl⟩ := (lGLEquiv_iff_exists_scalar_lSLEquiv ψ psiW).mp hgl
  let x : ℕ → ThreeQubitVec := fun n ↦ (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (c • psiW))
  have hx_lsl : ∀ n : ℕ, LSLEquiv ψ (x n) := fun n ↦
    lSLEquiv_equivalence.trans hsl
      (lSLEquiv_equivalence.symm (lslEquiv_inv_nat_smul_psiW c n))
  have htend_fx : Tendsto (fun n ↦ f (x n)) atTop (𝓝 0) :=
    hf0 ▸ hf.continuousAt.tendsto.comp (tendsto_inv_nat_smul (c • psiW))
  have hconst : (fun n ↦ f (x n)) = fun _ ↦ f ψ :=
    funext fun n ↦ (hlsl ψ (x n) (hx_lsl n)).symm
  rw [hconst] at htend_fx
  exact tendsto_const_nhds_iff.mp htend_fx

private lemma continuous_finset_sum_strat {ι α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_ofLp_apply (σ : Fin 3 → Fin 2) :
    Continuous (fun ψ : ThreeQubitVec ↦ ψ.ofLp σ) :=
  (continuous_apply σ).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 3 → Fin 2 ↦ ℂ))

private lemma continuous_localAction (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (localAction M) := by
  have h : localAction M = WithLp.toLp 2 ∘ fun ψ : ThreeQubitVec ↦
      fun σ : Fin 3 → Fin 2 ↦
        ∑ τ : Fin 3 → Fin 2, (∏ a : Fin 3, M a (σ a) (τ a)) * ψ.ofLp τ := by
    ext ψ σ; simp [localAction_apply]
  rw [h]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 → Fin 2 ↦ ℂ)).comp (continuous_pi fun σ ↦ ?_)
  exact continuous_finset_sum_strat Finset.univ fun τ _ ↦
    continuous_const.mul (continuous_ofLp_apply τ)

private lemma continuous_permAction (π : Equiv.Perm (Fin 3)) : Continuous (permAction π) := by
  have h : permAction π = WithLp.toLp 2 ∘ fun ψ : ThreeQubitVec ↦
      fun σ : Fin 3 → Fin 2 ↦ ψ.ofLp (σ ∘ π) := by
    ext ψ σ; simp [permAction_apply]
  rw [h]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 → Fin 2 ↦ ℂ)).comp
    (continuous_pi fun σ ↦ continuous_ofLp_apply (σ ∘ π))

private lemma continuous_cayleyHyperdet : Continuous cayleyHyperdet := by
  have h000 := continuous_ofLp_apply (idx₃ 0 0 0)
  have h001 := continuous_ofLp_apply (idx₃ 0 0 1)
  have h010 := continuous_ofLp_apply (idx₃ 0 1 0)
  have h011 := continuous_ofLp_apply (idx₃ 0 1 1)
  have h100 := continuous_ofLp_apply (idx₃ 1 0 0)
  have h101 := continuous_ofLp_apply (idx₃ 1 0 1)
  have h110 := continuous_ofLp_apply (idx₃ 1 1 0)
  have h111 := continuous_ofLp_apply (idx₃ 1 1 1)
  let d1 : ThreeQubitVec → ℂ := fun ψ ↦ ψ.ofLp (idx₃ 0 0 0) * ψ.ofLp (idx₃ 1 1 1)
  let d2 : ThreeQubitVec → ℂ := fun ψ ↦ ψ.ofLp (idx₃ 0 0 1) * ψ.ofLp (idx₃ 1 1 0)
  let d3 : ThreeQubitVec → ℂ := fun ψ ↦ ψ.ofLp (idx₃ 0 1 0) * ψ.ofLp (idx₃ 1 0 1)
  let d4 : ThreeQubitVec → ℂ := fun ψ ↦ ψ.ofLp (idx₃ 0 1 1) * ψ.ofLp (idx₃ 1 0 0)
  have hc : cayleyHyperdet = fun ψ : ThreeQubitVec ↦
      d1 ψ ^ 2 + d2 ψ ^ 2 + d3 ψ ^ 2 + d4 ψ ^ 2 -
      2 * (d1 ψ * d2 ψ + d1 ψ * d3 ψ + d1 ψ * d4 ψ +
           d2 ψ * d3 ψ + d2 ψ * d4 ψ + d3 ψ * d4 ψ) +
      4 * (ψ.ofLp (idx₃ 0 0 0) * ψ.ofLp (idx₃ 0 1 1) *
             ψ.ofLp (idx₃ 1 0 1) * ψ.ofLp (idx₃ 1 1 0) +
           ψ.ofLp (idx₃ 0 0 1) * ψ.ofLp (idx₃ 0 1 0) *
             ψ.ofLp (idx₃ 1 0 0) * ψ.ofLp (idx₃ 1 1 1)) := by
    ext ψ; rw [cayleyHyperdet_def]
  rw [hc]
  have hd1 : Continuous d1 := h000.mul h111
  have hd2 : Continuous d2 := h001.mul h110
  have hd3 : Continuous d3 := h010.mul h101
  have hd4 : Continuous d4 := h011.mul h100
  have hp1 := (((hd1.pow 2).add (hd2.pow 2)).add (hd3.pow 2)).add (hd4.pow 2)
  have hp2 := (continuous_const (y := (2 : ℂ))).mul
    ((((((hd1.mul hd2).add (hd1.mul hd3)).add (hd1.mul hd4)).add
      (hd2.mul hd3)).add (hd2.mul hd4)).add (hd3.mul hd4))
  have hp3 := (continuous_const (y := (4 : ℂ))).mul
    ((((h000.mul h011).mul h101).mul h110).add (((h001.mul h010).mul h100).mul h111))
  exact (hp1.sub hp2).add hp3

private lemma continuous_threeTangle : Continuous threeTangle := by
  have h : threeTangle = fun ψ : ThreeQubitVec ↦ 4 * ‖cayleyHyperdet ψ‖ :=
    funext threeTangle_eq_four_norm_hyperdet
  rw [h]; exact continuous_const.mul (continuous_norm.comp continuous_cayleyHyperdet)

private lemma continuous_quadTensor_apply (a : Fin 3) (p : Fin 2 × Fin 2) :
    Continuous (fun ψ : ThreeQubitVec ↦ (quadTensor a ψ).ofLp p) := by
  rcases p with ⟨i, j⟩
  rcases fin3_cases_strat a with rfl | rfl | rfl
  · have h : (fun ψ : ThreeQubitVec ↦ (quadTensor 0 ψ).ofLp (i, j)) = fun ψ ↦
        ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
          epsilon m m' * epsilon n n' * ψ.ofLp (idx₃ i m n) * ψ.ofLp (idx₃ j m' n') :=
      funext fun ψ ↦ quadTensor_zero_apply ψ i j
    rw [h]; refine continuous_finset_sum_strat _ fun m _ ↦
      continuous_finset_sum_strat _ fun m' _ ↦
      continuous_finset_sum_strat _ fun n _ ↦ continuous_finset_sum_strat _ fun n' _ ↦ ?_
    exact (continuous_const.mul (continuous_ofLp_apply _)).mul (continuous_ofLp_apply _)
  · have h : (fun ψ : ThreeQubitVec ↦ (quadTensor 1 ψ).ofLp (i, j)) = fun ψ ↦
        ∑ l : Fin 2, ∑ l' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
          epsilon l l' * epsilon n n' * ψ.ofLp (idx₃ l i n) * ψ.ofLp (idx₃ l' j n') :=
      funext fun ψ ↦ quadTensor_one_apply ψ i j
    rw [h]; refine continuous_finset_sum_strat _ fun l _ ↦
      continuous_finset_sum_strat _ fun l' _ ↦
      continuous_finset_sum_strat _ fun n _ ↦ continuous_finset_sum_strat _ fun n' _ ↦ ?_
    exact (continuous_const.mul (continuous_ofLp_apply _)).mul (continuous_ofLp_apply _)
  · have h : (fun ψ : ThreeQubitVec ↦ (quadTensor 2 ψ).ofLp (i, j)) = fun ψ ↦
        ∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2,
          epsilon l l' * epsilon m m' * ψ.ofLp (idx₃ l m i) * ψ.ofLp (idx₃ l' m' j) :=
      funext fun ψ ↦ quadTensor_two_apply ψ i j
    rw [h]; refine continuous_finset_sum_strat _ fun l _ ↦
      continuous_finset_sum_strat _ fun l' _ ↦
      continuous_finset_sum_strat _ fun m _ ↦ continuous_finset_sum_strat _ fun m' _ ↦ ?_
    exact (continuous_const.mul (continuous_ofLp_apply _)).mul (continuous_ofLp_apply _)

private lemma continuous_concurrence (a : Fin 3) : Continuous (concurrence a) := by
  have h : concurrence a = fun ψ : ThreeQubitVec ↦
      Real.sqrt ((∑ p : Fin 2 × Fin 2, ‖(quadTensor (otherPair a).1 ψ).ofLp p‖ ^ 2) +
        (∑ p : Fin 2 × Fin 2, ‖(quadTensor (otherPair a).2 ψ).ofLp p‖ ^ 2)) := by
    ext ψ; rw [concurrence_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [h]
  refine Real.continuous_sqrt.comp (Continuous.add ?_ ?_) <;>
    exact continuous_finset_sum_strat Finset.univ fun p _ ↦
      (continuous_norm.comp (continuous_quadTensor_apply _ p)).pow 2

private lemma inSLOCCClass_lgl_congr (C : SLOCCClass) {ψ φ : ThreeQubitVec} (h : LGLEquiv ψ φ) :
    InSLOCCClass C ψ ↔ InSLOCCClass C φ := by
  rw [inSLOCCClass_iff, inSLOCCClass_iff]
  exact ⟨fun hψ ↦ lGLEquiv_equivalence.trans (lGLEquiv_equivalence.symm h) hψ,
    fun hφ ↦ lGLEquiv_equivalence.trans h hφ⟩

private lemma inSLOCCClass_permAction_wClass (π : Equiv.Perm (Fin 3)) (ψ : ThreeQubitVec) :
    InSLOCCClass .wClass (permAction π ψ) ↔ InSLOCCClass .wClass ψ := by
  rw [inSLOCCClass_wClass_iff, inSLOCCClass_wClass_iff, wMeasure_permAction, threeTangle_permAction]

private lemma mem_closure_of_lglEquiv {S : Set ThreeQubitVec}
    (hS : ∀ {x y}, LGLEquiv x y → x ∈ S → y ∈ S)
    {ψ φ : ThreeQubitVec} (h : LGLEquiv ψ φ) (hφ : φ ∈ closure S) : ψ ∈ closure S := by
  obtain ⟨G, rfl⟩ := (lGLEquiv_iff ψ φ).mp h
  rw [mem_closure_iff_seq_limit] at hφ ⊢
  obtain ⟨x, hxS, hxt⟩ := hφ
  refine ⟨fun n ↦ localAction (fun a ↦ (G a : Matrix (Fin 2) (Fin 2) ℂ)) (x n), fun n ↦ ?_, ?_⟩
  · have hxn : LGLEquiv (x n) (localAction (fun a ↦ (G a : Matrix (Fin 2) (Fin 2) ℂ)) (x n)) :=
      lGLEquiv_equivalence.symm ((lGLEquiv_iff _ (x n)).mpr ⟨G, rfl⟩)
    exact hS hxn (hxS n)
  · exact (continuous_localAction _).continuousAt.tendsto.comp hxt

/-- Topological closure of the `GHZ` class is all of `ThreeQubitVec` (`Set.univ`). -/
theorem closure_ghzClass : closure {ψ : ThreeQubitVec | InSLOCCClass .ghzClass ψ} = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro ψ
  obtain ⟨η, θ, hη, _, _, _, hlu⟩ := exists_lu_acinCanonical ψ
  obtain ⟨U, hU⟩ := (lUEquiv_iff ψ (acinCanonical η θ)).mp hlu
  let Um : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun a ↦ (U a : Matrix (Fin 2) (Fin 2) ℂ)
  let ε : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  let η' : ℕ → Fin 5 → ℝ := fun n ↦ ![η 0 + ε n, η 1, η 2, η 3, η 4 + ε n]
  have hε_pos (n : ℕ) : 0 < ε n := inv_pos.mpr (by positivity)
  have hη' : ∀ n i, 0 ≤ η' n i := fun n i ↦ by
    fin_cases i
    · change 0 ≤ η 0 + ε n; linarith [hη 0, hε_pos n]
    · exact hη 1
    · exact hη 2
    · exact hη 3
    · change 0 ≤ η 4 + ε n; linarith [hη 4, hε_pos n]
  have hghz : ∀ n, InSLOCCClass .ghzClass (localAction Um (acinCanonical (η' n) θ)) := by
    intro n
    have hlgl : LGLEquiv (localAction Um (acinCanonical (η' n) θ)) (acinCanonical (η' n) θ) :=
      lUEquiv_implies_lGLEquiv ((lUEquiv_iff _ _).mpr ⟨U, rfl⟩)
    rw [inSLOCCClass_lgl_congr .ghzClass hlgl, inSLOCCClass_ghzClass_iff,
      threeTangle_acinCanonical (hη' n) θ]
    have h0pos : 0 < η' n 0 := by change 0 < η 0 + ε n; linarith [hη 0, hε_pos n]
    have h4pos : 0 < η' n 4 := by change 0 < η 4 + ε n; linarith [hη 4, hε_pos n]
    positivity
  have htend_ε : Tendsto ε atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_inv_atTop_nhds_zero_nat
  have htend_η' : ∀ i : Fin 5, Tendsto (fun n ↦ η' n i) atTop (𝓝 (η i)) := fun i ↦ by
    fin_cases i
    · simpa [η'] using tendsto_const_nhds.add htend_ε
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · simpa [η'] using tendsto_const_nhds.add htend_ε
  have htend_c : Tendsto (fun n ↦ acinCanonical (η' n) θ) atTop (𝓝 (acinCanonical η θ)) := by
    simp only [acinCanonical_def]
    have hs (i : Fin 5) :
        Tendsto (fun n ↦ ((Real.sqrt (η' n i) : ℝ) : ℂ)) atTop
          (𝓝 ((Real.sqrt (η i) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.continuous_sqrt.continuousAt.tendsto.comp (htend_η' i))
    exact (((((hs 0).smul tendsto_const_nhds).add
      ((tendsto_const_nhds.mul (hs 1)).smul tendsto_const_nhds)).add
      ((hs 2).smul tendsto_const_nhds)).add
      ((hs 3).smul tendsto_const_nhds)).add
      ((hs 4).smul tendsto_const_nhds)
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n ↦ localAction Um (acinCanonical (η' n) θ), hghz, ?_⟩
  rw [hU]; exact (continuous_localAction Um).continuousAt.tendsto.comp htend_c

private lemma ket000_mem_closure_wClass :
    ket₃ 0 0 0 ∈ closure {ψ : ThreeQubitVec | InSLOCCClass .wClass ψ} := by
  rw [mem_closure_iff_seq_limit]
  let ε : ℕ → ℂ := fun n ↦ (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))
  let x : ℕ → ThreeQubitVec := fun n ↦ ket₃ 0 0 0 + ε n • (ket₃ 1 0 1 + ket₃ 1 1 0)
  refine ⟨x, fun n ↦ ?_, ?_⟩
  · have hε : ε n ≠ 0 := by dsimp only [ε]; positivity
    let G : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![pauliXMatStrat * diagGLMatStrat 1 (ε n)⁻¹, diagGLMatStrat 1 1, diagGLMatStrat 1 1]
    have hG : ∀ a, (G a).det ≠ 0 := fun a ↦ by
      fin_cases a <;>
        simp [G, Matrix.det_mul, pauliXMatStrat_det, diagGLMatStrat_det, hε]
    let y := localAction G (x n)
    have hy_lgl : LGLEquiv (x n) y := lglEquiv_of_matrices_strat G hG rfl
    have hy_eq : y = ((Real.sqrt 3 : ℝ) : ℂ) • psiW := by
      refine PiLp.ext fun σ ↦ ?_; rw [idx₃_eta σ]
      generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
      dsimp only [y]; rw [localAction_idx₃]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        (simp only [Fin.mk_zero, Fin.mk_one, Fin.sum_univ_two, G, x, pauliXMatStrat,
          diagGLMatStrat, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, ket₃_apply, psiW_apply_strat, funext_iff, Fin.forall_fin_succ]
         norm_num) <;>
        exact inv_mul_cancel₀ hε
    have hsmul_lgl : LGLEquiv (((Real.sqrt 3 : ℝ) : ℂ) • psiW) psiW :=
      (lGLEquiv_iff_exists_scalar_lSLEquiv _ psiW).mpr
        ⟨((Real.sqrt 3 : ℝ) : ℂ), by norm_num, lSLEquiv_equivalence.refl _⟩
    change InSLOCCClass .wClass (x n)
    rw [inSLOCCClass_iff, sloccRep_wClass]
    exact lGLEquiv_equivalence.trans hy_lgl (hy_eq ▸ hsmul_lgl)
  · have htend_ε : Tendsto ε atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_add_atTop_iff_nat 1).mpr tendsto_inv_atTop_nhds_zero_nat)
    simpa [x] using tendsto_const_nhds.add
      (htend_ε.smul (tendsto_const_nhds (x := ket₃ 1 0 1 + ket₃ 1 1 0)))

private lemma psiBisep_two_mem_closure_wClass :
    psiBisep 2 ∈ closure {ψ : ThreeQubitVec | InSLOCCClass .wClass ψ} := by
  rw [mem_closure_iff_seq_limit]
  let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let ε : ℕ → ℂ := fun n ↦ (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))
  let x : ℕ → ThreeQubitVec := fun n ↦ psiBisep 2 + (r2 * ε n) • ket₃ 1 0 1
  refine ⟨x, fun n ↦ ?_, ?_⟩
  · have hε : ε n ≠ 0 := by dsimp only [ε]; positivity
    have hr2 : r2 ≠ 0 := by simp [r2]
    let G : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliXMatStrat, 1, diagGLMatStrat 1 (ε n)⁻¹]
    have hG : ∀ a, (G a).det ≠ 0 := fun a ↦ by
      fin_cases a <;> simp [G, pauliXMatStrat_det, diagGLMatStrat_det, hε]
    let y := localAction G (x n)
    have hy_lgl : LGLEquiv (x n) y := lglEquiv_of_matrices_strat G hG rfl
    have hy_eq : y = (r2 * ((Real.sqrt 3 : ℝ) : ℂ)) • psiW := by
      refine PiLp.ext fun σ ↦ ?_; rw [idx₃_eta σ]
      generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
      dsimp only [y]; rw [localAction_idx₃]
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        (simp only [Fin.mk_zero, Fin.mk_one, Fin.sum_univ_two, G, x, pauliXMatStrat,
          diagGLMatStrat, Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, ket₃_apply, psiBisep_two_apply_strat, psiW_apply_strat, funext_iff,
          Fin.forall_fin_succ, r2]
         norm_num)
      field_simp [hε]
    have hsmul_lgl : LGLEquiv ((r2 * ((Real.sqrt 3 : ℝ) : ℂ)) • psiW) psiW :=
      (lGLEquiv_iff_exists_scalar_lSLEquiv _ psiW).mpr
        ⟨r2 * ((Real.sqrt 3 : ℝ) : ℂ), mul_ne_zero hr2 (by norm_num), lSLEquiv_equivalence.refl _⟩
    change InSLOCCClass .wClass (x n)
    rw [inSLOCCClass_iff, sloccRep_wClass]
    exact lGLEquiv_equivalence.trans hy_lgl (hy_eq ▸ hsmul_lgl)
  · have htend_ε : Tendsto ε atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_add_atTop_iff_nat 1).mpr tendsto_inv_atTop_nhds_zero_nat)
    have htend_c : Tendsto (fun n ↦ r2 * ε n) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul htend_ε
    simpa [x] using tendsto_const_nhds.add (htend_c.smul (tendsto_const_nhds (x := ket₃ 1 0 1)))

/-- Topological closure of the `W` class is `{ψ | threeTangle ψ = 0}`. -/
theorem closure_wClass :
    closure {ψ : ThreeQubitVec | InSLOCCClass .wClass ψ} =
      {ψ : ThreeQubitVec | threeTangle ψ = 0} := by
  refine Set.Subset.antisymm
    (closure_minimal ?_ (isClosed_eq continuous_threeTangle continuous_const)) ?_
  · intro ψ hψ; exact ((inSLOCCClass_wClass_iff ψ).mp hψ).2
  · intro ψ htau
    obtain ⟨C, hC⟩ := exists_inSLOCCClass ψ
    have hlgl : LGLEquiv ψ (sloccRep C) := (inSLOCCClass_iff C ψ).mp hC
    have hS : ∀ {x y}, LGLEquiv x y → x ∈ {φ | InSLOCCClass .wClass φ} →
        y ∈ {φ | InSLOCCClass .wClass φ} :=
      fun hxy hx ↦ (inSLOCCClass_lgl_congr .wClass hxy).mp hx
    cases C with
    | null =>
      rw [sloccRep_null] at hlgl; refine mem_closure_of_lglEquiv hS hlgl ?_
      rw [mem_closure_iff_seq_limit]
      exact ⟨fun n ↦ (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • psiW),
        fun n ↦ (inSLOCCClass_lgl_congr .wClass (lglEquiv_inv_nat_smul psiW n)).mpr
          ((inSLOCCClass_iff .wClass psiW).mpr
            (by rw [sloccRep_wClass]; exact lGLEquiv_equivalence.refl psiW)),
        tendsto_inv_nat_smul psiW⟩
    | trisep =>
      rw [sloccRep_trisep] at hlgl
      exact mem_closure_of_lglEquiv hS hlgl ket000_mem_closure_wClass
    | bisep a =>
      rw [sloccRep_bisep] at hlgl; refine mem_closure_of_lglEquiv hS hlgl ?_
      have hinv : permAction (Equiv.swap a 2) (psiBisep 2) = psiBisep a := by
        rw [← permAction_swap_two_psiBisep_strat a, ← permAction_mul, Equiv.swap_mul_self,
          permAction_id]
      rw [← hinv]
      have h2 := psiBisep_two_mem_closure_wClass
      rw [mem_closure_iff_seq_limit] at h2 ⊢
      obtain ⟨x, hx, hxt⟩ := h2
      refine ⟨fun n ↦ permAction (Equiv.swap a 2) (x n), fun n ↦ ?_, ?_⟩
      · exact (inSLOCCClass_permAction_wClass _ _).mpr (hx n)
      · exact (continuous_permAction _).continuousAt.tendsto.comp hxt
    | wClass => exact subset_closure hC
    | ghzClass =>
      have hpos := (inSLOCCClass_ghzClass_iff ψ).mp hC
      change threeTangle ψ = 0 at htau; linarith

private lemma ket000_mem_closure_bisep (a : Fin 3) :
    ket₃ 0 0 0 ∈ closure {ψ : ThreeQubitVec | InSLOCCClass (.bisep a) ψ} := by
  rw [mem_closure_iff_seq_limit]
  let ε : ℕ → ℂ := fun n ↦ (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))
  let ketOther : ThreeQubitVec := match a with
    | 0 => ket₃ 0 1 1 | 1 => ket₃ 1 0 1 | 2 => ket₃ 1 1 0
  let x : ℕ → ThreeQubitVec := fun n ↦ ket₃ 0 0 0 + ε n • ketOther
  refine ⟨x, fun n ↦ ?_, ?_⟩
  · have hε : ε n ≠ 0 := by dsimp only [ε]; positivity
    let G : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := match a with
      | 0 => ![1, 1, diagGLMatStrat 1 (ε n)⁻¹]
      | 1 => ![1, 1, diagGLMatStrat 1 (ε n)⁻¹]
      | 2 => ![1, diagGLMatStrat 1 (ε n)⁻¹, 1]
    have hG : ∀ b, (G b).det ≠ 0 := fun b ↦ by
      fin_cases a <;> fin_cases b <;> simp [G, diagGLMatStrat_det, hε]
    let y := localAction G (x n)
    have hy_lgl : LGLEquiv (x n) y := lglEquiv_of_matrices_strat G hG rfl
    have hy_eq : y = ((Real.sqrt 2 : ℝ) : ℂ) • psiBisep a := by
      refine PiLp.ext fun σ ↦ ?_; rw [idx₃_eta σ]
      generalize σ 0 = i; generalize σ 1 = j; generalize σ 2 = k
      dsimp only [y]; rw [localAction_idx₃]
      rcases fin3_cases_strat a with rfl | rfl | rfl
      · fin_cases i <;> fin_cases j <;> fin_cases k <;>
          (simp only [Fin.mk_zero, Fin.mk_one, Fin.sum_univ_two, G, x, ketOther, diagGLMatStrat,
            Matrix.one_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, WithLp.ofLp_add,
            WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket₃_apply,
            psiBisep_zero_apply_strat, funext_iff, Fin.forall_fin_succ]
           norm_num)
        exact inv_mul_cancel₀ hε
      · fin_cases i <;> fin_cases j <;> fin_cases k <;>
          (simp only [Fin.mk_zero, Fin.mk_one, Fin.sum_univ_two, G, x, ketOther, diagGLMatStrat,
            Matrix.one_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, WithLp.ofLp_add,
            WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket₃_apply,
            psiBisep_one_apply_strat, funext_iff, Fin.forall_fin_succ]
           norm_num)
        exact inv_mul_cancel₀ hε
      · fin_cases i <;> fin_cases j <;> fin_cases k <;>
          (simp only [Fin.mk_zero, Fin.mk_one, Fin.sum_univ_two, G, x, ketOther, diagGLMatStrat,
            Matrix.one_apply, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, WithLp.ofLp_add,
            WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ket₃_apply,
            psiBisep_two_apply_strat, funext_iff, Fin.forall_fin_succ]
           norm_num)
        exact inv_mul_cancel₀ hε
    have hsmul_lgl : LGLEquiv (((Real.sqrt 2 : ℝ) : ℂ) • psiBisep a) (psiBisep a) :=
      (lGLEquiv_iff_exists_scalar_lSLEquiv _ (psiBisep a)).mpr
        ⟨((Real.sqrt 2 : ℝ) : ℂ), by norm_num, lSLEquiv_equivalence.refl _⟩
    change InSLOCCClass (.bisep a) (x n)
    rw [inSLOCCClass_iff, sloccRep_bisep]
    exact lGLEquiv_equivalence.trans hy_lgl (hy_eq ▸ hsmul_lgl)
  · have htend_ε : Tendsto ε atTop (𝓝 0) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_add_atTop_iff_nat 1).mpr tendsto_inv_atTop_nhds_zero_nat)
    simpa [x] using tendsto_const_nhds.add (htend_ε.smul (tendsto_const_nhds (x := ketOther)))

private lemma sloccRep_concurrence_eq_zero_iff_strat (a : Fin 3) (C : SLOCCClass) :
    concurrence a (sloccRep C) = 0 ↔ C = .null ∨ C = .trisep ∨ C = .bisep a := by
  cases C with
  | null => simp
  | trisep => simp
  | bisep b =>
    by_cases hba : b = a
    · subst hba; simp
    · simp [concurrence_ne_psiBisep (Ne.symm hba), hba]
  | wClass =>
    have hpos : 0 < concurrence a psiW := by
      rw [concurrence_psiW]; exact Real.sqrt_pos.mpr (by norm_num)
    simp [hpos.ne']
  | ghzClass => simp

/-- Topological closure of the biseparable class `.bisep a` is `{ψ | concurrence a ψ = 0}`. -/
theorem closure_bisep (a : Fin 3) :
    closure {ψ : ThreeQubitVec | InSLOCCClass (.bisep a) ψ} =
      {ψ : ThreeQubitVec | concurrence a ψ = 0} := by
  refine Set.Subset.antisymm
    (closure_minimal ?_ (isClosed_eq (continuous_concurrence a) continuous_const)) ?_
  · intro ψ hψ; exact ((inSLOCCClass_bisep_iff a ψ).mp hψ).2.1
  · intro ψ hca
    obtain ⟨C, hC⟩ := exists_inSLOCCClass ψ
    have hlgl : LGLEquiv ψ (sloccRep C) := (inSLOCCClass_iff C ψ).mp hC
    have hc := concurrence_lgl_eq_zero_iff a hlgl
    rw [show concurrence a ψ = 0 from hca, eq_comm,
      sloccRep_concurrence_eq_zero_iff_strat] at hc
    have hS : ∀ {x y}, LGLEquiv x y → x ∈ {φ | InSLOCCClass (.bisep a) φ} →
        y ∈ {φ | InSLOCCClass (.bisep a) φ} :=
      fun hxy hx ↦ (inSLOCCClass_lgl_congr (.bisep a) hxy).mp hx
    rcases hc.mp rfl with rfl | rfl | rfl
    · rw [sloccRep_null] at hlgl; refine mem_closure_of_lglEquiv hS hlgl ?_
      rw [mem_closure_iff_seq_limit]
      exact ⟨fun n ↦ (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • psiBisep a),
        fun n ↦ (inSLOCCClass_lgl_congr (.bisep a)
          (lglEquiv_inv_nat_smul (psiBisep a) n)).mpr
          ((inSLOCCClass_iff (.bisep a) (psiBisep a)).mpr
            (by rw [sloccRep_bisep]; exact lGLEquiv_equivalence.refl (psiBisep a))),
        tendsto_inv_nat_smul (psiBisep a)⟩
    · rw [sloccRep_trisep] at hlgl
      exact mem_closure_of_lglEquiv hS hlgl (ket000_mem_closure_bisep a)
    · exact subset_closure hC

/-- Topological closure of the triseparable class is `{ψ | ∀ a, concurrence a ψ = 0}`. -/
theorem closure_trisep :
    closure {ψ : ThreeQubitVec | InSLOCCClass .trisep ψ} =
      {ψ : ThreeQubitVec | ∀ a : Fin 3, concurrence a ψ = 0} := by
  have hclosed : IsClosed {ψ : ThreeQubitVec | ∀ a : Fin 3, concurrence a ψ = 0} := by
    have heq : {ψ : ThreeQubitVec | ∀ a : Fin 3, concurrence a ψ = 0} =
        ⋂ a : Fin 3, {ψ : ThreeQubitVec | concurrence a ψ = 0} := by ext ψ; simp
    rw [heq]; exact isClosed_iInter fun a ↦ isClosed_eq (continuous_concurrence a) continuous_const
  refine Set.Subset.antisymm (closure_minimal ?_ hclosed) ?_
  · intro ψ hψ; exact ((inSLOCCClass_trisep_iff ψ).mp hψ).2
  · intro ψ hall
    by_cases hψ : ψ = 0
    · subst hψ; rw [mem_closure_iff_seq_limit]
      exact ⟨fun n ↦ (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • ket₃ 0 0 0),
        fun n ↦ (inSLOCCClass_lgl_congr .trisep (lglEquiv_inv_nat_smul (ket₃ 0 0 0) n)).mpr
          ((inSLOCCClass_iff .trisep (ket₃ 0 0 0)).mpr
            (by rw [sloccRep_trisep]; exact lGLEquiv_equivalence.refl (ket₃ 0 0 0))),
        tendsto_inv_nat_smul (ket₃ 0 0 0)⟩
    · exact subset_closure ((inSLOCCClass_trisep_iff ψ).mpr ⟨norm_pos_iff.mpr hψ, hall⟩)

end Papers.arxiv_2511_07617

end

end
