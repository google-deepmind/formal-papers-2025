module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruifen Ma, Yanjing Sun, Xiaofei Qi,
   "Several kinds of Gaussian quantum channels related to Einstein-Podolsky-Rosen steering",
   arXiv:2511.05003 (v2), https://arxiv.org/abs/2511.05003. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05003.SteeringBreaking

/-!
# Gaussian Channel Class Relationships (Section III & Figure 1)

Formalization of Section III's inclusion, non-inclusion, and non-empty intersection results
(`Figure1.jpg`) relating $\mathcal{GC}^{(m,n)}_{\mathcal{SA}}$,
$\mathcal{GC}^{(m,n)}_{\mathcal{MUS}}$, and $\mathcal{GC}^{(m+n)}_{\mathcal{SB}}$ from Ruifen Ma,
Yanjing Sun, and Xiaofei Qi, *"Several kinds of Gaussian quantum channels related to
Einstein-Podolsky-Rosen steering"*, `arXiv:2511.05003v2`:

- `steeringAnnihilating_subset_maxUnsteerable`, `steeringAnnihilating_ssubset_maxUnsteerable`:
  $\mathcal{GC}^{(m,n)}_{\mathcal{SA}} \subsetneq \mathcal{GC}^{(m,n)}_{\mathcal{MUS}}$ for all
  $m, n \ge 1$.
- `comp_mem_steeringAnnihilating_inter_steeringBreaking`,
  `steeringAnnihilating_inter_steeringBreaking_nonempty`: non-emptiness and composition membership
  in $\mathcal{GC}^{(m,n)}_{\mathcal{SA}} \cap \mathcal{GC}^{(m+n)}_{\mathcal{SB}}$.
- `const_mem_steeringBreaking`, `const_mem_steeringAnnihilating_iff`,
  `const_mem_maxUnsteerable_iff`: characterization of constant Gaussian channels.
- `steeringBreaking_not_subset_steeringAnnihilating`,
  `steeringBreaking_not_subset_maxUnsteerable`: $\mathcal{GC}^{(m+n)}_{\mathcal{SB}}
  \not\subseteq \mathcal{GC}^{(m,n)}_{\mathcal{SA}}, \mathcal{GC}^{(m,n)}_{\mathcal{MUS}}$.
- `attenuatorTensorId_mem_SA_not_SB`, `steeringAnnihilating_not_subset_steeringBreaking`:
  pure-lossy attenuator $\otimes I_B$ witness and general-$m,n$ separation
  $\mathcal{GC}^{(m,n)}_{\mathcal{SA}} \not\subseteq \mathcal{GC}^{(m+n)}_{\mathcal{SB}}$.
-/

namespace Papers.arxiv_2511_05003

open QuantumInformation
open scoped Matrix ComplexOrder

public section

section PrivateHelpers

private lemma skew_conj_sympForm {μ : Type*} [Fintype μ] [DecidableEq μ]
    (K : Matrix (μ × Fin 2) (μ × Fin 2) ℝ) :
    (K * sympForm μ * Kᵀ)ᵀ = -(K * sympForm μ * Kᵀ) := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
    sympForm_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

private lemma norm_skew_quadForm_eq {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℝ} (hB : Bᵀ = -B) (w : ι → ℂ) :
    ‖star w ⬝ᵥ B.map Complex.ofReal *ᵥ w‖ =
      2 * |(fun i ↦ (w i).re) ⬝ᵥ B *ᵥ (fun i ↦ (w i).im)| := by
  rw [dotProduct_mulVec_skew_complex hB w, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]

private lemma submatrix_equiv_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M N : Matrix κ κ ℝ) (e : ι ≃ κ) :
    M.submatrix e e * N.submatrix e e = (M * N).submatrix e e := by
  ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact e.sum_comp fun k ↦ M (e i) k * N k (e j)

private lemma sympForm_submatrix_prodCongr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) :
    (sympForm α).submatrix (Equiv.prodCongr e (.refl _)) (Equiv.prodCongr e (.refl _)) =
      sympForm β := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [sympForm_apply]

private lemma norm_skew_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B : Matrix κ κ ℝ} (hB : Bᵀ = -B) (e : ι ≃ κ) (w : ι → ℂ) :
    ‖star w ⬝ᵥ (B.submatrix e e).map Complex.ofReal *ᵥ w‖ =
      ‖star (w ∘ e.symm) ⬝ᵥ B.map Complex.ofReal *ᵥ (w ∘ e.symm)‖ := by
  have hskew : (B.submatrix e e)ᵀ = -B.submatrix e e := by
    ext i j; simpa using congr_fun₂ hB (e i) (e j)
  rw [norm_skew_quadForm_eq hskew, norm_skew_quadForm_eq hB]
  congr 2
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply,
    Finset.mul_sum]
  rw [← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Equiv.sum_comp e.symm]; simp

private def relabelState {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : GaussianState α) (e : α ≃ β) : GaussianState β where
  cov := ρ.cov.submatrix (Equiv.prodCongr e.symm (.refl _)) (Equiv.prodCongr e.symm (.refl _))
  mean := ρ.mean ∘ Equiv.prodCongr e.symm (.refl _)
  isSymm := by ext ⟨i, a⟩ ⟨j, b⟩; simpa using ρ.isSymm.apply (e.symm i, a) (e.symm j, b)
  uncertainty := by
    have hSymm : (ρ.cov.submatrix
        (Equiv.prodCongr e.symm (.refl _)) (Equiv.prodCongr e.symm (.refl _))).IsSymm := by
      ext ⟨i, a⟩ ⟨j, b⟩; simpa using ρ.isSymm.apply (e.symm i, a) (e.symm j, b)
    rw [posSemidef_ofReal_add_I_smul_iff hSymm (sympForm_transpose β)]
    intro w
    rw [re_dotProduct_submatrix_equiv ρ.cov (Equiv.prodCongr e.symm (.refl _)) w,
      ← sympForm_submatrix_prodCongr (α := α) e.symm,
      norm_skew_submatrix_equiv (sympForm_transpose α) (Equiv.prodCongr e.symm (.refl _)) w]
    exact ρ.le_quadForm _

@[simp]
private lemma relabelState_cov {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : GaussianState α) (e : α ≃ β) :
    (relabelState ρ e).cov =
      ρ.cov.submatrix (Equiv.prodCongr e.symm (.refl _)) (Equiv.prodCongr e.symm (.refl _)) := by
  rfl

private lemma vacuum_sum_eq_prod (m n : ℕ) :
    GaussianState.vacuum (Fin m ⊕ Fin n) =
      (GaussianState.vacuum (Fin m)).prod (GaussianState.vacuum (Fin n)) := by
  ext ⟨i | j, a⟩ ⟨k | l, b⟩ <;> simp [Matrix.one_apply]

end PrivateHelpers

/-! ### Section III & Figure 1 (`Figure1.jpg`): Channel Class Relationships -/

private noncomputable def embedBipartiteEquiv (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (Fin 1 ⊕ Fin 1) ⊕ (Fin (m - 1) ⊕ Fin (n - 1)) ≃ Fin m ⊕ Fin n :=
  let mkFinEquiv : ∀ (k : ℕ) (hk : 1 ≤ k), Fin 1 ⊕ Fin (k - 1) ≃ Fin k := fun k hk ↦
    { toFun := fun | Sum.inl _ => ⟨0, hk⟩ | Sum.inr j => ⟨j.1 + 1, by omega⟩
      invFun := fun i ↦ if h : i.1 = 0 then Sum.inl 0 else Sum.inr ⟨i.1 - 1, by omega⟩
      left_inv := by
        rintro (i | j)
        · fin_cases i; simp
        · simp
      right_inv := by intro i; by_cases h : i.1 = 0 <;> simp [h, Fin.ext_iff]; omega }
  (Equiv.sumSumSumComm (Fin 1) (Fin 1) (Fin (m - 1)) (Fin (n - 1))).trans
    (Equiv.sumCongr (mkFinEquiv m hm) (mkFinEquiv n hn))

private noncomputable def embeddedTwoModeSqueezed (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    GaussianState (Fin m ⊕ Fin n) :=
  relabelState ((GaussianState.twoModeSqueezed (Fin 1) 1).prod
    (GaussianState.vacuum (Fin (m - 1) ⊕ Fin (n - 1)))) (embedBipartiteEquiv m n hm hn)

private lemma twoModeSqueezed_witness_cov :
    let w₀ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun
      | (Sum.inl 0, 0) => 1 | (Sum.inl 0, 1) => Complex.I
      | (Sum.inr 0, 0) => -1 | (Sum.inr 0, 1) => Complex.I
    (star w₀ ⬝ᵥ (GaussianState.twoModeSqueezed (Fin 1) 1).cov.map Complex.ofReal *ᵥ w₀).re =
      4 * (Real.cosh 2 - Real.sinh 2) := by
  intro w₀
  rw [GaussianState.twoModeSqueezed_cov, re_dotProduct_mulVec_ofReal]
  have hval :
      (fun i ↦ (w₀ i).re) ⬝ᵥ
          ((Matrix.fromBlocks (Real.cosh (2 * 1) • (1 : Matrix (Fin 1 × Fin 2) _ ℝ))
              (Real.sinh (2 * 1) • timeRev (Fin 1)) (Real.sinh (2 * 1) • timeRev (Fin 1))
              (Real.cosh (2 * 1) • (1 : Matrix (Fin 1 × Fin 2) _ ℝ))).submatrix
            (bipartitePhaseEquiv (Fin 1) (Fin 1)) (bipartitePhaseEquiv (Fin 1) (Fin 1))) *ᵥ
          (fun i ↦ (w₀ i).re) +
        (fun i ↦ (w₀ i).im) ⬝ᵥ
          ((Matrix.fromBlocks (Real.cosh (2 * 1) • (1 : Matrix (Fin 1 × Fin 2) _ ℝ))
              (Real.sinh (2 * 1) • timeRev (Fin 1)) (Real.sinh (2 * 1) • timeRev (Fin 1))
              (Real.cosh (2 * 1) • (1 : Matrix (Fin 1 × Fin 2) _ ℝ))).submatrix
            (bipartitePhaseEquiv (Fin 1) (Fin 1)) (bipartitePhaseEquiv (Fin 1) (Fin 1))) *ᵥ
          (fun i ↦ (w₀ i).im) =
        4 * Real.cosh 2 - 4 * Real.sinh 2 := by
    simp [w₀, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
      Fin.sum_univ_two, Matrix.one_apply, timeRev_apply, sigmaBlock_apply]
    ring
  rw [hval]
  ring

private lemma embeddedTwoModeSqueezed_not_unsteerable {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ IsUnsteerableAB (embeddedTwoModeSqueezed m n hm hn) ∧
      ¬ IsUnsteerableBA (embeddedTwoModeSqueezed m n hm hn) := by
  let e := embedBipartiteEquiv m n hm hn
  let f : ((Fin 1 ⊕ Fin 1) ⊕ (Fin (m - 1) ⊕ Fin (n - 1))) × Fin 2 ≃
      (Fin m ⊕ Fin n) × Fin 2 := Equiv.prodCongr e (.refl _)
  let w : (Fin m ⊕ Fin n) × Fin 2 → ℂ := fun p ↦
    if p = (Sum.inl ⟨0, hm⟩, 0) then 1 else if p = (Sum.inl ⟨0, hm⟩, 1) then Complex.I
    else if p = (Sum.inr ⟨0, hn⟩, 0) then -1 else if p = (Sum.inr ⟨0, hn⟩, 1) then Complex.I
    else 0
  let w₀ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun
    | (Sum.inl 0, 0) => 1 | (Sum.inl 0, 1) => Complex.I
    | (Sum.inr 0, 0) => -1 | (Sum.inr 0, 1) => Complex.I
  have hwf : w ∘ f = Sum.elim w₀ 0 ∘ bipartitePhaseEquiv (Fin 1 ⊕ Fin 1) _ := by
    ext ⟨(i | j) | (k | l), a⟩
    · fin_cases i; fin_cases a <;>
        simp [w, f, e, embedBipartiteEquiv, w₀, bipartitePhaseEquiv_inl, Prod.mk.injEq]
    · fin_cases j; fin_cases a <;>
        simp [w, f, e, embedBipartiteEquiv, w₀, bipartitePhaseEquiv_inl, Prod.mk.injEq]
    · fin_cases a <;>
        simp [w, f, e, embedBipartiteEquiv, w₀, bipartitePhaseEquiv_inr, Prod.mk.injEq, Fin.ext_iff]
    · fin_cases a <;>
        simp [w, f, e, embedBipartiteEquiv, w₀, bipartitePhaseEquiv_inr, Prod.mk.injEq, Fin.ext_iff]
  have hre : (star w ⬝ᵥ (embeddedTwoModeSqueezed m n hm hn).cov.map Complex.ofReal *ᵥ w).re =
      4 * Real.exp (-2) := by
    have hf_symm : Equiv.prodCongr e.symm (.refl (Fin 2)) = f.symm := rfl
    rw [embeddedTwoModeSqueezed, relabelState_cov, hf_symm,
      re_dotProduct_submatrix_equiv _ f.symm w]
    have hcomp : w ∘ f.symm.symm = w ∘ f := rfl
    rw [hcomp, hwf]
    have hprod_re : (star (Sum.elim w₀ 0 ∘ bipartitePhaseEquiv (Fin 1 ⊕ Fin 1)
          (Fin (m - 1) ⊕ Fin (n - 1))) ⬝ᵥ
        ((GaussianState.twoModeSqueezed (Fin 1) 1).prod
          (GaussianState.vacuum (Fin (m - 1) ⊕ Fin (n - 1)))).cov.map Complex.ofReal *ᵥ
        (Sum.elim w₀ 0 ∘ bipartitePhaseEquiv (Fin 1 ⊕ Fin 1) (Fin (m - 1) ⊕ Fin (n - 1)))).re =
        (star w₀ ⬝ᵥ (GaussianState.twoModeSqueezed (Fin 1) 1).cov.map Complex.ofReal *ᵥ w₀).re := by
      rw [re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal]
      simp only [GaussianState.prod_cov, dotProduct, Matrix.mulVec, Matrix.submatrix_apply,
        Fintype.sum_prod_type, Fintype.sum_sum_type, bipartitePhaseEquiv_inl,
        bipartitePhaseEquiv_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Complex.zero_re,
        Complex.zero_im, zero_mul, Finset.sum_const_zero, add_zero]
    rw [hprod_re, twoModeSqueezed_witness_cov]
    have hcs_exp : Real.cosh 2 - Real.sinh 2 = Real.exp (-2) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [hcs_exp]
  have hexp_lt : 4 * Real.exp (-2) < 2 := by
    have h3 : (3 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    rw [Real.exp_neg 2, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 2)]; linarith
  have hAB : ‖star w ⬝ᵥ (partSympAB (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ = 2 := by
    rw [norm_skew_quadForm_eq (partSympAB_transpose (Fin m) (Fin n))]
    have hdot : (fun i ↦ (w i).re) ⬝ᵥ partSympAB (Fin m) (Fin n) *ᵥ (fun i ↦ (w i).im) = -1 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        partSympAB_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, ite_mul,
        Fin.sum_univ_two]
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [w, omegaBlock_apply, Prod.mk.injEq]
      · intro b _ hb; simp [w, hb, Prod.mk.injEq]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdot]; norm_num
  have hBA : ‖star w ⬝ᵥ (partSympBA (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ = 2 := by
    rw [norm_skew_quadForm_eq (partSympBA_transpose (Fin m) (Fin n))]
    have hdot : (fun i ↦ (w i).re) ⬝ᵥ partSympBA (Fin m) (Fin n) *ᵥ (fun i ↦ (w i).im) = 1 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        partSympBA_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, ite_mul,
        Fin.sum_univ_two]
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp [w, omegaBlock_apply, Prod.mk.injEq]
      · intro b _ hb; simp [w, hb, Prod.mk.injEq]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdot]; norm_num
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hw := (isUnsteerableAB_iff_quadForm _).mp h w; linarith
  · have hw := (isUnsteerableBA_iff_quadForm _).mp h w; linarith

/-- Every steering-annihilating channel is maximal Gaussian unsteerable (Section III, L575):
$\mathcal{GC}^{(m,n)}_{\mathcal{SA}} \subseteq \mathcal{GC}^{(m,n)}_{\mathcal{MUS}}$. -/
theorem steeringAnnihilating_subset_maxUnsteerable (m n : ℕ) :
    steeringAnnihilatingChannels m n ⊆ maxUnsteerableChannels m n := by
  intro φ hφ
  rw [mem_steeringAnnihilatingChannels_iff, isSteeringAnnihilating_def,
    isSteeringAnnihilatingAB_def, isSteeringAnnihilatingBA_def] at hφ
  rw [mem_maxUnsteerableChannels_iff, isMaxUnsteerableChannel_def,
    isMaxUnsteerableChannelAB_def, isMaxUnsteerableChannelBA_def]
  rcases hφ with hAB | hBA
  · exact Or.inl fun ρ _ ↦ hAB ρ
  · exact Or.inr fun ρ _ ↦ hBA ρ

/-- Strict inclusion $\mathcal{GC}^{(m,n)}_{\mathcal{SA}} \subsetneq
\mathcal{GC}^{(m,n)}_{\mathcal{MUS}}$ for all $m \ge 1, n \ge 1$ (`Figure1.jpg`), witnessed by
the bipartite identity channel. -/
theorem steeringAnnihilating_ssubset_maxUnsteerable {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    steeringAnnihilatingChannels m n ⊂ maxUnsteerableChannels m n := by
  refine ⟨steeringAnnihilating_subset_maxUnsteerable m n, ?_⟩
  intro hsub
  have hid_mus : GaussianChannel.id (Fin m ⊕ Fin n) ∈ maxUnsteerableChannels m n := by
    rw [mem_maxUnsteerableChannels_iff, isMaxUnsteerableChannel_def]
    exact Or.inl (id_isUnsteerableChannelAB (Fin m) (Fin n)).to_maxUnsteerableChannelAB
  have hid_sa := hsub hid_mus
  rw [mem_steeringAnnihilatingChannels_iff, isSteeringAnnihilating_def,
    isSteeringAnnihilatingAB_def, isSteeringAnnihilatingBA_def] at hid_sa
  obtain ⟨hnotAB, hnotBA⟩ := embeddedTwoModeSqueezed_not_unsteerable hm hn
  rcases hid_sa with hAB | hBA
  · exact hnotAB (by simpa [GaussianChannel.id_apply] using hAB (embeddedTwoModeSqueezed m n hm hn))
  · exact hnotBA (by simpa [GaussianChannel.id_apply] using hBA (embeddedTwoModeSqueezed m n hm hn))

/-- Composition of any steering-annihilating channel with any steering-breaking channel lies in
$\mathcal{GC}^{(m,n)}_{\mathcal{SA}} \cap \mathcal{GC}^{(m+n)}_{\mathcal{SB}}$ (Section III,
L577). -/
theorem comp_mem_steeringAnnihilating_inter_steeringBreaking (m n : ℕ)
    {φ : GaussianChannel (Fin m ⊕ Fin n)} {ψ : GaussianChannel (Fin m ⊕ Fin n)}
    (hφ : φ ∈ steeringAnnihilatingChannels m n)
    (hψ : ψ ∈ steeringBreakingChannels (Fin m ⊕ Fin n)) :
    φ.comp ψ ∈ steeringAnnihilatingChannels m n ∩ steeringBreakingChannels (Fin m ⊕ Fin n) := by
  rw [mem_steeringAnnihilatingChannels_iff] at hφ
  rw [mem_steeringBreakingChannels_iff] at hψ
  exact ⟨by rw [mem_steeringAnnihilatingChannels_iff]; exact hφ.comp_right ψ,
    by rw [mem_steeringBreakingChannels_iff]; exact hψ.comp_left φ⟩

/-- Every constant Gaussian channel $\Theta(0, \Gamma_0, \mathbf{d}_0)$ is Gaussian
steering-breaking (Section III, L581–582). -/
theorem const_mem_steeringBreaking {μ : Type*} [Fintype μ] [DecidableEq μ]
    (ρ₀ : GaussianState μ) : GaussianChannel.const ρ₀ ∈ steeringBreakingChannels μ := by
  rw [mem_steeringBreakingChannels_iff, isSteeringBreaking_def]
  refine Or.inr ((isSteeringBreakingBA_iff _).mpr ?_)
  rw [GaussianChannel.const_noise]; exact ρ₀.uncertainty

/-- Characterization of when a constant Gaussian channel $\Theta_{\rho_0}$ belongs to
$\mathcal{GC}^{(m,n)}_{\mathcal{SA}}$ (Section III, L581–583). -/
theorem const_mem_steeringAnnihilating_iff (m n : ℕ) (ρ₀ : GaussianState (Fin m ⊕ Fin n)) :
    GaussianChannel.const ρ₀ ∈ steeringAnnihilatingChannels m n ↔
      ρ₀ ∈ unsteerableABStates m n ∪ unsteerableBAStates m n := by
  rw [mem_steeringAnnihilatingChannels_iff, isSteeringAnnihilating_def,
    isSteeringAnnihilatingAB_def, isSteeringAnnihilatingBA_def]
  simp only [GaussianChannel.const_apply, Set.mem_union, mem_unsteerableABStates_iff,
    mem_unsteerableBAStates_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (h ρ₀)
    · exact Or.inr (h ρ₀)
  · rintro (h | h)
    · exact Or.inl fun _ ↦ h
    · exact Or.inr fun _ ↦ h

/-- Characterization of when a constant Gaussian channel $\Theta_{\rho_0}$ belongs to
$\mathcal{GC}^{(m,n)}_{\mathcal{MUS}}$ (Section III, L581–583). -/
theorem const_mem_maxUnsteerable_iff (m n : ℕ) (ρ₀ : GaussianState (Fin m ⊕ Fin n)) :
    GaussianChannel.const ρ₀ ∈ maxUnsteerableChannels m n ↔
      ρ₀ ∈ unsteerableABStates m n ∪ unsteerableBAStates m n := by
  rw [mem_maxUnsteerableChannels_iff, isMaxUnsteerableChannel_def,
    isMaxUnsteerableChannelAB_def, isMaxUnsteerableChannelBA_def]
  simp only [GaussianChannel.const_apply, Set.mem_union, mem_unsteerableABStates_iff,
    mem_unsteerableBAStates_iff]
  have hvac_AB : IsUnsteerableAB (GaussianState.vacuum (Fin m ⊕ Fin n)) := by
    rw [vacuum_sum_eq_prod]; exact prod_isUnsteerableAB _ _
  have hvac_BA : IsUnsteerableBA (GaussianState.vacuum (Fin m ⊕ Fin n)) := by
    rw [vacuum_sum_eq_prod]; exact prod_isUnsteerableBA _ _
  constructor
  · rintro (h | h)
    · exact Or.inl (h _ hvac_AB)
    · exact Or.inr (h _ hvac_BA)
  · rintro (h | h)
    · exact Or.inl fun _ _ ↦ h
    · exact Or.inr fun _ _ ↦ h

/-- The intersection $\mathcal{GC}^{(m,n)}_{\mathcal{SA}} \cap
\mathcal{GC}^{(m+n)}_{\mathcal{SB}}$ is nonempty for all $m, n \in \mathbb{N}$ (Section III,
L577–579 & `Figure1.jpg`). -/
theorem steeringAnnihilating_inter_steeringBreaking_nonempty (m n : ℕ) :
    (steeringAnnihilatingChannels m n ∩ steeringBreakingChannels (Fin m ⊕ Fin n)).Nonempty := by
  refine ⟨GaussianChannel.const (GaussianState.vacuum (Fin m ⊕ Fin n)), ?_,
    const_mem_steeringBreaking _⟩
  rw [const_mem_steeringAnnihilating_iff]
  left; rw [mem_unsteerableABStates_iff, vacuum_sum_eq_prod]
  exact prod_isUnsteerableAB _ _

/-- $\mathcal{GC}^{(m+n)}_{\mathcal{SB}} \not\subseteq \mathcal{GC}^{(m,n)}_{\mathcal{SA}}$
for $m \ge 1, n \ge 1$ (Section III, L584). -/
theorem steeringBreaking_not_subset_steeringAnnihilating {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ (steeringBreakingChannels (Fin m ⊕ Fin n) ⊆ steeringAnnihilatingChannels m n) := by
  intro hsub
  have hmem := hsub (const_mem_steeringBreaking (embeddedTwoModeSqueezed m n hm hn))
  rw [const_mem_steeringAnnihilating_iff] at hmem
  simp only [Set.mem_union, mem_unsteerableABStates_iff, mem_unsteerableBAStates_iff] at hmem
  obtain ⟨hnotAB, hnotBA⟩ := embeddedTwoModeSqueezed_not_unsteerable hm hn
  rcases hmem with hAB | hBA
  · exact hnotAB hAB
  · exact hnotBA hBA

/-- $\mathcal{GC}^{(m+n)}_{\mathcal{SB}} \not\subseteq \mathcal{GC}^{(m,n)}_{\mathcal{MUS}}$
for $m \ge 1, n \ge 1$ (Section III, L585). -/
theorem steeringBreaking_not_subset_maxUnsteerable {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ (steeringBreakingChannels (Fin m ⊕ Fin n) ⊆ maxUnsteerableChannels m n) := by
  intro hsub
  have hmem := hsub (const_mem_steeringBreaking (embeddedTwoModeSqueezed m n hm hn))
  rw [const_mem_maxUnsteerable_iff] at hmem
  simp only [Set.mem_union, mem_unsteerableABStates_iff, mem_unsteerableBAStates_iff] at hmem
  obtain ⟨hnotAB, hnotBA⟩ := embeddedTwoModeSqueezed_not_unsteerable hm hn
  rcases hmem with hAB | hBA
  · exact hnotAB hAB
  · exact hnotBA hBA

/-- Pure-lossy attenuator tensor identity $\tilde{\phi} = \phi_{\theta}^1 \otimes I_B$ (Section III,
L589–616): when $0 \le \cos\theta \le \frac{\sqrt{2}}{2}$, $\tilde{\phi}$ satisfies Theorem 4(1)
and belongs to $\mathcal{GC}^{(1,1)}_{\mathcal{SA}}$, yet fails both LMI conditions of Theorem 7
and therefore does not belong to $\mathcal{GC}^{(2)}_{\mathcal{SB}}$. -/
theorem attenuatorTensorId_mem_SA_not_SB (θ : ℝ) (d₀ : Fin 1 × Fin 2 → ℝ)
    (hcos0 : 0 ≤ Real.cos θ) (hcos_le : Real.cos θ ≤ Real.sqrt 2 / 2) :
    let φtilde : GaussianChannel (Fin 1 ⊕ Fin 1) :=
      (GaussianChannel.pureLossy θ d₀).tensorId (Fin 1)
    ((φtilde.noise.map Complex.ofReal +
      Complex.I • (partSympAB (Fin 1) (Fin 1) -
        φtilde.lin * sympForm (Fin 1 ⊕ Fin 1) * φtilde.linᵀ).map Complex.ofReal).PosSemidef) ∧
      φtilde ∈ steeringAnnihilatingChannels 1 1 ∧
      ¬ (φtilde.noise.map Complex.ofReal -
        Complex.I • (φtilde.lin * sympForm (Fin 1 ⊕ Fin 1) * φtilde.linᵀ).map
          Complex.ofReal).PosSemidef ∧
      ¬ (φtilde.noise.map Complex.ofReal +
        Complex.I • (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal).PosSemidef ∧
      φtilde ∉ steeringBreakingChannels (Fin 1 ⊕ Fin 1) := by
  intro φtilde
  have hcos_sq : Real.cos θ ^ 2 ≤ 1 / 2 := by
    have hsq : Real.cos θ ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hcos_le
    have hs2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    linarith
  have hsin_ge : Real.cos θ ^ 2 ≤ Real.sin θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have hconj : φtilde.lin * sympForm (Fin 1 ⊕ Fin 1) * φtilde.linᵀ =
      (Matrix.fromBlocks (Real.cos θ ^ 2 • sympForm (Fin 1)) 0 0 (sympForm (Fin 1))).submatrix
        (bipartitePhaseEquiv (Fin 1) (Fin 1)) (bipartitePhaseEquiv (Fin 1) (Fin 1)) := by
    have hsym : sympForm (Fin 1 ⊕ Fin 1) =
        (Matrix.fromBlocks (sympForm (Fin 1)) 0 0 (sympForm (Fin 1))).submatrix
          (bipartitePhaseEquiv (Fin 1) (Fin 1)) (bipartitePhaseEquiv (Fin 1) (Fin 1)) := by
      ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp
    rw [show φtilde = (GaussianChannel.pureLossy θ d₀).tensorId (Fin 1) from rfl,
      GaussianChannel.tensorId_lin, GaussianChannel.pureLossy_lin, hsym, Matrix.transpose_submatrix,
      submatrix_equiv_mul, submatrix_equiv_mul, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.transpose_one, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    congr 1
    ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) <;> simp [smul_smul, sq]
  have hcond1 : (φtilde.noise.map Complex.ofReal +
      Complex.I • (partSympAB (Fin 1) (Fin 1) -
        φtilde.lin * sympForm (Fin 1 ⊕ Fin 1) * φtilde.linᵀ).map Complex.ofReal).PosSemidef := by
    have hskew : (partSympAB (Fin 1) (Fin 1) -
        φtilde.lin * sympForm (Fin 1 ⊕ Fin 1) * φtilde.linᵀ)ᵀ =
        -(partSympAB (Fin 1) (Fin 1) -
          φtilde.lin * sympForm (Fin 1 ⊕ Fin 1) * φtilde.linᵀ) := by
      rw [Matrix.transpose_sub, partSympAB_transpose, skew_conj_sympForm]; abel
    rw [posSemidef_ofReal_add_I_smul_iff φtilde.isSymm hskew]
    intro w
    have hre : (star w ⬝ᵥ φtilde.noise.map Complex.ofReal *ᵥ w).re =
        Real.sin θ ^ 2 * ((w (Sum.inl 0, 0)).re ^ 2 + (w (Sum.inl 0, 0)).im ^ 2 +
          (w (Sum.inl 0, 1)).re ^ 2 + (w (Sum.inl 0, 1)).im ^ 2) := by
      rw [re_dotProduct_mulVec_ofReal]
      simp [φtilde, GaussianChannel.tensorId_noise, GaussianChannel.pureLossy_noise,
        dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.one_apply]
      ring
    have hnorm : ‖star w ⬝ᵥ (partSympAB (Fin 1) (Fin 1) -
        φtilde.lin * sympForm (Fin 1 ⊕ Fin 1) * φtilde.linᵀ).map Complex.ofReal *ᵥ w‖ =
        Real.cos θ ^ 2 * (2 * |(w (Sum.inl 0, 0)).re * (w (Sum.inl 0, 1)).im -
          (w (Sum.inl 0, 1)).re * (w (Sum.inl 0, 0)).im|) := by
      rw [norm_skew_quadForm_eq hskew]
      have hdot : (fun i ↦ (w i).re) ⬝ᵥ
          (partSympAB (Fin 1) (Fin 1) - φtilde.lin * sympForm (Fin 1 ⊕ Fin 1) * φtilde.linᵀ) *ᵥ
          (fun i ↦ (w i).im) =
          -(Real.cos θ ^ 2) * ((w (Sum.inl 0, 0)).re * (w (Sum.inl 0, 1)).im -
            (w (Sum.inl 0, 1)).re * (w (Sum.inl 0, 0)).im) := by
        rw [hconj, partSympAB_def]
        simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
          Fin.sum_univ_two, sympForm_apply, omegaBlock_apply]
        ring
      rw [hdot, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]; ring
    rw [hre, hnorm]
    have h2 : 2 * |(w (Sum.inl 0, 0)).re * (w (Sum.inl 0, 1)).im -
        (w (Sum.inl 0, 1)).re * (w (Sum.inl 0, 0)).im| ≤
        (w (Sum.inl 0, 0)).re ^ 2 + (w (Sum.inl 0, 0)).im ^ 2 +
          (w (Sum.inl 0, 1)).re ^ 2 + (w (Sum.inl 0, 1)).im ^ 2 := by
      rcases abs_choice ((w (Sum.inl 0, 0)).re * (w (Sum.inl 0, 1)).im -
          (w (Sum.inl 0, 1)).re * (w (Sum.inl 0, 0)).im) with h | h <;> rw [h]
      · nlinarith [sq_nonneg ((w (Sum.inl 0, 0)).re - (w (Sum.inl 0, 1)).im),
          sq_nonneg ((w (Sum.inl 0, 1)).re + (w (Sum.inl 0, 0)).im)]
      · nlinarith [sq_nonneg ((w (Sum.inl 0, 0)).re + (w (Sum.inl 0, 1)).im),
          sq_nonneg ((w (Sum.inl 0, 1)).re - (w (Sum.inl 0, 0)).im)]
    calc Real.cos θ ^ 2 * (2 * |(w (Sum.inl 0, 0)).re * (w (Sum.inl 0, 1)).im -
            (w (Sum.inl 0, 1)).re * (w (Sum.inl 0, 0)).im|)
        ≤ Real.cos θ ^ 2 * ((w (Sum.inl 0, 0)).re ^ 2 + (w (Sum.inl 0, 0)).im ^ 2 +
            (w (Sum.inl 0, 1)).re ^ 2 + (w (Sum.inl 0, 1)).im ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ Real.sin θ ^ 2 * ((w (Sum.inl 0, 0)).re ^ 2 + (w (Sum.inl 0, 0)).im ^ 2 +
            (w (Sum.inl 0, 1)).re ^ 2 + (w (Sum.inl 0, 1)).im ^ 2) :=
          mul_le_mul_of_nonneg_right hsin_ge (by positivity)
  have hSA : φtilde ∈ steeringAnnihilatingChannels 1 1 := theorem_4 1 1 φtilde (Or.inl hcond1)
  let w : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun
    | (Sum.inr 0, 0) => 1 | (Sum.inr 0, 1) => Complex.I | _ => 0
  have hw_noise : (star w ⬝ᵥ φtilde.noise.map Complex.ofReal *ᵥ w).re = 0 := by
    rw [re_dotProduct_mulVec_ofReal]
    simp [w, φtilde, GaussianChannel.tensorId_noise, GaussianChannel.pureLossy_noise,
      dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hnot1 : ¬ (φtilde.noise.map Complex.ofReal -
      Complex.I • (φtilde.lin * sympForm (Fin 1 ⊕ Fin 1) * φtilde.linᵀ).map
        Complex.ofReal).PosSemidef := by
    have hskew : (-(φtilde.lin * sympForm (Fin 1 ⊕ Fin 1) * φtilde.linᵀ))ᵀ =
        -(-(φtilde.lin * sympForm (Fin 1 ⊕ Fin 1) * φtilde.linᵀ)) := by
      rw [Matrix.transpose_neg, skew_conj_sympForm]
    have heq : φtilde.noise.map Complex.ofReal -
        Complex.I • (φtilde.lin * sympForm (Fin 1 ⊕ Fin 1) * φtilde.linᵀ).map Complex.ofReal =
        φtilde.noise.map Complex.ofReal +
          Complex.I • (-(φtilde.lin * sympForm (Fin 1 ⊕ Fin 1) * φtilde.linᵀ)).map
            Complex.ofReal := by ext i j; simp [sub_eq_add_neg]
    rw [heq, posSemidef_ofReal_add_I_smul_iff φtilde.isSymm hskew]
    intro h; have hw := h w
    rw [hw_noise, norm_skew_quadForm_eq hskew] at hw
    have hdot : (fun i ↦ (w i).re) ⬝ᵥ
        (-(φtilde.lin * sympForm (Fin 1 ⊕ Fin 1) * φtilde.linᵀ)) *ᵥ (fun i ↦ (w i).im) = -1 := by
      rw [hconj]
      simp [w, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Fin.sum_univ_two, sympForm_apply, omegaBlock_apply]
    rw [hdot] at hw; norm_num at hw
  have hnot2 : ¬ (φtilde.noise.map Complex.ofReal +
      Complex.I • (sympForm (Fin 1 ⊕ Fin 1)).map Complex.ofReal).PosSemidef := by
    rw [posSemidef_ofReal_add_I_smul_iff φtilde.isSymm (sympForm_transpose (Fin 1 ⊕ Fin 1))]
    intro h; have hw := h w
    rw [hw_noise, norm_skew_quadForm_eq (sympForm_transpose (Fin 1 ⊕ Fin 1))] at hw
    have hdot : (fun i ↦ (w i).re) ⬝ᵥ sympForm (Fin 1 ⊕ Fin 1) *ᵥ (fun i ↦ (w i).im) = 1 := by
      simp [w, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Fin.sum_univ_two, sympForm_apply, omegaBlock_apply]
    rw [hdot] at hw; norm_num at hw
  have hnotSB : φtilde ∉ steeringBreakingChannels (Fin 1 ⊕ Fin 1) := by
    intro hSB
    rw [mem_steeringBreakingChannels_iff] at hSB
    rcases (isSteeringBreaking_iff φtilde).2.2.mp hSB with h1 | h2
    · exact hnot1 h1
    · exact hnot2 h2
  exact ⟨hcond1, hSA, hnot1, hnot2, hnotSB⟩

/-- $\mathcal{GC}^{(m,n)}_{\mathcal{SA}} \not\subseteq \mathcal{GC}^{(m+n)}_{\mathcal{SB}}$
for all $m \ge 1, n \ge 1$ (Section III, L588 & `Figure1.jpg`). -/
theorem steeringAnnihilating_not_subset_steeringBreaking {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ¬ (steeringAnnihilatingChannels m n ⊆ steeringBreakingChannels (Fin m ⊕ Fin n)) := by
  let α (p1 : Fin m ⊕ Fin n) : ℝ :=
    if p1 = Sum.inl ⟨0, hm⟩ then 3 / 4 else
      if p1 ≠ Sum.inl ⟨0, hm⟩ ∧ p1 ≠ Sum.inr ⟨0, hn⟩ then 1 else 0
  let β (p1 : Fin m ⊕ Fin n) : ℝ :=
    if p1 = Sum.inl ⟨0, hm⟩ then 1 / 2 else if p1 = Sum.inr ⟨0, hn⟩ then 1 else 0
  let diagM (g : Fin m ⊕ Fin n → ℝ) :
      Matrix ((Fin m ⊕ Fin n) × Fin 2) ((Fin m ⊕ Fin n) × Fin 2) ℝ :=
    Matrix.of fun p q ↦ if p = q then g p.1 else 0
  let blkO (g : Fin m ⊕ Fin n → ℝ) :
      Matrix ((Fin m ⊕ Fin n) × Fin 2) ((Fin m ⊕ Fin n) × Fin 2) ℝ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then g p.1 * omegaBlock p.2 q.2 else 0
  have hM_symm : (diagM α).IsSymm := by
    ext p q; simp only [Matrix.transpose_apply, diagM, Matrix.of_apply]
    by_cases hp : p = q
    · subst hp; simp
    · simp [hp, Ne.symm hp]
  have hK_symp : diagM β * sympForm (Fin m ⊕ Fin n) * (diagM β)ᵀ =
      blkO (fun p1 ↦ β p1 ^ 2) := by
    ext ⟨p1, a⟩ ⟨q1, b⟩
    have hK_mul : ∀ x, (∑ y, diagM β (p1, a) y * sympForm (Fin m ⊕ Fin n) y x) =
        β p1 * sympForm (Fin m ⊕ Fin n) (p1, a) x := fun x ↦ by
      rw [Finset.sum_eq_single (p1, a)]
      · simp [diagM]
      · intro y _ hy; simp [diagM, hy.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hK_mul, blkO, Matrix.of_apply]
    rw [Finset.sum_eq_single (q1, b)]
    · by_cases hpq : p1 = q1
      · subst hpq; simp only [sympForm_apply, diagM, Matrix.of_apply, ↓reduceIte]; ring
      · simp [hpq, sympForm_apply]
    · intro x _ hx; simp [diagM, hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hM_re : ∀ w : (Fin m ⊕ Fin n) × Fin 2 → ℂ,
      (star w ⬝ᵥ (diagM α).map Complex.ofReal *ᵥ w).re = ∑ p1, α p1 *
        ((w (p1, 0)).re ^ 2 + (w (p1, 0)).im ^ 2 + (w (p1, 1)).re ^ 2 + (w (p1, 1)).im ^ 2) := by
    intro w; rw [re_dotProduct_mulVec_ofReal]
    have hmv : ∀ u p, (diagM α *ᵥ u) p = α p.1 * u p := fun u p ↦ by
      simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_eq_single p]
      · simp [diagM]
      · intro q _ hq; simp [diagM, hq.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [dotProduct, hmv, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p1 _ ↦ by ring
  have hdiag_omega : ∀ (f : Fin m ⊕ Fin n → ℝ) (_ : ∀ p1, |f p1| ≤ α p1),
      ((diagM α).map Complex.ofReal + Complex.I • (blkO f).map Complex.ofReal).PosSemidef := by
    intro f hf_le
    have hB_sk : (blkO f)ᵀ = -blkO f := by
      ext ⟨p1, a⟩ ⟨q1, b⟩
      simp only [Matrix.transpose_apply, Matrix.neg_apply, blkO, Matrix.of_apply]
      by_cases hpq : p1 = q1
      · subst hpq; simp only [↓reduceIte, ← mul_neg]; congr 1
        simpa using congr_fun₂ omegaBlock_transpose a b
      · simp [hpq, Ne.symm hpq]
    rw [posSemidef_ofReal_add_I_smul_iff hM_symm hB_sk]
    intro w; rw [hM_re w, norm_skew_quadForm_eq hB_sk]
    have hdot : (fun i ↦ (w i).re) ⬝ᵥ blkO f *ᵥ (fun i ↦ (w i).im) = ∑ p1 : Fin m ⊕ Fin n,
        f p1 * ((w (p1, 0)).re * (w (p1, 1)).im - (w (p1, 1)).re * (w (p1, 0)).im) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        blkO, Matrix.of_apply]
      refine Finset.sum_congr rfl fun p1 _ ↦ ?_
      rw [Finset.sum_eq_single p1, Finset.sum_eq_single p1]
      · simp [omegaBlock_apply]; ring
      · intro q1 _ hq1; simp [hq1.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro q1 _ hq1; simp [hq1.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdot]
    calc 2 * |∑ p1 : Fin m ⊕ Fin n, _| ≤ 2 * ∑ p1 : Fin m ⊕ Fin n, |_| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ = ∑ p1 : Fin m ⊕ Fin n, |f p1| *
          (2 * |(w (p1, 0)).re * (w (p1, 1)).im - (w (p1, 1)).re * (w (p1, 0)).im|) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p1 _ ↦ ?_; rw [abs_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun p1 _ ↦ mul_le_mul (hf_le p1) (by
          rcases abs_choice ((w (p1, 0)).re * (w (p1, 1)).im -
              (w (p1, 1)).re * (w (p1, 0)).im) with h | h <;> rw [h]
          · nlinarith [sq_nonneg ((w (p1, 0)).re - (w (p1, 1)).im),
              sq_nonneg ((w (p1, 1)).re + (w (p1, 0)).im)]
          · nlinarith [sq_nonneg ((w (p1, 0)).re + (w (p1, 1)).im),
              sq_nonneg ((w (p1, 1)).re - (w (p1, 0)).im)])
          (by positivity) (by dsimp [α]; split_ifs <;> norm_num)
  have hcp : ((diagM α).map Complex.ofReal +
      Complex.I • (sympForm (Fin m ⊕ Fin n) - diagM β * sympForm (Fin m ⊕ Fin n) *
        (diagM β)ᵀ).map Complex.ofReal).PosSemidef := by
    have hsub : sympForm (Fin m ⊕ Fin n) - diagM β * sympForm (Fin m ⊕ Fin n) * (diagM β)ᵀ =
        blkO (fun p1 ↦ 1 - β p1 ^ 2) := by
      rw [hK_symp]; ext ⟨p1, a⟩ ⟨q1, b⟩
      simp only [Matrix.sub_apply, sympForm_apply, blkO, Matrix.of_apply]
      by_cases hpq : p1 = q1
      · subst hpq; simp only [↓reduceIte, ← one_sub_mul]
      · simp [hpq]
    have hle : ∀ p1, |1 - β p1 ^ 2| ≤ α p1 := fun p1 ↦ by
      dsimp [α, β]
      by_cases h1 : p1 = Sum.inl ⟨0, hm⟩
      · simp [h1]; norm_num
      · by_cases h2 : p1 = Sum.inr ⟨0, hn⟩ <;> simp [h1, h2]
    have hres := hdiag_omega (fun p1 ↦ 1 - β p1 ^ 2) hle
    exact hsub ▸ hres
  let φ : GaussianChannel (Fin m ⊕ Fin n) :=
    ⟨diagM β, diagM α, 0, hM_symm, hcp⟩
  have hSA_lmi : (φ.noise.map Complex.ofReal + Complex.I •
      (partSympAB (Fin m) (Fin n) - φ.lin * sympForm (Fin m ⊕ Fin n) *
        φ.linᵀ).map Complex.ofReal).PosSemidef := by
    have hsub : partSympAB (Fin m) (Fin n) - diagM β * sympForm (Fin m ⊕ Fin n) * (diagM β)ᵀ =
        blkO (fun p1 ↦ (match p1 with | Sum.inr _ => 1 | Sum.inl _ => 0) - β p1 ^ 2) := by
      rw [hK_symp]; ext ⟨p1, a⟩ ⟨q1, b⟩
      simp only [Matrix.sub_apply, partSympAB_apply, blkO, Matrix.of_apply]
      by_cases hpq : p1 = q1
      · subst hpq; rcases p1 with i | j
        · simp only [↓reduceIte, zero_sub, ← neg_mul]
        · simp only [↓reduceIte, ← one_sub_mul]
      · rcases p1 with i | j <;> rcases q1 with k | l
        · simp only [hpq, ↓reduceIte, sub_self]
        · simp only [hpq, ↓reduceIte, sub_self]
        · simp only [hpq, ↓reduceIte, sub_self]
        · have hne : j ≠ l := fun h ↦ hpq (congrArg Sum.inr h)
          simp only [hpq, hne, ↓reduceIte, sub_self]
    have hle : ∀ p1, |(match p1 with | Sum.inr _ => (1 : ℝ) | Sum.inl _ => 0) - β p1 ^ 2| ≤
        α p1 := fun p1 ↦ by
      rcases p1 with i | j <;> dsimp [α, β]
      · by_cases h1 : (Sum.inl i : Fin m ⊕ Fin n) = Sum.inl ⟨0, hm⟩
        · simp [h1]; norm_num
        · simp [h1]
      · by_cases h2 : (Sum.inr j : Fin m ⊕ Fin n) = Sum.inr ⟨0, hn⟩ <;> simp [h2]
    have hres := hdiag_omega
      (fun p1 ↦ (match p1 with | Sum.inr _ => 1 | Sum.inl _ => 0) - β p1 ^ 2) hle
    exact (show φ.noise = diagM α from rfl) ▸ (show φ.lin = diagM β from rfl) ▸
      hsub ▸ hres
  have hSA : φ ∈ steeringAnnihilatingChannels m n := theorem_4 m n φ (Or.inl hSA_lmi)
  let w : (Fin m ⊕ Fin n) × Fin 2 → ℂ := fun p ↦
    if p = (Sum.inr ⟨0, hn⟩, 0) then 1 else if p = (Sum.inr ⟨0, hn⟩, 1) then Complex.I else 0
  have hw_re : (star w ⬝ᵥ φ.noise.map Complex.ofReal *ᵥ w).re = 0 := by
    have hnoise : φ.noise = diagM α := rfl
    rw [hnoise, hM_re w]; refine Finset.sum_eq_zero fun p1 _ ↦ ?_
    by_cases h2 : p1 = Sum.inr ⟨0, hn⟩
    · subst h2; simp [α]
    · simp [w, h2, Prod.mk.injEq]
  have hw_inl : ∀ i : Fin m, ∀ a : Fin 2, (w (Sum.inl i, a)).re = 0 ∧ (w (Sum.inl i, a)).im = 0 :=
    fun i a ↦ by simp [w, Prod.mk.injEq]
  have hw_dot : ∀ (g : Fin m ⊕ Fin n → ℝ),
      (fun i ↦ (w i).re) ⬝ᵥ blkO g *ᵥ (fun i ↦ (w i).im) = g (Sum.inr ⟨0, hn⟩) := by
    intro g; simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
      blkO, Matrix.of_apply, Fin.sum_univ_two, fun i a ↦ (hw_inl i a).1,
      fun i a ↦ (hw_inl i a).2, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [w, Prod.mk.injEq, omegaBlock_apply]
    · intro b _ hb; simp [w, hb, Prod.mk.injEq]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnot1 : ¬ (φ.noise.map Complex.ofReal -
      Complex.I • (φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ).map Complex.ofReal).PosSemidef := by
    have hskn := (Matrix.transpose_neg _).trans (congrArg Neg.neg (skew_conj_sympForm φ.lin))
    have heq : φ.noise.map Complex.ofReal -
        Complex.I • (φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ).map Complex.ofReal =
        φ.noise.map Complex.ofReal +
          Complex.I • (-(φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ)).map Complex.ofReal := by
      ext i j; simp [sub_eq_add_neg]
    rw [heq, posSemidef_ofReal_add_I_smul_iff φ.isSymm hskn]
    intro h; have hw := h w; rw [hw_re, norm_skew_quadForm_eq hskn] at hw
    have hconj : -(φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ) = blkO (fun p1 ↦ -(β p1 ^ 2)) := by
      have hlin : φ.lin = diagM β := rfl
      rw [hlin, hK_symp]; ext p q
      simp only [Matrix.neg_apply, blkO, Matrix.of_apply]
      by_cases hpq : p.1 = q.1 <;> simp only [hpq, ↓reduceIte, neg_zero]
      ring
    have hd := hw_dot (fun p1 ↦ -(β p1 ^ 2))
    rw [hconj, hd] at hw; simp [β] at hw; norm_num at hw
  have hnot2 : ¬ (φ.noise.map Complex.ofReal +
      Complex.I • (sympForm (Fin m ⊕ Fin n)).map Complex.ofReal).PosSemidef := by
    rw [posSemidef_ofReal_add_I_smul_iff φ.isSymm (sympForm_transpose (Fin m ⊕ Fin n))]
    intro h; have hw := h w
    have heq1 : sympForm (Fin m ⊕ Fin n) = blkO 1 := by
      ext ⟨i, a⟩ ⟨j, b⟩; simp [blkO, sympForm_apply]
    have hd1 := hw_dot 1
    rw [hw_re, norm_skew_quadForm_eq (sympForm_transpose (Fin m ⊕ Fin n)), heq1, hd1] at hw
    norm_num at hw
  intro hsub; have hSB := hsub hSA; rw [mem_steeringBreakingChannels_iff] at hSB
  rcases (isSteeringBreaking_iff φ).2.2.mp hSB with h1 | h2
  · exact hnot1 h1
  · exact hnot2 h2

private lemma not_mem_steeringBreaking_of_symplectic_noiseless {m n : ℕ} (hm : 1 ≤ m)
    (φ : GaussianChannel (Fin m ⊕ Fin n)) (hnoise : φ.noise = 0)
    (hsymp : φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ = sympForm (Fin m ⊕ Fin n)) :
    φ ∉ steeringBreakingChannels (Fin m ⊕ Fin n) := by
  let w : (Fin m ⊕ Fin n) × Fin 2 → ℂ := fun p ↦
    if p = (Sum.inl ⟨0, hm⟩, 0) then 1 else if p = (Sum.inl ⟨0, hm⟩, 1) then Complex.I else 0
  have hw_re : (star w ⬝ᵥ (0 : Matrix ((Fin m ⊕ Fin n) × Fin 2) _ ℝ).map Complex.ofReal *ᵥ w).re =
      0 := by
    simp
  have hw_dot : (fun i ↦ (w i).re) ⬝ᵥ sympForm (Fin m ⊕ Fin n) *ᵥ (fun i ↦ (w i).im) = 1 := by
    have hw_inr : ∀ j : Fin n, ∀ a : Fin 2,
        (w (Sum.inr j, a)).re = 0 ∧ (w (Sum.inr j, a)).im = 0 :=
      fun j a ↦ by simp [w, Prod.mk.injEq]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
      sympForm_apply, Fin.sum_univ_two, fun j a ↦ (hw_inr j a).1, fun j a ↦ (hw_inr j a).2,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp [w, Prod.mk.injEq, omegaBlock_apply]
    · intro b _ hb; simp [w, hb, Prod.mk.injEq]
    · intro h; exact absurd (Finset.mem_univ _) h
  intro hSB
  rw [mem_steeringBreakingChannels_iff] at hSB
  rcases (isSteeringBreaking_iff φ).2.2.mp hSB with h1 | h2
  · rw [hnoise, hsymp] at h1
    have hneg_skew : (-sympForm (Fin m ⊕ Fin n))ᵀ = -(-sympForm (Fin m ⊕ Fin n)) := by simp
    have heq : (0 : Matrix ((Fin m ⊕ Fin n) × Fin 2) _ ℝ).map Complex.ofReal -
        Complex.I • (sympForm (Fin m ⊕ Fin n)).map Complex.ofReal =
        (0 : Matrix ((Fin m ⊕ Fin n) × Fin 2) _ ℝ).map Complex.ofReal +
          Complex.I • (-sympForm (Fin m ⊕ Fin n)).map Complex.ofReal := by
      ext i j; simp [sub_eq_add_neg]
    rw [heq, posSemidef_ofReal_add_I_smul_iff Matrix.isSymm_zero hneg_skew] at h1
    have hw := h1 w
    rw [hw_re, norm_skew_quadForm_eq hneg_skew, Matrix.neg_mulVec, dotProduct_neg, hw_dot] at hw
    norm_num at hw
  · rw [hnoise, posSemidef_ofReal_add_I_smul_iff Matrix.isSymm_zero
      (sympForm_transpose (Fin m ⊕ Fin n))] at h2
    have hw := h2 w
    rw [hw_re, norm_skew_quadForm_eq (sympForm_transpose (Fin m ⊕ Fin n)), hw_dot] at hw
    norm_num at hw

/-- Non-emptiness of the region
$(\mathcal{GC}^{(m,n)}_{\mathcal{MUS}} \setminus \mathcal{GC}^{(m,n)}_{\mathcal{SA}}) \cap
\mathcal{GC}^{(m+n)}_{\mathcal{SB}}$ for all $m \ge 1, n \ge 1$ (`Figure1.jpg`), witnessed by
the additive classical-noise channel $\phi(I, \Gamma_\rho, 0)$ whose noise matrix is the embedded
two-mode squeezed vacuum covariance $\Gamma_\rho$. -/
theorem maxUnsteerable_diff_steeringAnnihilating_inter_steeringBreaking_nonempty
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((maxUnsteerableChannels m n \ steeringAnnihilatingChannels m n) ∩
      steeringBreakingChannels (Fin m ⊕ Fin n)).Nonempty := by
  let ρ := embeddedTwoModeSqueezed m n hm hn
  have hzero_psd : (ρ.cov.map Complex.ofReal +
      Complex.I • (0 : Matrix ((Fin m ⊕ Fin n) × Fin 2) _ ℝ).map Complex.ofReal).PosSemidef := by
    rw [posSemidef_ofReal_add_I_smul_iff ρ.isSymm (by simp)]
    intro w
    rw [re_dotProduct_mulVec_ofReal]
    have h0 : ‖star w ⬝ᵥ (0 : Matrix ((Fin m ⊕ Fin n) × Fin 2) _ ℝ).map Complex.ofReal *ᵥ w‖ =
        0 := by simp
    rw [h0]
    exact add_nonneg (ρ.cov_posSemidef.dotProduct_mulVec_nonneg _)
      (ρ.cov_posSemidef.dotProduct_mulVec_nonneg _)
  let φ : GaussianChannel (Fin m ⊕ Fin n) :=
    { lin := 1
      noise := ρ.cov
      disp := 0
      isSymm := ρ.isSymm
      completePos := by simpa using hzero_psd }
  have hMUS : φ ∈ maxUnsteerableChannels m n := by
    rw [mem_maxUnsteerableChannels_iff, isMaxUnsteerableChannel_def]
    refine Or.inl (IsUnsteerableChannelAB.to_maxUnsteerableChannelAB ?_)
    rw [isUnsteerableChannelAB_def]
    simpa [φ] using hzero_psd
  have hSB : φ ∈ steeringBreakingChannels (Fin m ⊕ Fin n) := by
    rw [mem_steeringBreakingChannels_iff, isSteeringBreaking_def]
    exact Or.inr ((isSteeringBreakingBA_iff φ).mpr ρ.uncertainty)
  have hnotSA : φ ∉ steeringAnnihilatingChannels m n := by
    let e := embedBipartiteEquiv m n hm hn
    let f : ((Fin 1 ⊕ Fin 1) ⊕ (Fin (m - 1) ⊕ Fin (n - 1))) × Fin 2 ≃
        (Fin m ⊕ Fin n) × Fin 2 := Equiv.prodCongr e (.refl _)
    let w : (Fin m ⊕ Fin n) × Fin 2 → ℂ := fun p ↦
      if p = (Sum.inl ⟨0, hm⟩, 0) then 1 else if p = (Sum.inl ⟨0, hm⟩, 1) then Complex.I
      else if p = (Sum.inr ⟨0, hn⟩, 0) then -1 else if p = (Sum.inr ⟨0, hn⟩, 1) then Complex.I
      else 0
    let w₀ : (Fin 1 ⊕ Fin 1) × Fin 2 → ℂ := fun
      | (Sum.inl 0, 0) => 1 | (Sum.inl 0, 1) => Complex.I
      | (Sum.inr 0, 0) => -1 | (Sum.inr 0, 1) => Complex.I
    have hwf : w ∘ f = Sum.elim w₀ 0 ∘ bipartitePhaseEquiv (Fin 1 ⊕ Fin 1) _ := by
      ext ⟨(i | j) | (k | l), a⟩
      · fin_cases i; fin_cases a <;>
          simp [w, f, e, embedBipartiteEquiv, w₀, bipartitePhaseEquiv_inl, Prod.mk.injEq]
      · fin_cases j; fin_cases a <;>
          simp [w, f, e, embedBipartiteEquiv, w₀, bipartitePhaseEquiv_inl, Prod.mk.injEq]
      · fin_cases a <;>
          simp [w, f, e, embedBipartiteEquiv, w₀, bipartitePhaseEquiv_inr, Prod.mk.injEq,
            Fin.ext_iff]
      · fin_cases a <;>
          simp [w, f, e, embedBipartiteEquiv, w₀, bipartitePhaseEquiv_inr, Prod.mk.injEq,
            Fin.ext_iff]
    have hre : (star w ⬝ᵥ ρ.cov.map Complex.ofReal *ᵥ w).re = 4 * Real.exp (-2) := by
      have hf_symm : Equiv.prodCongr e.symm (.refl (Fin 2)) = f.symm := rfl
      rw [show ρ = embeddedTwoModeSqueezed m n hm hn from rfl, embeddedTwoModeSqueezed,
        relabelState_cov, hf_symm, re_dotProduct_submatrix_equiv _ f.symm w]
      have hcomp : w ∘ f.symm.symm = w ∘ f := rfl
      rw [hcomp, hwf]
      have hprod_re : (star (Sum.elim w₀ 0 ∘ bipartitePhaseEquiv (Fin 1 ⊕ Fin 1)
            (Fin (m - 1) ⊕ Fin (n - 1))) ⬝ᵥ
          ((GaussianState.twoModeSqueezed (Fin 1) 1).prod
            (GaussianState.vacuum (Fin (m - 1) ⊕ Fin (n - 1)))).cov.map Complex.ofReal *ᵥ
          (Sum.elim w₀ 0 ∘ bipartitePhaseEquiv (Fin 1 ⊕ Fin 1) (Fin (m - 1) ⊕ Fin (n - 1)))).re =
          (star w₀ ⬝ᵥ (GaussianState.twoModeSqueezed (Fin 1) 1).cov.map
            Complex.ofReal *ᵥ w₀).re := by
        rw [re_dotProduct_mulVec_ofReal, re_dotProduct_mulVec_ofReal]
        simp only [GaussianState.prod_cov, dotProduct, Matrix.mulVec, Matrix.submatrix_apply,
          Fintype.sum_prod_type, Fintype.sum_sum_type, bipartitePhaseEquiv_inl,
          bipartitePhaseEquiv_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
          Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Complex.zero_re,
          Complex.zero_im, zero_mul, Finset.sum_const_zero, add_zero]
      rw [hprod_re, twoModeSqueezed_witness_cov]
      have hcs_exp : Real.cosh 2 - Real.sinh 2 = Real.exp (-2) := by
        rw [Real.cosh_eq, Real.sinh_eq]; ring
      rw [hcs_exp]
    have hexp_lt : 4 * Real.exp (-2) < 2 := by
      have h3 : (3 : ℝ) < Real.exp 2 := by
        linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
      rw [Real.exp_neg 2, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 2)]; linarith
    have hdotAB : (fun i ↦ (w i).re) ⬝ᵥ partSympAB (Fin m) (Fin n) *ᵥ (fun i ↦ (w i).im) = -1 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        partSympAB_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, ite_mul,
        Fin.sum_univ_two]
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [w, omegaBlock_apply, Prod.mk.injEq]
      · intro b _ hb; simp [w, hb, Prod.mk.injEq]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdotBA : (fun i ↦ (w i).re) ⬝ᵥ partSympBA (Fin m) (Fin n) *ᵥ (fun i ↦ (w i).im) = 1 := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
        partSympBA_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, ite_mul,
        Fin.sum_univ_two]
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp [w, omegaBlock_apply, Prod.mk.injEq]
      · intro b _ hb; simp [w, hb, Prod.mk.injEq]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hAB : ‖star w ⬝ᵥ (partSympAB (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ = 2 := by
      rw [norm_skew_quadForm_eq (partSympAB_transpose (Fin m) (Fin n)), hdotAB]; norm_num
    have hBA : ‖star w ⬝ᵥ (partSympBA (Fin m) (Fin n)).map Complex.ofReal *ᵥ w‖ = 2 := by
      rw [norm_skew_quadForm_eq (partSympBA_transpose (Fin m) (Fin n)), hdotBA]; norm_num
    have hSymp0 : ‖star w ⬝ᵥ (φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ).map
        Complex.ofReal *ᵥ w‖ = 0 := by
      have h1 : φ.lin * sympForm (Fin m ⊕ Fin n) * φ.linᵀ = sympForm (Fin m ⊕ Fin n) := by
        simp [φ]
      rw [h1, norm_skew_quadForm_eq (sympForm_transpose (Fin m ⊕ Fin n)),
        ← partSympBA_add_partSympAB (Fin m) (Fin n), Matrix.add_mulVec, dotProduct_add,
        hdotBA, hdotAB]
      norm_num
    intro hSA
    rcases (theorem_6 m n φ).mp hSA with h | h
    · have hw := h w
      rw [hAB, hSymp0] at hw
      have hnoise : φ.noise = ρ.cov := rfl
      rw [hnoise, hre] at hw
      linarith
    · have hw := h w
      rw [hBA, hSymp0] at hw
      have hnoise : φ.noise = ρ.cov := rfl
      rw [hnoise, hre] at hw
      linarith
  exact ⟨φ, ⟨hMUS, hnotSA⟩, hSB⟩

/-- Non-emptiness of the region
$(\mathcal{GC}^{(m,n)}_{\mathcal{MUS}} \setminus \mathcal{GC}^{(m,n)}_{\mathcal{SA}}) \setminus
\mathcal{GC}^{(m+n)}_{\mathcal{SB}}$ for all $m \ge 1, n \ge 1$ (`Figure1.jpg`), witnessed by
the bipartite identity channel. -/
theorem maxUnsteerable_diff_steeringAnnihilating_diff_steeringBreaking_nonempty
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((maxUnsteerableChannels m n \ steeringAnnihilatingChannels m n) \
      steeringBreakingChannels (Fin m ⊕ Fin n)).Nonempty := by
  refine ⟨GaussianChannel.id (Fin m ⊕ Fin n), ⟨?_, ?_⟩, ?_⟩
  · rw [mem_maxUnsteerableChannels_iff, isMaxUnsteerableChannel_def]
    exact Or.inl (id_isUnsteerableChannelAB (Fin m) (Fin n)).to_maxUnsteerableChannelAB
  · intro hid_sa
    rw [mem_steeringAnnihilatingChannels_iff, isSteeringAnnihilating_def,
      isSteeringAnnihilatingAB_def, isSteeringAnnihilatingBA_def] at hid_sa
    obtain ⟨hnotAB, hnotBA⟩ := embeddedTwoModeSqueezed_not_unsteerable hm hn
    rcases hid_sa with hAB | hBA
    · exact hnotAB (by
        simpa [GaussianChannel.id_apply] using hAB (embeddedTwoModeSqueezed m n hm hn))
    · exact hnotBA (by
        simpa [GaussianChannel.id_apply] using hBA (embeddedTwoModeSqueezed m n hm hn))
  · exact not_mem_steeringBreaking_of_symplectic_noiseless hm _ (GaussianChannel.id_noise _)
      (by simp [GaussianChannel.id_lin])

/-- Non-emptiness of the outer region
$(\mathcal{GC}^{(m,n)}_{\mathcal{MUS}} \cup \mathcal{GC}^{(m+n)}_{\mathcal{SB}})^{\mathrm{c}}$
for all $m \ge 1, n \ge 1$ (`Figure1.jpg`), witnessed by an embedded unitary two-mode squeezing
channel. -/
theorem compl_maxUnsteerable_union_steeringBreaking_nonempty
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((maxUnsteerableChannels m n ∪ steeringBreakingChannels (Fin m ⊕ Fin n))ᶜ).Nonempty := by
  let S₀Block : Matrix ((Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2))
      ((Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2)) ℝ :=
    Matrix.fromBlocks (Real.cosh 1 • (1 : Matrix (Fin 1 × Fin 2) _ ℝ))
      (Real.sinh 1 • timeRev (Fin 1)) (Real.sinh 1 • timeRev (Fin 1))
      (Real.cosh 1 • (1 : Matrix (Fin 1 × Fin 2) _ ℝ))
  let S₀ : Matrix ((Fin 1 ⊕ Fin 1) × Fin 2) ((Fin 1 ⊕ Fin 1) × Fin 2) ℝ :=
    S₀Block.submatrix (bipartitePhaseEquiv (Fin 1) (Fin 1)) (bipartitePhaseEquiv (Fin 1) (Fin 1))
  have hS₀_symm : S₀ᵀ = S₀ := by
    simp [S₀, S₀Block, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
      timeRev_transpose]
  have hZΩ_anticomm : sympForm (Fin 1) * timeRev (Fin 1) +
      timeRev (Fin 1) * sympForm (Fin 1) = 0 := by
    have h := congrArg (· * timeRev (Fin 1)) (timeRev_mul_sympForm_mul_timeRev (Fin 1))
    simp only [Matrix.mul_assoc, timeRev_mul_self, Matrix.mul_one, Matrix.neg_mul] at h
    rw [h, add_neg_cancel]
  have hS₀_symp : S₀ * sympForm (Fin 1 ⊕ Fin 1) * S₀ = sympForm (Fin 1 ⊕ Fin 1) := by
    have hsym11 : sympForm (Fin 1 ⊕ Fin 1) =
        (Matrix.fromBlocks (sympForm (Fin 1)) 0 0 (sympForm (Fin 1))).submatrix
          (bipartitePhaseEquiv (Fin 1) (Fin 1)) (bipartitePhaseEquiv (Fin 1) (Fin 1)) := by
      ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp
    rw [hsym11, submatrix_equiv_mul, submatrix_equiv_mul]
    congr 1
    simp only [S₀Block, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, timeRev_mul_sympForm_mul_timeRev]
    have hcs : Real.cosh 1 * Real.cosh 1 - Real.sinh 1 * Real.sinh 1 = 1 := by
      have h := Real.cosh_sq_sub_sinh_sq 1
      linarith [sq (Real.cosh 1), sq (Real.sinh 1)]
    have h11 : (Real.cosh 1 * Real.cosh 1) • sympForm (Fin 1) +
        (Real.sinh 1 * Real.sinh 1) • (-sympForm (Fin 1)) = sympForm (Fin 1) := by
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, hcs, one_smul]
    have h12 : (Real.sinh 1 * Real.cosh 1) • (sympForm (Fin 1) * timeRev (Fin 1)) +
        (Real.cosh 1 * Real.sinh 1) • (timeRev (Fin 1) * sympForm (Fin 1)) = 0 := by
      rw [mul_comm (Real.sinh 1) (Real.cosh 1), ← smul_add, hZΩ_anticomm, smul_zero]
    have h21 : (Real.cosh 1 * Real.sinh 1) • (timeRev (Fin 1) * sympForm (Fin 1)) +
        (Real.sinh 1 * Real.cosh 1) • (sympForm (Fin 1) * timeRev (Fin 1)) = 0 := by
      rw [add_comm, h12]
    have h22 : (Real.sinh 1 * Real.sinh 1) • (-sympForm (Fin 1)) +
        (Real.cosh 1 * Real.cosh 1) • sympForm (Fin 1) = sympForm (Fin 1) := by
      rw [add_comm, h11]
    rw [h11, h12, h21, h22]
  have hS₀_sq : S₀ * S₀ = (GaussianState.twoModeSqueezed (Fin 1) 1).cov := by
    rw [GaussianState.twoModeSqueezed_cov, submatrix_equiv_mul]
    congr 1
    simp only [S₀Block, Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, timeRev_mul_self]
    have hcosh2 : Real.cosh 1 * Real.cosh 1 + Real.sinh 1 * Real.sinh 1 = Real.cosh (2 * 1) := by
      rw [show (2 : ℝ) * 1 = 1 + 1 by norm_num, Real.cosh_add]
    have hsinh2 : Real.cosh 1 * Real.sinh 1 + Real.sinh 1 * Real.cosh 1 = Real.sinh (2 * 1) := by
      rw [show (2 : ℝ) * 1 = 1 + 1 by norm_num, Real.sinh_add]; ring
    have h11 : (Real.cosh 1 * Real.cosh 1) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) +
        (Real.sinh 1 * Real.sinh 1) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) =
        Real.cosh (2 * 1) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) := by
      rw [← add_smul, hcosh2]
    have h12 : (Real.cosh 1 * Real.sinh 1) • timeRev (Fin 1) +
        (Real.sinh 1 * Real.cosh 1) • timeRev (Fin 1) =
        Real.sinh (2 * 1) • timeRev (Fin 1) := by
      rw [← add_smul, hsinh2]
    have h21 : (Real.sinh 1 * Real.cosh 1) • timeRev (Fin 1) +
        (Real.cosh 1 * Real.sinh 1) • timeRev (Fin 1) =
        Real.sinh (2 * 1) • timeRev (Fin 1) := by
      rw [add_comm, h12]
    have h22 : (Real.sinh 1 * Real.sinh 1) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) +
        (Real.cosh 1 * Real.cosh 1) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) =
        Real.cosh (2 * 1) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) := by
      rw [add_comm, h11]
    rw [h11, h12, h21, h22]
  let S₁ : Matrix (((Fin 1 ⊕ Fin 1) ⊕ (Fin (m - 1) ⊕ Fin (n - 1))) × Fin 2)
      (((Fin 1 ⊕ Fin 1) ⊕ (Fin (m - 1) ⊕ Fin (n - 1))) × Fin 2) ℝ :=
    (Matrix.fromBlocks S₀ 0 0
      (1 : Matrix ((Fin (m - 1) ⊕ Fin (n - 1)) × Fin 2) _ ℝ)).submatrix
      (bipartitePhaseEquiv (Fin 1 ⊕ Fin 1) (Fin (m - 1) ⊕ Fin (n - 1)))
      (bipartitePhaseEquiv (Fin 1 ⊕ Fin 1) (Fin (m - 1) ⊕ Fin (n - 1)))
  have hS₁_symm : S₁ᵀ = S₁ := by
    simp [S₁, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose, hS₀_symm]
  have hS₁_symp : S₁ * sympForm ((Fin 1 ⊕ Fin 1) ⊕ (Fin (m - 1) ⊕ Fin (n - 1))) * S₁ =
      sympForm ((Fin 1 ⊕ Fin 1) ⊕ (Fin (m - 1) ⊕ Fin (n - 1))) := by
    have hsym_blk : sympForm ((Fin 1 ⊕ Fin 1) ⊕ (Fin (m - 1) ⊕ Fin (n - 1))) =
        (Matrix.fromBlocks (sympForm (Fin 1 ⊕ Fin 1)) 0 0
          (sympForm (Fin (m - 1) ⊕ Fin (n - 1)))).submatrix
          (bipartitePhaseEquiv (Fin 1 ⊕ Fin 1) (Fin (m - 1) ⊕ Fin (n - 1)))
          (bipartitePhaseEquiv (Fin 1 ⊕ Fin 1) (Fin (m - 1) ⊕ Fin (n - 1))) := by
      ext ⟨i | i, a⟩ ⟨j | j, b⟩ <;> simp
    rw [hsym_blk, submatrix_equiv_mul, submatrix_equiv_mul]
    congr 1
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, Matrix.mul_one]
    rw [hS₀_symp]
  have hS₁_sq : S₁ * S₁ = ((GaussianState.twoModeSqueezed (Fin 1) 1).prod
      (GaussianState.vacuum (Fin (m - 1) ⊕ Fin (n - 1)))).cov := by
    rw [GaussianState.prod_cov, GaussianState.vacuum_cov, submatrix_equiv_mul]
    congr 1
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul]
    rw [hS₀_sq]
  let e := embedBipartiteEquiv m n hm hn
  let f : (Fin m ⊕ Fin n) × Fin 2 ≃
      ((Fin 1 ⊕ Fin 1) ⊕ (Fin (m - 1) ⊕ Fin (n - 1))) × Fin 2 :=
    Equiv.prodCongr e.symm (.refl _)
  let K : Matrix ((Fin m ⊕ Fin n) × Fin 2) ((Fin m ⊕ Fin n) × Fin 2) ℝ := S₁.submatrix f f
  have hK_symm : Kᵀ = K := by
    simp [K, Matrix.transpose_submatrix, hS₁_symm]
  have hK_symp : K * sympForm (Fin m ⊕ Fin n) * Kᵀ = sympForm (Fin m ⊕ Fin n) := by
    rw [← sympForm_submatrix_prodCongr (α := (Fin 1 ⊕ Fin 1) ⊕ (Fin (m - 1) ⊕ Fin (n - 1))) e.symm]
    rw [hK_symm]
    change S₁.submatrix f f *
        (sympForm ((Fin 1 ⊕ Fin 1) ⊕ (Fin (m - 1) ⊕ Fin (n - 1)))).submatrix f f *
        S₁.submatrix f f =
      (sympForm ((Fin 1 ⊕ Fin 1) ⊕ (Fin (m - 1) ⊕ Fin (n - 1)))).submatrix f f
    rw [submatrix_equiv_mul, submatrix_equiv_mul, hS₁_symp]
  let φ : GaussianChannel (Fin m ⊕ Fin n) :=
    { lin := K
      noise := 0
      disp := 0
      isSymm := Matrix.isSymm_zero
      completePos := by
        rw [hK_symp, sub_self]
        simpa using (Matrix.PosSemidef.zero :
          (0 : Matrix ((Fin m ⊕ Fin n) × Fin 2) ((Fin m ⊕ Fin n) × Fin 2) ℂ).PosSemidef) }
  have hcov_eq : (φ.apply (GaussianState.vacuum (Fin m ⊕ Fin n))).cov =
      (embeddedTwoModeSqueezed m n hm hn).cov := by
    rw [GaussianChannel.apply_cov, GaussianState.vacuum_cov]
    change K * 1 * Kᵀ + 0 = (embeddedTwoModeSqueezed m n hm hn).cov
    rw [Matrix.mul_one, add_zero, hK_symm]
    change S₁.submatrix f f * S₁.submatrix f f =
      (((GaussianState.twoModeSqueezed (Fin 1) 1).prod
        (GaussianState.vacuum (Fin (m - 1) ⊕ Fin (n - 1)))).cov).submatrix f f
    rw [submatrix_equiv_mul, hS₁_sq]
  have hnotMUS : φ ∉ maxUnsteerableChannels m n := by
    intro hMUS
    rw [mem_maxUnsteerableChannels_iff, isMaxUnsteerableChannel_def,
      isMaxUnsteerableChannelAB_def, isMaxUnsteerableChannelBA_def] at hMUS
    have hvac_AB : IsUnsteerableAB (GaussianState.vacuum (Fin m ⊕ Fin n)) := by
      rw [vacuum_sum_eq_prod]; exact prod_isUnsteerableAB _ _
    have hvac_BA : IsUnsteerableBA (GaussianState.vacuum (Fin m ⊕ Fin n)) := by
      rw [vacuum_sum_eq_prod]; exact prod_isUnsteerableBA _ _
    obtain ⟨hnotAB, hnotBA⟩ := embeddedTwoModeSqueezed_not_unsteerable hm hn
    rcases hMUS with hAB | hBA
    · have h := hAB _ hvac_AB
      rw [isUnsteerableAB_def, hcov_eq, ← isUnsteerableAB_def] at h
      exact hnotAB h
    · have h := hBA _ hvac_BA
      rw [isUnsteerableBA_def, hcov_eq, ← isUnsteerableBA_def] at h
      exact hnotBA h
  have hnotSB : φ ∉ steeringBreakingChannels (Fin m ⊕ Fin n) :=
    not_mem_steeringBreaking_of_symplectic_noiseless hm φ rfl hK_symp
  refine ⟨φ, ?_⟩
  rw [Set.mem_compl_iff, Set.mem_union]
  rintro (h | h)
  · exact hnotMUS h
  · exact hnotSB h

/-- Non-emptiness of all six regions of the Venn diagram in `Figure1.jpg` relating
$\mathcal{GC}^{(m,n)}_{\mathcal{SA}}$, $\mathcal{GC}^{(m,n)}_{\mathcal{MUS}}$, and
$\mathcal{GC}^{(m+n)}_{\mathcal{SB}}$ for all $m \ge 1, n \ge 1$. -/
theorem figure1_all_six_regions_nonempty {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (steeringAnnihilatingChannels m n ∩ steeringBreakingChannels (Fin m ⊕ Fin n)).Nonempty ∧
      (steeringAnnihilatingChannels m n \ steeringBreakingChannels (Fin m ⊕ Fin n)).Nonempty ∧
      ((maxUnsteerableChannels m n \ steeringAnnihilatingChannels m n) ∩
        steeringBreakingChannels (Fin m ⊕ Fin n)).Nonempty ∧
      ((maxUnsteerableChannels m n \ steeringAnnihilatingChannels m n) \
        steeringBreakingChannels (Fin m ⊕ Fin n)).Nonempty ∧
      (steeringBreakingChannels (Fin m ⊕ Fin n) \ maxUnsteerableChannels m n).Nonempty ∧
      ((maxUnsteerableChannels m n ∪ steeringBreakingChannels (Fin m ⊕ Fin n))ᶜ).Nonempty := by
  refine ⟨steeringAnnihilating_inter_steeringBreaking_nonempty m n, ?_,
    maxUnsteerable_diff_steeringAnnihilating_inter_steeringBreaking_nonempty hm hn,
    maxUnsteerable_diff_steeringAnnihilating_diff_steeringBreaking_nonempty hm hn, ?_,
    compl_maxUnsteerable_union_steeringBreaking_nonempty hm hn⟩
  · obtain ⟨φ, hSA, hnotSB⟩ :=
      Set.not_subset.mp (steeringAnnihilating_not_subset_steeringBreaking hm hn)
    exact ⟨φ, hSA, hnotSB⟩
  · obtain ⟨φ, hSB, hnotMUS⟩ :=
      Set.not_subset.mp (steeringBreaking_not_subset_maxUnsteerable hm hn)
    exact ⟨φ, hSB, hnotMUS⟩

end

end Papers.arxiv_2511_05003
