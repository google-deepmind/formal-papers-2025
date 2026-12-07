module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Ye-Chao Liu, Sebastian Pokutta,
   "Convex semidefinite tensor optimization and quantum entanglement", arXiv:2511.05258,
   https://arxiv.org/abs/2511.05258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05258.PSDTensorCone

/-!
# Dual Cones, Interior, Regularity, and Extreme Rays of PSD Tensor Cones

Dual geometry of the positive-semidefinite tensor cones $\mathrm{PSDT}_{\mathbb{F}}(\mathbf{d})$:
extreme-ray dual-cone characterization, identity-matrix interiority and regularity of
`hermPsdtCone d`, and exact rank-one classification of extreme rays for *Convex semidefinite
tensor optimization and quantum entanglement* (`arXiv:2511.05258v1`).

## Main declarations

- **Dual cones and identity membership**:
  `Papers.arxiv_2511_05258.mem_innerDual_realPsdtCone_iff`,
  `Papers.arxiv_2511_05258.mem_innerDual_hermPsdtCone_iff`,
  `Papers.arxiv_2511_05258.realPsdtCone_le_innerDual`,
  `Papers.arxiv_2511_05258.hermPsdtCone_le_innerDual`,
  `Papers.arxiv_2511_05258.realId_mem_realPsdtCone`,
  `Papers.arxiv_2511_05258.hermId_mem_hermPsdtCone`.
- **Interior, regularity, and spanning**:
  `Papers.arxiv_2511_05258.hermId_mem_interior_hermPsdtCone`,
  `Papers.arxiv_2511_05258.maximallyMixedState_mem_interior_hermPsdtCone`,
  `Papers.arxiv_2511_05258.isSolid_hermPsdtCone`,
  `Papers.arxiv_2511_05258.isRegular_hermPsdtCone`,
  `Papers.arxiv_2511_05258.span_range_hermProdTensor_eq_top`.
- **Extreme rays and dual representation**: `Papers.arxiv_2511_05258.IsExtremeRay`,
  `Papers.arxiv_2511_05258.realProdTensor_eq_zero_iff`,
  `Papers.arxiv_2511_05258.hermProdTensor_eq_zero_iff`,
  `Papers.arxiv_2511_05258.isExtremeRay_realProdTensor`,
  `Papers.arxiv_2511_05258.isExtremeRay_hermProdTensor`,
  `Papers.arxiv_2511_05258.isExtremeRay_realPsdtCone_iff`,
  `Papers.arxiv_2511_05258.isExtremeRay_hermPsdtCone_iff`,
  `Papers.arxiv_2511_05258.mem_innerDual_realPsdtCone_iff_isExtremeRay`,
  `Papers.arxiv_2511_05258.mem_innerDual_hermPsdtCone_iff_isExtremeRay`.

## Source correspondence

Corresponds to `paperv2.tex` (`arXiv:2511.05258v1`, Section 2.1):
- Extreme-ray classification and dual-cone characterization (`paperv2.tex` L470–504):
  `Papers.arxiv_2511_05258.isExtremeRay_realPsdtCone_iff`,
  `Papers.arxiv_2511_05258.isExtremeRay_hermPsdtCone_iff`,
  `Papers.arxiv_2511_05258.mem_innerDual_realPsdtCone_iff_isExtremeRay`,
  `Papers.arxiv_2511_05258.mem_innerDual_hermPsdtCone_iff_isExtremeRay`.

## Formalization Notes

None (see `Papers.arxiv_2511_05258.EntanglementWitness` for the self-duality dichotomy when
`m ≥ 2` and at most one subsystem has dimension `≥ 2`).
-/

public section

open scoped ComplexOrder Kronecker

namespace Papers.arxiv_2511_05258

/-! ### Dual-cone membership and identity membership -/

/-- Membership in `ProperCone.innerDual (realPsdtCone d)` means nonnegativity against all
rank-one real product tensors. -/
theorem mem_innerDual_realPsdtCone_iff {m : ℕ} {d : Fin m → ℕ} {y : RealTensorSpace d} :
    y ∈ ProperCone.innerDual (realPsdtCone d : Set (RealTensorSpace d)) ↔
      ∀ x : ∀ k, EuclideanSpace ℝ (Fin (d k)), 0 ≤ inner ℝ (realProdTensor x) y := by
  rw [ProperCone.mem_innerDual]
  refine ⟨fun h x ↦ h (realProdTensor_mem_realPsdtCone x), fun h w hw ↦ ?_⟩
  rw [SetLike.mem_coe, mem_realPsdtCone_iff] at hw
  induction hw using Submodule.span_induction with
  | mem _ hx => rcases hx with ⟨x, rfl⟩; exact h x
  | zero => simp
  | add _ _ _ _ hx hy => rw [inner_add_left]; exact add_nonneg hx hy
  | smul r _ _ hx =>
    change 0 ≤ inner ℝ (r.1 • _) y
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_nonneg r.2 hx

/-- Membership in `ProperCone.innerDual (hermPsdtCone d)` means nonnegativity against all
rank-one complex Hermitian product tensors. -/
theorem mem_innerDual_hermPsdtCone_iff {m : ℕ} {d : Fin m → ℕ} {y : HermTensorSpace d} :
    y ∈ ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d)) ↔
      ∀ x : ∀ k, EuclideanSpace ℂ (Fin (d k)), 0 ≤ inner ℝ (hermProdTensor x) y := by
  rw [ProperCone.mem_innerDual]
  refine ⟨fun h x ↦ h (hermProdTensor_mem_hermPsdtCone x), fun h w hw ↦ ?_⟩
  rw [SetLike.mem_coe, mem_hermPsdtCone_iff] at hw
  induction hw using Submodule.span_induction with
  | mem _ hx => rcases hx with ⟨x, rfl⟩; exact h x
  | zero => simp
  | add _ _ _ _ hx hy => rw [inner_add_left]; exact add_nonneg hx hy
  | smul r _ _ hx =>
    change 0 ≤ inner ℝ (r.1 • _) y
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_nonneg r.2 hx

/-- `realPsdtCone d` is contained in its dual cone. -/
theorem realPsdtCone_le_innerDual {m : ℕ} (d : Fin m → ℕ) :
    realPsdtCone d ≤ ProperCone.innerDual (realPsdtCone d : Set (RealTensorSpace d)) := by
  intro w hw
  change w ∈ ProperCone.innerDual (realPsdtCone d : Set (RealTensorSpace d))
  rw [mem_innerDual_realPsdtCone_iff]
  intro x
  exact ProperCone.inner_nonneg_of_mem_psdCone (realPsdtCone_le_psdCone d
    (realProdTensor_mem_realPsdtCone x)) (realPsdtCone_le_psdCone d hw)

/-- `hermPsdtCone d` is contained in its dual cone. -/
theorem hermPsdtCone_le_innerDual {m : ℕ} (d : Fin m → ℕ) :
    hermPsdtCone d ≤ ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d)) := by
  intro w hw
  change w ∈ ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d))
  rw [mem_innerDual_hermPsdtCone_iff]
  intro x
  exact ProperCone.inner_nonneg_of_mem_hermPsdCone (hermPsdtCone_le_hermPsdCone d
    (hermProdTensor_mem_hermPsdtCone x)) (hermPsdtCone_le_hermPsdCone d hw)

/-- `realId d` always belongs to `realPsdtCone d`. -/
theorem realId_mem_realPsdtCone {m : ℕ} (d : Fin m → ℕ) : realId d ∈ realPsdtCone d := by
  have h1 : realId d =
      ∑ σ : TensorIdx d, realProdTensor (fun k ↦ EuclideanSpace.single (σ k) 1) := by
    ext α β
    simp only [toMatrix_realId, Matrix.one_apply, map_sum, Matrix.sum_apply,
      toMatrix_realProdTensor_apply]
    have hterm : ∀ σ : TensorIdx d,
        (∏ k : Fin m, (EuclideanSpace.single (σ k) (1 : ℝ)).ofLp (α k) *
          (EuclideanSpace.single (σ k) (1 : ℝ)).ofLp (β k)) =
          if σ = α ∧ α = β then 1 else 0 := fun σ ↦ by
      by_cases hσab : σ = α ∧ α = β
      · rcases hσab with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        exact Finset.prod_eq_one fun k _ ↦ by simp
      · have hex : ∃ k, σ k ≠ α k ∨ α k ≠ β k := by
          by_contra! hall
          exact hσab ⟨funext fun k ↦ (hall k).1, funext fun k ↦ (hall k).2⟩
        simp only [hσab, ↓reduceIte]
        rcases hex with ⟨k, hsk | hab⟩
        · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Ne.symm hsk])
        · by_cases hsk' : σ k = α k
          · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hsk', Ne.symm hab])
          · exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Ne.symm hsk'])
    simp_rw [hterm]
    by_cases hab : α = β
    · subst hab; simp
    · simp [hab]
  rw [h1]
  exact Submodule.sum_mem (realPsdtCone d).toPointedCone fun σ _ ↦
    realProdTensor_mem_realPsdtCone _

/-- `hermId d` always belongs to `hermPsdtCone d`. -/
theorem hermId_mem_hermPsdtCone {m : ℕ} (d : Fin m → ℕ) : hermId d ∈ hermPsdtCone d := by
  by_cases hd : ∀ k, 0 < d k
  · have hpos : (0 : ℝ) < ambientDim d := Nat.cast_pos.mpr (ambientDim_pos hd)
    have hsep := (maximallyMixedState_mem_separableStates hd).1
    have hid : hermId d = (ambientDim d : ℝ) • maximallyMixedState d := by
      rw [maximallyMixedState_eq_smul_hermId, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [hid]
    exact (hermPsdtCone d).smul_mem hsep (Nat.cast_nonneg _)
  · push Not at hd
    rcases hd with ⟨k₀, hk₀⟩
    have : IsEmpty (Fin (d k₀)) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
    have : IsEmpty (TensorIdx d) := ⟨fun σ ↦ IsEmpty.false (σ k₀)⟩
    have h0 : hermId d = 0 := Subsingleton.elim _ 0
    rw [h0]
    exact (hermPsdtCone d).zero_mem

/-! ### Interior, regularity, and spanning of `hermPsdtCone` -/

private def fourRoots : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

private lemma sum_fourRoots_weighted_eq (u₁ u₂ v₁ v₂ : ℂ) :
    (∑ c : Fin 4,
      fourRoots c * (u₁ + fourRoots c * u₂) * (v₁ + star (fourRoots c) * v₂)) =
      4 * u₁ * v₂ := by
  simp only [Fin.sum_univ_four, fourRoots, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, RCLike.star_def, map_one, map_neg, Complex.conj_I, neg_neg]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  simp only [hI2]
  ring

private lemma hermTrace_product_im_eq_zero {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  have hst : star (A * B).trace = (A * B).trace := by
    calc star (A * B).trace = (A * B).conjTranspose.trace :=
          (Matrix.trace_conjTranspose (A * B)).symm
      _ = (B.conjTranspose * A.conjTranspose).trace := by rw [Matrix.conjTranspose_mul]
      _ = (B * A).trace := by rw [hA.eq, hB.eq]
      _ = (A * B).trace := Matrix.trace_mul_comm B A
  have him := congrArg Complex.im hst
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

private lemma eq_zero_of_mem_innerDual_hermPsdtCone_trace_le_zero {m : ℕ} {d : Fin m → ℕ}
    {y : HermTensorSpace d}
    (hy : y ∈ ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d)))
    (htr : inner ℝ (hermId d) y ≤ 0) : y = 0 := by
  classical
  by_cases hd : ∀ k, 0 < d k
  · have hdiag_re : ∀ σ : TensorIdx d, 0 ≤ (y.toMatrix σ σ).re := fun σ ↦ by
      let eσ : ∀ k, EuclideanSpace ℂ (Fin (d k)) := fun k ↦ EuclideanSpace.single (σ k) 1
      have h0 : 0 ≤ inner ℝ (hermProdTensor eσ) y := (mem_innerDual_hermPsdtCone_iff.mp hy) eσ
      rw [Matrix.HermFrobenius.inner_eq_re_trace_mul] at h0
      have htrσ : ((hermProdTensor eσ).toMatrix * y.toMatrix).trace = y.toMatrix σ σ := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, toMatrix_hermProdTensor_apply,
          eσ]
        rw [Finset.sum_eq_single σ, Finset.sum_eq_single σ]
        · have h1 : (∏ k : Fin m, (EuclideanSpace.single (σ k) (1 : ℂ)).ofLp (σ k) *
              star ((EuclideanSpace.single (σ k) (1 : ℂ)).ofLp (σ k))) = 1 :=
            Finset.prod_eq_one fun k _ ↦ by simp
          rw [h1, one_mul]
        · intro β _ hβ
          obtain ⟨k, hk⟩ := Function.ne_iff.mp hβ
          have hk0 : (∏ j : Fin m, (EuclideanSpace.single (σ j) (1 : ℂ)).ofLp (σ j) *
              star ((EuclideanSpace.single (σ j) (1 : ℂ)).ofLp (β j))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
          rw [hk0, zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ σ))
        · intro α _ hα
          refine Finset.sum_eq_zero fun β _ ↦ ?_
          obtain ⟨k, hk⟩ := Function.ne_iff.mp hα
          have hk0 : (∏ j : Fin m, (EuclideanSpace.single (σ j) (1 : ℂ)).ofLp (α j) *
              star ((EuclideanSpace.single (σ j) (1 : ℂ)).ofLp (β j))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
          rw [hk0, zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ σ))
      rwa [htrσ] at h0
    have hdiag_zero : ∀ σ : TensorIdx d, y.toMatrix σ σ = 0 := fun σ ↦ by
      rw [inner_hermId_left, Matrix.trace, Complex.re_sum] at htr
      have hsum0 : ∑ α : TensorIdx d, (y.toMatrix α α).re = 0 :=
        le_antisymm htr (Finset.sum_nonneg fun α _ ↦ hdiag_re α)
      have hre : (y.toMatrix σ σ).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦ hdiag_re α).mp hsum0 σ (Finset.mem_univ σ)
      have him : (y.toMatrix σ σ).im = 0 := by
        have hii : star (y.toMatrix σ σ) = y.toMatrix σ σ := by
          simpa only [Matrix.conjTranspose_apply] using
            congrFun (congrFun y.isHermitian_toMatrix σ) σ
        have h' := congrArg Complex.im hii
        simp only [RCLike.star_def, Complex.conj_im] at h'
        linarith
      exact Complex.ext hre him
    have hstrong : ∀ r : ℕ, ∀ σ τ : TensorIdx d,
        (Finset.univ.filter fun k : Fin m ↦ σ k ≠ τ k).card = r → y.toMatrix σ τ = 0 := by
      intro r
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        intro σ τ hcard
        rcases r with _ | r'
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
          have hst : σ = τ := funext fun k ↦ by
            by_contra hne; exact hcard (Finset.mem_univ k) hne
          subst hst; exact hdiag_zero σ
        · let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ σ k ≠ τ k
          have hS_card : S.card = r' + 1 := hcard
          obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          let x : (Fin m → ℂ) → ∀ k, EuclideanSpace ℂ (Fin (d k)) := fun z k ↦
            if k ∈ S then
              EuclideanSpace.single (σ k) (1 : ℂ) + z k • EuclideanSpace.single (τ k) (1 : ℂ)
            else EuclideanSpace.single (σ k) (1 : ℂ)
          have hprod_factor : ∀ (z : Fin m → ℂ) (α β : TensorIdx d) (k : Fin m),
              (x z k).ofLp (α k) * star ((x z k).ofLp (β k)) =
                if k ∈ S then
                  (if α k = σ k then
                    (if β k = σ k then 1 else if β k = τ k then star (z k) else 0)
                  else if α k = τ k then
                    (if β k = σ k then z k else if β k = τ k then z k * star (z k) else 0)
                  else 0)
                else if α k = σ k ∧ β k = σ k then 1 else 0 := by
            intro z α β k
            by_cases hkS : k ∈ S
            · have hk_ne : σ k ≠ τ k := (Finset.mem_filter.mp hkS).2
              simp only [x, hkS, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_apply]
              split_ifs <;> simp_all [hk_ne.symm]
            · simp only [x, hkS, ↓reduceIte, PiLp.ofLp_single, Pi.single_apply]
              split_ifs <;> simp_all
          have hsurv : ∀ (z : Fin m → ℂ) (α β : TensorIdx d),
              (∏ k : Fin m, (x z k).ofLp (α k) * star ((x z k).ofLp (β k))) *
                  y.toMatrix β α ≠ 0 →
                (∀ k ∉ S, α k = σ k ∧ β k = σ k) ∧
                  ∀ k ∈ S, (α k = σ k ∧ β k = τ k) ∨ (α k = τ k ∧ β k = σ k) := by
            intro z α β hne
            have hprod_ne :
                (∏ k : Fin m, (x z k).ofLp (α k) * star ((x z k).ofLp (β k))) ≠ 0 :=
              left_ne_zero_of_mul hne
            have hy_ne : y.toMatrix β α ≠ 0 := right_ne_zero_of_mul hne
            have hall_k : ∀ k, (x z k).ofLp (α k) * star ((x z k).ofLp (β k)) ≠ 0 := fun k hk ↦
              hprod_ne (Finset.prod_eq_zero (Finset.mem_univ k) hk)
            have hout : ∀ k ∉ S, α k = σ k ∧ β k = σ k := fun k hk ↦ by
              have hk0 := hall_k k
              rw [hprod_factor z α β k] at hk0
              simp only [hk, ↓reduceIte] at hk0
              by_contra hcon
              simp only [hcon, ↓reduceIte] at hk0
              exact hk0 rfl
            have hin : ∀ k ∈ S, (α k = σ k ∨ α k = τ k) ∧ (β k = σ k ∨ β k = τ k) :=
              fun k hk ↦ by
                have hk0 := hall_k k
                rw [hprod_factor z α β k] at hk0
                simp only [hk, ↓reduceIte] at hk0
                constructor
                · by_contra hcon; push Not at hcon; simp [hcon.1, hcon.2] at hk0
                · by_contra hcon; push Not at hcon
                  by_cases h1 : α k = σ k <;> by_cases h2 : α k = τ k <;>
                    simp [h1, h2, hcon.1, hcon.2] at hk0
            have hdiff_sub : (Finset.univ.filter fun k : Fin m ↦ β k ≠ α k) ⊆ S := fun k hk ↦ by
              by_contra hnot
              have := hout k hnot
              exact (Finset.mem_filter.mp hk).2 (this.2.trans this.1.symm)
            have hdiff_eq : (Finset.univ.filter fun k : Fin m ↦ β k ≠ α k) = S := by
              by_contra hneq
              have hss : (Finset.univ.filter fun k : Fin m ↦ β k ≠ α k) ⊂ S :=
                ssubset_iff_subset_ne.mpr ⟨hdiff_sub, hneq⟩
              have hlt : (Finset.univ.filter fun k : Fin m ↦ β k ≠ α k).card < r' + 1 :=
                hS_card ▸ Finset.card_lt_card hss
              exact hy_ne (ih _ hlt β α rfl)
            refine ⟨hout, fun k hk ↦ ?_⟩
            have hk' : k ∈ Finset.univ.filter fun j : Fin m ↦ β j ≠ α j := by
              rw [hdiff_eq]; exact hk
            have hba : β k ≠ α k := (Finset.mem_filter.mp hk').2
            rcases hin k hk with ⟨ha | ha, hb | hb⟩
            · exact False.elim (hba (hb.trans ha.symm))
            · exact .inl ⟨ha, hb⟩
            · exact .inr ⟨ha, hb⟩
            · exact False.elim (hba (hb.trans ha.symm))
          have hpair_zero : ∀ z : Fin m → ℂ, inner ℝ (hermProdTensor (x z)) y = 0 := fun z ↦ by
            have hz1 : 0 ≤ inner ℝ (hermProdTensor (x z)) y :=
              (mem_innerDual_hermPsdtCone_iff.mp hy) (x z)
            have hz2 : 0 ≤ inner ℝ (hermProdTensor (x (Function.update z k₀ (-z k₀)))) y :=
              (mem_innerDual_hermPsdtCone_iff.mp hy) (x (Function.update z k₀ (-z k₀)))
            have hneg : inner ℝ (hermProdTensor (x (Function.update z k₀ (-z k₀)))) y =
                - inner ℝ (hermProdTensor (x z)) y := by
              rw [Matrix.HermFrobenius.inner_eq_re_trace_mul,
                Matrix.HermFrobenius.inner_eq_re_trace_mul, ← Complex.neg_re]
              congr 1
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
                toMatrix_hermProdTensor_apply]
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun β _ ↦ ?_
              by_cases hbad : (∀ k ∉ S, α k = σ k ∧ β k = σ k) ∧
                  ∀ k ∈ S, (α k = σ k ∧ β k = τ k) ∨ (α k = τ k ∧ β k = σ k)
              · rw [← neg_mul]; congr 1
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), ← neg_mul]
                have hrest :
                    (∏ k ∈ Finset.univ.erase k₀,
                        (x (Function.update z k₀ (-z k₀)) k).ofLp (α k) *
                          star ((x (Function.update z k₀ (-z k₀)) k).ofLp (β k))) =
                      ∏ k ∈ Finset.univ.erase k₀,
                        (x z k).ofLp (α k) * star ((x z k).ofLp (β k)) :=
                  Finset.prod_congr rfl fun k hk ↦ by
                    have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
                    by_cases hkS : k ∈ S <;> simp [x, hkS, Function.update_of_ne hne]
                rw [hrest]; congr 1
                have hk_ne : σ k₀ ≠ τ k₀ := (Finset.mem_filter.mp hk₀).2
                rcases hbad.2 k₀ hk₀ with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · rw [hprod_factor _ α β k₀, hprod_factor z α β k₀]
                  simp [hk₀, ha, hb, hk_ne.symm]
                · rw [hprod_factor _ α β k₀, hprod_factor z α β k₀]
                  simp [hk₀, ha, hb, hk_ne.symm]
              · have hzero1 :
                    (∏ k : Fin m, (x z k).ofLp (α k) * star ((x z k).ofLp (β k))) *
                        y.toMatrix β α = 0 := by
                  by_contra hne; exact hbad (hsurv z α β hne)
                have hzero2 :
                    (∏ k : Fin m, (x (Function.update z k₀ (-z k₀)) k).ofLp (α k) *
                        star ((x (Function.update z k₀ (-z k₀)) k).ofLp (β k))) *
                        y.toMatrix β α = 0 := by
                  by_contra hne; exact hbad (hsurv (Function.update z k₀ (-z k₀)) α β hne)
                rw [hzero1, hzero2, neg_zero]
            linarith
          have htrace_zero : ∀ z : Fin m → ℂ,
              ((hermProdTensor (x z)).toMatrix * y.toMatrix).trace = 0 := fun z ↦ by
            have hre : ((hermProdTensor (x z)).toMatrix * y.toMatrix).trace.re = 0 := by
              rw [← Matrix.HermFrobenius.inner_eq_re_trace_mul]; exact hpair_zero z
            have him : ((hermProdTensor (x z)).toMatrix * y.toMatrix).trace.im = 0 :=
              hermTrace_product_im_eq_zero (hermProdTensor (x z)).isHermitian_toMatrix
                y.isHermitian_toMatrix
            exact Complex.ext hre him
          have hfour : (∑ s : Fin m → Fin 4, (∏ k ∈ S, fourRoots (s k)) *
              ((hermProdTensor (x fun k ↦ fourRoots (s k))).toMatrix * y.toMatrix).trace) = 0 :=
            Finset.sum_eq_zero fun s _ ↦ by rw [htrace_zero, mul_zero]
          have hfour_eval :
              (∑ s : Fin m → Fin 4, (∏ k ∈ S, fourRoots (s k)) *
                  ((hermProdTensor (x fun k ↦ fourRoots (s k))).toMatrix * y.toMatrix).trace) =
                ((4 : ℂ) ^ m) * y.toMatrix τ σ := by
            let g : TensorIdx d → TensorIdx d → Fin m → Fin 4 → ℂ := fun α β k c ↦
              if k ∈ S then
                fourRoots c * ((x (fun _ ↦ fourRoots c) k).ofLp (α k) *
                  star ((x (fun _ ↦ fourRoots c) k).ofLp (β k)))
              else (x (fun _ ↦ fourRoots c) k).ofLp (α k) *
                star ((x (fun _ ↦ fourRoots c) k).ofLp (β k))
            have hterm_s : ∀ s : Fin m → Fin 4,
                (∏ k ∈ S, fourRoots (s k)) *
                  ((hermProdTensor (x fun k ↦ fourRoots (s k))).toMatrix * y.toMatrix).trace =
                  ∑ α : TensorIdx d, ∑ β : TensorIdx d,
                    y.toMatrix β α * ∏ k : Fin m, g α β k (s k) := fun s ↦ by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
                toMatrix_hermProdTensor_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
              have hprodS : (∏ k ∈ S, fourRoots (s k)) =
                  ∏ k : Fin m, if k ∈ S then fourRoots (s k) else 1 := by
                rw [← Finset.prod_filter]
                refine Finset.prod_congr (by ext k; simp) fun _ _ ↦ rfl
              calc (∏ k ∈ S, fourRoots (s k)) *
                    ((∏ k : Fin m, (x (fun k ↦ fourRoots (s k)) k).ofLp (α k) *
                      star ((x (fun k ↦ fourRoots (s k)) k).ofLp (β k))) * y.toMatrix β α)
                _ = y.toMatrix β α *
                      ((∏ k : Fin m, if k ∈ S then fourRoots (s k) else 1) *
                        ∏ k : Fin m, (x (fun k ↦ fourRoots (s k)) k).ofLp (α k) *
                          star ((x (fun k ↦ fourRoots (s k)) k).ofLp (β k))) := by
                    rw [hprodS]; ring
                _ = y.toMatrix β α * ∏ k : Fin m, g α β k (s k) := by
                    rw [← Finset.prod_mul_distrib]
                    congr 1
                    refine Finset.prod_congr rfl fun k _ ↦ ?_
                    by_cases hkS : k ∈ S <;> simp [g, x, hkS]
            simp_rw [hterm_s]
            rw [Finset.sum_comm]
            have hswap : (∑ α : TensorIdx d, ∑ s : Fin m → Fin 4, ∑ β : TensorIdx d,
                  y.toMatrix β α * ∏ k : Fin m, g α β k (s k)) =
                ∑ α : TensorIdx d, ∑ β : TensorIdx d,
                  y.toMatrix β α * ∑ s : Fin m → Fin 4, ∏ k : Fin m, g α β k (s k) := by
              refine Finset.sum_congr rfl fun α _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun β _ ↦ (Finset.mul_sum _ _ _).symm
            rw [hswap]
            have hinner_sum : ∀ α β : TensorIdx d,
                (∑ s : Fin m → Fin 4, ∏ k : Fin m, g α β k (s k)) =
                  ∏ k : Fin m, ∑ c : Fin 4, g α β k c := fun α β ↦
              (Fintype.prod_sum fun k c ↦ g α β k c).symm
            simp_rw [hinner_sum]
            have hk_sum : ∀ α β : TensorIdx d, ∀ k : Fin m,
                (∑ c : Fin 4, g α β k c) = if α k = σ k ∧ β k = τ k then 4 else 0 := by
              intro α β k
              let u₁ : ℂ := if α k = σ k then 1 else 0
              let u₂ : ℂ := if α k = τ k then 1 else 0
              let v₁ : ℂ := if β k = σ k then 1 else 0
              let v₂ : ℂ := if β k = τ k then 1 else 0
              by_cases hkS : k ∈ S
              · have hgc : ∀ c : Fin 4, g α β k c =
                    fourRoots c * (u₁ + fourRoots c * u₂) * (v₁ + star (fourRoots c) * v₂) :=
                  fun c ↦ by
                    simp only [g, hkS, ↓reduceIte, x, WithLp.ofLp_add, WithLp.ofLp_smul,
                      Pi.add_apply, Pi.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_apply,
                      star_add, star_mul, apply_ite star, star_one, star_zero, u₁, u₂, v₁, v₂]
                    ring
                simp_rw [hgc, sum_fourRoots_weighted_eq]
                by_cases h1 : α k = σ k <;> by_cases h2 : β k = τ k <;>
                  simp [u₁, v₂, h1, h2]
              · have hst : σ k = τ k := by
                  by_contra hne; exact hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
                have hgc : ∀ c : Fin 4, g α β k c = u₁ * v₁ := fun c ↦ by
                  simp only [g, hkS, ↓reduceIte, x, PiLp.ofLp_single, Pi.single_apply,
                    apply_ite star, star_one, star_zero, u₁, v₁]
                simp_rw [hgc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                by_cases h1 : α k = σ k <;> by_cases h2 : β k = τ k <;>
                  simp [u₁, v₁, ← hst, h1, h2]
            have hmode : ∀ α β : TensorIdx d,
                y.toMatrix β α * ∏ k : Fin m, ∑ c : Fin 4, g α β k c =
                  if α = σ ∧ β = τ then ((4 : ℂ) ^ m) * y.toMatrix τ σ else 0 := by
              intro α β
              simp_rw [hk_sum α β]
              by_cases hab : α = σ ∧ β = τ
              · rcases hab with ⟨rfl, rfl⟩
                simp [mul_comm]
              · have hex : ∃ k, ¬(α k = σ k ∧ β k = τ k) := by
                  by_contra! hall
                  exact hab ⟨funext fun k ↦ (hall k).1, funext fun k ↦ (hall k).2⟩
                obtain ⟨k, hk⟩ := hex
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab,
                  Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right_iff.mpr
                    fun h ↦ False.elim (hk h)), mul_zero]
            simp_rw [hmode]
            rw [Finset.sum_eq_single σ]
            · rw [Finset.sum_eq_single τ]
              · simp
              · intro β _ hβ; simp [hβ]
              · intro hmem; exact False.elim (hmem (Finset.mem_univ τ))
            · intro α _ hα
              refine Finset.sum_eq_zero fun β _ ↦ ?_
              simp [hα]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ σ))
          have hpow0 : ((4 : ℂ) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
          have hy_ts : y.toMatrix τ σ = 0 :=
            mul_left_cancel₀ hpow0 (by rw [← hfour_eval, hfour, mul_zero])
          have hy_st := congrFun (congrFun y.isHermitian_toMatrix.eq σ) τ
          simp only [Matrix.conjTranspose_apply, hy_ts, star_zero] at hy_st
          exact hy_st.symm
    exact Matrix.HermFrobenius.ext fun σ τ ↦ hstrong _ σ τ rfl
  · push Not at hd
    rcases hd with ⟨k₀, hk₀⟩
    have : IsEmpty (Fin (d k₀)) := ⟨fun i ↦ absurd i.isLt (by omega)⟩
    have : IsEmpty (TensorIdx d) := ⟨fun σ ↦ IsEmpty.false (σ k₀)⟩
    exact Subsingleton.elim y 0

/-- The identity matrix `hermId d` lies in the topological interior of `hermPsdtCone d`. -/
theorem hermId_mem_interior_hermPsdtCone {m : ℕ} (d : Fin m → ℕ) :
    hermId d ∈ interior (hermPsdtCone d : Set (HermTensorSpace d)) := by
  rw [ProperCone.mem_interior_iff_forall_innerDual_pos]
  intro y hy hy0
  by_contra hle
  push Not at hle
  exact hy0 (eq_zero_of_mem_innerDual_hermPsdtCone_trace_le_zero hy hle)

/-- When all subsystem dimensions are positive, `maximallyMixedState d` lies in the interior
of `hermPsdtCone d`. -/
theorem maximallyMixedState_mem_interior_hermPsdtCone {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ k, 0 < d k) :
    maximallyMixedState d ∈ interior (hermPsdtCone d : Set (HermTensorSpace d)) := by
  have hpos : (0 : ℝ) < (ambientDim d : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (ambientDim_pos hd))
  let e : HermTensorSpace d ≃ₜ HermTensorSpace d :=
    Homeomorph.smulOfNeZero ((ambientDim d : ℝ)⁻¹) hpos.ne'
  have him : e '' (hermPsdtCone d : Set (HermTensorSpace d)) ⊆ (hermPsdtCone d : Set _) := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hermPsdtCone d).smul_mem hw hpos.le
  rw [maximallyMixedState_eq_smul_hermId]
  exact interior_mono him (by rw [← e.image_interior]; exact ⟨hermId d,
    hermId_mem_interior_hermPsdtCone d, rfl⟩)

/-- `hermPsdtCone d` is always solid in `HermTensorSpace d`. -/
theorem isSolid_hermPsdtCone {m : ℕ} (d : Fin m → ℕ) : (hermPsdtCone d).IsSolid :=
  ⟨hermId d, hermId_mem_interior_hermPsdtCone d⟩

/-- `hermPsdtCone d` is always regular (both salient and solid) in `HermTensorSpace d`. -/
theorem isRegular_hermPsdtCone {m : ℕ} (d : Fin m → ℕ) : (hermPsdtCone d).IsRegular :=
  ⟨isSalient_hermPsdtCone d, isSolid_hermPsdtCone d⟩

/-- Complex Hermitian rank-one product tensors linearly span all of `HermTensorSpace d` over `ℝ`.
-/
theorem span_range_hermProdTensor_eq_top {m : ℕ} (d : Fin m → ℕ) :
    Submodule.span ℝ (Set.range (hermProdTensor (d := d))) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← (isSolid_hermPsdtCone d).span_eq_top, Submodule.span_le]
  intro w hw
  rw [SetLike.mem_coe, mem_hermPsdtCone_iff] at hw
  exact PointedCone.hull_le_span ℝ _ hw

/-! ### Extreme rays and dual-cone representation -/

/-- A nonzero element `y ∈ K` spans an extreme ray of a cone `K` if any decomposition
`a + b = y` with `a, b ∈ K` forces `a` and `b` to be nonnegative scalar multiples of `y`. -/
@[expose] def IsExtremeRay {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E]
    (K : ProperCone ℝ E) (y : E) : Prop :=
  y ≠ 0 ∧ y ∈ K ∧
    ∀ a b : E, a ∈ K → b ∈ K → a + b = y → ∃ α ≥ (0 : ℝ), ∃ β ≥ (0 : ℝ), a = α • y ∧ b = β • y

lemma isExtremeRay_def {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [Module ℝ E]
    (K : ProperCone ℝ E) (y : E) :
    IsExtremeRay K y = (y ≠ 0 ∧ y ∈ K ∧
      ∀ a b : E, a ∈ K → b ∈ K → a + b = y → ∃ α ≥ (0 : ℝ), ∃ β ≥ (0 : ℝ), a = α • y ∧ b = β • y) :=
  by rfl

/-- Characterization of `Papers.arxiv_2511_05258.IsExtremeRay`. -/
@[simp, grind =] lemma isExtremeRay_iff {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [Module ℝ E] (K : ProperCone ℝ E) (y : E) :
    IsExtremeRay K y ↔ y ≠ 0 ∧ y ∈ K ∧
      ∀ a b : E, a ∈ K → b ∈ K → a + b = y →
        ∃ α ≥ (0 : ℝ), ∃ β ≥ (0 : ℝ), a = α • y ∧ b = β • y := by exact .rfl

/-- A real product tensor `realProdTensor x` vanishes iff at least one factor `x k` is zero. -/
theorem realProdTensor_eq_zero_iff {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℝ (Fin (d k))) :
    realProdTensor x = 0 ↔ ∃ k, x k = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨k₀, hk₀⟩ ↦ ?_⟩
  · by_contra! hne
    rcases realProdTensor_eq_norm_smul x with ⟨hex, _⟩ | ⟨y, hy, hxy⟩
    · rcases hex with ⟨k, hk⟩; exact hne k hk
    · have htr := congrArg (fun M : RealTensorSpace d ↦ M.toMatrix.trace) h0
      rw [hxy, map_smul, Matrix.trace_smul, trace_toMatrix_realProdTensor, map_zero,
        Matrix.trace_zero, smul_eq_mul] at htr
      have hy1 : (∏ k : Fin m, ‖y k‖ ^ 2) = 1 :=
        Finset.prod_eq_one fun k _ ↦ by simp [hy k]
      rw [hy1, mul_one, Finset.prod_eq_zero_iff] at htr
      rcases htr with ⟨k, _, hk⟩
      have hn : ‖x k‖ = 0 := by simpa using hk
      exact hne k (norm_eq_zero.mp hn)
  · ext σ τ
    simp only [toMatrix_realProdTensor_apply, map_zero, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])

/-- A complex product tensor `hermProdTensor x` vanishes iff at least one factor `x k` is zero. -/
theorem hermProdTensor_eq_zero_iff {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℂ (Fin (d k))) :
    hermProdTensor x = 0 ↔ ∃ k, x k = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨k₀, hk₀⟩ ↦ ?_⟩
  · by_contra! hne
    rcases hermProdTensor_eq_norm_smul x with ⟨hex, _⟩ | ⟨y, hy, hxy⟩
    · rcases hex with ⟨k, hk⟩; exact hne k hk
    · have htr := congrArg (fun M : HermTensorSpace d ↦ (M.toMatrix.trace).re) h0
      rw [hxy, map_smul, Matrix.trace_smul, trace_toMatrix_hermProdTensor, map_zero,
        Matrix.trace_zero, Complex.zero_re, Complex.real_smul] at htr
      have hpr : (∏ k : Fin m, ((‖y k‖ ^ 2 : ℝ) : ℂ)) = 1 :=
        Finset.prod_eq_one fun k _ ↦ by simp [hy k]
      rw [hpr, mul_one, Complex.ofReal_re, Finset.prod_eq_zero_iff] at htr
      rcases htr with ⟨k, _, hk⟩
      have hn : ‖x k‖ = 0 := by simpa using hk
      exact hne k (norm_eq_zero.mp hn)
  · ext σ τ
    simp only [toMatrix_hermProdTensor_apply, map_zero, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])

private lemma quadForm_eq_zero_of_re_eq_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {u : n → 𝕜}
    (hre : RCLike.re (star u ⬝ᵥ A.mulVec u) = 0) : star u ⬝ᵥ A.mulVec u = 0 := by
  have hst : starRingEnd 𝕜 (star u ⬝ᵥ A.mulVec u) = star u ⬝ᵥ A.mulVec u := by
    simpa only [RCLike.star_def] using hA.star_dotProduct_mulVec_comm u u
  rw [← RCLike.conj_eq_iff_re.mp hst, hre, RCLike.ofReal_zero]

private lemma posSemidef_add_eq_vecMulVec_self_star {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    {A B : Matrix n n 𝕜} {v : n → 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : A + B = Matrix.vecMulVec v (star v))
    (horth_mul : ∀ u : n → 𝕜, star u ⬝ᵥ A.mulVec u = 0 → A.mulVec u = 0) :
    ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ A = (α : 𝕜) • Matrix.vecMulVec v (star v) := by
  classical
  by_cases hv : v = 0
  · refine ⟨0, le_rfl, zero_le_one, ?_⟩
    subst hv
    simp only [RCLike.ofReal_zero, star_zero, Matrix.vecMulVec_zero, zero_smul]
    have hAB0 : A + B = 0 := by simpa only [star_zero, Matrix.vecMulVec_zero] using hAB
    have hA0 : ∀ j : n, A.mulVec (Pi.single j 1) = 0 := fun j ↦ by
      refine horth_mul (Pi.single j 1) ?_
      have h1 : 0 ≤ RCLike.re (star (Pi.single j 1) ⬝ᵥ A.mulVec (Pi.single j 1)) :=
        (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (Pi.single j 1))).1
      have h2 : 0 ≤ RCLike.re (star (Pi.single j 1) ⬝ᵥ B.mulVec (Pi.single j 1)) :=
        (RCLike.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg (Pi.single j 1))).1
      have hsum :
          RCLike.re (star (Pi.single j 1) ⬝ᵥ A.mulVec (Pi.single j 1)) +
            RCLike.re (star (Pi.single j 1) ⬝ᵥ B.mulVec (Pi.single j 1)) = 0 := by
        rw [← map_add, ← dotProduct_add, ← Matrix.add_mulVec, hAB0, Matrix.zero_mulVec,
          dotProduct_zero, map_zero]
      exact quadForm_eq_zero_of_re_eq_zero hA.isHermitian (by linarith)
    ext i j
    have hij := congrFun (hA0 j) i
    simpa [Matrix.mulVec_single, mul_one] using hij
  · let nv : 𝕜 := star v ⬝ᵥ v
    have hnv_re : 0 < RCLike.re nv := by
      have hne : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
      obtain ⟨i₀, hi₀⟩ := hne
      have hre : RCLike.re nv = ∑ i : n, ‖v i‖ ^ 2 := by
        simp only [nv, dotProduct, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      rw [hre]
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
    have hnv : nv ≠ 0 := fun h ↦ by simp [h] at hnv_re
    have horth_u : ∀ w : n → 𝕜, A.mulVec (w - ((star v ⬝ᵥ w) / nv) • v) = 0 := fun w ↦ by
      let c : 𝕜 := (star v ⬝ᵥ w) / nv
      let u : n → 𝕜 := w - c • v
      have hvu : star v ⬝ᵥ u = 0 := by
        simp only [u, dotProduct_sub, dotProduct_smul, smul_eq_mul, c, nv]
        rw [div_mul_cancel₀ _ hnv, sub_self]
      have huv : star u ⬝ᵥ v = 0 := by
        have hst := congrArg star hvu
        rw [star_zero] at hst
        simp only [dotProduct, star_sum, star_mul] at hst
        simpa [dotProduct, mul_comm] using hst
      have hRu : star u ⬝ᵥ (Matrix.vecMulVec v (star v)).mulVec u = 0 := by
        have hm : (Matrix.vecMulVec v (star v)).mulVec u = (star v ⬝ᵥ u) • v := by
          ext i
          simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply,
            smul_eq_mul, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hm, hvu, zero_smul, dotProduct_zero]
      have hsum :
          RCLike.re (star u ⬝ᵥ A.mulVec u) + RCLike.re (star u ⬝ᵥ B.mulVec u) = 0 := by
        rw [← map_add, ← dotProduct_add, ← Matrix.add_mulVec, hAB, hRu, map_zero]
      have h1 : 0 ≤ RCLike.re (star u ⬝ᵥ A.mulVec u) :=
        (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg u)).1
      have h2 : 0 ≤ RCLike.re (star u ⬝ᵥ B.mulVec u) :=
        (RCLike.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg u)).1
      exact horth_mul u (quadForm_eq_zero_of_re_eq_zero hA.isHermitian (by linarith))
    let z : n → 𝕜 := nv⁻¹ • (A.mulVec v)
    have hAz : A = Matrix.vecMulVec z (star v) := by
      ext i j
      have h1 : A.mulVec (Pi.single j (1 : 𝕜)) i = A i j := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j] <;> simp +contextual
      have h2 : star v ⬝ᵥ Pi.single j (1 : 𝕜) = star (v j) := by
        rw [dotProduct, Finset.sum_eq_single j] <;> simp +contextual
      have hw := congrFun (horth_u (Pi.single j 1)) i
      rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Matrix.mulVec_smul,
        Pi.smul_apply, smul_eq_mul, h1, h2] at hw
      simp only [Matrix.vecMulVec_apply, Pi.star_apply, z, Pi.smul_apply, smul_eq_mul]
      rw [hw, div_eq_mul_inv]
      ring
    have hAz' : A = Matrix.vecMulVec v (star z) := by
      calc A = A.conjTranspose := hA.isHermitian.eq.symm
        _ = (Matrix.vecMulVec z (star v)).conjTranspose := by rw [hAz]
        _ = Matrix.vecMulVec (star (star v)) (star z) := by
          ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
        _ = Matrix.vecMulVec v (star z) := by simp
    let c : 𝕜 := (star z ⬝ᵥ v) / nv
    have hzv : z = c • v := by
      ext i
      have hi := congrFun (congrArg (fun M : Matrix n n 𝕜 ↦ M.mulVec v) hAz) i
      have hi' := congrFun (congrArg (fun M : Matrix n n 𝕜 ↦ M.mulVec v) hAz') i
      have hL : ((Matrix.vecMulVec z (star v)).mulVec v) i = z i * nv := by
        simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, nv, dotProduct,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hR : ((Matrix.vecMulVec v (star z)).mulVec v) i = v i * (star z ⬝ᵥ v) := by
        simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, dotProduct,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hL] at hi
      rw [hR] at hi'
      have heq := hi.symm.trans hi'
      rw [Pi.smul_apply, smul_eq_mul]
      calc z i = (z i * nv) / nv := (mul_div_cancel_right₀ _ hnv).symm
        _ = (v i * (star z ⬝ᵥ v)) / nv := by rw [← heq]
        _ = c * v i := by simp only [c]; ring
    have hAc : A = c • Matrix.vecMulVec v (star v) := by
      rw [hAz, hzv]
      ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
    have hc_real : c = (RCLike.re c : 𝕜) := by
      have hconj : star c • Matrix.vecMulVec v (star v) = c • Matrix.vecMulVec v (star v) := by
        calc star c • Matrix.vecMulVec v (star v)
            = (c • Matrix.vecMulVec v (star v)).conjTranspose := by
              ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_mul,
                mul_comm, mul_left_comm, mul_assoc]
          _ = A.conjTranspose := by rw [hAc]
          _ = A := hA.isHermitian.eq
          _ = c • Matrix.vecMulVec v (star v) := hAc
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
      have hi₀' : v i₀ ≠ 0 := by simpa only [Pi.zero_apply] using hi₀
      have hR0 : (Matrix.vecMulVec v (star v)) i₀ i₀ ≠ 0 := by
        simp [Matrix.vecMulVec_apply, mul_eq_zero, hi₀']
      have hent := congrFun (congrFun hconj i₀) i₀
      simp only [Matrix.smul_apply, smul_eq_mul] at hent
      have hceq : star c = c := mul_right_cancel₀ hR0 hent
      exact (RCLike.conj_eq_iff_re.mp hceq).symm
    let α : ℝ := RCLike.re c
    have hAα : A = (α : 𝕜) • Matrix.vecMulVec v (star v) := by
      rw [hAc]; congr 1
    have hRnn : 0 < RCLike.re (star v ⬝ᵥ (Matrix.vecMulVec v (star v)).mulVec v) := by
      have hval : star v ⬝ᵥ (Matrix.vecMulVec v (star v)).mulVec v = nv * nv := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, nv, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hval]
      have hnv_im : RCLike.im nv = 0 := by
        simp only [nv, dotProduct, map_sum, Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [← RCLike.ofReal_pow, RCLike.ofReal_im]
      have hmul_re : RCLike.re (nv * nv) = RCLike.re nv * RCLike.re nv := by
        rw [RCLike.mul_re, hnv_im, mul_zero, sub_zero]
      rw [hmul_re]
      exact mul_pos hnv_re hnv_re
    have hα_nn : 0 ≤ α := by
      have hq := hA.dotProduct_mulVec_nonneg v
      rw [hAα, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
      have hq_re : 0 ≤ RCLike.re ((α : 𝕜) * (star v ⬝ᵥ (Matrix.vecMulVec v (star v)).mulVec v)) :=
        (RCLike.nonneg_iff.mp hq).1
      simp only [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero] at hq_re
      exact nonneg_of_mul_nonneg_left hq_re hRnn
    have hα_le : α ≤ 1 := by
      have hBα : B = ((1 - α : ℝ) : 𝕜) • Matrix.vecMulVec v (star v) := by
        have hsub : B = Matrix.vecMulVec v (star v) - A := eq_sub_of_add_eq' hAB
        rw [hsub, hAα]
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, RCLike.ofReal_sub,
          RCLike.ofReal_one]
        ring
      have hq := hB.dotProduct_mulVec_nonneg v
      rw [hBα, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hq
      have hq_re : 0 ≤ RCLike.re (((1 - α : ℝ) : 𝕜) *
          (star v ⬝ᵥ (Matrix.vecMulVec v (star v)).mulVec v)) :=
        (RCLike.nonneg_iff.mp hq).1
      simp only [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero] at hq_re
      have h1sub : 0 ≤ 1 - α := nonneg_of_mul_nonneg_left hq_re hRnn
      linarith
    exact ⟨α, hα_nn, hα_le, hAα⟩

private lemma realProdTensor_toMatrix_eq_vecMulVec {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℝ (Fin (d k))) :
    (realProdTensor x).toMatrix =
      Matrix.vecMulVec (fun σ : TensorIdx d ↦ ∏ k, (x k).ofLp (σ k))
        (star fun σ : TensorIdx d ↦ ∏ k, (x k).ofLp (σ k)) := by
  ext σ τ
  simp only [toMatrix_realProdTensor_apply, Matrix.vecMulVec_apply, star_trivial,
    Finset.prod_mul_distrib]

private lemma hermProdTensor_toMatrix_eq_vecMulVec {m : ℕ} {d : Fin m → ℕ}
    (x : ∀ k, EuclideanSpace ℂ (Fin (d k))) :
    (hermProdTensor x).toMatrix =
      Matrix.vecMulVec (fun σ : TensorIdx d ↦ ∏ k, (x k).ofLp (σ k))
        (star fun σ : TensorIdx d ↦ ∏ k, (x k).ofLp (σ k)) := by
  ext σ τ
  simp only [toMatrix_hermProdTensor_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_prod,
    ← Finset.prod_mul_distrib]

private lemma mulVec_eq_zero_of_mul_vecMulVec_eq_zero {𝕜 n : Type*} [Field 𝕜] [StarRing 𝕜]
    [Fintype n] {A : Matrix n n 𝕜} {u : n → 𝕜}
    (hmul0 : A * Matrix.vecMulVec u (star u) = 0) : A.mulVec u = 0 := by
  classical
  by_cases hu0 : u = 0
  · subst hu0; simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hu0
    ext i
    have hij := congrFun (congrFun hmul0 i) j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.zero_apply] at hij
    have hfac : (∑ k, A i k * (u k * star (u j))) = (A.mulVec u) i * star (u j) := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfac] at hij
    exact (mul_eq_zero.mp hij).resolve_right (star_ne_zero.mpr hj)

/-- Every nonzero rank-one real product tensor spans an extreme ray of `realPsdtCone d`. -/
theorem isExtremeRay_realProdTensor {m : ℕ} {d : Fin m → ℕ}
    {x : ∀ k, EuclideanSpace ℝ (Fin (d k))} (hx : ∀ k, x k ≠ 0) :
    IsExtremeRay (realPsdtCone d) (realProdTensor x) := by
  refine ⟨fun h0 ↦ ?_, realProdTensor_mem_realPsdtCone x, fun a b ha hb hab ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (realProdTensor_eq_zero_iff x).mp h0
    exact hx k hk
  · have hA : a.toMatrix.PosSemidef := realPsdtCone_le_psdCone d ha
    have hB : b.toMatrix.PosSemidef := realPsdtCone_le_psdCone d hb
    have hAB : a.toMatrix + b.toMatrix =
        Matrix.vecMulVec (fun σ : TensorIdx d ↦ ∏ k, (x k).ofLp (σ k))
          (star fun σ : TensorIdx d ↦ ∏ k, (x k).ofLp (σ k)) := by
      rw [← realProdTensor_toMatrix_eq_vecMulVec x, ← hab, map_add]
    have horth : ∀ u : TensorIdx d → ℝ, star u ⬝ᵥ a.toMatrix.mulVec u = 0 →
        a.toMatrix.mulVec u = 0 := fun u hu ↦ by
      have htr : (a.toMatrix * Matrix.vecMulVec u (star u)).trace = 0 := by
        rw [← hu]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, star_trivial, dotProduct, Matrix.mulVec]
        calc ∑ i, ∑ j, a.toMatrix i j * (u j * u i)
          _ = ∑ i, ∑ j, u i * (a.toMatrix i j * u j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ i, u i * ∑ j, a.toMatrix i j * u j :=
              Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      have hmul0 := (hA.trace_mul_eq_zero_iff (Matrix.posSemidef_vecMulVec_self_star u)).mp htr
      exact mulVec_eq_zero_of_mul_vecMulVec_eq_zero hmul0
    obtain ⟨α, hα0, hα1, haα⟩ := posSemidef_add_eq_vecMulVec_self_star hA hB hAB horth
    have ha_eq : a = α • realProdTensor x := Matrix.SymmFrobenius.toMatrix_injective (by
      rw [map_smul, haα, ← realProdTensor_toMatrix_eq_vecMulVec x]; rfl)
    have hb_eq : b = (1 - α) • realProdTensor x := by
      rw [eq_sub_of_add_eq' hab, ha_eq]; module
    exact ⟨α, hα0, 1 - α, sub_nonneg.mpr hα1, ha_eq, hb_eq⟩

/-- Every nonzero rank-one complex product tensor spans an extreme ray of `hermPsdtCone d`. -/
theorem isExtremeRay_hermProdTensor {m : ℕ} {d : Fin m → ℕ}
    {x : ∀ k, EuclideanSpace ℂ (Fin (d k))} (hx : ∀ k, x k ≠ 0) :
    IsExtremeRay (hermPsdtCone d) (hermProdTensor x) := by
  refine ⟨fun h0 ↦ ?_, hermProdTensor_mem_hermPsdtCone x, fun a b ha hb hab ↦ ?_⟩
  · obtain ⟨k, hk⟩ := (hermProdTensor_eq_zero_iff x).mp h0
    exact hx k hk
  · have hA : a.toMatrix.PosSemidef := hermPsdtCone_le_hermPsdCone d ha
    have hB : b.toMatrix.PosSemidef := hermPsdtCone_le_hermPsdCone d hb
    have hAB : a.toMatrix + b.toMatrix =
        Matrix.vecMulVec (fun σ : TensorIdx d ↦ ∏ k, (x k).ofLp (σ k))
          (star fun σ : TensorIdx d ↦ ∏ k, (x k).ofLp (σ k)) := by
      rw [← hermProdTensor_toMatrix_eq_vecMulVec x, ← hab, map_add]
    have horth : ∀ u : TensorIdx d → ℂ, star u ⬝ᵥ a.toMatrix.mulVec u = 0 →
        a.toMatrix.mulVec u = 0 := fun u hu ↦ by
      have htr : Matrix.hermTraceInner a.toMatrix (Matrix.vecMulVec u (star u)) = 0 := by
        rw [Matrix.hermTraceInner_def]
        have heq : (a.toMatrix * Matrix.vecMulVec u (star u)).trace =
            star u ⬝ᵥ a.toMatrix.mulVec u := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
            Pi.star_apply, dotProduct, Matrix.mulVec]
          calc ∑ i, ∑ j, a.toMatrix i j * (u j * star (u i))
            _ = ∑ i, ∑ j, star (u i) * (a.toMatrix i j * u j) :=
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
            _ = ∑ i, star (u i) * ∑ j, a.toMatrix i j * u j :=
                Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        rw [heq, hu, Complex.zero_re]
      have hmul0 :=
        (hA.hermTraceInner_eq_zero_iff_mul_eq_zero (Matrix.posSemidef_vecMulVec_self_star u)).mp htr
      exact mulVec_eq_zero_of_mul_vecMulVec_eq_zero hmul0
    obtain ⟨α, hα0, hα1, haα⟩ := posSemidef_add_eq_vecMulVec_self_star hA hB hAB horth
    have ha_eq : a = α • hermProdTensor x := Matrix.HermFrobenius.toMatrix_injective (by
      rw [map_smul, haα, ← hermProdTensor_toMatrix_eq_vecMulVec x]; simp)
    have hb_eq : b = (1 - α) • hermProdTensor x := by
      rw [eq_sub_of_add_eq' hab, ha_eq]; module
    exact ⟨α, hα0, 1 - α, sub_nonneg.mpr hα1, ha_eq, hb_eq⟩

private lemma exists_pos_smul_mem_gen_of_isExtremeRay {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (K : ProperCone ℝ E)
    (hK : (K : Set E) = (PointedCone.hull ℝ S : Set E)) {y : E} (hy : IsExtremeRay K y) :
    ∃ g ∈ S, ∃ c > (0 : ℝ), y = c • g := by
  classical
  rcases hy with ⟨hy0, hyK, hyext⟩
  have hyH : y ∈ PointedCone.hull ℝ S := by
    change y ∈ (K : Set E) at hyK
    rwa [hK] at hyK
  rw [PointedCone.mem_hull_set] at hyH
  rcases hyH with ⟨f, hf_sub, hf_nn, rfl⟩
  let s := f.support.filter (· ≠ 0)
  have hsum_s : f.sum (fun m r ↦ r • m) = ∑ g ∈ s, f g • g := by
    rw [Finsupp.sum, ← Finset.sum_filter_add_sum_filter_not f.support (· ≠ 0)]
    have h0 : ∑ g ∈ f.support.filter (fun z ↦ ¬z ≠ 0), f g • g = 0 :=
      Finset.sum_eq_zero fun g hg ↦ by
        have hgz : g = 0 := by simpa using (Finset.mem_filter.mp hg).2
        simp [hgz]
    rw [h0, add_zero]
  rw [hsum_s] at hy0 hyext ⊢
  have hs_ne : s.Nonempty := by
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty] at hmt
    simp [hmt] at hy0
  obtain ⟨g₀, hg₀⟩ := hs_ne
  have hg₀_mem : g₀ ∈ f.support := (Finset.mem_filter.mp hg₀).1
  have hg₀_ne : g₀ ≠ 0 := (Finset.mem_filter.mp hg₀).2
  have hfg_pos : 0 < f g₀ :=
    lt_of_le_of_ne (hf_nn g₀) (Ne.symm (Finsupp.mem_support_iff.mp hg₀_mem))
  have hsubK : ∀ g ∈ f.support, f g • g ∈ K := fun g hg ↦ by
    change f g • g ∈ (K : Set E)
    rw [hK]
    exact PointedCone.smul_mem _ (hf_nn g) (PointedCone.subset_hull (hf_sub hg))
  have ha_mem : f g₀ • g₀ ∈ K := hsubK g₀ hg₀_mem
  have hb_mem : (∑ g ∈ s.erase g₀, f g • g) ∈ K := by
    change _ ∈ (K : Set E)
    rw [hK]
    exact Submodule.sum_mem (PointedCone.hull ℝ S) fun g hg ↦ by
      change f g • g ∈ (PointedCone.hull ℝ S : Set E)
      rw [← hK]
      exact hsubK g (Finset.mem_filter.mp (Finset.mem_of_mem_erase hg)).1
  have hab : f g₀ • g₀ + ∑ g ∈ s.erase g₀, f g • g = ∑ g ∈ s, f g • g :=
    Finset.add_sum_erase s (fun g ↦ f g • g) hg₀
  obtain ⟨α, hα, _, _, ha_eq, _⟩ := hyext _ _ ha_mem hb_mem hab
  have hα_pos : 0 < α := by
    by_contra! hα0
    have hαz : α = 0 := le_antisymm hα0 hα
    rw [hαz, zero_smul] at ha_eq
    rcases smul_eq_zero.mp ha_eq with h1 | h2
    · linarith
    · exact hg₀_ne h2
  refine ⟨g₀, hf_sub hg₀_mem, f g₀ / α, div_pos hfg_pos hα_pos, ?_⟩
  calc ∑ g ∈ s, f g • g
      = α⁻¹ • (α • ∑ g ∈ s, f g • g) := by
        rw [smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
    _ = α⁻¹ • (f g₀ • g₀) := by rw [← ha_eq]
    _ = (f g₀ / α) • g₀ := by rw [smul_smul, div_eq_inv_mul, mul_comm]

/-- For `m ≥ 1`, the extreme rays of `realPsdtCone d` are precisely the nonzero rank-one real
product tensors. -/
theorem isExtremeRay_realPsdtCone_iff {m : ℕ} (hm : 0 < m) {d : Fin m → ℕ}
    {y : RealTensorSpace d} :
    IsExtremeRay (realPsdtCone d) y ↔ y ≠ 0 ∧ ∃ x, y = realProdTensor x := by
  refine ⟨fun hy ↦ ⟨hy.1, ?_⟩, fun ⟨hy0, x, hxy⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨x, rfl⟩, c, hc, rfl⟩ :=
      exists_pos_smul_mem_gen_of_isExtremeRay (realPsdtCone d) (realPsdtCone_def d) hy
    refine ⟨Function.update x ⟨0, hm⟩ (Real.sqrt c • x ⟨0, hm⟩), ?_⟩
    rw [realProdTensor_update_smul, Real.sq_sqrt hc.le]
  · subst hxy
    refine isExtremeRay_realProdTensor fun k hk ↦ hy0 ?_
    exact (realProdTensor_eq_zero_iff x).mpr ⟨k, hk⟩

/-- For `m ≥ 1`, the extreme rays of `hermPsdtCone d` are precisely the nonzero rank-one complex
Hermitian product tensors. -/
theorem isExtremeRay_hermPsdtCone_iff {m : ℕ} (hm : 0 < m) {d : Fin m → ℕ}
    {y : HermTensorSpace d} :
    IsExtremeRay (hermPsdtCone d) y ↔ y ≠ 0 ∧ ∃ x, y = hermProdTensor x := by
  refine ⟨fun hy ↦ ⟨hy.1, ?_⟩, fun ⟨hy0, x, hxy⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨x, rfl⟩, c, hc, rfl⟩ :=
      exists_pos_smul_mem_gen_of_isExtremeRay (hermPsdtCone d) (hermPsdtCone_def d) hy
    refine ⟨Function.update x ⟨0, hm⟩ (Real.sqrt c • x ⟨0, hm⟩), ?_⟩
    rw [hermProdTensor_update_smul, Real.sq_sqrt hc.le]
  · subst hxy
    refine isExtremeRay_hermProdTensor fun k hk ↦ hy0 ?_
    exact (hermProdTensor_eq_zero_iff x).mpr ⟨k, hk⟩

/-- Dual cone of `realPsdtCone d` is determined by nonnegativity on extreme rays. -/
theorem mem_innerDual_realPsdtCone_iff_isExtremeRay {m : ℕ} {d : Fin m → ℕ}
    {y : RealTensorSpace d} :
    y ∈ ProperCone.innerDual (realPsdtCone d : Set (RealTensorSpace d)) ↔
      ∀ z, IsExtremeRay (realPsdtCone d) z → 0 ≤ inner ℝ y z := by
  rw [mem_innerDual_realPsdtCone_iff]
  refine ⟨fun h z hz ↦ ?_, fun h x ↦ ?_⟩
  · rw [real_inner_comm]
    exact ProperCone.mem_innerDual.mp (mem_innerDual_realPsdtCone_iff.mpr h) hz.2.1
  · by_cases hx : ∀ k, x k ≠ 0
    · rw [real_inner_comm]
      exact h (realProdTensor x) (isExtremeRay_realProdTensor hx)
    · push Not at hx
      rcases hx with ⟨k, hk⟩
      rw [(realProdTensor_eq_zero_iff x).mpr ⟨k, hk⟩, inner_zero_left]

/-- Dual cone of `hermPsdtCone d` is determined by nonnegativity on extreme rays. -/
theorem mem_innerDual_hermPsdtCone_iff_isExtremeRay {m : ℕ} {d : Fin m → ℕ}
    {y : HermTensorSpace d} :
    y ∈ ProperCone.innerDual (hermPsdtCone d : Set (HermTensorSpace d)) ↔
      ∀ z, IsExtremeRay (hermPsdtCone d) z → 0 ≤ inner ℝ y z := by
  rw [mem_innerDual_hermPsdtCone_iff]
  refine ⟨fun h z hz ↦ ?_, fun h x ↦ ?_⟩
  · rw [real_inner_comm]
    exact ProperCone.mem_innerDual.mp (mem_innerDual_hermPsdtCone_iff.mpr h) hz.2.1
  · by_cases hx : ∀ k, x k ≠ 0
    · rw [real_inner_comm]
      exact h (hermProdTensor x) (isExtremeRay_hermProdTensor hx)
    · push Not at hx
      rcases hx with ⟨k, hk⟩
      rw [(hermProdTensor_eq_zero_iff x).mpr ⟨k, hk⟩, inner_zero_left]

attribute [nolint defsWithUnderscore] IsExtremeRay

end Papers.arxiv_2511_05258
