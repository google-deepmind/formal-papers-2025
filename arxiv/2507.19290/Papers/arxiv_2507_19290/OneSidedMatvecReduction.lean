module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza
   Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson, "Query Efficient
   Structured Matrix Learning", arXiv:2507.19290 (v2), https://arxiv.org/abs/2507.19290.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19290.GaussianAntiConcentration
public import Papers.arxiv_2507_19290.GaussianOrthonormalStep
public import Papers.arxiv_2507_19290.QueryModel

import all Papers.arxiv_2507_19290.QueryModel
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# One-Sided Adaptive Matvec Reduction on Rank-One Gaussian Matrices

Formalizes the on-the-fly orthonormalization reduction for arbitrary measurable one-sided
`AdaptiveMatvecAlg` acting on `rankOneFirstRow g = e₀ gᵀ` (`g ~ 𝒩(0, I_n)`) from Appendix A.2
(`\label{sec:lower_onesided}`, L1065–1067 and L1117–1128) of `arXiv:2507.19290v2`:

- `one_sided_matvec_hidden_gaussian`: inductively tracks the adaptive transcript via normalized
  orthonormal projections `QMap, VMap` and scalar normal history `y : Ω' → Fin m → ℝ` determining
  `alg.evalAnswers (ω s) (rankOneFirstRow (g s))`, with an independent residual
  `h ~ 𝒩(0, I_{n - m})` satisfying `g s = QMap (ω s, y s) *ᵥ y s + VMap (ω s, y s) *ᵥ (h s).ofLp`.
- `prob_rankOneFirstRow_norm_sub_le_of_isOneSided_of_pos` and
  `prob_rankOneFirstRow_norm_sub_le_of_isOneSided`: Fubini anti-concentration upper bounds on
  `P'.real {s | ‖rankOneFirstRow (g s) - alg.run (ω s) (rankOneFirstRow (g s))‖_F ≤ ε}`.

## Source correspondence

- `main.tex` (`arXiv:2507.19290v2`):
  - On-the-fly orthogonalization note (L1065–1067): `one_sided_matvec_hidden_gaussian`.
  - Lower-bound error anti-concentration step (L1117–1128):
    `prob_rankOneFirstRow_norm_sub_le_of_isOneSided`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_19290

section OneSidedMatvecReduction

private lemma transpose_mulVec_dotProduct {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  symm
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private theorem one_sided_matvec_hidden_gaussian_aux {n m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    {Ω Out Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Out] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (alg : AdaptiveMatvecAlg n m Ω Out) (halg : alg.IsOneSided) (hm_alg : alg.IsMeasurable)
    {ω : Ω' → Ω} (hω : Measurable ω) {g : Ω' → Fin n → ℝ} (hg_meas : Measurable g)
    (hg_law : HasLaw (WithLp.toLp 2 ∘ g) (stdGaussian (EuclideanSpace ℝ (Fin n))) P')
    (hg_ind : IndepFun ω g P') :
    ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (QMap : Ω × (Fin k → ℝ) → Matrix (Fin n) (Fin k) ℝ)
        (VMap : Ω × (Fin k → ℝ) → Matrix (Fin n) (Fin (n - k)) ℝ)
        (ansMap : Ω × (Fin k → ℝ) → (Fin k → Fin n → ℝ))
        (y : Ω' → Fin k → ℝ) (H : Ω' → Matrix (Fin (n - k)) (Fin 1) ℝ),
        Measurable QMap ∧ Measurable VMap ∧ Measurable ansMap ∧
          Measurable y ∧ Measurable H ∧
          (∀ p, (QMap p).IsUnitaryCols) ∧ (∀ p, (VMap p).IsUnitaryCols) ∧
          (∀ p, (QMap p)ᵀ * VMap p = 0) ∧
          (∀ p, QMap p * (QMap p)ᵀ + VMap p * (VMap p)ᵀ = 1) ∧
          (∀ s, alg.evalPrefix (ω s) (rankOneFirstRow (g s)) k hk = ansMap (ω s, y s)) ∧
          (∀ s, g s = QMap (ω s, y s) *ᵥ y s + VMap (ω s, y s) *ᵥ fromColMat (H s)) ∧
          HasLaw H (TauCeti.Probability.stdGaussianMatrix (n - k) 1) P' ∧
          IndepFun (fun s ↦ (ω s, y s)) H P'
  | 0, hk => by
    let Q₀ : Ω × (Fin 0 → ℝ) → Matrix (Fin n) (Fin 0) ℝ := fun _ ↦ 0
    let V₀ : Ω × (Fin 0 → ℝ) → Matrix (Fin n) (Fin (n - 0)) ℝ :=
      fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (finCongr (Nat.sub_zero n).symm)
    let ans₀ : Ω × (Fin 0 → ℝ) → (Fin 0 → Fin n → ℝ) := fun _ ↦ Fin.elim0
    let y₀ : Ω' → Fin 0 → ℝ := fun _ ↦ Fin.elim0
    let H₀ : Ω' → Matrix (Fin (n - 0)) (Fin 1) ℝ :=
      fun s ↦ (toColMat (g s)).submatrix (finCongr (Nat.sub_zero n).symm) id
    have hH0_m : Measurable (fun x : Fin n → ℝ ↦
        (toColMat x).submatrix (finCongr (Nat.sub_zero n).symm) id) :=
      Matrix.measurable_iff.mpr fun _ _ ↦ Matrix.measurable_apply.comp measurable_toColMat
    refine ⟨Q₀, V₀, ans₀, y₀, H₀, measurable_const, measurable_const,
      measurable_pi_iff.mpr fun j ↦ Fin.elim0 j, measurable_pi_iff.mpr fun j ↦ Fin.elim0 j,
      hH0_m.comp hg_meas, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; rw [Matrix.isUnitaryCols_iff]; ext i _; exact Fin.elim0 i
    · intro _
      rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; simp [V₀, Matrix.mul_apply, Matrix.one_apply]
    · intro _; ext i _; exact Fin.elim0 i
    · intro _; ext i j; simp [Q₀, V₀, Matrix.one_apply]
    · intro _; rfl
    · intro s; ext i
      rw [show (Q₀ (ω s, y₀ s) *ᵥ y₀ s) = 0 from by ext _; simp [Q₀, Matrix.mulVec, dotProduct]]
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, V₀, H₀, fromColMat_def, toColMat_def,
        Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
        Matrix.replicateCol_apply]
      rw [Finset.sum_eq_single ⟨i.1, by omega⟩]
      · simp
      · intro b _ hb
        have hne : i ≠ finCongr (Nat.sub_zero n).symm b := fun h ↦
          hb (Fin.ext (by simpa using congrArg Fin.val h.symm))
        rw [show (if i = finCongr (Nat.sub_zero n).symm b then (1 : ℝ) else 0) = 0 from
          ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · exact (measurePreserving_submatrix_finCongr_stdGaussianMatrix
        (Nat.sub_zero n).symm).comp_hasLaw (hasLaw_toColMat_of_stdGaussian hg_law)
    · have hconst : Measurable (fun x : Ω ↦ (x, (Fin.elim0 : Fin 0 → ℝ))) :=
        measurable_id.prodMk measurable_const
      exact hg_ind.comp hconst hH0_m
  | k + 1, hk => by
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    obtain ⟨QMap, VMap, ansMap, y, H, hQ_m, hV_m, hans_m, hy_m, hH_m, hQ_orth, hV_orth,
        hQV, hres, heval_eq, hg_decomp, hH_law, hSH_ind⟩ :=
      one_sided_matvec_hidden_gaussian_aux hn hm alg halg hm_alg hω hg_meas hg_law hg_ind k hk'
    let S : Ω' → Ω × (Fin k → ℝ) := fun s ↦ (ω s, y s)
    have hS_m : Measurable S := hω.prodMk hy_m
    let xMap : Ω × (Fin k → ℝ) → Fin n → ℝ := fun p ↦ (alg.step ⟨k, hk⟩ p.1 (ansMap p)).2
    have hx_m : Measurable xMap :=
      measurable_snd.comp ((hm_alg.step_measurable ⟨k, hk⟩).comp (measurable_fst.prodMk hans_m))
    let r : Ω × (Fin k → ℝ) → Fin (n - k) → ℝ := fun p ↦ (VMap p)ᵀ *ᵥ xMap p
    have hr_m : Measurable r := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      simp only [r, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        (Matrix.measurable_apply.comp hV_m).mul ((measurable_pi_apply i).comp hx_m)
    let rn : Ω × (Fin k → ℝ) → ℝ := fun p ↦ Real.sqrt (r p ⬝ᵥ r p)
    have hrn_m : Measurable rn := continuous_sqrt.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp hr_m).mul ((measurable_pi_apply i).comp hr_m))
    let hnk : 1 ≤ n - k := by omega
    let wSafe : Ω × (Fin k → ℝ) → Fin (n - k) → ℝ :=
      fun p ↦ if r p = 0 then Pi.single ⟨0, hnk⟩ 1 else (rn p)⁻¹ • r p
    have hwSafe_m : Measurable wSafe := by
      have hzero : MeasurableSet {p : Ω × (Fin k → ℝ) | r p = 0} := by
        have heq : {p : Ω × (Fin k → ℝ) | r p = 0} =
            ⋂ i : Fin (n - k), (fun p ↦ r p i) ⁻¹' {0} := by
          ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
            Set.mem_singleton_iff]
          exact ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩
        rw [heq]
        exact MeasurableSet.iInter fun i ↦
          (measurableSet_singleton 0).preimage ((measurable_pi_apply i).comp hr_m)
      refine Measurable.ite hzero measurable_const (measurable_pi_iff.mpr fun i ↦ ?_)
      exact hrn_m.inv.mul ((measurable_pi_apply i).comp hr_m)
    have hwSafe_unit (p : Ω × (Fin k → ℝ)) : wSafe p ⬝ᵥ wSafe p = 1 := by
      by_cases hr0 : r p = 0
      · simp [wSafe, hr0]
      · have hpos : 0 < r p ⬝ᵥ r p := by
          have hnn : 0 ≤ r p ⬝ᵥ r p := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (r p i)
          exact lt_of_le_of_ne hnn fun h ↦ hr0 (dotProduct_self_eq_zero.mp h.symm)
        have hsq : rn p * rn p = r p ⬝ᵥ r p := Real.mul_self_sqrt hpos.le
        simp only [wSafe, hr0, ↓reduceIte, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        calc (rn p)⁻¹ * ((rn p)⁻¹ * (r p ⬝ᵥ r p))
            = ((rn p * rn p)⁻¹) * (r p ⬝ᵥ r p) := by ring
          _ = (r p ⬝ᵥ r p)⁻¹ * (r p ⬝ᵥ r p) := by rw [hsq]
          _ = 1 := inv_mul_cancel₀ hpos.ne'
    have hrn_wSafe (p : Ω × (Fin k → ℝ)) : rn p • wSafe p = r p := by
      by_cases hr0 : r p = 0
      · simp [rn, hr0]
      · have hpos : 0 < r p ⬝ᵥ r p := by
          have hnn : 0 ≤ r p ⬝ᵥ r p := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (r p i)
          exact lt_of_le_of_ne hnn fun h ↦ hr0 (dotProduct_self_eq_zero.mp h.symm)
        have hrn_pos : 0 < rn p := Real.sqrt_pos.mpr hpos
        simp [wSafe, hr0, smul_smul, mul_inv_cancel₀ hrn_pos.ne']
    have ⟨hQ'_m, hV'_m, hQ'_orth, hV'_orth, hQ'V', hres', hV_rec, hz_eq, hH'_law, hSzH'_ind⟩ :=
      gaussian_orthonormal_step (by omega : k + 1 ≤ n) hS_m hH_law hSH_ind QMap VMap
        hQ_m hV_m hQ_orth hV_orth hQV hres wSafe hwSafe_m hwSafe_unit
    let W := fun a ↦ Matrix.householderComplement hnk (Matrix.replicateCol (Fin 1) (wSafe a))
    let U := fun a ↦ Matrix.concatOrthonormalCols hnk (Matrix.replicateCol (Fin 1) (wSafe a)) (W a)
    let Hrot : Ω' → Matrix (Fin (n - k)) (Fin 1) ℝ := fun s ↦ (U (S s))ᵀ * H s
    let z : Ω' → ℝ := fun s ↦ Hrot s ⟨0, hnk⟩ 0
    let H' : Ω' → Matrix (Fin (n - (k + 1))) (Fin 1) ℝ :=
      fun s ↦ (Hrot s).submatrix (fun i ↦ ⟨1 + i.1, by omega⟩) id
    have hz_eq' (s : Ω') : z s = wSafe (S s) ⬝ᵥ fromColMat (H s) := hz_eq s
    have hV_rec' (s : Ω') : VMap (S s) *ᵥ fromColMat (H s) =
        z s • (VMap (S s) *ᵥ wSafe (S s)) +
          ((VMap (S s) * W (S s)).submatrix id
            (finCongr (by omega : n - (k + 1) = (n - k) - 1))) *ᵥ fromColMat (H' s) :=
      hV_rec s
    have hSzH'_ind' : IndepFun (fun s ↦ (S s, z s)) H' P' := hSzH'_ind
    have hW_m : Measurable W := by
      have hcomp : W = fun a ↦ (VMap a)ᵀ * (VMap a * W a) := by
        funext a
        have hVtV : (VMap a)ᵀ * VMap a = 1 := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.isUnitaryCols_iff.mp (hV_orth a)
        rw [← Matrix.mul_assoc, hVtV, Matrix.one_mul]
      have hVW_m : Measurable (fun a ↦ VMap a * W a) := by
        let e := finCongr (by omega : n - (k + 1) = (n - k) - 1)
        rw [Matrix.measurable_iff]
        intro i j
        have hfun : (fun a ↦ (VMap a * W a) i j) =
            fun a ↦ ((VMap a * W a).submatrix id e) i (e.symm j) := by
          funext a; simp only [Matrix.submatrix_apply, id_eq, Equiv.apply_symm_apply]
        rw [hfun]
        exact (Matrix.measurable_apply (i := i) (j := e.symm j)).comp hV'_m
      rw [hcomp]
      exact TauCeti.measurable_matrix_mul.comp ((Matrix.measurable_iff.mpr fun i j ↦
        (Matrix.measurable_apply (i := j) (j := i)).comp hV_m).prodMk hVW_m)
    have hU_m : Measurable U := by
      rw [Matrix.measurable_iff]
      intro i j
      by_cases hj : j.1 < 1
      · simp only [U, Matrix.concatOrthonormalCols_apply, hj, ↓reduceDIte,
          Matrix.replicateCol_apply]
        exact (measurable_pi_apply i).comp hwSafe_m
      · simp only [U, Matrix.concatOrthonormalCols_apply, hj, ↓reduceDIte]
        exact Matrix.measurable_apply.comp hW_m
    have hHrot_m : Measurable Hrot :=
      TauCeti.measurable_matrix_mul.comp ((Matrix.measurable_iff.mpr fun i j ↦
        ((Matrix.measurable_apply (i := j) (j := i)).comp hU_m).comp hS_m).prodMk hH_m)
    have hz_m : Measurable z := Matrix.measurable_apply.comp hHrot_m
    have hH'_m : Measurable H' := Matrix.measurable_iff.mpr fun i j ↦ by
      simp only [H', Matrix.submatrix_apply, id_eq]
      exact (Matrix.measurable_apply (i := ⟨1 + i.1, by omega⟩) (j := j)).comp hHrot_m
    let back : Ω × (Fin (k + 1) → ℝ) → Ω × (Fin k → ℝ) := fun p ↦ (p.1, fun j ↦ p.2 j.castSucc)
    have hback_m : Measurable back := measurable_fst.prodMk
      (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.castSucc).comp measurable_snd)
    let QMap' := fun p ↦ Matrix.snocCol (QMap (back p)) (VMap (back p) *ᵥ wSafe (back p))
    let VMap' := fun p ↦
      (VMap (back p) * W (back p)).submatrix id
        (finCongr (by omega : n - (k + 1) = (n - k) - 1))
    let nextAns : Ω × (Fin (k + 1) → ℝ) → Fin n → ℝ := fun p ↦
      (((QMap (back p) *ᵥ (back p).2) ⬝ᵥ xMap (back p)) +
        rn (back p) * p.2 (Fin.last k)) • Pi.single ⟨0, hn⟩ (1 : ℝ)
    let ansMap' : Ω × (Fin (k + 1) → ℝ) → Fin (k + 1) → Fin n → ℝ := fun p ↦
      @Fin.snoc k (fun _ ↦ Fin n → ℝ) (ansMap (back p)) (nextAns p)
    have hnext_m : Measurable nextAns := by
      have hq_dot_m : Measurable (fun p : Ω × (Fin k → ℝ) ↦
          (QMap p *ᵥ p.2) ⬝ᵥ xMap p) := by
        simp only [dotProduct, Matrix.mulVec]
        exact Finset.measurable_sum Finset.univ fun i _ ↦
          (Finset.measurable_sum Finset.univ fun j _ ↦
            (Matrix.measurable_apply.comp hQ_m).mul
              ((measurable_pi_apply j).comp measurable_snd)).mul
            ((measurable_pi_apply i).comp hx_m)
      have hscal_m : Measurable (fun p : Ω × (Fin (k + 1) → ℝ) ↦
          ((QMap (back p) *ᵥ (back p).2) ⬝ᵥ xMap (back p)) +
            rn (back p) * p.2 (Fin.last k)) :=
        (hq_dot_m.comp hback_m).add
          ((hrn_m.comp hback_m).mul ((measurable_pi_apply (Fin.last k)).comp measurable_snd))
      exact measurable_pi_iff.mpr fun i ↦ hscal_m.mul measurable_const
    have hans'_m : Measurable ansMap' := by
      refine measurable_pi_iff.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [ansMap', Fin.snoc_last]; exact hnext_m
      · simp only [ansMap', Fin.snoc_castSucc]
        exact (measurable_pi_apply i).comp (hans_m.comp hback_m)
    let y' : Ω' → Fin (k + 1) → ℝ := fun s ↦ @Fin.snoc k (fun _ ↦ ℝ) (y s) (z s)
    have hy'_m : Measurable y' := by
      refine measurable_pi_iff.mpr fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [y', Fin.snoc_last]; exact hz_m
      · simp only [y', Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp hy_m
    have hback_S (s : Ω') : back (ω s, y' s) = S s :=
      Prod.ext rfl (funext fun j ↦ by simp [back, y', S, Fin.snoc_castSucc])
    have hlast_y' (s : Ω') : y' s (Fin.last k) = z s := by simp [y', Fin.snoc_last]
    refine ⟨QMap', VMap', ansMap', y', H', hQ'_m.comp hback_m, hV'_m.comp hback_m, hans'_m,
      hy'_m, hH'_m, fun p ↦ hQ'_orth (back p), fun p ↦ hV'_orth (back p),
      fun p ↦ hQ'V' (back p), fun p ↦ hres' (back p), ?_, ?_, hH'_law, ?_⟩
    · intro s
      ext j i
      cases j using Fin.lastCases with
      | last =>
        rw [alg.evalPrefix_last (ω s) (rankOneFirstRow (g s)) hk]
        simp only [ansMap', Fin.snoc_last, heval_eq s]
        have hside : (alg.step ⟨k, hk⟩ (ω s) (ansMap (S s))).1 = false :=
          halg ⟨k, hk⟩ (ω s) (ansMap (S s))
        rw [hside, matvecSide_false, rankOneFirstRow_mulVec hn]
        have hgdot : g s ⬝ᵥ xMap (S s) =
            ((QMap (S s) *ᵥ y s) ⬝ᵥ xMap (S s)) + rn (S s) * z s := by
          calc g s ⬝ᵥ xMap (S s)
              = (QMap (S s) *ᵥ y s + VMap (S s) *ᵥ fromColMat (H s)) ⬝ᵥ xMap (S s) := by
                rw [hg_decomp s]
            _ = (QMap (S s) *ᵥ y s) ⬝ᵥ xMap (S s) +
                  (VMap (S s) *ᵥ fromColMat (H s)) ⬝ᵥ xMap (S s) := add_dotProduct _ _ _
            _ = (QMap (S s) *ᵥ y s) ⬝ᵥ xMap (S s) +
                  fromColMat (H s) ⬝ᵥ (rn (S s) • wSafe (S s)) := by
                rw [dotProduct_comm (VMap (S s) *ᵥ fromColMat (H s)),
                  ← transpose_mulVec_dotProduct, dotProduct_comm _ (fromColMat (H s)),
                  hrn_wSafe (S s)]
            _ = (QMap (S s) *ᵥ y s) ⬝ᵥ xMap (S s) + rn (S s) * z s := by
                rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (fromColMat (H s)), ← hz_eq' s]
        change ((g s ⬝ᵥ xMap (S s)) • Pi.single ⟨0, hn⟩ (1 : ℝ)) i = nextAns (ω s, y' s) i
        simp only [nextAns, hback_S s, hlast_y' s]
        rw [hgdot]
      | cast j' =>
        rw [alg.evalPrefix_castSucc (ω s) (rankOneFirstRow (g s)) hk j', heval_eq s]
        simp [ansMap', hback_S s, S]
    · intro s
      have hQsplit : QMap' (ω s, y' s) *ᵥ y' s =
          QMap (S s) *ᵥ y s + z s • (VMap (S s) *ᵥ wSafe (S s)) := by
        simp only [QMap', hback_S s]
        ext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Matrix.snocCol_apply_castSucc,
          Matrix.snocCol_apply_last, y', Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, mul_comm (z s)]
      calc g s = QMap (S s) *ᵥ y s + VMap (S s) *ᵥ fromColMat (H s) := hg_decomp s
        _ = QMap (S s) *ᵥ y s +
              (z s • (VMap (S s) *ᵥ wSafe (S s)) + VMap' (ω s, y' s) *ᵥ fromColMat (H' s)) := by
            simp only [VMap', hback_S s]; exact congrArg (QMap (S s) *ᵥ y s + ·) (hV_rec' s)
        _ = QMap' (ω s, y' s) *ᵥ y' s + VMap' (ω s, y' s) *ᵥ fromColMat (H' s) := by
            rw [hQsplit, add_assoc]
    · let pack : (Ω × (Fin k → ℝ)) × ℝ → Ω × (Fin (k + 1) → ℝ) :=
        fun pr ↦ (pr.1.1, @Fin.snoc k (fun _ ↦ ℝ) pr.1.2 pr.2)
      have hpack_m : Measurable pack := by
        refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun j ↦ ?_)
        cases j using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact measurable_snd
        | cast j' =>
          simp only [Fin.snoc_castSucc]
          exact (measurable_pi_apply j').comp (measurable_snd.comp measurable_fst)
      have hfst : (fun s ↦ (ω s, y' s)) = pack ∘ fun s ↦ (S s, z s) := rfl
      rw [hfst]
      exact hSzH'_ind'.comp hpack_m measurable_id

/-- **On-the-fly orthonormalization reduction** for any measurable one-sided `AdaptiveMatvecAlg`
acting on `rankOneFirstRow g = e₀ gᵀ` (`0 < n`, `m ≤ n`): produces a scalar standard normal
transcript `y : Ω' → Fin m → ℝ`, measurable `QMap, VMap, ansMap`, and an independent residual
`h ~ 𝒩(0, I_{n - m})` satisfying `alg.evalAnswers (ω s) (rankOneFirstRow (g s)) = ansMap (ω s, y s)`
and `g s = QMap (ω s, y s) *ᵥ y s + VMap (ω s, y s) *ᵥ (h s).ofLp`. -/
theorem one_sided_matvec_hidden_gaussian {n m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    {Ω Out Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Out] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    (alg : AdaptiveMatvecAlg n m Ω Out) (halg : alg.IsOneSided) (hm_alg : alg.IsMeasurable)
    {ω : Ω' → Ω} (hω : Measurable ω) {g : Ω' → Fin n → ℝ} (hg_meas : Measurable g)
    (hg_law : HasLaw (WithLp.toLp 2 ∘ g) (stdGaussian (EuclideanSpace ℝ (Fin n))) P')
    (hg_ind : IndepFun ω g P') :
    ∃ (QMap : Ω × (Fin m → ℝ) → Matrix (Fin n) (Fin m) ℝ)
      (VMap : Ω × (Fin m → ℝ) → Matrix (Fin n) (Fin (n - m)) ℝ)
      (ansMap : Ω × (Fin m → ℝ) → (Fin m → Fin n → ℝ))
      (y : Ω' → Fin m → ℝ) (h : Ω' → EuclideanSpace ℝ (Fin (n - m))),
      Measurable QMap ∧ Measurable VMap ∧ Measurable ansMap ∧ Measurable y ∧
        (∀ p, (QMap p).IsUnitaryCols) ∧ (∀ p, (VMap p).IsUnitaryCols) ∧
        (∀ p, (QMap p)ᵀ * VMap p = 0) ∧
        (∀ p, QMap p * (QMap p)ᵀ + VMap p * (VMap p)ᵀ = 1) ∧
        (∀ s, alg.evalAnswers (ω s) (rankOneFirstRow (g s)) = ansMap (ω s, y s)) ∧
        (∀ s, g s = QMap (ω s, y s) *ᵥ y s + VMap (ω s, y s) *ᵥ (h s).ofLp) ∧
        HasLaw h (stdGaussian (EuclideanSpace ℝ (Fin (n - m)))) P' ∧
        IndepFun (fun s ↦ (ω s, y s)) h P' := by
  obtain ⟨QMap, VMap, ansMap, y, H, hQ_m, hV_m, hans_m, hy_m, _, hQ_orth, hV_orth,
      hQV, hres, heval_eq, hg_decomp, hH_law, hSH_ind⟩ :=
    one_sided_matvec_hidden_gaussian_aux hn hm alg halg hm_alg hω hg_meas hg_law hg_ind m le_rfl
  refine ⟨QMap, VMap, ansMap, y, fun s ↦ WithLp.toLp 2 (fromColMat (H s)),
    hQ_m, hV_m, hans_m, hy_m, hQ_orth, hV_orth, hQV, hres, heval_eq, hg_decomp,
    hasLaw_toLp_fromColMat_of_stdGaussianMatrix hH_law, ?_⟩
  have hcomp : (fun s ↦ WithLp.toLp 2 (fromColMat (H s))) =
      (WithLp.toLp 2 ∘ fromColMat) ∘ H := rfl
  rw [hcomp]
  exact hSH_ind.comp measurable_id (by fun_prop)

private lemma norm_transpose_mulVec_le {n r : ℕ} {Q : Matrix (Fin n) (Fin r) ℝ}
    {V : Matrix (Fin n) (Fin (n - r)) ℝ} (hres : Q * Qᵀ + V * Vᵀ = 1) (u : Fin n → ℝ) :
    ‖WithLp.toLp 2 (Vᵀ *ᵥ u)‖ ≤ ‖WithLp.toLp 2 u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsq : ∀ v : Fin n → ℝ, ∑ i, v i ^ 2 = v ⬝ᵥ v := fun v ↦ by
    simp only [dotProduct, sq]
  have hsq' : ∑ i, (Vᵀ *ᵥ u) i ^ 2 = (Vᵀ *ᵥ u) ⬝ᵥ (Vᵀ *ᵥ u) := by simp only [dotProduct, sq]
  rw [hsq', hsq]
  have hVtV : (Vᵀ *ᵥ u) ⬝ᵥ (Vᵀ *ᵥ u) = u ⬝ᵥ ((V * Vᵀ) *ᵥ u) := by
    rw [transpose_mulVec_dotProduct, Matrix.mulVec_mulVec]
  have hQtQ : (Qᵀ *ᵥ u) ⬝ᵥ (Qᵀ *ᵥ u) = u ⬝ᵥ ((Q * Qᵀ) *ᵥ u) := by
    rw [transpose_mulVec_dotProduct, Matrix.mulVec_mulVec]
  have hnn : 0 ≤ (Qᵀ *ᵥ u) ⬝ᵥ (Qᵀ *ᵥ u) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  rw [hVtV, eq_sub_of_add_eq' hres, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← hQtQ]
  linarith

private lemma prob_rankOneFirstRow_norm_sub_le_bound {n m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ))
    (halg : alg.IsOneSided) (hm_alg : alg.IsMeasurable)
    {ω : Ω' → Ω} (hω : Measurable ω) {g : Ω' → Fin n → ℝ} (hg_meas : Measurable g)
    (hg_law : HasLaw (WithLp.toLp 2 ∘ g) (stdGaussian (EuclideanSpace ℝ (Fin n))) P')
    (hg_ind : IndepFun ω g P') {ε C : ℝ} (hC_nn : 0 ≤ C)
    (hball : ∀ a : EuclideanSpace ℝ (Fin (n - m)),
      (stdGaussian (EuclideanSpace ℝ (Fin (n - m)))).real (Metric.closedBall a ε) ≤ C) :
    P'.real {s | (open scoped Matrix.Norms.Frobenius in
        ‖rankOneFirstRow (g s) - alg.run (ω s) (rankOneFirstRow (g s))‖) ≤ ε} ≤ C := by
  obtain ⟨QMap, VMap, ansMap, y, h, hQ_m, hV_m, hans_m, hy_m, _, hV_orth, hQV, hres, heval_eq,
      hg_decomp, hh_law, hSh_ind⟩ :=
    one_sided_matvec_hidden_gaussian hn hm alg halg hm_alg hω hg_meas hg_law hg_ind
  let S : Ω' → Ω × (Fin m → ℝ) := fun s ↦ (ω s, y s)
  have hS_m : Measurable S := hω.prodMk hy_m
  let bVec : Ω × (Fin m → ℝ) → Fin n → ℝ := fun p ↦ alg.output p.1 (ansMap p) ⟨0, hn⟩
  have hbVec_m : Measurable bVec := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    exact (Matrix.measurable_apply (i := ⟨0, hn⟩) (j := j)).comp
      (hm_alg.output_measurable.comp (measurable_fst.prodMk hans_m))
  let center : Ω × (Fin m → ℝ) → EuclideanSpace ℝ (Fin (n - m)) :=
    fun p ↦ WithLp.toLp 2 ((VMap p)ᵀ *ᵥ bVec p)
  have hcenter_m : Measurable center := by
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦ ?_)
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (Matrix.measurable_apply.comp hV_m).mul ((measurable_pi_apply i).comp hbVec_m)
  let E : Set ((Ω × (Fin m → ℝ)) × EuclideanSpace ℝ (Fin (n - m))) :=
    {q | dist q.2 (center q.1) ≤ ε}
  have hE_m : MeasurableSet E := measurableSet_le
    (continuous_dist.measurable.comp (measurable_snd.prodMk (hcenter_m.comp measurable_fst)))
    measurable_const
  have hsub : {s | (open scoped Matrix.Norms.Frobenius in
        ‖rankOneFirstRow (g s) - alg.run (ω s) (rankOneFirstRow (g s))‖) ≤ ε} ⊆
      (fun s ↦ (S s, h s)) ⁻¹' E := by
    intro s hs
    have hrun_eq : alg.run (ω s) (rankOneFirstRow (g s)) ⟨0, hn⟩ = bVec (S s) := by
      rw [AdaptiveMatvecAlg.run_def, heval_eq s]
    have hrow : ‖WithLp.toLp 2 (g s - bVec (S s))‖ ≤ ε := by
      rw [← hrun_eq]
      exact (norm_sub_row_zero_le_frobenius_rankOneFirstRow hn (g s) _).trans hs
    have hcontr : ‖WithLp.toLp 2 ((VMap (S s))ᵀ *ᵥ (g s - bVec (S s)))‖ ≤ ε :=
      (norm_transpose_mulVec_le (hres (S s)) _).trans hrow
    have hVQ : (VMap (S s))ᵀ * QMap (S s) = 0 := by
      have ht := congrArg Matrix.transpose (hQV (S s))
      simpa [Matrix.transpose_mul] using ht
    have hVtV : (VMap (S s))ᵀ * VMap (S s) = 1 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isUnitaryCols_iff.mp (hV_orth (S s))
    have heq_diff : WithLp.toLp 2 ((VMap (S s))ᵀ *ᵥ (g s - bVec (S s))) =
        h s - center (S s) := by
      ext i
      have hvec : (VMap (S s))ᵀ *ᵥ (g s - bVec (S s)) =
          (h s).ofLp - (VMap (S s))ᵀ *ᵥ bVec (S s) := by
        rw [hg_decomp s, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, hVQ,
          Matrix.zero_mulVec, zero_add, Matrix.mulVec_mulVec, hVtV, Matrix.one_mulVec]
      simpa [center] using congrFun hvec i
    simpa only [E, Set.mem_preimage, Set.mem_ofPred_eq, dist_eq_norm, ← heq_diff] using hcontr
  let μS := P'.map S
  have hjoint : P'.map (fun s ↦ (S s, h s)) =
      μS.prod (stdGaussian (EuclideanSpace ℝ (Fin (n - m)))) := by
    rw [hSh_ind.map_prod_eq_prod_map_map hS_m.aemeasurable hh_law.aemeasurable, hh_law.map_eq]
  -- Compute in `ENNReal` via `prod_apply` on `(S, h)` law without strong measurability of `h`.
  have hle_enn : P' ((fun s ↦ (S s, h s)) ⁻¹' E) ≤ ENNReal.ofReal C := by
    have hmap_eq : P' ((fun s ↦ (S s, h s)) ⁻¹' E) =
        (μS.prod (stdGaussian (EuclideanSpace ℝ (Fin (n - m))))) E := by
      rw [← hjoint, Measure.map_apply_of_aemeasurable (hS_m.aemeasurable.prodMk hh_law.aemeasurable)
        hE_m]
    rw [hmap_eq, Measure.prod_apply hE_m]
    have hpt (p : Ω × (Fin m → ℝ)) :
        (stdGaussian (EuclideanSpace ℝ (Fin (n - m)))) (Prod.mk p ⁻¹' E) ≤ ENNReal.ofReal C := by
      have hpre : Prod.mk p ⁻¹' E = Metric.closedBall (center p) ε := by
        ext v; simp [E, Metric.mem_closedBall]
      have hle := hball (center p)
      rw [measureReal_def] at hle
      rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hle
    have : IsProbabilityMeasure μS :=
      (Measure.isProbabilityMeasure_map_iff hS_m.aemeasurable).mpr inferInstance
    calc ∫⁻ p, (stdGaussian (EuclideanSpace ℝ (Fin (n - m)))) (Prod.mk p ⁻¹' E) ∂μS
        ≤ ∫⁻ _p, ENNReal.ofReal C ∂μS := lintegral_mono hpt
      _ = ENNReal.ofReal C := by simp
  have hreal_pre : P'.real ((fun s ↦ (S s, h s)) ⁻¹' E) ≤ C := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hC_nn hle_enn
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hreal_pre

/-- Anti-concentration upper bound for any measurable one-sided `AdaptiveMatvecAlg` on
`rankOneFirstRow g` (`g ~ 𝒩(0, I_n)`) when `1 ≤ n - m`. -/
theorem prob_rankOneFirstRow_norm_sub_le_of_isOneSided_of_pos {n m : ℕ} (hm : m < n)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ))
    (halg : alg.IsOneSided) (hm_alg : alg.IsMeasurable)
    {ω : Ω' → Ω} (hω : Measurable ω) {g : Ω' → Fin n → ℝ} (hg_meas : Measurable g)
    (hg_law : HasLaw (WithLp.toLp 2 ∘ g) (stdGaussian (EuclideanSpace ℝ (Fin n))) P')
    (hg_ind : IndepFun ω g P') {ε : ℝ} (hε : 0 ≤ ε) :
    P'.real {s | (open scoped Matrix.Norms.Frobenius in
        ‖rankOneFirstRow (g s) - alg.run (ω s) (rankOneFirstRow (g s))‖) ≤ ε} ≤
      Real.sqrt ((1 / (Real.pi * ((n - m : ℕ) : ℝ))) *
        (Real.exp 1 * ε ^ 2 / ((n - m : ℕ) : ℝ)) ^ (n - m)) :=
  prob_rankOneFirstRow_norm_sub_le_bound (by omega) hm.le alg halg hm_alg hω hg_meas hg_law
    hg_ind (Real.sqrt_nonneg _)
    (fun a ↦ gaussian_closedBall_measureReal_le_of_pos (by omega) a hε)

/-- Anti-concentration upper bound for any measurable one-sided `AdaptiveMatvecAlg` on
`rankOneFirstRow g` (`g ~ 𝒩(0, I_n)`) matching `\label{lem:other_anti_concentration}` when
`2 ≤ n - m`. -/
theorem prob_rankOneFirstRow_norm_sub_le_of_isOneSided {n m : ℕ} (hm : m + 2 ≤ n)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    (alg : AdaptiveMatvecAlg n m Ω (Matrix (Fin n) (Fin n) ℝ))
    (halg : alg.IsOneSided) (hm_alg : alg.IsMeasurable)
    {ω : Ω' → Ω} (hω : Measurable ω) {g : Ω' → Fin n → ℝ} (hg_meas : Measurable g)
    (hg_law : HasLaw (WithLp.toLp 2 ∘ g) (stdGaussian (EuclideanSpace ℝ (Fin n))) P')
    (hg_ind : IndepFun ω g P') {ε : ℝ} (hε : 0 ≤ ε) :
    P'.real {s | (open scoped Matrix.Norms.Frobenius in
        ‖rankOneFirstRow (g s) - alg.run (ω s) (rankOneFirstRow (g s))‖) ≤ ε} ≤
      Real.sqrt (((n - m : ℕ) : ℝ) / (4 * Real.pi) *
        (Real.exp 1 * ε ^ 2 / ((n - m : ℕ) : ℝ)) ^ (n - m)) :=
  prob_rankOneFirstRow_norm_sub_le_bound (by omega) (by omega) alg halg hm_alg hω hg_meas hg_law
    hg_ind (Real.sqrt_nonneg _)
    (fun a ↦ gaussian_closedBall_measureReal_le (by omega) a hε)

end OneSidedMatvecReduction

end Papers.arxiv_2507_19290

end
