module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Cornillault, Samuel Belliard,
   "Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
   thermodynamic limits", arXiv:2509.11797, https://arxiv.org/abs/2509.11797v3, DOI:
   https://doi.org/10.21468/SciPostPhys.20.3.076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11797.PartitionDeterminants

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic

/-!
# Direct Foda–Wheeler Determinant Induction and Non-Vacuity Witnesses

This module proves Appendix A.1 of Cornillault–Belliard (`arXiv:2509.11797`),
providing an independent direct determinant-level derivation of Proposition 1.3 via multi-step
sequential cobounded row/column reduction from the square
lattice `K₃` formula, together with concrete non-vacuity witnesses:

- `tendsto_mixedIzerginFactor_snoc_row_le`, `seqCoboundedTendsto_mixedIzerginFactor_row_le`,
  `seqCoboundedTendsto_mixedIzerginFactor_col_le`: one-step and multi-step sequential cobounded
  asymptotic reductions of `mixedIzerginFactor`.
- `partitionFn_rankOneTwist_newformulaZ_via_fodaWheeler`: direct Appendix A.1 Foda–Wheeler proof
  of `newformulaZ` when `tr(B) ≠ 0`, `tr(Ĉ) ≠ 0`, and `tr(B Ĉ) ≠ 0`.
- `nonvacuity_newformulaZ_rect_le`, `nonvacuity_newformulaZ_rect_ge`, `nonvacuity_dwbc_fin_two`:
  explicit nonzero rectangular (`1 × 2`, `2 × 1`) and square DWBC (`2 × 2`) witnesses.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2509_11797

/-! ### Private algebraic and cobounded-limit helpers -/

private lemma prodPair_ratG_ne_zero'' {c : ℂ} (hc : c ≠ 0) {n m : ℕ} {u : Fin n → ℂ}
    {v : Fin m → ℂ} (huv : ∀ i j, u i ≠ v j) : prodPair (ratG c) u v ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
    div_ne_zero hc (sub_ne_zero.mpr (huv i j))

private lemma vdmDelta_ne_zero'' {c : ℂ} (hc : c ≠ 0) {n : ℕ} {u : Fin n → ℂ}
    (hu : Function.Injective u) : vdmDelta c u ≠ 0 := by
  rw [vdmDelta_eq_prod_sub_div]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
    div_ne_zero (sub_ne_zero.mpr fun h ↦ (ne_of_lt (Finset.mem_Ioi.mp hj)) (hu h).symm) hc

private lemma vdmDeltaPrime_ne_zero'' {c : ℂ} (hc : c ≠ 0) {m : ℕ} {v : Fin m → ℂ}
    (hv : Function.Injective v) : vdmDeltaPrime c v ≠ 0 := by
  rw [vdmDeltaPrime_eq_vdmDelta_neg]; exact vdmDelta_ne_zero'' hc (neg_injective.comp hv)

private lemma tendsto_finset_prod'' {α ι R : Type*} [TopologicalSpace R] [CommMonoid R]
    [ContinuousMul R] {l : Filter α} (s : Finset ι) (f : ι → α → R) (g : ι → R)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun y ↦ ∏ i ∈ s, f i y) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using
      (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_matrix_det'' {α ι : Type*} [Fintype ι] [DecidableEq ι] {l : Filter α}
    {A : α → Matrix ι ι ℂ} {B : Matrix ι ι ℂ}
    (h : ∀ i j, Filter.Tendsto (fun x ↦ A x i j) l (𝓝 (B i j))) :
    Filter.Tendsto (fun x ↦ (A x).det) l (𝓝 B.det) :=
  (continuous_id.matrix_det : Continuous Matrix.det).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ h i j)

private lemma tendsto_inv_cobounded_zero'' :
    Filter.Tendsto (fun z : ℂ ↦ z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    ((tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))).congr
      fun z ↦ (norm_inv z).symm)

private lemma eventually_cobounded_ne'' (a : ℂ) : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ a := by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖a‖] with z hz h
  subst h; exact (lt_irrefl _) hz

private lemma eventually_cobounded_ne_forall'' {ι : Type*} [Finite ι] (f : ι → ℂ) :
    ∀ᶠ z : ℂ in Bornology.cobounded ℂ, ∀ i, z ≠ f i :=
  Filter.eventually_all.mpr fun i ↦ eventually_cobounded_ne'' (f i)

private lemma injective_snoc'' {n : ℕ} {a : Fin n → ℂ} {z : ℂ} (ha : Function.Injective a)
    (hz : ∀ i, z ≠ a i) : Function.Injective (Fin.snoc a z) := fun x y h ↦ by
  revert h; refine Fin.lastCases ?_ (fun _ ↦ ?_) x <;> refine Fin.lastCases ?_ (fun _ ↦ ?_) y
  · exact fun _ ↦ rfl
  · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact fun h ↦ (hz _ h).elim
  · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact fun h ↦ (hz _ h.symm).elim
  · simp only [Fin.snoc_castSucc]; exact fun h ↦ congrArg Fin.castSucc (ha h)

/-! ### Appendix A.1 direct Foda–Wheeler determinant induction -/

private lemma vdmDelta_eq_zero_of_not_inj {c : ℂ} {r : ℕ} {u : Fin r → ℂ}
    (h : ¬Function.Injective u) : vdmDelta c u = 0 := by
  rw [Function.Injective] at h; push Not at h; obtain ⟨i, j, hij, hne⟩ := h
  rw [vdmDelta_eq_prod_sub_div]; rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by rw [← hij, sub_self, zero_div]))
  · exact absurd rfl hne
  · exact Finset.prod_eq_zero (Finset.mem_univ j)
      (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) (by rw [hij, sub_self, zero_div]))

private lemma vdmDeltaPrime_eq_zero_of_not_inj {c : ℂ} {m : ℕ} {v : Fin m → ℂ}
    (h : ¬Function.Injective v) : vdmDeltaPrime c v = 0 := by
  rw [vdmDeltaPrime_eq_vdmDelta_neg]
  exact vdmDelta_eq_zero_of_not_inj fun hneg ↦ h fun a b hab ↦ hneg (congrArg Neg.neg hab)

private lemma vdmDelta_snoc_eq (c : ℂ) {r : ℕ} (u' : Fin r → ℂ) (z : ℂ) :
    vdmDelta c (Fin.snoc u' z) = vdmDelta c u' * ∏ i : Fin r, (z - u' i) / c := by
  simp_rw [vdmDelta_eq_prod_sub_div, Fin.prod_univ_castSucc]
  rw [show Finset.Ioi (Fin.last r) = ∅ from by ext j; simp [(Fin.le_last j).not_gt],
    Finset.prod_empty, mul_one, mul_comm (∏ i : Fin r, _), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have himg : Finset.Ioi q.castSucc = insert (Fin.last r) ((Finset.Ioi q).map Fin.castSuccEmb) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_Ioi, Fin.castSuccEmb_apply]
    refine Fin.lastCases (by simp [Fin.castSucc_lt_last]) (fun s ↦ ?_) j
    simp [Fin.castSucc_ne_last, Fin.castSucc_inj]
  rw [himg, Finset.prod_insert (by simp), Finset.prod_map]; simp [Fin.snoc_last, Fin.snoc_castSucc]

private lemma prodPair_snoc_left (φ : ℂ → ℂ → ℂ) {r m : ℕ} (u' : Fin r → ℂ) (z : ℂ)
    (v : Fin m → ℂ) :
    prodPair φ (Fin.snoc u' z) v = prodPair φ u' v * ∏ l : Fin m, φ z (v l) := by
  simp [prodPair_apply, Fin.prod_univ_castSucc]

private lemma det_updateRow_add_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (r₀ : Fin m)
    (row0 : Fin m → ℂ) {ι : Type*} (T : Finset ι) (idx : ι → Fin m)
    (hidx : ∀ t ∈ T, idx t ≠ r₀) (w : ι → ℂ) :
    (M.updateRow r₀ (row0 + ∑ t ∈ T, w t • M (idx t))).det = (M.updateRow r₀ row0).det := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have ha_ne := hidx a (Finset.mem_insert_self a T)
    have hz : (M.updateRow r₀ (M (idx a))).det = 0 :=
      Matrix.det_zero_of_row_eq ha_ne.symm (by ext j; simp [Matrix.updateRow_ne ha_ne])
    rw [Finset.sum_insert ha, add_comm (w a • M (idx a)), ← add_assoc,
      Matrix.det_updateRow_add, Matrix.det_updateRow_smul, hz, mul_zero, add_zero]
    exact ih fun t ht ↦ hidx t (Finset.mem_insert_of_mem ht)

private lemma scaled_phiBeta_decomp {c z a : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) (hza : z ≠ a)
    (k : ℕ) : (z / c) ^ (k + 1) * (c / (z - a)) = (a / c) ^ k +
      (∑ l ∈ Finset.range k, (z / c) ^ (k - l) * (a / c) ^ l) +
      (a / c) ^ k * (a * z⁻¹) * (1 - a * z⁻¹)⁻¹ := by
  have hq_ne : 1 - a * z⁻¹ ≠ 0 := fun h ↦ hza (by
    calc z = z * 1 := (mul_one z).symm
    _ = z * (a * z⁻¹) := by rw [sub_eq_zero.mp h]
    _ = a := by field_simp [hz])
  have hgeom := congrArg (· * (1 - a * z⁻¹)⁻¹) (geom_sum_mul_neg (a * z⁻¹) (k + 1))
  rw [mul_assoc, mul_inv_cancel₀ hq_ne, mul_one, sub_mul, one_mul, Finset.sum_range_succ] at hgeom
  have hinv : (1 - a * z⁻¹)⁻¹ = (a * z⁻¹) ^ k + (∑ l ∈ Finset.range k, (a * z⁻¹) ^ l) +
      (a * z⁻¹) ^ (k + 1) * (1 - a * z⁻¹)⁻¹ := by linear_combination -hgeom
  have hfac : (z / c) ^ (k + 1) * (c / (z - a)) = (z / c) ^ k * (1 - a * z⁻¹)⁻¹ := by
    rw [pow_succ']; field_simp [hc, hz, sub_ne_zero.mpr hza, hq_ne]
  conv_lhs => rw [hfac, hinv, mul_add, mul_add, Finset.mul_sum]
  have h1 : (z / c) ^ k * (a * z⁻¹) ^ k = (a / c) ^ k := by
    rw [← mul_pow]; congr 1; field_simp [hc, hz]
  have h2 : ∑ l ∈ Finset.range k, (z / c) ^ k * (a * z⁻¹) ^ l =
      ∑ l ∈ Finset.range k, (z / c) ^ (k - l) * (a / c) ^ l := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hpow : (z / c) ^ k = (z / c) ^ (k - l) * (z / c) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt (Finset.mem_range.mp hl))]
    rw [hpow, mul_assoc, ← mul_pow]; congr 2; field_simp [hc, hz]
  have h3 : (z / c) ^ k * ((a * z⁻¹) ^ (k + 1) * (1 - a * z⁻¹)⁻¹) =
      (a / c) ^ k * (a * z⁻¹) * (1 - a * z⁻¹)⁻¹ := by rw [← h1, pow_succ]; ring
  conv_lhs => rw [h1, h2, h3]

private lemma tendsto_mixedIzerginFactor_snoc_row_le_any {c : ℂ} (hc : c ≠ 0) (β : ℂ)
    {r m : ℕ} (hrm : r + 1 ≤ m) (u' : Fin r → ℂ) (v : Fin m → ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ (c / z) ^ m * mixedIzerginFactor c β (Fin.snoc u' z) v)
      (Bornology.cobounded ℂ) (𝓝 ((1 - β) * mixedIzerginFactor c β u' v)) := by
  by_cases hgood : Function.Injective u' ∧ Function.Injective v ∧ ∀ i j, u' i ≠ v j
  · obtain ⟨hu', hv, huv⟩ := hgood
    let k := m - (r + 1); let r₀ : Fin m := ⟨r, hrm⟩
    let M₀ := mixedIzerginMatLe c β (Nat.le_of_succ_le hrm) u' v
    let P₀ := prodPair (ratH c) u' v /
      (prodPair (ratG c) u' v * vdmDelta c u' * vdmDeltaPrime c v)
    let S (z : ℂ) := (∏ l : Fin m, (1 - (v l - c) * z⁻¹) * (1 - v l * z⁻¹)) *
      (∏ i : Fin r, (1 - u' i * z⁻¹))⁻¹
    let rem (z : ℂ) (j : Fin m) : ℂ := (v j / c) ^ k * (v j * z⁻¹) * (1 - v j * z⁻¹)⁻¹ -
      β * (((v j - c) / c) ^ k * ((v j - c) * z⁻¹) * (1 - (v j - c) * z⁻¹)⁻¹)
    let A (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
      M₀.updateRow r₀ fun j ↦ (1 - β) * (v j / c) ^ k + rem z j
    have hlin (a : ℂ) : Filter.Tendsto (fun z : ℂ ↦ 1 - a * z⁻¹)
        (Bornology.cobounded ℂ) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_cobounded_zero'')
    have hS_ten : Filter.Tendsto S (Bornology.cobounded ℂ) (𝓝 1) := by
      have hnum := tendsto_finset_prod'' Finset.univ
        (fun l z ↦ (1 - (v l - c) * z⁻¹) * (1 - v l * z⁻¹)) (fun _ ↦ 1)
        fun l _ ↦ by simpa using (hlin (v l - c)).mul (hlin (v l))
      have hden := (tendsto_finset_prod'' Finset.univ (fun i z ↦ 1 - u' i * z⁻¹)
        (fun _ ↦ 1) fun i _ ↦ hlin (u' i)).inv₀ (by simp)
      simpa [S] using hnum.mul hden
    have hrem_ten (j : Fin m) :
        Filter.Tendsto (fun z ↦ rem z j) (Bornology.cobounded ℂ) (𝓝 0) := by
      have ht (a : ℂ) :
          Filter.Tendsto (fun z : ℂ ↦ (a / c) ^ k * (a * z⁻¹) * (1 - a * z⁻¹)⁻¹)
            (Bornology.cobounded ℂ) (𝓝 0) := by
        simpa using
          ((tendsto_const_nhds.mul (tendsto_const_nhds.mul tendsto_inv_cobounded_zero'')).mul
            ((hlin a).inv₀ one_ne_zero))
      simpa only [rem, sub_zero, mul_zero] using
        (ht (v j)).sub ((tendsto_const_nhds (x := β)).mul (ht (v j - c)))
    have hA_ten : Filter.Tendsto (fun z ↦ (A z).det) (Bornology.cobounded ℂ)
        (𝓝 ((1 - β) * M₀.det)) := by
      have hM₀_r (j : Fin m) : M₀ r₀ j = (v j / c) ^ k := by
        simp [M₀, mixedIzerginMatLe_apply, r₀, psiPoly_def, k, show m - 1 - r = k by omega]
      rw [← Matrix.updateRow_eq_self M₀ r₀, ← Matrix.det_updateRow_smul]
      refine tendsto_matrix_det'' fun i j ↦ ?_
      by_cases hi : i = r₀
      · subst hi; simp only [A, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, hM₀_r]
        simpa using tendsto_const_nhds.add (hrem_ten j)
      · simp only [A, Matrix.updateRow_ne hi]; exact tendsto_const_nhds
    have htot : Filter.Tendsto (fun z ↦ P₀ * S z * (A z).det) (Bornology.cobounded ℂ)
        (𝓝 ((1 - β) * mixedIzerginFactor c β u' v)) := by
      have heq : P₀ * 1 * ((1 - β) * M₀.det) = (1 - β) * mixedIzerginFactor c β u' v := by
        rw [mixedIzerginFactor_eq_le c β (Nat.le_of_succ_le hrm) u' v]; dsimp only [P₀, M₀]; ring
      simpa only [heq] using ((tendsto_const_nhds (x := P₀)).mul hS_ten).mul hA_ten
    refine htot.congr' ?_
    filter_upwards [eventually_cobounded_ne'' 0, eventually_cobounded_ne_forall'' u',
      eventually_cobounded_ne_forall'' v, eventually_cobounded_ne_forall'' (fun l ↦ v l - c)]
      with z hz hzu hzv hzvc
    have hne_fac (a : ℂ) (hza : z ≠ a) : 1 - a * z⁻¹ ≠ 0 := fun h ↦ hza (by
      calc z = z * 1 := (mul_one z).symm
      _ = z * (a * z⁻¹) := by rw [sub_eq_zero.mp h]
      _ = a := by field_simp [hz])
    let Mz := mixedIzerginMatLe c β hrm (Fin.snoc u' z) v
    have hpref : (c / z) ^ m * (prodPair (ratH c) (Fin.snoc u' z) v /
        (prodPair (ratG c) (Fin.snoc u' z) v * vdmDelta c (Fin.snoc u' z) * vdmDeltaPrime c v)) =
        P₀ * S z * (z / c) ^ (k + 1) := by
      rw [prodPair_snoc_left, prodPair_snoc_left, vdmDelta_snoc_eq]
      have hGv_ne : (∏ l : Fin m, ratG c z (v l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ ↦ div_ne_zero hc (sub_ne_zero.mpr (hzv l))
      have hHG : ∏ l : Fin m, ratH c z (v l) = (∏ l : Fin m, ratG c z (v l)) *
          ((z / c) ^ (2 * m) * ∏ l : Fin m, (1 - (v l - c) * z⁻¹) * (1 - v l * z⁻¹)) := by
        rw [mul_comm (∏ l : Fin m, ratG c z (v l)), ← div_eq_iff hGv_ne, ← Finset.prod_div_distrib,
          pow_mul, show ((z / c) ^ 2) ^ m = ∏ _ : Fin m, (z / c) ^ 2 by
            rw [Finset.prod_const, Finset.card_fin], ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        rw [ratH_def, ratG_def]; field_simp [hc, hz, sub_ne_zero.mpr (hzv l)]; ring
      have hV : ∏ i : Fin r, (z - u' i) / c = (z / c) ^ r * ∏ i : Fin r, (1 - u' i * z⁻¹) := by
        rw [show (z / c) ^ r = ∏ _ : Fin r, (z / c) by rw [Finset.prod_const, Finset.card_fin],
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_; field_simp [hc, hz]
      have hpow : (z / c) ^ (2 * m) = (z / c) ^ m * (z / c) ^ r * (z / c) ^ (k + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hdu_ne : (∏ i : Fin r, (1 - u' i * z⁻¹)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne_fac (u' i) (hzu i)
      dsimp only [P₀, S]; rw [mul_div_assoc', hHG, hV, hpow, div_pow, div_pow]
      field_simp [hc, hz, div_ne_zero hz hc, prodPair_ratG_ne_zero'' hc huv,
        vdmDelta_ne_zero'' hc hu', vdmDeltaPrime_ne_zero'' hc hv, hdu_ne, hGv_ne]
    let botIdx (t : Fin k) : Fin m := ⟨m - 1 - t.1, by omega⟩
    have hbot_ne (t : Fin k) : botIdx t ≠ r₀ := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [botIdx, r₀] at this; omega
    have hbot_row (t : Fin k) (j : Fin m) : Mz (botIdx t) j = (v j / c) ^ t.1 := by
      have hge : ¬(botIdx t).1 < r + 1 := by dsimp only [botIdx]; omega
      simp [Mz, mixedIzerginMatLe_apply, hge, psiPoly_def,
        show m - 1 - (botIdx t).1 = t.1 by dsimp only [botIdx]; omega]
    let w1 (t : Fin k) : ℂ := (z / c) ^ (k - t.1) - β * (k.choose t.1 : ℂ) * (-1) ^ (k - t.1)
    let w2 (p : Fin k × Fin k) : ℂ := if p.2.1 ≤ p.1.1 then
      -β * (z / c) ^ (k - p.1.1) * (p.1.1.choose p.2.1 : ℂ) * (-1) ^ (p.1.1 - p.2.1) else 0
    let baseRow : Fin m → ℂ := fun j ↦ (1 - β) * (v j / c) ^ k + rem z j
    have hrow_eq : (z / c) ^ (k + 1) • Mz r₀ = baseRow +
        (∑ t : Fin k, w1 t • Mz (botIdx t)) + ∑ p : Fin k × Fin k, w2 p • Mz (botIdx p.2) := by
      ext j; simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, hbot_row]
      have hr_lt : r₀.1 < r + 1 := Nat.lt_succ_self r
      have hMz_r : Mz r₀ j = c / (z - v j) - β * (c / (z - (v j - c))) := by
        simp only [Mz, mixedIzerginMatLe_apply, hr_lt, ↓reduceDIte,
          show (⟨r₀.1, hr_lt⟩ : Fin (r + 1)) = Fin.last r from Fin.ext rfl, Fin.snoc_last,
          phiBeta_def, show z - v j + c = z - (v j - c) by ring]
      rw [hMz_r, mul_sub, mul_left_comm _ β, scaled_phiBeta_decomp hc hz (hzv j) k,
        scaled_phiBeta_decomp hc hz (hzvc j) k]
      have hbin (n : ℕ) : ((v j - c) / c) ^ n = ∑ t ∈ Finset.range (n + 1),
          (n.choose t : ℂ) * (-1 : ℂ) ^ (n - t) * (v j / c) ^ t := by
        rw [show (v j - c) / c = v j / c + (-1 : ℂ) by field_simp [hc]; ring, add_pow]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hbk : ((v j - c) / c) ^ k = (v j / c) ^ k +
          ∑ t : Fin k, (k.choose t.1 : ℂ) * (-1) ^ (k - t.1) * (v j / c) ^ t.1 := by
        rw [hbin, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self,
          ← Fin.sum_univ_eq_sum_range (fun t ↦
            (k.choose t : ℂ) * (-1) ^ (k - t) * (v j / c) ^ t) k]; simp [add_comm]
      have hsum_d : ∑ l ∈ Finset.range k, (z / c) ^ (k - l) * ((v j - c) / c) ^ l =
          ∑ p : Fin k × Fin k, (if p.2.1 ≤ p.1.1 then (z / c) ^ (k - p.1.1) *
            (p.1.1.choose p.2.1 : ℂ) * (-1) ^ (p.1.1 - p.2.1) * (v j / c) ^ p.2.1 else 0) := by
        rw [Fintype.sum_prod_type]; dsimp only; rw [← Fin.sum_univ_eq_sum_range _ k]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hbin l.1, Finset.mul_sum, show Finset.range (l.1 + 1) = (Finset.range k).filter
            (fun t ↦ t ≤ l.1) from by ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega,
          Finset.sum_filter (p := fun t ↦ t ≤ l.1), ← Fin.sum_univ_eq_sum_range _ k]
        exact Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
      have hS1 : (∑ t : Fin k, (z / c) ^ (k - t.1) * (v j / c) ^ t.1) -
          β * ∑ t : Fin k, (k.choose t.1 : ℂ) * (-1) ^ (k - t.1) * (v j / c) ^ t.1 =
          ∑ t : Fin k, w1 t * (v j / c) ^ t.1 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hS2 : -(β * ∑ p : Fin k × Fin k, if p.2.1 ≤ p.1.1 then (z / c) ^ (k - p.1.1) *
          (p.1.1.choose p.2.1 : ℂ) * (-1) ^ (p.1.1 - p.2.1) * (v j / c) ^ p.2.1 else 0) =
          ∑ p : Fin k × Fin k, w2 p * (v j / c) ^ p.2.1 := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [w2]; split_ifs <;> ring
      dsimp only [baseRow, rem]; rw [hbk, ← Fin.sum_univ_eq_sum_range _ k, hsum_d]
      linear_combination hS1 + hS2
    have hdet_eq : (z / c) ^ (k + 1) * Mz.det = (A z).det := by
      have hsmul :
          (z / c) ^ (k + 1) * Mz.det = (Mz.updateRow r₀ ((z / c) ^ (k + 1) • Mz r₀)).det := by
        rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      rw [hsmul, hrow_eq,
        det_updateRow_add_sum Mz r₀ (baseRow + ∑ t : Fin k, w1 t • Mz (botIdx t)) Finset.univ
          (fun p ↦ botIdx p.2) (fun p _ ↦ hbot_ne p.2) w2,
        det_updateRow_add_sum Mz r₀ baseRow Finset.univ botIdx (fun t _ ↦ hbot_ne t) w1]
      congr 1; ext i j; by_cases hi : i = r₀
      · subst hi; simp [A, baseRow]
      · simp only [A, Matrix.updateRow_ne hi]
        by_cases hir : i.1 < r
        · simp only [Mz, M₀, mixedIzerginMatLe_apply, hir, ↓reduceDIte, show i.1 < r + 1 by omega]
          rw [show (⟨i.1, by omega⟩ : Fin (r + 1)) = (⟨i.1, hir⟩ : Fin r).castSucc from rfl,
            Fin.snoc_castSucc]
        · have hir' : ¬i.1 < r + 1 := fun h ↦ hi (Fin.ext (by dsimp only [r₀]; omega))
          simp [Mz, M₀, mixedIzerginMatLe_apply, hir, hir']
    rw [mixedIzerginFactor_eq_le c β hrm (Fin.snoc u' z) v]
    calc P₀ * S z * (A z).det = P₀ * S z * ((z / c) ^ (k + 1) * Mz.det) := by rw [hdet_eq]
      _ = (c / z) ^ m * (prodPair (ratH c) (Fin.snoc u' z) v /
            (prodPair (ratG c) (Fin.snoc u' z) v * vdmDelta c (Fin.snoc u' z) *
              vdmDeltaPrime c v) * Mz.det) := by
          rw [← mul_assoc, ← hpref]; ring
  · have hden0 : prodPair (ratG c) u' v * vdmDelta c u' * vdmDeltaPrime c v = 0 := by
      simp only [not_and_or, not_forall, not_not] at hgood
      rcases hgood with h | h | ⟨i₀, j₀, heq⟩
      · simp [vdmDelta_eq_zero_of_not_inj h]
      · simp [vdmDeltaPrime_eq_zero_of_not_inj h]
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i₀)
          (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [ratG_def, heq]))) _) _
    have h0 : mixedIzerginFactor c β u' v = 0 := by rw [mixedIzerginFactor_apply, hden0]; simp
    have hz (z : ℂ) : mixedIzerginFactor c β (Fin.snoc u' z) v = 0 := by
      rw [mixedIzerginFactor_apply, prodPair_snoc_left, prodPair_snoc_left, vdmDelta_snoc_eq]
      have hdenz : prodPair (ratG c) u' v * (∏ l, ratG c z (v l)) *
          (vdmDelta c u' * ∏ i, (z - u' i) / c) * vdmDeltaPrime c v = 0 := by
        linear_combination (∏ l, ratG c z (v l)) * (∏ i, (z - u' i) / c) * hden0
      rw [hdenz]; simp
    simp only [h0, hz, mul_zero, tendsto_const_nhds]

/-- One-step cobounded row removal limit for the mixed Cauchy–Vandermonde
factor `mixedIzerginFactor`: as `z → ∞` along `Bornology.cobounded ℂ`,
`(c / z)^m * mixedIzerginFactor c β (Fin.snoc u' z) v̄` converges to
`(1 - β) * mixedIzerginFactor c β u' v̄`. -/
theorem tendsto_mixedIzerginFactor_snoc_row_le {c : ℂ} (hc : c ≠ 0) (β : ℂ)
    {r m : ℕ} (hrm : r + 1 ≤ m) (u' : Fin r → ℂ) (v : Fin m → ℂ)
    (_hv : Function.Injective v) (_huv : ∀ i j, u' i ≠ v j) :
    Filter.Tendsto (fun z : ℂ ↦ (c / z) ^ m * mixedIzerginFactor c β (Fin.snoc u' z) v)
      (Bornology.cobounded ℂ) (𝓝 ((1 - β) * mixedIzerginFactor c β u' v)) :=
  tendsto_mixedIzerginFactor_snoc_row_le_any hc β hrm u' v

private lemma SeqCoboundedTendsto.const_mul' {k : ℕ} {F : (Fin k → ℂ) → ℂ} {L : ℂ}
    (a : ℂ) (h : SeqCoboundedTendsto F L) : SeqCoboundedTendsto (fun w ↦ a * F w) (a * L) := by
  induction k with
  | zero => rw [seqCoboundedTendsto_zero] at h ⊢; intro w; rw [h w]
  | succ k ih =>
    rw [seqCoboundedTendsto_succ] at h ⊢; obtain ⟨G, hG, hGL⟩ := h
    exact ⟨fun w ↦ a * G w, fun w ↦ tendsto_const_nhds.mul (hG w), ih hGL⟩

private lemma SeqCoboundedTendsto.comp_neg' {k : ℕ} {F : (Fin k → ℂ) → ℂ} {L : ℂ}
    (h : SeqCoboundedTendsto F L) : SeqCoboundedTendsto (fun w ↦ F (-w)) L := by
  induction k with
  | zero => rw [seqCoboundedTendsto_zero] at h ⊢; intro w; exact h (-w)
  | succ k ih =>
    rw [seqCoboundedTendsto_succ] at h ⊢; obtain ⟨G, hG, hGL⟩ := h
    refine ⟨fun w ↦ G (-w), fun w ↦ ?_, ih hGL⟩
    have hneg (z : ℂ) : -(Fin.snoc w z) = Fin.snoc (α := fun _ ↦ ℂ) (-w) (-z) := by
      funext r; exact Fin.lastCases (by simp) (fun j ↦ by simp) r
    exact ((hG (-w)).comp (Filter.tendsto_neg_cobounded (E := ℂ))).congr fun z ↦ by
      simp [Function.comp_apply, hneg]

private lemma seqCoboundedTendsto_prod_bounded (K : ℕ) (G : ∀ k : ℕ, (Fin k → ℂ) → ℂ)
    (α : ℂ → ℂ) (τ : ℂ) (h0 : ∀ w : Fin 0 → ℂ, G 0 w = G 0 finZeroElim)
    (hstep : ∀ k : ℕ, k + 1 ≤ K → ∀ w : Fin k → ℂ,
      Filter.Tendsto (fun z : ℂ ↦ α z * G (k + 1) (Fin.snoc w z))
        (Bornology.cobounded ℂ) (𝓝 (τ * G k w))) :
    ∀ k ≤ K, SeqCoboundedTendsto (fun w : Fin k → ℂ ↦ (∏ r : Fin k, α (w r)) * G k w)
      (τ ^ k * G 0 finZeroElim) := by
  intro k hk; induction k with
  | zero => rw [seqCoboundedTendsto_zero]; intro w; simp [h0 w]
  | succ k ih =>
    rw [seqCoboundedTendsto_succ]
    refine ⟨fun w ↦ τ * ((∏ r : Fin k, α (w r)) * G k w), fun w ↦ ?_, ?_⟩
    · have hm := (tendsto_const_nhds (x := ∏ r : Fin k, α (w r))).mul (hstep k hk w)
      rw [show (∏ r : Fin k, α (w r)) * (τ * G k w) =
        τ * ((∏ r : Fin k, α (w r)) * G k w) by ring] at hm
      exact hm.congr fun z ↦ by
        rw [show (∏ r : Fin k, α (w r)) * (α z * G (k + 1) (Fin.snoc w z)) =
          (∏ r : Fin (k + 1), α (Fin.snoc (α := fun _ ↦ ℂ) w z r)) * G (k + 1) (Fin.snoc w z)
          from by rw [Fin.prod_univ_castSucc]; simp [mul_assoc]]
    · rw [pow_succ', mul_assoc]; exact (ih (Nat.le_of_succ_le hk)).const_mul' τ

private lemma mixedIzerginFactor_comp_finCast_left (c β : ℂ) {n₁ n₂ m : ℕ} (h : n₁ = n₂)
    (u : Fin n₂ → ℂ) (v : Fin m → ℂ) :
    mixedIzerginFactor c β (u ∘ Fin.cast h) v = mixedIzerginFactor c β u v := by subst h; rfl

private lemma fin_append_snoc_comp_cast' {n k : ℕ} (u : Fin n → ℂ) (w : Fin k → ℂ) (z : ℂ) :
    Fin.append u (Fin.snoc w z) ∘ Fin.cast (Nat.add_assoc n k 1) = Fin.snoc (Fin.append u w) z := by
  funext r; refine Fin.lastCases ?_ (fun q ↦ ?_) r
  · rw [Fin.snoc_last, Function.comp_apply, show Fin.cast (Nat.add_assoc n k 1) (Fin.last (n + k))
      = Fin.natAdd n (Fin.last k) by ext; simp, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, Function.comp_apply]; refine Fin.addCases (fun i ↦ ?_) (fun s ↦ ?_) q
    · rw [show Fin.cast (Nat.add_assoc n k 1) (Fin.castAdd k i).castSucc =
        Fin.castAdd (k + 1) i by ext; simp, Fin.append_left, Fin.append_left]
    · rw [show Fin.cast (Nat.add_assoc n k 1) (Fin.natAdd n s).castSucc =
        Fin.natAdd n s.castSucc by ext; simp, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private lemma fin_append_zero_eq_cast' {n : ℕ} (u : Fin n → ℂ) (w : Fin 0 → ℂ) :
    Fin.append u w = u ∘ Fin.cast (Nat.add_zero n) := by
  funext r; refine Fin.addCases (fun i ↦ ?_) (fun s ↦ s.elim0) r
  rw [Fin.append_left, Function.comp_apply]; congr 1

/-- Sequential `(m - n)`-step cobounded row reduction (`n ≤ m`) for `mixedIzerginFactor`:
when `c ≠ 0`, `(∏ r, (c / w_r)^m) * mixedIzerginFactor c β (extendFinLe hnm u w) v̄` converges
sequentially along `Bornology.cobounded ℂ` to `(1 - β)^{m - n} * mixedIzerginFactor c β ū v̄`. -/
theorem seqCoboundedTendsto_mixedIzerginFactor_row_le {c : ℂ} (hc : c ≠ 0) (β : ℂ)
    {n m : ℕ} (hnm : n ≤ m) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    SeqCoboundedTendsto
      (fun w : Fin (m - n) → ℂ ↦
        (∏ r : Fin (m - n), (c / w r) ^ m) * mixedIzerginFactor c β (extendFinLe hnm u w) v)
      ((1 - β) ^ (m - n) * mixedIzerginFactor c β u v) := by
  have hgen := seqCoboundedTendsto_prod_bounded (m - n)
    (fun k w ↦ mixedIzerginFactor c β (Fin.append u w) v) (fun z ↦ (c / z) ^ m) (1 - β)
    (fun w ↦ by rw [Subsingleton.elim w finZeroElim])
    (fun k hk w ↦ (tendsto_mixedIzerginFactor_snoc_row_le_any hc β (by omega)
      (Fin.append u w) v).congr fun z ↦ by
        rw [← fin_append_snoc_comp_cast', mixedIzerginFactor_comp_finCast_left])
    (m - n) le_rfl
  rw [fin_append_zero_eq_cast', mixedIzerginFactor_comp_finCast_left] at hgen
  simpa only [extendFinLe_def, mixedIzerginFactor_comp_finCast_left] using hgen

/-- Sequential `(n - m)`-step cobounded column reduction (`m ≤ n`) for `mixedIzerginFactor`:
when `c ≠ 0`, `(∏ r, (c / (-w_r))^n) * mixedIzerginFactor c β ū (extendFinLe hmn v w)` converges
sequentially along `Bornology.cobounded ℂ` to `(1 - β)^{n - m} * mixedIzerginFactor c β ū v̄`. -/
theorem seqCoboundedTendsto_mixedIzerginFactor_col_le {c : ℂ} (hc : c ≠ 0) (β : ℂ)
    {n m : ℕ} (hmn : m ≤ n) (u : Fin n → ℂ) (v : Fin m → ℂ) :
    SeqCoboundedTendsto
      (fun w : Fin (n - m) → ℂ ↦
        (∏ r : Fin (n - m), (c / (-w r)) ^ n) * mixedIzerginFactor c β u (extendFinLe hmn v w))
      ((1 - β) ^ (n - m) * mixedIzerginFactor c β u v) := by
  have hrow := (seqCoboundedTendsto_mixedIzerginFactor_row_le hc β hmn (-v) (-u)).comp_neg'
  rw [mixedIzerginFactor_neg_swap] at hrow
  refine Eq.mp (congrArg (fun f ↦ SeqCoboundedTendsto f _) ?_) hrow
  funext w; simp only [Pi.neg_apply, ← mixedIzerginFactor_neg_swap c β u (extendFinLe hmn v w)]
  congr 2; ext i; simp only [extendFinLe_def, Function.comp_apply, Pi.neg_apply]
  exact Fin.addCases (fun a ↦ by simp) (fun b ↦ by simp) (Fin.cast (Nat.add_sub_of_le hmn).symm i)

private lemma seqCoboundedTendsto_eq_of_good (P : ∀ k : ℕ, (Fin k → ℂ) → Prop)
    (hP_step : ∀ {k : ℕ} (w : Fin k → ℂ), P k w →
      ∀ᶠ z : ℂ in Bornology.cobounded ℂ, P (k + 1) (Fin.snoc w z)) :
    ∀ {k : ℕ} {F G : (Fin k → ℂ) → ℂ} {LF LG : ℂ},
      SeqCoboundedTendsto F LF → SeqCoboundedTendsto G LG →
      (∀ w : Fin k → ℂ, P k w → F w = G w) → P 0 finZeroElim → LF = LG := by
  intro k; induction k with
  | zero =>
    intro F G LF LG hF hG hFG hP0; rw [seqCoboundedTendsto_zero] at hF hG
    exact (hF finZeroElim).symm.trans ((hFG finZeroElim hP0).trans (hG finZeroElim))
  | succ k ih =>
    intro F G LF LG hF hG hFG hP0
    rw [seqCoboundedTendsto_succ] at hF hG; obtain ⟨F', hF', hFL⟩ := hF; obtain ⟨G', hG', hGL⟩ := hG
    exact ih hFL hGL (fun w hw ↦ tendsto_nhds_unique (hF' w) ((hG' w).congr'
      ((hP_step w hw).mono fun z hz ↦ (hFG (Fin.snoc w z) hz).symm))) hP0

private lemma injective_extendFinLe {n m : ℕ} (hnm : n ≤ m) {a : Fin n → ℂ} {b : Fin (m - n) → ℂ}
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ r i, b r ≠ a i) :
    Function.Injective (extendFinLe hnm a b) := by
  intro x y hxy; apply Fin.cast_injective (Nat.add_sub_of_le hnm).symm
  revert hxy; simp only [extendFinLe_def, Function.comp_apply]
  refine Fin.addCases (fun i₁ ↦ ?_) (fun r₁ ↦ ?_) (Fin.cast (Nat.add_sub_of_le hnm).symm x) <;>
    refine Fin.addCases (fun i₂ ↦ ?_) (fun r₂ ↦ ?_) (Fin.cast (Nat.add_sub_of_le hnm).symm y)
  · simp only [Fin.append_left]; exact fun h ↦ congrArg (Fin.castAdd _) (ha h)
  · simp only [Fin.append_left, Fin.append_right]; exact fun h ↦ absurd h.symm (hab r₂ i₁)
  · simp only [Fin.append_left, Fin.append_right]; exact fun h ↦ absurd h (hab r₁ i₂)
  · simp only [Fin.append_right]; exact fun h ↦ congrArg (Fin.natAdd n) (hb h)

private lemma forall_extendFinLe {n m : ℕ} (hnm : n ≤ m) {a : Fin n → ℂ} {b : Fin (m - n) → ℂ}
    {P : ℂ → Prop} (ha : ∀ i, P (a i)) (hb : ∀ r, P (b r)) (k : Fin m) :
    P (extendFinLe hnm a b k) := by
  rw [extendFinLe_def]
  exact Fin.addCases (motive := fun x ↦ P (Fin.append a b x))
    (fun i ↦ by simpa [Fin.append_left] using ha i)
    (fun r ↦ by simpa [Fin.append_right] using hb r) (Fin.cast (Nat.add_sub_of_le hnm).symm k)

private lemma trace_cancel_fodaWheeler {a b ab β : ℂ} (ha : a ≠ 0) (hab : (1 - β) * ab = a * b)
    {n m : ℕ} (hnm : n ≤ m) :
    (a ^ (m - n))⁻¹ * ab ^ m * (1 - β) ^ (m - n) = ab ^ n * b ^ (m - n) := by
  have hpow : ab ^ m = ab ^ n * ab ^ (m - n) := by rw [← pow_add, Nat.add_sub_of_le hnm]
  calc (a ^ (m - n))⁻¹ * ab ^ m * (1 - β) ^ (m - n)
      = (a ^ (m - n))⁻¹ * (ab ^ n * ((1 - β) * ab) ^ (m - n)) := by rw [hpow, mul_pow]; ring
    _ = ((a ^ (m - n))⁻¹ * a ^ (m - n)) * (ab ^ n * b ^ (m - n)) := by
        rw [hab, mul_pow]; ring
    _ = ab ^ n * b ^ (m - n) := by rw [inv_mul_cancel₀ (pow_ne_zero _ ha), one_mul]

private lemma snoc_forall_rel {ι : Type*} {N : ℕ} {g : Fin N → ℂ} {z : ℂ} (R : ℂ → ι → Prop)
    (hz : ∀ i, R z i) (hg : ∀ r i, R (g r) i) :
    ∀ r i, R (Fin.snoc (α := fun _ ↦ ℂ) g z r) i :=
  fun r i ↦ Fin.lastCases (by simpa using hz i) (fun r' ↦ by simpa using hg r' i) r

/-- Appendix A.1 direct Foda–Wheeler proof of Proposition 1.3 via multi-step sequential
cobounded reduction from a square lattice `K₃`
representation whenever `tr(B) ≠ 0`, `tr(Ĉ) ≠ 0`, and `tr(B Ĉ) ≠ 0`. -/
theorem partitionFn_rankOneTwist_newformulaZ_via_fodaWheeler {c : ℂ} (hc : c ≠ 0) {n m : ℕ}
    (e w s nVec : SpinSpace) {u : Fin n → ℂ} {v : Fin m → ℂ}
    (hB : (rankOneTwist e w).trace ≠ 0) (hChat : (rankOneTwist s nVec).trace ≠ 0)
    (hBC : (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) (huvc : ∀ i j, u i - v j + c ≠ 0) :
    partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) =
      rankOnePrefactor n m (rankOneTwist e w) (rankOneTwist s nVec) *
        mixedIzerginFactor c (twistBeta (rankOneTwist e w) (rankOneTwist s nVec)) u v := by
  let B := rankOneTwist e w; let Chat := rankOneTwist s nVec; let β := twistBeta B Chat
  have h1b : (1 - β) * (B * Chat).trace = B.trace * Chat.trace := one_sub_twistBeta_mul_trace hBC
  by_cases hnm : n ≤ m
  · let P : ∀ k : ℕ, (Fin k → ℂ) → Prop := fun _ g ↦ Function.Injective g ∧
      (∀ r i, g r ≠ u i) ∧ (∀ r j, g r ≠ v j) ∧ (∀ r j, g r ≠ v j - c)
    have hF := seqCoboundedTendsto_partitionFn_row_le hc hnm u v B Chat hB
    have hG := (seqCoboundedTendsto_mixedIzerginFactor_row_le hc β hnm u v).const_mul'
      ((B.trace ^ (m - n))⁻¹ * (B * Chat).trace ^ m)
    have heq := seqCoboundedTendsto_eq_of_good P (fun {k} g ⟨hg1, hg2, hg3, hg4⟩ ↦ by
        filter_upwards [eventually_cobounded_ne_forall'' g, eventually_cobounded_ne_forall'' u,
          eventually_cobounded_ne_forall'' v,
          eventually_cobounded_ne_forall'' (fun j ↦ v j - c)]
          with z hz1 hz2 hz3 hz4
        exact ⟨injective_snoc'' hg1 hz1,
          snoc_forall_rel (fun x i ↦ x ≠ u i) hz2 hg2,
          snoc_forall_rel (fun x j ↦ x ≠ v j) hz3 hg3,
          snoc_forall_rel (fun x j ↦ x ≠ v j - c) hz4 hg4⟩)
      hF hG (fun g ⟨hg1, hg2, hg3, hg4⟩ ↦ by
        have huv' : ∀ i j, extendFinLe hnm u g i ≠ v j := fun i j ↦
          forall_extendFinLe (P := fun x ↦ x ≠ v j) hnm (fun a ↦ huv a j) (fun r ↦ hg3 r j) i
        have hK3 := partitionFn_rankOneTwist_eq_K3 hc e w s nVec hBC
          (injective_extendFinLe hnm hu hg1 hg2) hv huv'
          (fun i j ↦ forall_extendFinLe (P := fun x ↦ x - v j + c ≠ 0) hnm (fun a ↦ huvc a j)
            (fun r h ↦ hg4 r j (by rw [← sub_eq_zero]; linear_combination h)) i)
        rw [← prodPair_mul_mixedIzerginFactor_self hc β huv', ← mul_assoc,
          mul_assoc _ _ (prodPair _ _ _), inv_mul_cancel₀ (prodPair_ratG_ne_zero'' hc huv'),
          mul_one] at hK3
        rw [hK3]; ring)
      ⟨fun i ↦ i.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩
    rw [heq, rankOnePrefactor_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hnm h),
      Nat.min_eq_left hnm, ← mul_assoc]; congr 1
    simpa only [B, Chat] using trace_cancel_fodaWheeler hB h1b hnm
  · have hmn : m ≤ n := Nat.le_of_not_ge hnm
    let P : ∀ k : ℕ, (Fin k → ℂ) → Prop := fun _ g ↦ Function.Injective g ∧
      (∀ r j, g r ≠ v j) ∧ (∀ r i, g r ≠ u i) ∧ (∀ r i, g r ≠ u i + c)
    have hF := seqCoboundedTendsto_partitionFn_col_le hc hmn u v B Chat hChat
    have hG := (seqCoboundedTendsto_mixedIzerginFactor_col_le hc β hmn u v).const_mul'
      ((Chat.trace ^ (n - m))⁻¹ * (B * Chat).trace ^ n)
    have heq := seqCoboundedTendsto_eq_of_good P (fun {k} g ⟨hg1, hg2, hg3, hg4⟩ ↦ by
        filter_upwards [eventually_cobounded_ne_forall'' g, eventually_cobounded_ne_forall'' v,
          eventually_cobounded_ne_forall'' u,
          eventually_cobounded_ne_forall'' (fun i ↦ u i + c)]
          with z hz1 hz2 hz3 hz4
        exact ⟨injective_snoc'' hg1 hz1,
          snoc_forall_rel (fun x j ↦ x ≠ v j) hz2 hg2,
          snoc_forall_rel (fun x i ↦ x ≠ u i) hz3 hg3,
          snoc_forall_rel (fun x i ↦ x ≠ u i + c) hz4 hg4⟩)
      hF hG (fun g ⟨hg1, hg2, hg3, hg4⟩ ↦ by
        have huv' : ∀ i j, u i ≠ extendFinLe hmn v g j := fun i j ↦
          forall_extendFinLe (P := fun x ↦ u i ≠ x) hmn (fun b ↦ huv i b)
            (fun r ↦ (hg3 r i).symm) j
        have hK3 := partitionFn_rankOneTwist_eq_K3 hc e w s nVec hBC hu
          (injective_extendFinLe hmn hv hg1 hg2) huv'
          (fun i j ↦ forall_extendFinLe (P := fun x ↦ u i - x + c ≠ 0) hmn (fun b ↦ huvc i b)
            (fun r h ↦ hg4 r i (by rw [← sub_eq_zero]; linear_combination -h)) j)
        rw [← prodPair_mul_mixedIzerginFactor_self hc β huv', ← mul_assoc,
          mul_assoc _ _ (prodPair _ _ _), inv_mul_cancel₀ (prodPair_ratG_ne_zero'' hc huv'),
          mul_one] at hK3
        rw [hK3]; ring)
      ⟨fun i ↦ i.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0⟩
    rw [heq, rankOnePrefactor_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hnm),
      Nat.min_eq_right hmn, ← mul_assoc]; congr 1
    simpa only [B, Chat] using trace_cancel_fodaWheeler hChat (by rw [h1b, mul_comm]) hmn

/-! ### Non-vacuity witnesses -/

private lemma nonvacuity_twist_eq :
    let e : SpinSpace := ![1, 1]; let w : SpinSpace := ![1, -2]
    let s : SpinSpace := ![1, 0]; let nVec : SpinSpace := ![1, 0]
    (rankOneTwist e w).trace = -1 ∧ (rankOneTwist s nVec).trace = 1 ∧
      (rankOneTwist e w * rankOneTwist s nVec).trace = 1 ∧
      twistBeta (rankOneTwist e w) (rankOneTwist s nVec) = 2 := by
  simp only [trace_rankOneTwist, trace_rankOneTwist_mul, twistBeta_def, spinPair_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-- Non-vacuity witness (`Fin 1 × Fin 2`): joint satisfiability of
`partitionFn_rankOneTwist_eq_newformulaZ`, `partitionFn_rankOneTwist_newformulaZ_via_fodaWheeler`,
and `partitionFn_rankOneTwist_eq_det_modIzerginK2Mat` at `c = 1`, `β = 2`, `u = ![0]`,
`v = ![2, 4]`, giving nonzero partition function `-13`. -/
theorem nonvacuity_newformulaZ_rect_le :
    let c : ℂ := 1
    let e : SpinSpace := ![1, 1]
    let w : SpinSpace := ![1, -2]
    let s : SpinSpace := ![1, 0]
    let nVec : SpinSpace := ![1, 0]
    let u : Fin 1 → ℂ := ![0]
    let v : Fin 2 → ℂ := ![2, 4]
    c ≠ 0 ∧ (rankOneTwist e w).trace ≠ 0 ∧ (rankOneTwist s nVec).trace ≠ 0 ∧
      (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0 ∧
      Function.Injective u ∧ Function.Injective v ∧
      (∀ i j, u i ≠ v j) ∧ (∀ i j, u i - v j + c ≠ 0) ∧
      partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) = -13 ∧
      partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) ≠ 0 := by
  obtain ⟨hc, _, hu, hv, huv, huvc, _, hfac, _⟩ := nonvacuity_rect_le
  obtain ⟨htrB, htrC, htrBC, htw⟩ := nonvacuity_twist_eq
  have hB : (rankOneTwist ![1, 1] ![1, -2]).trace ≠ 0 := by rw [htrB]; norm_num
  have hC : (rankOneTwist ![1, 0] ![1, 0]).trace ≠ 0 := by rw [htrC]; exact one_ne_zero
  have hBC : (rankOneTwist ![1, 1] ![1, -2] * rankOneTwist ![1, 0] ![1, 0]).trace ≠ 0 := by
    rw [htrBC]; exact one_ne_zero
  have hZ := partitionFn_rankOneTwist_newformulaZ_via_fodaWheeler hc _ _ _ _ hB hC hBC
    hu hv huv huvc
  rw [rankOnePrefactor_apply, ite_eq_left_iff.mpr (by decide), Nat.min_eq_left (by decide),
    htrBC, htrC, htw, hfac] at hZ
  norm_num at hZ; exact ⟨hc, hB, hC, hBC, hu, hv, huv, huvc, hZ, by rw [hZ]; norm_num⟩

/-- Non-vacuity witness (`Fin 2 × Fin 1`): joint satisfiability of
`partitionFn_rankOneTwist_eq_newformulaZ`, `partitionFn_rankOneTwist_newformulaZ_via_fodaWheeler`,
and `partitionFn_rankOneTwist_eq_K1` at `c = 1`, `β = 2`, `u = ![0, 2]`, `v = ![-2]`, giving
nonzero partition function `1`. -/
theorem nonvacuity_newformulaZ_rect_ge :
    let c : ℂ := 1
    let e : SpinSpace := ![1, 1]
    let w : SpinSpace := ![1, -2]
    let s : SpinSpace := ![1, 0]
    let nVec : SpinSpace := ![1, 0]
    let u : Fin 2 → ℂ := ![0, 2]
    let v : Fin 1 → ℂ := ![-2]
    c ≠ 0 ∧ (rankOneTwist e w).trace ≠ 0 ∧ (rankOneTwist s nVec).trace ≠ 0 ∧
      (rankOneTwist e w * rankOneTwist s nVec).trace ≠ 0 ∧
      Function.Injective u ∧ Function.Injective v ∧
      (∀ i j, u i ≠ v j) ∧ (∀ i j, u i - v j + c ≠ 0) ∧
      partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) = 1 ∧
      partitionFn c u v (rankOneTwist e w) (rankOneTwist s nVec) ≠ 0 := by
  obtain ⟨hc, _, hu, hv, huv, huvc, _, hfac, _⟩ := nonvacuity_rect_ge
  obtain ⟨htrB, htrC, htrBC, htw⟩ := nonvacuity_twist_eq
  have hB : (rankOneTwist ![1, 1] ![1, -2]).trace ≠ 0 := by rw [htrB]; norm_num
  have hC : (rankOneTwist ![1, 0] ![1, 0]).trace ≠ 0 := by rw [htrC]; exact one_ne_zero
  have hBC : (rankOneTwist ![1, 1] ![1, -2] * rankOneTwist ![1, 0] ![1, 0]).trace ≠ 0 := by
    rw [htrBC]; exact one_ne_zero
  have hZ := partitionFn_rankOneTwist_newformulaZ_via_fodaWheeler hc _ _ _ _ hB hC hBC
    hu hv huv huvc
  rw [rankOnePrefactor_apply, ite_eq_right_iff.mpr (by decide), Nat.min_eq_right (by decide),
    htrBC, htrB, htw, hfac] at hZ
  norm_num at hZ; exact ⟨hc, hB, hC, hBC, hu, hv, huv, huvc, hZ, by rw [hZ]; norm_num⟩

/-- Non-vacuity witness (`Fin 2 × Fin 2` DWBC): joint satisfiability of
`partitionFn_dwbc_eq_modIzerginK3` at `c = 1`, `β = 1`, `u = ![0, 2]`, `v = ![-2, -4]`, giving
nonzero partition function `37`. -/
theorem nonvacuity_dwbc_fin_two :
    let c : ℂ := 1
    let u : Fin 2 → ℂ := ![0, 2]
    let v : Fin 2 → ℂ := ![-2, -4]
    c ≠ 0 ∧ Function.Injective u ∧ Function.Injective v ∧
      (∀ i j, u i ≠ v j) ∧ (∀ i j, u i - v j + c ≠ 0) ∧
      partitionFn c u v (rankOneTwist ketDown ketUp) (rankOneTwist ketUp ketDown) = 37 ∧
      partitionFn c u v (rankOneTwist ketDown ketUp) (rankOneTwist ketUp ketDown) ≠ 0 := by
  obtain ⟨hc, hu, hv, huv, huvc, _, _, _, _, _, _⟩ := nonvacuity_square
  have hdwbc := partitionFn_dwbc_eq_modIzerginK3 hc hu hv huv huvc
  have hk3 : modIzerginK3 1 1 ![0, 2] ![-2, -4] = 37 / 192 := by
    rw [modIzerginK3_apply, Matrix.det_fin_two, prodPair_apply, vdmDelta_eq_prod_sub_div,
      vdmDeltaPrime_eq_prod_sub_div]
    simp_rw [Fin.prod_univ_two, Matrix.of_apply]
    rw [show Finset.Ioi (0 : Fin 2) = {1} from by ext j; fin_cases j <;> simp,
      show Finset.Ioi (1 : Fin 2) = ∅ from by ext j; fin_cases j <;> simp]
    norm_num [ratH_def, phiBeta_def]
  have hpp : prodPair (ratG 1) ![0, 2] ![-2, -4] = 1 / 192 := by
    simp [prodPair_apply, Fin.prod_univ_two, ratG_def]; norm_num
  rw [hk3, hpp] at hdwbc; norm_num at hdwbc
  exact ⟨hc, hu, hv, huv, huvc, hdwbc, by rw [hdwbc]; norm_num⟩

end Papers.arxiv_2509_11797
