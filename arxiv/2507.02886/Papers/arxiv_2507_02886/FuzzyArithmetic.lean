module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Kim Nhung Dang, Benedikt Peterseim,
   Milan Lopuhaä-Zwakenberg, Mariëlle Stoelinga, "Fuzzy Fault Trees: the Fast and the Formal",
   arXiv:2507.02886 (v2), https://arxiv.org/abs/2507.02886v2, DOI:
   https://doi.org/10.1007/978-3-032-05792-1_14. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.FuzzyInteraction
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2507_02886.AlphaCut

/-!
# Alpha-Cut Fuzzy Arithmetic, Trapezoidal Formulas, and Non-Closure under Multiplication

This module formalizes the Zadeh-extended arithmetic formulas and worked triangular multiplication
example from Section 3.1 (lines 171–178) and Section 6.1 (lines 189–216) of *Fuzzy Fault Trees:
the Fast and the Formal* (`arXiv:2507.02886v2`) under standard Lean axioms:

1. **Bridges to `FuzzySet.trapezoidalMembership`
   (`PaperLib.Logic.ManyValued.FuzzyInteraction`)**:
   `coe_trap_eq_trapezoidalMembership` and `isAdmissibleFuzzySet_trap` on non-degenerate
   trapezoids (`a < b`, `b ≤ c`, `c < d`).
2. **Interval $\alpha$-cut arithmetic on regular fuzzy numbers**:
   `fuzzyAdd_alphaCut`, `fuzzySub_alphaCut`, `fuzzySub_crisp_one_alphaCut`, and
   `fuzzyMul_alphaCut_of_isNonnegative`, together with exact trapezoidal closure under addition and
   subtraction (`trap_fuzzyAdd_trap`, `trap_fuzzySub_trap`).
3. **Non-preservation of triangular/trapezoidal shape under multiplication**:
   $\alpha$-cut interval $[\alpha^2 + 4\alpha + 3, 2\alpha^2 - 12\alpha + 18]$
   (`tri_fuzzyMul_tri_alphaCut`), exact radical membership function (`coe_tri_fuzzyMul_tri`), and
   non-existence of any trapezoidal or triangular representation
   (`not_exists_trap_eq_tri_fuzzyMul_tri`, `not_exists_tri_eq_tri_fuzzyMul_tri`) for
   $\triangle_{1,2,3} \;\widetilde{\cdot}\; \triangle_{3,4,6}$.

## Main declarations

- `Papers.arxiv_2507_02886.coe_trap_eq_trapezoidalMembership`,
  `Papers.arxiv_2507_02886.isAdmissibleFuzzySet_trap`
- `Papers.arxiv_2507_02886.fuzzyAdd_alphaCut`,
  `Papers.arxiv_2507_02886.fuzzySub_alphaCut`,
  `Papers.arxiv_2507_02886.fuzzySub_crisp_one_alphaCut`,
  `Papers.arxiv_2507_02886.fuzzyMul_alphaCut_of_isNonnegative`,
  `Papers.arxiv_2507_02886.trap_fuzzyAdd_trap`,
  `Papers.arxiv_2507_02886.trap_fuzzySub_trap`
- `Papers.arxiv_2507_02886.tri_fuzzyMul_tri_alphaCut`,
  `Papers.arxiv_2507_02886.coe_tri_fuzzyMul_tri`,
  `Papers.arxiv_2507_02886.not_exists_trap_eq_tri_fuzzyMul_tri`,
  `Papers.arxiv_2507_02886.not_exists_tri_eq_tri_fuzzyMul_tri`

## Source correspondence

- `sections/fuzzy_theory.tex` (lines 171–178) and `sections/intro.tex` (lines 50–55):
  `trap_fuzzyAdd_trap`, `trap_fuzzySub_trap`, `not_exists_trap_eq_tri_fuzzyMul_tri`,
  `not_exists_tri_eq_tri_fuzzyMul_tri`.
- `sections/calculation.tex` (lines 189–216): `fuzzyAdd_alphaCut`, `fuzzySub_alphaCut`,
  `fuzzySub_crisp_one_alphaCut`, `fuzzyMul_alphaCut_of_isNonnegative`, `tri_123_alphaCut`,
  `tri_346_alphaCut`, `tri_fuzzyMul_tri_alphaCut`, `coe_tri_fuzzyMul_tri`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_02886

/-! ### 1. Bridge to `FuzzySet.trapezoidalMembership` -/

/-- Bridge to `FuzzySet.trapezoidalMembership` (`PaperLib.Logic.ManyValued.FuzzyInteraction`)
when `a < b`, `b ≤ c`, and `c < d` (while `trap` also covers degenerate `a = b` and `c = d`). -/
theorem coe_trap_eq_trapezoidalMembership {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (x : ℝ) :
    (trap a b c d hab.le hbc hcd.le x : ℝ) = FuzzySet.trapezoidalMembership a b c d x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdc : 0 < d - c := sub_pos.mpr hcd
  rw [coe_trap_eq, FuzzySet.trapezoidalMembership_apply]
  split_ifs with h₁ h₂ h₃
  · have hleft : 1 ≤ (x - a) / (b - a) := (one_le_div hba).mpr (by linarith [h₁.1])
    have hright : 1 ≤ (d - x) / (d - c) := (one_le_div hdc).mpr (by linarith [h₁.2])
    rw [min_eq_right hleft, min_eq_left hright, max_eq_right zero_le_one]
  · have hleft_le : (x - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith [h₂.2])
    have hright : 1 ≤ (d - x) / (d - c) := (one_le_div hdc).mpr (by linarith [h₂.2])
    rw [min_eq_left hleft_le, min_eq_left (hleft_le.trans hright),
      max_eq_right (div_nonneg (by linarith [h₂.1]) hba.le)]
  · have hleft : 1 ≤ (x - a) / (b - a) := (one_le_div hba).mpr (by linarith [h₃.1])
    have hright_le : (d - x) / (d - c) ≤ 1 := (div_le_one hdc).mpr (by linarith [h₃.1])
    rw [min_eq_right hleft, min_eq_right hright_le,
      max_eq_right (div_nonneg (by linarith [h₃.2]) hdc.le)]
  · symm
    refine max_eq_left ?_
    rcases lt_or_ge x b with hxb | hbx
    · have hxa : x ≤ a := le_of_not_gt fun hax ↦ h₂ ⟨hax, hxb⟩
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)
    · have hcx : c < x := lt_of_not_ge fun hxc ↦ h₁ ⟨hbx, hxc⟩
      have hdx : d ≤ x := le_of_not_gt fun hxd ↦ h₃ ⟨hcx, hxd⟩
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hdc.le)

/-- Every non-degenerate trapezoidal fuzzy number (`a < b`, `b ≤ c`, `c < d`) defines an admissible
fuzzy set (`FuzzySet.IsAdmissibleFuzzySet`) on `[a, d]`. -/
theorem isAdmissibleFuzzySet_trap {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    FuzzySet.IsAdmissibleFuzzySet (fun x ↦ (trap a b c d hab.le hbc hcd.le x : ℝ))
      (Set.Icc a d) := by
  have hEq : (fun x ↦ (trap a b c d hab.le hbc hcd.le x : ℝ)) =
      FuzzySet.trapezoidalMembership a b c d :=
    funext (coe_trap_eq_trapezoidalMembership hab hbc hcd)
  rw [hEq]
  exact FuzzySet.isAdmissibleFuzzySet_trapezoidalMembership hab hbc hcd

/-! ### 2. Interval alpha-cut arithmetic and trapezoidal addition/subtraction -/

private theorem zadehExt₂_eq_restrictSet_fin2 {I : Set ℝ} (op : ℝ → ℝ → ℝ)
    {x₁ x₂ : FuzzyNumber} (hx₁ : x₁.IsSupportedIn I) (hx₂ : x₂.IsSupportedIn I) :
    zadehExt₂ op x₁ x₂ =
      zadehExt (fun v : Fin 2 → I ↦ op (v 0 : ℝ) (v 1 : ℝ))
        (fun i ↦ (![x₁, x₂] i).restrictSet I) := by
  rw [zadehExt₂_eq_zadehExt_fin2,
    zadehExt_eq_restrictSet_of_isSupportedIn (Fin.forall_fin_two.mpr ⟨hx₁, hx₂⟩)]

/-- Positive $\alpha$-cut formula for Zadeh-extended addition of regular fuzzy numbers:
$(\mathsf{x}_1 \;\widetilde{+}\; \mathsf{x}_2)^{(\alpha)} =
[\mathsf{x}_1^{(\alpha, l)} + \mathsf{x}_2^{(\alpha, l)},
 \mathsf{x}_1^{(\alpha, r)} + \mathsf{x}_2^{(\alpha, r)}]$. -/
theorem fuzzyAdd_alphaCut {x₁ x₂ : FuzzyNumber} (hx₁ : x₁.IsRegular) (hx₂ : x₂.IsRegular)
    {α : unitInterval} (hα : 0 < α) :
    (fuzzyAdd x₁ x₂).alphaCut α =
      Set.Icc (x₁.leftEndpoint α + x₂.leftEndpoint α)
        (x₁.rightEndpoint α + x₂.rightEndpoint α) := by
  have hsupp₁ : x₁.IsSupportedIn Set.univ :=
    FuzzyElem.isSupportedIn_iff.mpr fun _ ht ↦ (ht trivial).elim
  have hsupp₂ : x₂.IsSupportedIn Set.univ :=
    FuzzyElem.isSupportedIn_iff.mpr fun _ ht ↦ (ht trivial).elim
  let f : (Fin 2 → (Set.univ : Set ℝ)) → ℝ := fun v ↦ (v 0 : ℝ) + (v 1 : ℝ)
  have hf_cont : Continuous f :=
    (continuous_subtype_val.comp (continuous_apply 0)).add
      (continuous_subtype_val.comp (continuous_apply 1))
  rw [fuzzyAdd_def, zadehExt₂_eq_restrictSet_fin2 (· + ·) hsupp₁ hsupp₂,
    zadehExt_alphaCut_eq_Icc_of_monotone isClosed_univ (Fin.forall_fin_two.mpr ⟨hx₁, hx₂⟩)
      (Fin.forall_fin_two.mpr ⟨hsupp₁, hsupp₂⟩) hf_cont (fun _ _ h ↦ add_le_add (h 0) (h 1)) hα]
  simp [f]

/-- Positive $\alpha$-cut formula for Zadeh-extended subtraction of regular fuzzy numbers:
$(\mathsf{x}_1 \;\widetilde{-}\; \mathsf{x}_2)^{(\alpha)} =
[\mathsf{x}_1^{(\alpha, l)} - \mathsf{x}_2^{(\alpha, r)},
 \mathsf{x}_1^{(\alpha, r)} - \mathsf{x}_2^{(\alpha, l)}]$. -/
theorem fuzzySub_alphaCut {x₁ x₂ : FuzzyNumber} (hx₁ : x₁.IsRegular) (hx₂ : x₂.IsRegular)
    {α : unitInterval} (hα : 0 < α) :
    (fuzzySub x₁ x₂).alphaCut α =
      Set.Icc (x₁.leftEndpoint α - x₂.rightEndpoint α)
        (x₁.rightEndpoint α - x₂.leftEndpoint α) := by
  have hsupp₁ : x₁.IsSupportedIn Set.univ :=
    FuzzyElem.isSupportedIn_iff.mpr fun _ ht ↦ (ht trivial).elim
  have hsupp₂ : x₂.IsSupportedIn Set.univ :=
    FuzzyElem.isSupportedIn_iff.mpr fun _ ht ↦ (ht trivial).elim
  have hg : Continuous (fun v : Fin 2 → (Set.univ : Set ℝ) ↦ (v 0 : ℝ) - (v 1 : ℝ)) :=
    (continuous_subtype_val.comp (continuous_apply 0)).sub
      (continuous_subtype_val.comp (continuous_apply 1))
  rw [fuzzySub_def, zadehExt₂_eq_zadehExt_fin2, zadehExt_real_alphaCut_eq_image isClosed_univ
    (Fin.forall_fin_two.mpr ⟨hx₁, hx₂⟩) (Fin.forall_fin_two.mpr ⟨hsupp₁, hsupp₂⟩) hg hα]
  have hcut₁ := hx₁.alphaCut_eq_Icc hα
  have hcut₂ := hx₂.alphaCut_eq_Icc hα
  have hlr₁ := hx₁.leftEndpoint_le_rightEndpoint hα
  have hlr₂ := hx₂.leftEndpoint_le_rightEndpoint hα
  ext y; constructor
  · rintro ⟨w, hw, rfl⟩
    have hw0 : w 0 ∈ Set.Icc (x₁.leftEndpoint α) (x₁.rightEndpoint α) := hcut₁ ▸ hw 0
    have hw1 : w 1 ∈ Set.Icc (x₂.leftEndpoint α) (x₂.rightEndpoint α) := hcut₂ ▸ hw 1
    exact ⟨sub_le_sub hw0.1 hw1.2, sub_le_sub hw0.2 hw1.1⟩
  · rintro ⟨hyl, hyr⟩
    by_cases hsame : x₁.leftEndpoint α - x₂.rightEndpoint α =
        x₁.rightEndpoint α - x₂.leftEndpoint α
    · refine ⟨![x₁.leftEndpoint α, x₂.rightEndpoint α], Fin.forall_fin_two.mpr
        ⟨hcut₁ ▸ ⟨le_rfl, hlr₁⟩, hcut₂ ▸ ⟨hlr₂, le_rfl⟩⟩, by simp; linarith⟩
    · have hpos : 0 < (x₁.rightEndpoint α - x₂.leftEndpoint α) -
          (x₁.leftEndpoint α - x₂.rightEndpoint α) :=
        lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (Ne.symm hsame)).symm
      let s : ℝ := (y - (x₁.leftEndpoint α - x₂.rightEndpoint α)) /
        ((x₁.rightEndpoint α - x₂.leftEndpoint α) - (x₁.leftEndpoint α - x₂.rightEndpoint α))
      have hs0 : 0 ≤ s := div_nonneg (by linarith) hpos.le
      have hs1 : s ≤ 1 := (div_le_one hpos).mpr (by linarith)
      let w0 := (1 - s) * x₁.leftEndpoint α + s * x₁.rightEndpoint α
      let w1 := (1 - s) * x₂.rightEndpoint α + s * x₂.leftEndpoint α
      refine ⟨![w0, w1], Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_⟩
      · change w0 ∈ x₁.alphaCut α; rw [hcut₁, Set.mem_Icc]; exact ⟨by nlinarith, by nlinarith⟩
      · change w1 ∈ x₂.alphaCut α; rw [hcut₂, Set.mem_Icc]; exact ⟨by nlinarith, by nlinarith⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, w0, w1, s]
        have hne := hpos.ne'; field_simp [hne]; ring

/-- Positive $\alpha$-cut formula for $1 \;\widetilde{-}\; \mathsf{x}$ on a regular fuzzy number
`x`: $(1 \;\widetilde{-}\; \mathsf{x})^{(\alpha)} = [1 - \mathsf{x}^{(\alpha, r)},
1 - \mathsf{x}^{(\alpha, l)}]$. -/
theorem fuzzySub_crisp_one_alphaCut {x : FuzzyNumber} (hx : x.IsRegular)
    {α : unitInterval} (hα : 0 < α) :
    (fuzzySub (FuzzyElem.crisp 1) x).alphaCut α =
      Set.Icc (1 - x.rightEndpoint α) (1 - x.leftEndpoint α) := by
  have h1 : (FuzzyElem.crisp (1 : ℝ)).alphaCut α = Set.Icc 1 1 := by
    rw [crisp_eq_intervalFuzzy 1]; exact intervalFuzzy_alphaCut 1 1 le_rfl hα
  obtain ⟨hl1, hr1⟩ := FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc le_rfl h1
  rw [fuzzySub_alphaCut (isRegular_crisp 1) hx hα, ← hl1, ← hr1]

/-- Positive $\alpha$-cut formula for Zadeh-extended multiplication of nonnegative regular fuzzy
numbers: $(\mathsf{x}_1 \;\widetilde{\cdot}\; \mathsf{x}_2)^{(\alpha)} =
[\mathsf{x}_1^{(\alpha, l)} \mathsf{x}_2^{(\alpha, l)},
 \mathsf{x}_1^{(\alpha, r)} \mathsf{x}_2^{(\alpha, r)}]$. -/
theorem fuzzyMul_alphaCut_of_isNonnegative {x₁ x₂ : FuzzyNumber}
    (hx₁ : x₁.IsRegular) (hx₂ : x₂.IsRegular)
    (hnn₁ : x₁.IsNonnegative) (hnn₂ : x₂.IsNonnegative)
    {α : unitInterval} (hα : 0 < α) :
    (fuzzyMul x₁ x₂).alphaCut α =
      Set.Icc (x₁.leftEndpoint α * x₂.leftEndpoint α)
        (x₁.rightEndpoint α * x₂.rightEndpoint α) := by
  let I : Set ℝ := Set.Ici 0
  have hsupp₁ : x₁.IsSupportedIn I := FuzzyElem.isNonnegative_iff_isSupportedIn_Ici.mp hnn₁
  have hsupp₂ : x₂.IsSupportedIn I := FuzzyElem.isNonnegative_iff_isSupportedIn_Ici.mp hnn₂
  let f : (Fin 2 → I) → ℝ := fun v ↦ (v 0 : ℝ) * (v 1 : ℝ)
  have hf_cont : Continuous f :=
    (continuous_subtype_val.comp (continuous_apply 0)).mul
      (continuous_subtype_val.comp (continuous_apply 1))
  have hf_mono : Monotone f := fun u v huv ↦ mul_le_mul (huv 0) (huv 1) (u 1).2 (v 0).2
  rw [fuzzyMul_def, zadehExt₂_eq_restrictSet_fin2 (· * ·) hsupp₁ hsupp₂,
    zadehExt_alphaCut_eq_Icc_of_monotone isClosed_Ici (Fin.forall_fin_two.mpr ⟨hx₁, hx₂⟩)
      (Fin.forall_fin_two.mpr ⟨hsupp₁, hsupp₂⟩) hf_cont hf_mono hα]
  simp [f]

/-- Exact trapezoidal addition formula:
$$\mathsf{trap}_{a_1, a_2, a_3, a_4} \;\widetilde{+}\; \mathsf{trap}_{b_1, b_2, b_3, b_4} =
  \mathsf{trap}_{a_1 + b_1, a_2 + b_2, a_3 + b_3, a_4 + b_4}.$$ -/
theorem trap_fuzzyAdd_trap (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ)
    (ha₁₂ : a₁ ≤ a₂) (ha₂₃ : a₂ ≤ a₃) (ha₃₄ : a₃ ≤ a₄)
    (hb₁₂ : b₁ ≤ b₂) (hb₂₃ : b₂ ≤ b₃) (hb₃₄ : b₃ ≤ b₄) :
    fuzzyAdd (trap a₁ a₂ a₃ a₄ ha₁₂ ha₂₃ ha₃₄) (trap b₁ b₂ b₃ b₄ hb₁₂ hb₂₃ hb₃₄) =
      trap (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) (a₄ + b₄)
        (add_le_add ha₁₂ hb₁₂) (add_le_add ha₂₃ hb₂₃) (add_le_add ha₃₄ hb₃₄) := by
  refine FuzzyElem.ext_alphaCut fun α hα ↦ ?_
  obtain ⟨hla, hra⟩ := FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc (by nlinarith [α.2.1, α.2.2])
    (trap_alphaCut a₁ a₂ a₃ a₄ ha₁₂ ha₂₃ ha₃₄ hα)
  obtain ⟨hlb, hrb⟩ := FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc (by nlinarith [α.2.1, α.2.2])
    (trap_alphaCut b₁ b₂ b₃ b₄ hb₁₂ hb₂₃ hb₃₄ hα)
  rw [fuzzyAdd_alphaCut (isRegular_trap a₁ a₂ a₃ a₄ ha₁₂ ha₂₃ ha₃₄)
      (isRegular_trap b₁ b₂ b₃ b₄ hb₁₂ hb₂₃ hb₃₄) hα,
    trap_alphaCut (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) (a₄ + b₄)
      (add_le_add ha₁₂ hb₁₂) (add_le_add ha₂₃ hb₂₃) (add_le_add ha₃₄ hb₃₄) hα,
    ← hla, ← hra, ← hlb, ← hrb]; congr 1 <;> ring

/-- Exact trapezoidal subtraction formula:
$$\mathsf{trap}_{a_1, a_2, a_3, a_4} \;\widetilde{-}\; \mathsf{trap}_{b_1, b_2, b_3, b_4} =
  \mathsf{trap}_{a_1 - b_4, a_2 - b_3, a_3 - b_2, a_4 - b_1}.$$ -/
theorem trap_fuzzySub_trap (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ)
    (ha₁₂ : a₁ ≤ a₂) (ha₂₃ : a₂ ≤ a₃) (ha₃₄ : a₃ ≤ a₄)
    (hb₁₂ : b₁ ≤ b₂) (hb₂₃ : b₂ ≤ b₃) (hb₃₄ : b₃ ≤ b₄) :
    fuzzySub (trap a₁ a₂ a₃ a₄ ha₁₂ ha₂₃ ha₃₄) (trap b₁ b₂ b₃ b₄ hb₁₂ hb₂₃ hb₃₄) =
      trap (a₁ - b₄) (a₂ - b₃) (a₃ - b₂) (a₄ - b₁)
        (sub_le_sub ha₁₂ hb₃₄) (sub_le_sub ha₂₃ hb₂₃) (sub_le_sub ha₃₄ hb₁₂) := by
  refine FuzzyElem.ext_alphaCut fun α hα ↦ ?_
  obtain ⟨hla, hra⟩ := FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc (by nlinarith [α.2.1, α.2.2])
    (trap_alphaCut a₁ a₂ a₃ a₄ ha₁₂ ha₂₃ ha₃₄ hα)
  obtain ⟨hlb, hrb⟩ := FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc (by nlinarith [α.2.1, α.2.2])
    (trap_alphaCut b₁ b₂ b₃ b₄ hb₁₂ hb₂₃ hb₃₄ hα)
  rw [fuzzySub_alphaCut (isRegular_trap a₁ a₂ a₃ a₄ ha₁₂ ha₂₃ ha₃₄)
      (isRegular_trap b₁ b₂ b₃ b₄ hb₁₂ hb₂₃ hb₃₄) hα,
    trap_alphaCut (a₁ - b₄) (a₂ - b₃) (a₃ - b₂) (a₄ - b₁)
      (sub_le_sub ha₁₂ hb₃₄) (sub_le_sub ha₂₃ hb₂₃) (sub_le_sub ha₃₄ hb₁₂) hα,
    ← hla, ← hra, ← hlb, ← hrb]; congr 1 <;> ring

/-! ### 3. Worked triangular multiplication example -/

/-- Positive $\alpha$-cut $\triangle_{1,2,3}^{(\alpha)} = [1 + \alpha, 3 - \alpha]$. -/
theorem tri_123_alphaCut {α : unitInterval} (hα : 0 < α) :
    (tri 1 2 3 (by norm_num) (by norm_num)).alphaCut α =
      Set.Icc (1 + (α : ℝ)) (3 - (α : ℝ)) := by
  rw [tri_alphaCut 1 2 3 (by norm_num) (by norm_num) hα]; congr 1 <;> ring

/-- Positive $\alpha$-cut $\triangle_{3,4,6}^{(\alpha)} = [3 + \alpha, 6 - 2\alpha]$. -/
theorem tri_346_alphaCut {α : unitInterval} (hα : 0 < α) :
    (tri 3 4 6 (by norm_num) (by norm_num)).alphaCut α =
      Set.Icc (3 + (α : ℝ)) (6 - 2 * (α : ℝ)) := by
  rw [tri_alphaCut 3 4 6 (by norm_num) (by norm_num) hα]; congr 1 <;> ring

/-- Quadratic $\alpha$-cut interval of $\triangle_{1,2,3} \;\widetilde{\cdot}\; \triangle_{3,4,6}$:
$$(\triangle_{1,2,3} \;\widetilde{\cdot}\; \triangle_{3,4,6})^{(\alpha)} =
  [\alpha^2 + 4\alpha + 3,\; 2\alpha^2 - 12\alpha + 18].$$ -/
theorem tri_fuzzyMul_tri_alphaCut {α : unitInterval} (hα : 0 < α) :
    (fuzzyMul (tri 1 2 3 (by norm_num) (by norm_num))
      (tri 3 4 6 (by norm_num) (by norm_num))).alphaCut α =
      Set.Icc ((α : ℝ) ^ 2 + 4 * (α : ℝ) + 3) (2 * (α : ℝ) ^ 2 - 12 * (α : ℝ) + 18) := by
  have hnn₁ : (tri 1 2 3 (by norm_num) (by norm_num)).IsNonnegative :=
    FuzzyElem.isNonnegative_iff.mpr fun x hx ↦
      FuzzyElem.isSupportedIn_iff.mp (isSupportedIn_tri 1 2 3 (by norm_num) (by norm_num)) x
        (by rw [Set.mem_Icc]; intro h; linarith [h.1])
  have hnn₂ : (tri 3 4 6 (by norm_num) (by norm_num)).IsNonnegative :=
    FuzzyElem.isNonnegative_iff.mpr fun x hx ↦
      FuzzyElem.isSupportedIn_iff.mp (isSupportedIn_tri 3 4 6 (by norm_num) (by norm_num)) x
        (by rw [Set.mem_Icc]; intro h; linarith [h.1])
  obtain ⟨hl₁, hr₁⟩ := FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc (by nlinarith [α.2.1, α.2.2])
    (tri_alphaCut 1 2 3 (by norm_num) (by norm_num) hα)
  obtain ⟨hl₂, hr₂⟩ := FuzzyElem.eq_endpoints_of_alphaCut_eq_Icc (by nlinarith [α.2.1, α.2.2])
    (tri_alphaCut 3 4 6 (by norm_num) (by norm_num) hα)
  rw [fuzzyMul_alphaCut_of_isNonnegative (isRegular_tri 1 2 3 (by norm_num) (by norm_num))
      (isRegular_tri 3 4 6 (by norm_num) (by norm_num)) hnn₁ hnn₂ hα,
    ← hl₁, ← hr₁, ← hl₂, ← hr₂]; congr 1 <;> ring

/-- Exact piecewise radical membership function of
$\triangle_{1,2,3} \;\widetilde{\cdot}\; \triangle_{3,4,6}$:
$$(\triangle_{1,2,3} \;\widetilde{\cdot}\; \triangle_{3,4,6})[x] = \begin{cases}
  -2 + \sqrt{1 + x}, & \text{if } 3 \le x \le 8,\\
  \frac{6 - \sqrt{2x}}{2}, & \text{if } 8 < x \le 18,\\
  0, & \text{otherwise.}
\end{cases}$$ -/
theorem coe_tri_fuzzyMul_tri (x : ℝ) :
    ((fuzzyMul (tri 1 2 3 (by norm_num) (by norm_num))
        (tri 3 4 6 (by norm_num) (by norm_num))) x : ℝ) =
      if 3 ≤ x ∧ x ≤ 8 then -2 + Real.sqrt (1 + x)
      else if 8 < x ∧ x ≤ 18 then (6 - Real.sqrt (2 * x)) / 2 else 0 := by
  let g : FuzzyNumber :=
    ⟨fun t ↦
      if h₁ : 3 ≤ t ∧ t ≤ 8 then
        ⟨-2 + Real.sqrt (1 + t), by
          have h4 : (2 : ℝ) ≤ Real.sqrt (1 + t) := by
            rw [Real.le_sqrt (by norm_num) (by linarith [h₁.1])]; linarith [h₁.1]
          linarith, by
          have h9 : Real.sqrt (1 + t) ≤ 3 :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [h₁.2]⟩
          linarith⟩
      else if h₂ : 8 < t ∧ t ≤ 18 then
        ⟨(6 - Real.sqrt (2 * t)) / 2, by
          have h36 : Real.sqrt (2 * t) ≤ 6 :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [h₂.2]⟩
          linarith, by
          have h16 : (4 : ℝ) ≤ Real.sqrt (2 * t) := by
            rw [Real.le_sqrt (by norm_num) (by linarith [h₂.1])]; linarith [h₂.1]
          linarith⟩
      else 0⟩
  have hg_coe : ∀ t : ℝ, (g t : ℝ) =
      if 3 ≤ t ∧ t ≤ 8 then -2 + Real.sqrt (1 + t)
      else if 8 < t ∧ t ≤ 18 then (6 - Real.sqrt (2 * t)) / 2 else 0 := fun t ↦ by
    dsimp only [g, FuzzySet.LFuzzySet.mk_apply]; split_ifs <;> rfl
  suffices hEq : fuzzyMul (tri 1 2 3 (by norm_num) (by norm_num))
      (tri 3 4 6 (by norm_num) (by norm_num)) = g by rw [hEq, hg_coe]
  refine FuzzyElem.ext_alphaCut fun α hα ↦ ?_
  rw [tri_fuzzyMul_tri_alphaCut hα]
  have hα_pos : (0 : ℝ) < α := hα
  have hα_le : (α : ℝ) ≤ 1 := α.2.2
  ext t; rw [Set.mem_Icc, FuzzyElem.mem_alphaCut_iff, ← Subtype.coe_le_coe, hg_coe]
  split_ifs with h₁ h₂
  · constructor
    · rintro ⟨hl, _⟩
      have hrt : (α : ℝ) + 2 ≤ Real.sqrt (1 + t) := by
        rw [Real.le_sqrt (by linarith) (by linarith [h₁.1])]; nlinarith
      linarith
    · intro hle
      have hrt : (α : ℝ) + 2 ≤ Real.sqrt (1 + t) := by linarith
      rw [Real.le_sqrt (by linarith) (by linarith [h₁.1])] at hrt
      exact ⟨by nlinarith, by nlinarith [h₁.2]⟩
  · constructor
    · rintro ⟨_, hr⟩
      have hrt : Real.sqrt (2 * t) ≤ 6 - 2 * (α : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      linarith
    · intro hle
      have hsq := (Real.sqrt_le_iff.mp (by linarith : Real.sqrt (2 * t) ≤ 6 - 2 * (α : ℝ))).2
      exact ⟨by nlinarith [h₂.1], by nlinarith⟩
  · constructor
    · rintro ⟨hl, hr⟩; exfalso
      rcases le_or_gt t 8 with ht8 | ht8
      · exact h₁ ⟨by nlinarith, ht8⟩
      · exact h₂ ⟨ht8, by nlinarith⟩
    · intro hle; linarith

/-- Zadeh-extended multiplication does not preserve trapezoidal fuzzy numbers:
$\triangle_{1,2,3} \;\widetilde{\cdot}\; \triangle_{3,4,6}$ is not equal to `trap a b c d` for any
`a ≤ b ≤ c ≤ d`. -/
theorem not_exists_trap_eq_tri_fuzzyMul_tri :
    ¬ ∃ (a b c d : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d),
      fuzzyMul (tri 1 2 3 (by norm_num) (by norm_num))
        (tri 3 4 6 (by norm_num) (by norm_num)) = trap a b c d hab hbc hcd := by
  rintro ⟨a, b, c, d, hab, hbc, hcd, hEq⟩
  have hleft : ∀ (α : unitInterval), 0 < α →
      (α : ℝ) ^ 2 + 4 * (α : ℝ) + 3 = (b - a) * (α : ℝ) + a := fun α hα ↦ by
    have hcuts : (fuzzyMul (tri 1 2 3 (by norm_num) (by norm_num))
          (tri 3 4 6 (by norm_num) (by norm_num))).alphaCut α =
        (trap a b c d hab hbc hcd).alphaCut α := by rw [hEq]
    rw [tri_fuzzyMul_tri_alphaCut hα, trap_alphaCut a b c d hab hbc hcd hα] at hcuts
    have h1 := congrArg sInf hcuts
    rwa [csInf_Icc (by nlinarith [α.2.1, α.2.2]), csInf_Icc (by nlinarith [α.2.1, α.2.2])] at h1
  have h_one := hleft 1 zero_lt_one
  have h_half := hleft ⟨1 / 2, by norm_num, by norm_num⟩ (by change (0 : ℝ) < 1 / 2; norm_num)
  have h_quarter := hleft ⟨1 / 4, by norm_num, by norm_num⟩ (by change (0 : ℝ) < 1 / 4; norm_num)
  change (1 : ℝ) ^ 2 + 4 * 1 + 3 = (b - a) * 1 + a at h_one
  change (1 / 2 : ℝ) ^ 2 + 4 * (1 / 2 : ℝ) + 3 = (b - a) * (1 / 2 : ℝ) + a at h_half
  change (1 / 4 : ℝ) ^ 2 + 4 * (1 / 4 : ℝ) + 3 = (b - a) * (1 / 4 : ℝ) + a at h_quarter
  linarith

/-- Zadeh-extended multiplication does not preserve triangular fuzzy numbers:
$\triangle_{1,2,3} \;\widetilde{\cdot}\; \triangle_{3,4,6}$ is not equal to `tri a b d` for any
`a ≤ b ≤ d`. -/
theorem not_exists_tri_eq_tri_fuzzyMul_tri :
    ¬ ∃ (a b d : ℝ) (hab : a ≤ b) (hbd : b ≤ d),
      fuzzyMul (tri 1 2 3 (by norm_num) (by norm_num))
        (tri 3 4 6 (by norm_num) (by norm_num)) = tri a b d hab hbd := by
  rintro ⟨a, b, d, hab, hbd, hEq⟩
  rw [tri_def a b d hab hbd] at hEq
  exact not_exists_trap_eq_tri_fuzzyMul_tri ⟨a, b, b, d, hab, le_rfl, hbd, hEq⟩

end Papers.arxiv_2507_02886
