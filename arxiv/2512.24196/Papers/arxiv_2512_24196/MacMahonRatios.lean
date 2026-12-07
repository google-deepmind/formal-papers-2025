module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Lin, "On the 1-leg Donaldson-Thomas
   $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex", arXiv:2512.24196, https://arxiv.org/abs/2512.24196.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.AsymptoticPartition

/-!
# Compound MacMahon Ratios and Formal Color Indeterminate Identities

Klein four-group color conventions, formal indeterminate non-pole properties, compound and shifted
MacMahon ratio functions, and exact algebraic ratio simplifications from Yijie Lin, *"On the 1-leg
Donaldson-Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_24196.Z2Z2`, `color0`–`colorC`, `swapABEquiv`, `swap0CEquiv`: Klein
  four-group color elements and variable-exchange involutions.
- `Papers.arxiv_2512_24196.qVar`, `q0`, `qa`, `qb`, `qc`, `qProd`: formal color indeterminates in
  `MvPowerSeries.FormalSeriesField`, `IsFormalQPair` closure, and Laurent non-pole theorems.
- `Papers.arxiv_2512_24196.macMahonHat`, `macMahonTildeSub0`/`1`, `macMahonHatSub0`/`1`,
  `macMahonTildeSub`, `macMahonHatSub`, `macMahonAux0`–`2`, `macMahonHatAux1`/`2`: Section 1 and
  Section 4.1 compound/auxiliary MacMahon ratios, plus `IsMacMahonHom` compatibility.
- `Papers.arxiv_2512_24196.phiRatio`, `upsilonRatio`, `z4ZeroLegFormula`, `z2z2ZeroLegFormula`,
  `pyramidZeroLegFormula`: $\Phi$, $\Upsilon$, and zero-leg closed-form MacMahon expressions.
- Ratio simplifications: `macMahonTildeSub1_q_mul_inv_add_one`, `lemma423FactorC1_mul_C2`,
  `lemma423FactorC3_mul_C4`, `lemma430FactorC5_mul_C6_inv`, `lemma430FactorC7_mul_C8_inv`,
  `z4ZeroLegFormula_orbifold_ratio`, `orbifold_hook_to_tildeSub0`/`1`, `thm435_phi_cancel`,
  `cor436_rpc_cancel`, and `z2z2_nonvanishing_for_cancel`.

## Source correspondence

- Section 1 (`On_the_one_leg_Donaldson-Thomas_Z2Z2_vertex.tex`, lines 153–213): compound MacMahon
  notations, shift relation (line 169), $\Phi$ (lines 194–195), and $\Upsilon$ (lines 209–210).
- Section 4.1 (lines 2279–2294) & Sections 4.2–4.5 (lines 2437–2911): auxiliary functions
  $\mathbf{M}_0, \mathbf{M}_1, \mathbf{M}_2, \widehat{\mathbf{M}}_1, \widehat{\mathbf{M}}_2$ and
  ratio identities in Lemmas 4.23, 4.30, 4.34, Remarks 4.31, 4.33, Theorems 4.32, 4.35, Cor. 4.36.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

/-! ### 1. Klein four-group colors, involutions, and formal color indeterminates -/
section ColorsAndVariables
/-- The Klein four-group $\mathbb{Z}_2 \times \mathbb{Z}_2$, matching
`AlgebraicGeometry.z2z2Coloring`. -/
abbrev Z2Z2 : Type := ZMod 2 × ZMod 2
/-- Identity color $0 = (0, 0) \in \mathbb{Z}_2 \times \mathbb{Z}_2$. -/
def color0 : Z2Z2 := (0, 0)
/-- First generator color $a = (1, 0) \in \mathbb{Z}_2 \times \mathbb{Z}_2$. -/
def colorA : Z2Z2 := (1, 0)
/-- Second generator color $b = (0, 1) \in \mathbb{Z}_2 \times \mathbb{Z}_2$. -/
def colorB : Z2Z2 := (0, 1)
/-- Diagonal sum color $c = a + b = (1, 1) \in \mathbb{Z}_2 \times \mathbb{Z}_2$. -/
def colorC : Z2Z2 := (1, 1)
theorem color0_def : color0 = ((0 : ZMod 2), (0 : ZMod 2)) := rfl
theorem colorA_def : colorA = ((1 : ZMod 2), (0 : ZMod 2)) := rfl
theorem colorB_def : colorB = ((0 : ZMod 2), (1 : ZMod 2)) := rfl
theorem colorC_def : colorC = ((1 : ZMod 2), (1 : ZMod 2)) := rfl
theorem color0_eq_zero : color0 = (0 : Z2Z2) := rfl
@[simp] theorem color0_ne_colorA : color0 ≠ colorA := by decide
@[simp] theorem colorA_ne_color0 : colorA ≠ color0 := by decide
@[simp] theorem color0_ne_colorB : color0 ≠ colorB := by decide
@[simp] theorem colorB_ne_color0 : colorB ≠ color0 := by decide
@[simp] theorem color0_ne_colorC : color0 ≠ colorC := by decide
@[simp] theorem colorC_ne_color0 : colorC ≠ color0 := by decide
@[simp] theorem colorA_ne_colorB : colorA ≠ colorB := by decide
@[simp] theorem colorB_ne_colorA : colorB ≠ colorA := by decide
@[simp] theorem colorA_ne_colorC : colorA ≠ colorC := by decide
@[simp] theorem colorC_ne_colorA : colorC ≠ colorA := by decide
@[simp] theorem colorB_ne_colorC : colorB ≠ colorC := by decide
@[simp] theorem colorC_ne_colorB : colorC ≠ colorB := by decide
@[simp] theorem color0_add (g : Z2Z2) : color0 + g = g := zero_add g
@[simp] theorem add_color0 (g : Z2Z2) : g + color0 = g := add_zero g
@[simp] theorem colorA_add_colorA : colorA + colorA = color0 := by decide
@[simp] theorem colorB_add_colorB : colorB + colorB = color0 := by decide
@[simp] theorem colorC_add_colorC : colorC + colorC = color0 := by decide
@[simp] theorem colorA_add_colorB : colorA + colorB = colorC := by decide
@[simp] theorem colorB_add_colorA : colorB + colorA = colorC := by decide
@[simp] theorem colorA_add_colorC : colorA + colorC = colorB := by decide
@[simp] theorem colorC_add_colorA : colorC + colorA = colorB := by decide
@[simp] theorem colorB_add_colorC : colorB + colorC = colorA := by decide
@[simp] theorem colorC_add_colorB : colorC + colorB = colorA := by decide
/-- Exhaustive enumeration of elements of `Z2Z2`. -/
theorem z2z2_cases (g : Z2Z2) : g = color0 ∨ g = colorA ∨ g = colorB ∨ g = colorC := by
  rcases g with ⟨u, v⟩; fin_cases u <;> fin_cases v <;> decide
/-- Every element of `Z2Z2` has order dividing $2$. -/
theorem z2z2_add_self (g : Z2Z2) : g + g = 0 := by
  rcases z2z2_cases g with rfl | rfl | rfl | rfl <;> decide
/-- Negation on `Z2Z2` is the identity. -/
theorem z2z2_neg (g : Z2Z2) : -g = g := by
  rcases z2z2_cases g with rfl | rfl | rfl | rfl <;> decide
/-- Subtraction on `Z2Z2` coincides with addition. -/
theorem z2z2_sub (g h : Z2Z2) : g - h = g + h := by rw [sub_eq_add_neg, z2z2_neg]
/-- `Finset.univ` on `Z2Z2` consists precisely of `{color0, colorA, colorB, colorC}`. -/
theorem z2z2_univ : ({color0, colorA, colorB, colorC} : Finset Z2Z2) = Finset.univ := by decide
/-- Expansion of a product over `Z2Z2` into the four color factors. -/
theorem prod_univ_z2z2 {M : Type*} [CommMonoid M] (f : Z2Z2 → M) :
    (∏ g : Z2Z2, f g) = f color0 * f colorA * f colorB * f colorC := by
  rw [← z2z2_univ]; simp [mul_assoc]
theorem z2z2Coloring_zero : z2z2Coloring (0, 0, 0) = color0 := by
  rw [z2z2Coloring_apply]; ext <;> simp [color0_def]
theorem z2z2Coloring_e1_eq : z2z2Coloring (1, 0, 0) = colorA := z2z2Coloring_e1
theorem z2z2Coloring_e2_eq : z2z2Coloring (0, 1, 0) = colorB := z2z2Coloring_e2
theorem z2z2Coloring_e3_eq : z2z2Coloring (0, 0, 1) = colorC := z2z2Coloring_e3
/-- Additive automorphism $(u, v) \mapsto (v, u)$ of $\mathbb{Z}_2 \times \mathbb{Z}_2$ exchanging
`colorA ↔ colorB` and fixing `color0` and `colorC`. -/
def swapABEquiv : Z2Z2 ≃+ Z2Z2 where
  toFun g := (g.2, g.1); invFun g := (g.2, g.1)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
@[simp] theorem swapABEquiv_color0 : swapABEquiv color0 = color0 := rfl
@[simp] theorem swapABEquiv_colorA : swapABEquiv colorA = colorB := rfl
@[simp] theorem swapABEquiv_colorB : swapABEquiv colorB = colorA := rfl
@[simp] theorem swapABEquiv_colorC : swapABEquiv colorC = colorC := rfl
@[simp] theorem swapABEquiv_symm : swapABEquiv.symm = swapABEquiv := rfl
@[simp] theorem swapABEquiv_apply_apply (g : Z2Z2) : swapABEquiv (swapABEquiv g) = g := rfl
/-- As a bijection, `swapABEquiv` coincides with `Equiv.swap colorA colorB`. -/
theorem swapABEquiv_toEquiv_eq_swap : swapABEquiv.toEquiv = Equiv.swap colorA colorB := by
  ext g : 1; rcases z2z2_cases g with rfl | rfl | rfl | rfl <;> decide
/-- Bijection of `Z2Z2` exchanging `color0 ↔ colorC` while fixing `colorA` and `colorB`. -/
def swap0CEquiv : Z2Z2 ≃ Z2Z2 := Equiv.swap color0 colorC
@[simp] theorem swap0CEquiv_color0 : swap0CEquiv color0 = colorC := by decide
@[simp] theorem swap0CEquiv_colorA : swap0CEquiv colorA = colorA := by decide
@[simp] theorem swap0CEquiv_colorB : swap0CEquiv colorB = colorB := by decide
@[simp] theorem swap0CEquiv_colorC : swap0CEquiv colorC = color0 := by decide
@[simp] theorem swap0CEquiv_symm : swap0CEquiv.symm = swap0CEquiv := Equiv.symm_swap _ _
@[simp] theorem swap0CEquiv_apply_apply (g : Z2Z2) : swap0CEquiv (swap0CEquiv g) = g :=
  Equiv.swap_apply_self _ _ g
@[simp] theorem z2z2CycleEquiv_color0 : z2z2CycleEquiv color0 = color0 := map_zero z2z2CycleEquiv
@[simp] theorem z2z2CycleEquiv_colorA : z2z2CycleEquiv colorA = colorC := by
  rw [← z2z2Coloring_e1_eq, z2z2CycleEquiv_comp_z2z2Coloring]; exact z2z2Coloring_e3_eq
@[simp] theorem z2z2CycleEquiv_colorB : z2z2CycleEquiv colorB = colorA := by
  rw [← z2z2Coloring_e2_eq, z2z2CycleEquiv_comp_z2z2Coloring]; exact z2z2Coloring_e1_eq
@[simp] theorem z2z2CycleEquiv_colorC : z2z2CycleEquiv colorC = colorB := by
  rw [← z2z2Coloring_e3_eq, z2z2CycleEquiv_comp_z2z2Coloring]; exact z2z2Coloring_e2_eq
@[simp] theorem z2z2CycleEquiv_symm_color0 : z2z2CycleEquiv.symm color0 = color0 := by
  apply z2z2CycleEquiv.injective; simp
@[simp] theorem z2z2CycleEquiv_symm_colorA : z2z2CycleEquiv.symm colorA = colorB := by
  apply z2z2CycleEquiv.injective; simp
@[simp] theorem z2z2CycleEquiv_symm_colorB : z2z2CycleEquiv.symm colorB = colorC := by
  apply z2z2CycleEquiv.injective; simp
@[simp] theorem z2z2CycleEquiv_symm_colorC : z2z2CycleEquiv.symm colorC = colorA := by
  apply z2z2CycleEquiv.injective; simp
/-- The $i$-th formal coordinate indeterminate $X_i$ in `FormalSeriesField σ`. -/
noncomputable def qVar {σ : Type*} (i : σ) : FormalSeriesField σ :=
  algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (MvPowerSeries.X i)
theorem qVar_def {σ : Type*} (i : σ) :
    qVar i = algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (MvPowerSeries.X i) := rfl
/-- Every coordinate indeterminate `qVar i` is nonzero in `FormalSeriesField σ`. -/
theorem qVar_ne_zero {σ : Type*} (i : σ) : qVar i ≠ 0 := by
  rw [qVar_def, Ne, IsFractionRing.to_map_eq_zero_iff]
  intro h; have hc := congrArg (coeff (Finsupp.single i 1)) h; simp at hc
@[simp] theorem renameFormalSeriesField_qVar {σ τ : Type*} (e : σ ↪ τ) (i : σ) :
    renameFormalSeriesField e (qVar i) = qVar (e i) := by
  rw [qVar_def, renameFormalSeriesField_algebraMap, rename_X, qVar_def]
/-- `renameFormalSeriesFieldEquiv` agrees pointwise with `renameFormalSeriesField e.toEmbedding`. -/
theorem renameFormalSeriesFieldEquiv_apply_eq_rename {σ τ : Type*} (e : σ ≃ τ)
    (x : FormalSeriesField σ) :
    renameFormalSeriesFieldEquiv e x = renameFormalSeriesField e.toEmbedding x := by
  have hhom : (renameFormalSeriesFieldEquiv e).toRingHom =
      renameFormalSeriesField e.toEmbedding :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPowerSeries σ ℚ)) <|
      RingHom.ext fun f ↦ (renameFormalSeriesFieldEquiv_algebraMap e f).trans
        (renameFormalSeriesField_algebraMap e.toEmbedding f).symm
  exact RingHom.congr_fun hhom x
@[simp] theorem renameFormalSeriesFieldEquiv_qVar {σ τ : Type*} (e : σ ≃ τ) (i : σ) :
    renameFormalSeriesFieldEquiv e (qVar i) = qVar (e i) := by
  rw [renameFormalSeriesFieldEquiv_apply_eq_rename, renameFormalSeriesField_qVar]; rfl
@[simp] theorem doubleExpFieldHom_qVar {σ : Type*} (i : σ) :
    doubleExpFieldHom σ (qVar i) = qVar (Sum.inl i) ^ 2 := by
  rw [qVar_def, doubleExpFieldHom_algebraMap, doubleExpRingHom_X, map_pow, qVar_def]
private lemma mvPowerSeries_X_pow_eq_monomial {σ : Type*} (i : σ) (n : ℕ) :
    (MvPowerSeries.X i : MvPowerSeries σ ℚ) ^ n = monomial (Finsupp.single i n) 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, X_def, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
private lemma mvPowerSeries_prod_X_pow_eq_monomial {σ : Type*} (s : Finset σ) (f : σ → ℕ) :
    (∏ i ∈ s, (MvPowerSeries.X i : MvPowerSeries σ ℚ) ^ f i) =
      monomial (∑ i ∈ s, Finsupp.single i (f i)) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, mvPowerSeries_X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]
private lemma finsupp_sum_univ_single_apply {σ : Type*} [Fintype σ] (f : σ → ℕ) (j : σ) :
    (∑ i : σ, Finsupp.single i (f i)) j = f j := by
  classical rw [Finset.sum_apply']; simp [Finsupp.single_apply]
/-- Over a finite index type `σ`, the product of all `qVar i` is nonzero. -/
theorem prod_qVar_ne_zero {σ : Type*} [Fintype σ] : (∏ i : σ, qVar i) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ qVar_ne_zero i
private lemma qVar_zpow_prod_eq_const_iff {σ : Type*} [Fintype σ] (e : σ → ℤ) (c : ℚ) :
    (∏ i : σ, qVar i ^ e i) = algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (C c) ↔
      c = 1 ∧ ∀ i : σ, e i = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, he⟩ ↦ by
    rw [hc, map_one, map_one]; exact Finset.prod_eq_one fun i _ ↦ by rw [he i, zpow_zero]⟩
  have hclear : (∏ i : σ, qVar i ^ e i) * (∏ i : σ, qVar i ^ (e i).natAbs) =
      ∏ i : σ, qVar i ^ (e i + (e i).natAbs).toNat := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast (qVar i), ← zpow_add₀ (qVar_ne_zero i), ← zpow_natCast]; congr 1; omega
  have hps : (∏ i : σ, (MvPowerSeries.X i : MvPowerSeries σ ℚ) ^ (e i + (e i).natAbs).toNat) =
      C c * ∏ i : σ, (MvPowerSeries.X i : MvPowerSeries σ ℚ) ^ (e i).natAbs := by
    apply algebraMap_injective_formalSeriesField σ
    simp only [map_mul, map_prod, map_pow, ← qVar_def, ← hclear, h]
  rw [mvPowerSeries_prod_X_pow_eq_monomial, mvPowerSeries_prod_X_pow_eq_monomial] at hps
  let d₁ := ∑ i : σ, Finsupp.single i (e i + (e i).natAbs).toNat
  have hc := congrArg (coeff d₁) hps
  classical rw [coeff_monomial_same, coeff_C_mul, coeff_monomial] at hc
  split_ifs at hc with hd
  · rw [mul_one] at hc; refine ⟨hc.symm, fun i ↦ ?_⟩
    have hi := Finsupp.ext_iff.mp hd i; simp only [d₁, finsupp_sum_univ_single_apply] at hi; omega
  · simp only [mul_zero] at hc; exact absurd hc.symm zero_ne_one
/-- A Laurent monomial `∏ i, qVar i ^ e i` in `FormalSeriesField σ` equals `1` iff all
exponents `e i` vanish. -/
theorem qVar_zpow_prod_eq_one_iff {σ : Type*} [Fintype σ] (e : σ → ℤ) :
    (∏ i : σ, qVar i ^ e i) = 1 ↔ ∀ i : σ, e i = 0 := by
  simpa [map_one] using qVar_zpow_prod_eq_const_iff e 1
/-- A negated Laurent monomial `-(∏ i, qVar i ^ e i)` never equals `1` in `FormalSeriesField σ`. -/
theorem neg_qVar_zpow_prod_ne_one {σ : Type*} [Fintype σ] (e : σ → ℤ) :
    -(∏ i : σ, qVar i ^ e i) ≠ 1 := fun h ↦ by
  have ⟨hc, _⟩ := (qVar_zpow_prod_eq_const_iff e (-1)).mp
    (by rw [map_neg, map_one, map_neg, map_one]; exact neg_eq_iff_eq_neg.mp h)
  norm_num at hc
/-- Over a nonempty finite index type `σ`, every Laurent monomial `∏ i, qVar i ^ e i` forms a
formal $q$-pair with `∏ i, qVar i`. -/
theorem isFormalQPair_qVar_zpow_prod {σ : Type*} [Fintype σ] [Nonempty σ] (e : σ → ℤ) :
    IsFormalQPair (∏ i : σ, qVar i ^ e i) (∏ i : σ, qVar i) := by
  let q₀ : MvPowerSeries σ ℚ := ∏ i : σ, MvPowerSeries.X i
  have hq₀ : constantCoeff q₀ = 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty σ›
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (constantCoeff_X i₀)
  let N₀ : ℕ := ∑ i : σ, (e i).natAbs
  refine ⟨q₀, hq₀, by simp [q₀, map_prod, qVar_def], N₀,
    ∏ i : σ, MvPowerSeries.X i ^ (e i + N₀).toNat, ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]; simp only [map_prod, map_pow, ← qVar_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hle : (e i).natAbs ≤ N₀ :=
    Finset.single_le_sum (f := fun j : σ ↦ (e j).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  rw [← zpow_natCast (qVar i), ← zpow_natCast (qVar i) N₀, ← zpow_add₀ (qVar_ne_zero i)]; congr 1
  omega
/-- Over a nonempty finite index type `σ`, every negated Laurent monomial `-(∏ i, qVar i ^ e i)`
forms a formal $q$-pair with `∏ i, qVar i`. -/
theorem isFormalQPair_neg_qVar_zpow_prod {σ : Type*} [Fintype σ] [Nonempty σ] (e : σ → ℤ) :
    IsFormalQPair (-(∏ i : σ, qVar i ^ e i)) (∏ i : σ, qVar i) :=
  isFormalQPair_neg (isFormalQPair_qVar_zpow_prod e)
/-- Formal color indeterminate $q_0 \in \mathcal{F}(\mathbb{Z}_2 \times \mathbb{Z}_2)$. -/
noncomputable def q0 : FormalSeriesField Z2Z2 := qVar color0
/-- Formal color indeterminate $q_a \in \mathcal{F}(\mathbb{Z}_2 \times \mathbb{Z}_2)$. -/
noncomputable def qa : FormalSeriesField Z2Z2 := qVar colorA
/-- Formal color indeterminate $q_b \in \mathcal{F}(\mathbb{Z}_2 \times \mathbb{Z}_2)$. -/
noncomputable def qb : FormalSeriesField Z2Z2 := qVar colorB
/-- Formal color indeterminate $q_c \in \mathcal{F}(\mathbb{Z}_2 \times \mathbb{Z}_2)$. -/
noncomputable def qc : FormalSeriesField Z2Z2 := qVar colorC
/-- Total product indeterminate $q = q_a q_b q_c q_0$. -/
noncomputable def qProd : FormalSeriesField Z2Z2 := qa * qb * qc * q0
theorem q0_def : q0 = qVar color0 := rfl
theorem qa_def : qa = qVar colorA := rfl
theorem qb_def : qb = qVar colorB := rfl
theorem qc_def : qc = qVar colorC := rfl
theorem qProd_def : qProd = qa * qb * qc * q0 := rfl
theorem q0_ne_zero : q0 ≠ 0 := qVar_ne_zero color0
theorem qa_ne_zero : qa ≠ 0 := qVar_ne_zero colorA
theorem qb_ne_zero : qb ≠ 0 := qVar_ne_zero colorB
theorem qc_ne_zero : qc ≠ 0 := qVar_ne_zero colorC
theorem qProd_ne_zero : qProd ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero qa_ne_zero qb_ne_zero) qc_ne_zero) q0_ne_zero
/-- `qProd` equals the product of `qVar g` over all `g : Z2Z2`. -/
theorem qProd_eq_prod_univ : qProd = ∏ g : Z2Z2, qVar g := by
  rw [prod_univ_z2z2, qProd_def, q0_def, qa_def, qb_def, qc_def]; ring
@[simp] theorem swapAB_q0 : renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2) q0 = q0 := by
  simp [q0_def]
@[simp] theorem swapAB_qa : renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2) qa = qb := by
  simp [qa_def, qb_def]
@[simp] theorem swapAB_qb : renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2) qb = qa := by
  simp [qa_def, qb_def]
@[simp] theorem swapAB_qc : renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2) qc = qc := by
  simp [qc_def]
@[simp] theorem swapAB_qProd :
    renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2) qProd = qProd := by
  simp only [qProd_def, map_mul, swapAB_qa, swapAB_qb, swapAB_qc, swapAB_q0]; ring
@[simp] theorem swap0C_q0 : renameFormalSeriesFieldEquiv swap0CEquiv q0 = qc := by
  simp [q0_def, qc_def]
@[simp] theorem swap0C_qa : renameFormalSeriesFieldEquiv swap0CEquiv qa = qa := by simp [qa_def]
@[simp] theorem swap0C_qb : renameFormalSeriesFieldEquiv swap0CEquiv qb = qb := by simp [qb_def]
@[simp] theorem swap0C_qc : renameFormalSeriesFieldEquiv swap0CEquiv qc = q0 := by
  simp [q0_def, qc_def]
@[simp] theorem swap0C_qProd : renameFormalSeriesFieldEquiv swap0CEquiv qProd = qProd := by
  simp only [qProd_def, map_mul, swap0C_qa, swap0C_qb, swap0C_qc, swap0C_q0]; ring
@[simp] theorem cycle_q0 :
    renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2) q0 = q0 := by simp [q0_def]
@[simp] theorem cycle_qa :
    renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2) qa = qc := by simp [qa_def, qc_def]
@[simp] theorem cycle_qb :
    renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2) qb = qa := by simp [qa_def, qb_def]
@[simp] theorem cycle_qc :
    renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2) qc = qb := by simp [qb_def, qc_def]
@[simp] theorem cycle_qProd :
    renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2) qProd = qProd := by
  simp only [qProd_def, map_mul, cycle_qa, cycle_qb, cycle_qc, cycle_q0]; ring
@[simp] theorem cycle_symm_q0 :
    renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm q0 = q0 := by simp [q0_def]
@[simp] theorem cycle_symm_qa :
    renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm qa = qb := by
  simp [qa_def, qb_def]
@[simp] theorem cycle_symm_qb :
    renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm qb = qc := by
  simp [qb_def, qc_def]
@[simp] theorem cycle_symm_qc :
    renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm qc = qa := by
  simp [qa_def, qc_def]
@[simp] theorem cycle_symm_qProd :
    renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm qProd = qProd := by
  simp only [qProd_def, map_mul, cycle_symm_qa, cycle_symm_qb, cycle_symm_qc, cycle_symm_q0]; ring
private def z2z2ExpFn (e1 e2 e3 e4 : ℤ) : Z2Z2 → ℤ
  | (0, 0) => e4 | (1, 0) => e1 | (0, 1) => e2 | (1, 1) => e3
private lemma z2z2_monomial_eq_prod (e1 e2 e3 e4 : ℤ) :
    qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4 = ∏ g : Z2Z2, qVar g ^ z2z2ExpFn e1 e2 e3 e4 g := by
  rw [prod_univ_z2z2, q0_def, qa_def, qb_def, qc_def]
  change _ = qVar color0 ^ e4 * qVar colorA ^ e1 * qVar colorB ^ e2 * qVar colorC ^ e3; ring
private lemma z2z2_monomial_mul_qProd (e1 e2 e3 e4 n : ℤ) :
    (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) * qProd ^ n =
      qa ^ (e1 + n) * qb ^ (e2 + n) * qc ^ (e3 + n) * q0 ^ (e4 + n) := by
  rw [qProd_def, mul_zpow, mul_zpow, mul_zpow, zpow_add₀ qa_ne_zero, zpow_add₀ qb_ne_zero,
    zpow_add₀ qc_ne_zero, zpow_add₀ q0_ne_zero]; ring
private lemma z2z2_monomial_inv (e1 e2 e3 e4 : ℤ) :
    (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)⁻¹ =
      qa ^ (-e1) * qb ^ (-e2) * qc ^ (-e3) * q0 ^ (-e4) := by
  simp only [mul_inv_rev, zpow_neg]; ring
private lemma z2z2_qProd_mul_monomial_inv (e1 e2 e3 e4 : ℤ) :
    qProd * (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)⁻¹ =
      qa ^ (1 - e1) * qb ^ (1 - e2) * qc ^ (1 - e3) * q0 ^ (1 - e4) := by
  rw [mul_comm, z2z2_monomial_inv, ← zpow_one qProd, z2z2_monomial_mul_qProd]
  simp only [sub_eq_add_neg, add_comm (1 : ℤ)]
/-- Every Laurent monomial `qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4` forms a formal $q$-pair with
`qProd`. -/
theorem isFormalQPair_z2z2_monomial (e1 e2 e3 e4 : ℤ) :
    IsFormalQPair (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) qProd := by
  rw [z2z2_monomial_eq_prod, qProd_eq_prod_univ]; exact isFormalQPair_qVar_zpow_prod _
/-- Every negated Laurent monomial `-(qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)` forms a formal
$q$-pair with `qProd`. -/
theorem isFormalQPair_neg_z2z2_monomial (e1 e2 e3 e4 : ℤ) :
    IsFormalQPair (-(qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)) qProd :=
  isFormalQPair_neg (isFormalQPair_z2z2_monomial e1 e2 e3 e4)
/-- Characterization of when a `Z2Z2` Laurent monomial equals `1`. -/
theorem z2z2_monomial_eq_one_iff (e1 e2 e3 e4 : ℤ) :
    qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4 = 1 ↔ e1 = 0 ∧ e2 = 0 ∧ e3 = 0 ∧ e4 = 0 := by
  rw [z2z2_monomial_eq_prod, qVar_zpow_prod_eq_one_iff]
  refine ⟨fun h ↦ ⟨h colorA, h colorB, h colorC, h color0⟩, fun ⟨h1, h2, h3, h4⟩ g ↦ ?_⟩
  rcases z2z2_cases g with rfl | rfl | rfl | rfl <;> assumption
/-- Characterization of when `(qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) * qProd ^ n = 1`. -/
theorem z2z2_monomial_mul_qProd_zpow_eq_one_iff (e1 e2 e3 e4 n : ℤ) :
    (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) * qProd ^ n = 1 ↔
      e1 + n = 0 ∧ e2 + n = 0 ∧ e3 + n = 0 ∧ e4 + n = 0 := by
  rw [z2z2_monomial_mul_qProd, z2z2_monomial_eq_one_iff]
/-- Whenever `(e1, e2, e3, e4)` are not all equal, `(qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) *
qProd ^ n ≠ 1` for every integer shift `n : ℤ`. -/
theorem z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq {e1 e2 e3 e4 : ℤ}
    (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (n : ℤ) :
    (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) * qProd ^ n ≠ 1 := by
  rw [Ne, z2z2_monomial_mul_qProd_zpow_eq_one_iff]; omega
/-- Every negated Laurent monomial shifted by `qProd ^ n` avoids `1` for all `n : ℤ`. -/
theorem neg_z2z2_monomial_mul_qProd_zpow_ne_one (e1 e2 e3 e4 n : ℤ) :
    -(qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) * qProd ^ n ≠ 1 := by
  rw [neg_mul, z2z2_monomial_mul_qProd, z2z2_monomial_eq_prod]; exact neg_qVar_zpow_prod_ne_one _
/-- Nonzero integer powers of `qProd` never equal `1`. -/
theorem qProd_zpow_ne_one {n : ℤ} (hn : n ≠ 0) : qProd ^ n ≠ 1 := by
  have h := z2z2_monomial_mul_qProd_zpow_eq_one_iff 0 0 0 0 n
  simp only [zpow_zero, mul_one, one_mul, zero_add, and_self] at h; exact mt h.mp hn
end ColorsAndVariables
/-! ### 2. Compound MacMahon ratios, embeddings, and zero-leg formulas -/
section CompoundRatios
variable {σ : Type*}
/-- Non-pole condition $x q^k \neq 1$ for all positive integers $k \ge 1$. -/
abbrev NonPole (x q : FormalSeriesField σ) : Prop := ∀ k : ℕ, 1 ≤ k → x * q ^ k ≠ 1
/-- The Lin hat MacMahon function
$\widehat{\mathbf{M}}(x, q) = (\widetilde{\mathbf{M}}(x, q) \widetilde{\mathbf{M}}(-x, q))^{-1}$. -/
noncomputable def macMahonHat (x q : FormalSeriesField σ) : FormalSeriesField σ :=
  (macMahonTilde x q * macMahonTilde (-x) q)⁻¹
@[simp, grind =] theorem macMahonHat_def (x q : FormalSeriesField σ) :
    macMahonHat x q = (macMahonTilde x q * macMahonTilde (-x) q)⁻¹ := rfl
/-- Inversion symmetry $\widehat{\mathbf{M}}(x^{-1}, q) = \widehat{\mathbf{M}}(x, q)$. -/
theorem macMahonHat_inv (x q : FormalSeriesField σ) : macMahonHat x⁻¹ q = macMahonHat x q := by
  rw [macMahonHat_def, macMahonHat_def, macMahonTilde_inv, ← inv_neg, macMahonTilde_inv]
/-- Sign symmetry $\widehat{\mathbf{M}}(-x, q) = \widehat{\mathbf{M}}(x, q)$. -/
theorem macMahonHat_neg (x q : FormalSeriesField σ) : macMahonHat (-x) q = macMahonHat x q := by
  simp only [macMahonHat_def, neg_neg, mul_comm]
/-- Nonvanishing of `macMahonHat x q` under formal $q$-pair and non-pole conditions. -/
theorem macMahonHat_ne_zero {x q : FormalSeriesField σ}
    (hx : IsFormalQPair x q) (hxinv : IsFormalQPair x⁻¹ q)
    (hne₁ : NonPole x q) (hne₂ : NonPole x⁻¹ q) (hne₃ : NonPole (-x) q) (hne₄ : NonPole (-x)⁻¹ q) :
    macMahonHat x q ≠ 0 := by
  rw [macMahonHat_def]
  exact inv_ne_zero (mul_ne_zero (macMahonTilde_ne_zero hx hxinv hne₁ hne₂)
    (macMahonTilde_ne_zero (isFormalQPair_neg hx) (by simpa [inv_neg] using isFormalQPair_neg hxinv)
      hne₃ hne₄))
/-- The shifted MacMahon ratio $\widetilde{\mathbf{M}}_0(x, q; l)$. -/
noncomputable def macMahonTildeSub0 (x q : FormalSeriesField σ) (l : ℤ) : FormalSeriesField σ :=
  macMahon (x * q ^ l) q / (macMahon x q * qPochhammerInf (q * x⁻¹) q ^ l)
@[simp, grind =] theorem macMahonTildeSub0_def (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonTildeSub0 x q l =
      macMahon (x * q ^ l) q / (macMahon x q * qPochhammerInf (q * x⁻¹) q ^ l) := rfl
/-- The conjugate shifted MacMahon ratio $\widetilde{\mathbf{M}}_1(x, q; l)$. -/
noncomputable def macMahonTildeSub1 (x q : FormalSeriesField σ) (l : ℤ) : FormalSeriesField σ :=
  macMahon (x⁻¹ * q ^ l) q / (macMahon x⁻¹ q * qPochhammerInf x q ^ l)
@[simp, grind =] theorem macMahonTildeSub1_def (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonTildeSub1 x q l =
      macMahon (x⁻¹ * q ^ l) q / (macMahon x⁻¹ q * qPochhammerInf x q ^ l) := rfl
/-- The signed shifted MacMahon ratio $\widehat{\mathbf{M}}_0(x, q; l)$. -/
noncomputable def macMahonHatSub0 (x q : FormalSeriesField σ) (l : ℤ) : FormalSeriesField σ :=
  macMahonTildeSub0 x q l * macMahonTildeSub0 (-x) q l
@[simp, grind =] theorem macMahonHatSub0_def (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonHatSub0 x q l = macMahonTildeSub0 x q l * macMahonTildeSub0 (-x) q l := rfl
/-- The signed conjugate shifted MacMahon ratio $\widehat{\mathbf{M}}_1(x, q; l)$ from Section 1. -/
noncomputable def macMahonHatSub1 (x q : FormalSeriesField σ) (l : ℤ) : FormalSeriesField σ :=
  macMahonTildeSub1 x q l * macMahonTildeSub1 (-x) q l
@[simp, grind =] theorem macMahonHatSub1_def (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonHatSub1 x q l = macMahonTildeSub1 x q l * macMahonTildeSub1 (-x) q l := rfl
/-- Parity-indexed selector $\widetilde{\mathbf{M}}_{\mathrm{idx} \bmod 2}(x, q; l)$. -/
noncomputable def macMahonTildeSub (idx : ℕ) (x q : FormalSeriesField σ) (l : ℤ) :
    FormalSeriesField σ :=
  if idx % 2 = 0 then macMahonTildeSub0 x q l else macMahonTildeSub1 x q l
theorem macMahonTildeSub_def (idx : ℕ) (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonTildeSub idx x q l =
      if idx % 2 = 0 then macMahonTildeSub0 x q l else macMahonTildeSub1 x q l := rfl
@[simp] theorem macMahonTildeSub_zero_idx (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonTildeSub 0 x q l = macMahonTildeSub0 x q l := rfl
@[simp] theorem macMahonTildeSub_one_idx (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonTildeSub 1 x q l = macMahonTildeSub1 x q l := rfl
@[simp] theorem macMahonTildeSub_two_mul (k : ℕ) (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonTildeSub (2 * k) x q l = macMahonTildeSub0 x q l := by simp [macMahonTildeSub_def]
@[simp] theorem macMahonTildeSub_two_mul_add_one (k : ℕ) (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonTildeSub (2 * k + 1) x q l = macMahonTildeSub1 x q l := by
  simp [macMahonTildeSub_def, Nat.add_mod]
/-- Parity-indexed signed selector $\widehat{\mathbf{M}}_{\mathrm{idx} \bmod 2}(x, q; l)$. -/
noncomputable def macMahonHatSub (idx : ℕ) (x q : FormalSeriesField σ) (l : ℤ) :
    FormalSeriesField σ :=
  if idx % 2 = 0 then macMahonHatSub0 x q l else macMahonHatSub1 x q l
theorem macMahonHatSub_def (idx : ℕ) (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonHatSub idx x q l =
      if idx % 2 = 0 then macMahonHatSub0 x q l else macMahonHatSub1 x q l := rfl
theorem macMahonHatSub_eq_mul (idx : ℕ) (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonHatSub idx x q l = macMahonTildeSub idx x q l * macMahonTildeSub idx (-x) q l := by
  rw [macMahonHatSub_def, macMahonTildeSub_def, macMahonTildeSub_def]; split_ifs <;> rfl
@[simp] theorem macMahonHatSub_zero_idx (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonHatSub 0 x q l = macMahonHatSub0 x q l := rfl
@[simp] theorem macMahonHatSub_one_idx (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonHatSub 1 x q l = macMahonHatSub1 x q l := rfl
@[simp] theorem macMahonHatSub_two_mul (k : ℕ) (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonHatSub (2 * k) x q l = macMahonHatSub0 x q l := by simp [macMahonHatSub_def]
@[simp] theorem macMahonHatSub_two_mul_add_one (k : ℕ) (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonHatSub (2 * k + 1) x q l = macMahonHatSub1 x q l := by
  simp [macMahonHatSub_def, Nat.add_mod]
/-- The signed auxiliary product $\mathbf{M}_0(x, q) = \mathbf{M}(x, q)\mathbf{M}(-x, q)$. -/
noncomputable def macMahonAux0 (x q : FormalSeriesField σ) : FormalSeriesField σ :=
  macMahon x q * macMahon (-x) q
@[simp, grind =] theorem macMahonAux0_def (x q : FormalSeriesField σ) :
    macMahonAux0 x q = macMahon x q * macMahon (-x) q := rfl
theorem macMahonAux0_neg (x q : FormalSeriesField σ) : macMahonAux0 (-x) q = macMahonAux0 x q := by
  simp only [macMahonAux0_def, neg_neg, mul_comm]
/-- The auxiliary MacMahon ratio $\mathbf{M}_1(x, y, q) = \mathbf{M}(x, q) / \mathbf{M}(x y, q)$. -/
noncomputable def macMahonAux1 (x y q : FormalSeriesField σ) : FormalSeriesField σ :=
  macMahon x q / macMahon (x * y) q
@[simp, grind =] theorem macMahonAux1_def (x y q : FormalSeriesField σ) :
    macMahonAux1 x y q = macMahon x q / macMahon (x * y) q := rfl
/-- The auxiliary shifted MacMahon ratio $\mathbf{M}_2(x, q; l)$. -/
noncomputable def macMahonAux2 (x q : FormalSeriesField σ) (l : ℤ) : FormalSeriesField σ :=
  macMahon (x * q ^ l) q / (macMahon x q * qPochhammerInf x q ^ l)
@[simp, grind =] theorem macMahonAux2_def (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonAux2 x q l = macMahon (x * q ^ l) q / (macMahon x q * qPochhammerInf x q ^ l) := rfl
/-- The signed auxiliary ratio $\widehat{\mathbf{M}}_1(x, y, q)$ from Section 4.1. -/
noncomputable def macMahonHatAux1 (x y q : FormalSeriesField σ) : FormalSeriesField σ :=
  macMahonAux1 x y q * macMahonAux1 (-x) y q
@[simp, grind =] theorem macMahonHatAux1_def (x y q : FormalSeriesField σ) :
    macMahonHatAux1 x y q = macMahonAux1 x y q * macMahonAux1 (-x) y q := rfl
/-- The signed auxiliary shifted ratio $\widehat{\mathbf{M}}_2(x, q; l)$ from Section 4.1. -/
noncomputable def macMahonHatAux2 (x q : FormalSeriesField σ) (l : ℤ) : FormalSeriesField σ :=
  macMahonAux2 x q l * macMahonAux2 (-x) q l
@[simp, grind =] theorem macMahonHatAux2_def (x q : FormalSeriesField σ) (l : ℤ) :
    macMahonHatAux2 x q l = macMahonAux2 x q l * macMahonAux2 (-x) q l := rfl
/-- The ratio factor $\Phi(q_a, q_b, q_c, q; m)$ connecting the $1$-leg $\mathbb{Z}_2 \times
\mathbb{Z}_2$ and $\mathbb{Z}_4$ Donaldson-Thomas vertices in Theorems 1.1 and 4.32. -/
noncomputable def phiRatio (qa qb qc q : FormalSeriesField σ) (m : ℕ) : FormalSeriesField σ :=
  let l : ℤ := ((m + 1) / 2 : ℕ)
  (macMahonHat qa q * macMahonHat qb q * macMahonHat qc q * macMahonHat (qa * qb * qc) q *
      macMahonTilde (qa * qb) q * macMahonTildeSub m (qa * qb) q (2 * l)) /
    (macMahonHatSub m qa q l * macMahonHatSub m qb q l *
      macMahonHatSub (m + 1) qc q l * macMahonHatSub m (qa * qb * qc) q l)
theorem phiRatio_def (qa qb qc q : FormalSeriesField σ) (m : ℕ) :
    let l : ℤ := ((m + 1) / 2 : ℕ)
    phiRatio qa qb qc q m = (macMahonHat qa q * macMahonHat qb q * macMahonHat qc q *
        macMahonHat (qa * qb * qc) q * macMahonTilde (qa * qb) q *
        macMahonTildeSub m (qa * qb) q (2 * l)) /
      (macMahonHatSub m qa q l * macMahonHatSub m qb q l *
        macMahonHatSub (m + 1) qc q l * macMahonHatSub m (qa * qb * qc) q l) := rfl
/-- Symmetry of `phiRatio` under $q_a \leftrightarrow q_b$. -/
theorem phiRatio_swap_ab (qa qb qc q : FormalSeriesField σ) (m : ℕ) :
    phiRatio qb qa qc q m = phiRatio qa qb qc q m := by
  simp only [phiRatio_def, show qb * qa = qa * qb from mul_comm qb qa]; ring_nf
/-- The closed-form $1$-leg factor $\Upsilon(q_a, q_b, q_c, q; m)$ in Theorems 1.2 and 4.35. -/
noncomputable def upsilonRatio (qa qb qc q : FormalSeriesField σ) (m : ℕ) : FormalSeriesField σ :=
  let l : ℤ := ((m + 1) / 2 : ℕ)
  (macMahonTildeSub m (qa * qb) q (2 * l) * (macMahonTildeSub (m + 1) (-qc) q l)⁻¹) /
    (macMahonTildeSub m (-qa) q l * macMahonTildeSub m (-qb) q l *
      macMahonTildeSub m (-(qa * qb * qc)) q l)
theorem upsilonRatio_def (qa qb qc q : FormalSeriesField σ) (m : ℕ) :
    let l : ℤ := ((m + 1) / 2 : ℕ)
    upsilonRatio qa qb qc q m =
      (macMahonTildeSub m (qa * qb) q (2 * l) * (macMahonTildeSub (m + 1) (-qc) q l)⁻¹) /
        (macMahonTildeSub m (-qa) q l * macMahonTildeSub m (-qb) q l *
          macMahonTildeSub m (-(qa * qb * qc)) q l) := rfl
/-- Symmetry of `upsilonRatio` under $q_a \leftrightarrow q_b$. -/
theorem upsilonRatio_swap_ab (qa qb qc q : FormalSeriesField σ) (m : ℕ) :
    upsilonRatio qb qa qc q m = upsilonRatio qa qb qc q m := by
  simp only [upsilonRatio_def, show qb * qa = qa * qb from mul_comm qb qa]; ring_nf
/-- Closed-form Bryan-Cadman-Young zero-leg $\mathbb{Z}_4$-vertex expression. -/
noncomputable def z4ZeroLegFormula (q0 q1 q2 q3 : FormalSeriesField σ) : FormalSeriesField σ :=
  let q := q0 * q1 * q2 * q3
  macMahon 1 q ^ 4 * macMahonTilde q1 q * macMahonTilde q2 q * macMahonTilde q3 q *
    macMahonTilde (q1 * q2) q * macMahonTilde (q2 * q3) q * macMahonTilde (q1 * q2 * q3) q
theorem z4ZeroLegFormula_def (q0 q1 q2 q3 : FormalSeriesField σ) :
    let q := q0 * q1 * q2 * q3
    z4ZeroLegFormula q0 q1 q2 q3 =
      macMahon 1 q ^ 4 * macMahonTilde q1 q * macMahonTilde q2 q * macMahonTilde q3 q *
        macMahonTilde (q1 * q2) q * macMahonTilde (q2 * q3) q *
        macMahonTilde (q1 * q2 * q3) q := rfl
/-- Closed-form Bryan-Young zero-leg $\mathbb{Z}_2 \times \mathbb{Z}_2$-vertex expression. -/
noncomputable def z2z2ZeroLegFormula (q0 qa qb qc : FormalSeriesField σ) : FormalSeriesField σ :=
  let q := q0 * qa * qb * qc
  macMahon 1 q ^ 4 * ((macMahonTilde (qa * qb) q * macMahonTilde (qa * qc) q *
      macMahonTilde (qb * qc) q) / (macMahonTilde (-qa) q * macMahonTilde (-qb) q *
        macMahonTilde (-qc) q * macMahonTilde (-(qa * qb * qc)) q))
theorem z2z2ZeroLegFormula_def (q0 qa qb qc : FormalSeriesField σ) :
    let q := q0 * qa * qb * qc
    z2z2ZeroLegFormula q0 qa qb qc =
      macMahon 1 q ^ 4 * ((macMahonTilde (qa * qb) q * macMahonTilde (qa * qc) q *
          macMahonTilde (qb * qc) q) / (macMahonTilde (-qa) q * macMahonTilde (-qb) q *
            macMahonTilde (-qc) q * macMahonTilde (-(qa * qb * qc)) q)) := rfl
/-- Closed-form Bryan-Young pyramid-partition generating series expression $Z_{\mathfrak{P}}$. -/
noncomputable def pyramidZeroLegFormula (q0 qa qb qc : FormalSeriesField σ) :
    FormalSeriesField σ :=
  let q := q0 * qa * qb * qc
  macMahon 1 q ^ 4 * ((macMahonTilde (qa * qc) q * macMahonTilde (qb * qc) q) /
      (macMahonTilde (-qa) q * macMahonTilde (-qb) q * macMahonTilde (-qc) q *
        macMahonTilde (-(qa * qb * qc)) q))
theorem pyramidZeroLegFormula_def (q0 qa qb qc : FormalSeriesField σ) :
    let q := q0 * qa * qb * qc
    pyramidZeroLegFormula q0 qa qb qc =
      macMahon 1 q ^ 4 * ((macMahonTilde (qa * qc) q * macMahonTilde (qb * qc) q) /
          (macMahonTilde (-qa) q * macMahonTilde (-qb) q * macMahonTilde (-qc) q *
            macMahonTilde (-(qa * qb * qc)) q)) := rfl
/-- A ring homomorphism `FormalSeriesField σ →+* FormalSeriesField τ` that commutes with `macMahon`
and `qPochhammerInf` on formal $q$-pairs. -/
structure IsMacMahonHom {σ τ : Type*} (f : FormalSeriesField σ →+* FormalSeriesField τ) : Prop where
  map_macMahon : ∀ {x q : FormalSeriesField σ}, IsFormalQPair x q → NonPole x q →
    f (macMahon x q) = macMahon (f x) (f q)
  map_qPochhammerInf : ∀ {x q : FormalSeriesField σ}, IsFormalQPair x q →
    f (qPochhammerInf x q) = qPochhammerInf (f x) (f q)
/-- Every variable-renaming embedding `renameFormalSeriesField e` preserves MacMahon functions. -/
theorem isMacMahonHom_renameFormalSeriesField {τ : Type*} (e : σ ↪ τ) :
    IsMacMahonHom (renameFormalSeriesField e) where
  map_macMahon hx hne := renameFormalSeriesField_macMahon e hx hne
  map_qPochhammerInf hx := renameFormalSeriesField_qPochhammerInf e hx
/-- Every variable-renaming equivalence `renameFormalSeriesFieldEquiv e` preserves MacMahon
functions. -/
theorem isMacMahonHom_renameFormalSeriesFieldEquiv {τ : Type*} (e : σ ≃ τ) :
    IsMacMahonHom (renameFormalSeriesFieldEquiv e).toRingHom where
  map_macMahon hx hne := by
    simpa [renameFormalSeriesFieldEquiv_apply_eq_rename] using
      renameFormalSeriesField_macMahon e.toEmbedding hx hne
  map_qPochhammerInf hx := by
    simpa [renameFormalSeriesFieldEquiv_apply_eq_rename] using
      renameFormalSeriesField_qPochhammerInf e.toEmbedding hx
/-- The exponent-doubling embedding `doubleExpFieldHom σ` preserves MacMahon functions. -/
theorem isMacMahonHom_doubleExpFieldHom (σ : Type*) :
    IsMacMahonHom (doubleExpFieldHom σ) where
  map_macMahon hx hne := doubleExpFieldHom_macMahon hx hne
  map_qPochhammerInf hx := doubleExpFieldHom_qPochhammerInf hx
namespace IsMacMahonHom
variable {τ : Type*} {f : FormalSeriesField σ →+* FormalSeriesField τ}
theorem map_macMahonTilde (hf : IsMacMahonHom f) {x q : FormalSeriesField σ}
    (hx : IsFormalQPair x q) (hxinv : IsFormalQPair x⁻¹ q)
    (h1 : NonPole x q) (h2 : NonPole x⁻¹ q) :
    f (macMahonTilde x q) = macMahonTilde (f x) (f q) := by
  rw [macMahonTilde_def, map_mul, hf.map_macMahon hx h1, hf.map_macMahon hxinv h2, map_inv₀,
    macMahonTilde_def]
theorem map_macMahonHat (hf : IsMacMahonHom f) {x q : FormalSeriesField σ}
    (hx : IsFormalQPair x q) (hxinv : IsFormalQPair x⁻¹ q)
    (h1 : NonPole x q) (h2 : NonPole x⁻¹ q) (h3 : NonPole (-x) q) (h4 : NonPole (-x)⁻¹ q) :
    f (macMahonHat x q) = macMahonHat (f x) (f q) := by
  rw [macMahonHat_def, map_inv₀, map_mul, hf.map_macMahonTilde hx hxinv h1 h2,
    hf.map_macMahonTilde (isFormalQPair_neg hx) (by simpa [inv_neg] using isFormalQPair_neg hxinv)
      h3 h4, map_neg, macMahonHat_def]
theorem map_macMahonTildeSub0 (hf : IsMacMahonHom f) {x q : FormalSeriesField σ} (l : ℤ)
    (hx : IsFormalQPair x q) (hxinv : IsFormalQPair x⁻¹ q)
    (h1 : NonPole x q) (h2 : NonPole (x * q ^ l) q) :
    f (macMahonTildeSub0 x q l) = macMahonTildeSub0 (f x) (f q) l := by
  have hqx : IsFormalQPair (q * x⁻¹) q := by
    rw [mul_comm]; simpa using isFormalQPair_mul_zpow hxinv 1
  rw [macMahonTildeSub0_def, map_div₀, map_mul, map_zpow₀,
    hf.map_macMahon (isFormalQPair_mul_zpow hx l) h2, hf.map_macMahon hx h1,
    hf.map_qPochhammerInf hqx, map_mul, map_zpow₀, map_mul, map_inv₀, macMahonTildeSub0_def]
theorem map_macMahonTildeSub1 (hf : IsMacMahonHom f) {x q : FormalSeriesField σ} (l : ℤ)
    (hx : IsFormalQPair x q) (hxinv : IsFormalQPair x⁻¹ q)
    (h1 : NonPole x⁻¹ q) (h2 : NonPole (x⁻¹ * q ^ l) q) :
    f (macMahonTildeSub1 x q l) = macMahonTildeSub1 (f x) (f q) l := by
  rw [macMahonTildeSub1_def, map_div₀, map_mul, map_zpow₀,
    hf.map_macMahon (isFormalQPair_mul_zpow hxinv l) h2, hf.map_macMahon hxinv h1,
    hf.map_qPochhammerInf hx, map_mul, map_zpow₀, map_inv₀, macMahonTildeSub1_def]
theorem map_macMahonTildeSub (hf : IsMacMahonHom f) (idx : ℕ) {x q : FormalSeriesField σ} (l : ℤ)
    (hx : IsFormalQPair x q) (hxinv : IsFormalQPair x⁻¹ q)
    (h1 : NonPole x q) (h2 : NonPole (x * q ^ l) q) (h3 : NonPole x⁻¹ q)
    (h4 : NonPole (x⁻¹ * q ^ l) q) :
    f (macMahonTildeSub idx x q l) = macMahonTildeSub idx (f x) (f q) l := by
  rw [macMahonTildeSub_def, macMahonTildeSub_def]; split_ifs
  · exact hf.map_macMahonTildeSub0 l hx hxinv h1 h2
  · exact hf.map_macMahonTildeSub1 l hx hxinv h3 h4
theorem map_macMahonHatSub0 (hf : IsMacMahonHom f) {x q : FormalSeriesField σ} (l : ℤ)
    (hx : IsFormalQPair x q) (hxinv : IsFormalQPair x⁻¹ q) (h1 : NonPole x q)
    (h2 : NonPole (x * q ^ l) q) (h3 : NonPole (-x) q) (h4 : NonPole ((-x) * q ^ l) q) :
    f (macMahonHatSub0 x q l) = macMahonHatSub0 (f x) (f q) l := by
  rw [macMahonHatSub0_def, map_mul, hf.map_macMahonTildeSub0 l hx hxinv h1 h2,
    hf.map_macMahonTildeSub0 l (isFormalQPair_neg hx)
      (by simpa [inv_neg] using isFormalQPair_neg hxinv) h3 h4, map_neg, macMahonHatSub0_def]
theorem map_macMahonHatSub1 (hf : IsMacMahonHom f) {x q : FormalSeriesField σ} (l : ℤ)
    (hx : IsFormalQPair x q) (hxinv : IsFormalQPair x⁻¹ q) (h1 : NonPole x⁻¹ q)
    (h2 : NonPole (x⁻¹ * q ^ l) q) (h3 : NonPole (-x)⁻¹ q) (h4 : NonPole ((-x)⁻¹ * q ^ l) q) :
    f (macMahonHatSub1 x q l) = macMahonHatSub1 (f x) (f q) l := by
  rw [macMahonHatSub1_def, map_mul, hf.map_macMahonTildeSub1 l hx hxinv h1 h2,
    hf.map_macMahonTildeSub1 l (isFormalQPair_neg hx)
      (by simpa [inv_neg] using isFormalQPair_neg hxinv) h3 h4, map_neg, macMahonHatSub1_def]
theorem map_macMahonHatSub (hf : IsMacMahonHom f) (idx : ℕ) {x q : FormalSeriesField σ} (l : ℤ)
    (hx : IsFormalQPair x q) (hxinv : IsFormalQPair x⁻¹ q) (h1 : NonPole x q)
    (h2 : NonPole (x * q ^ l) q) (h3 : NonPole (-x) q) (h4 : NonPole ((-x) * q ^ l) q)
    (h5 : NonPole x⁻¹ q) (h6 : NonPole (x⁻¹ * q ^ l) q) (h7 : NonPole (-x)⁻¹ q)
    (h8 : NonPole ((-x)⁻¹ * q ^ l) q) :
    f (macMahonHatSub idx x q l) = macMahonHatSub idx (f x) (f q) l := by
  rw [macMahonHatSub_def, macMahonHatSub_def]; split_ifs
  · exact hf.map_macMahonHatSub0 l hx hxinv h1 h2 h3 h4
  · exact hf.map_macMahonHatSub1 l hx hxinv h5 h6 h7 h8
theorem map_macMahonAux0 (hf : IsMacMahonHom f) {x q : FormalSeriesField σ}
    (hx : IsFormalQPair x q) (h1 : NonPole x q) (h2 : NonPole (-x) q) :
    f (macMahonAux0 x q) = macMahonAux0 (f x) (f q) := by
  rw [macMahonAux0_def, map_mul, hf.map_macMahon hx h1,
    hf.map_macMahon (isFormalQPair_neg hx) h2, map_neg, macMahonAux0_def]
theorem map_macMahonAux1 (hf : IsMacMahonHom f) {x y q : FormalSeriesField σ}
    (hx : IsFormalQPair x q) (hxy : IsFormalQPair (x * y) q)
    (h1 : NonPole x q) (h2 : NonPole (x * y) q) :
    f (macMahonAux1 x y q) = macMahonAux1 (f x) (f y) (f q) := by
  rw [macMahonAux1_def, map_div₀, hf.map_macMahon hx h1, hf.map_macMahon hxy h2, map_mul,
    macMahonAux1_def]
theorem map_macMahonAux2 (hf : IsMacMahonHom f) {x q : FormalSeriesField σ} (l : ℤ)
    (hx : IsFormalQPair x q) (h1 : NonPole x q) (h2 : NonPole (x * q ^ l) q) :
    f (macMahonAux2 x q l) = macMahonAux2 (f x) (f q) l := by
  rw [macMahonAux2_def, map_div₀, map_mul, map_zpow₀,
    hf.map_macMahon (isFormalQPair_mul_zpow hx l) h2, hf.map_macMahon hx h1,
    hf.map_qPochhammerInf hx, map_mul, map_zpow₀, macMahonAux2_def]
theorem map_macMahonHatAux1 (hf : IsMacMahonHom f) {x y q : FormalSeriesField σ}
    (hx : IsFormalQPair x q) (hxy : IsFormalQPair (x * y) q)
    (h1 : NonPole x q) (h2 : NonPole (x * y) q) (h3 : NonPole (-x) q) (h4 : NonPole ((-x) * y) q) :
    f (macMahonHatAux1 x y q) = macMahonHatAux1 (f x) (f y) (f q) := by
  rw [macMahonHatAux1_def, map_mul, hf.map_macMahonAux1 hx hxy h1 h2,
    hf.map_macMahonAux1 (isFormalQPair_neg hx) (by simpa [neg_mul] using isFormalQPair_neg hxy)
      h3 h4, map_neg, macMahonHatAux1_def]
theorem map_macMahonHatAux2 (hf : IsMacMahonHom f) {x q : FormalSeriesField σ} (l : ℤ)
    (hx : IsFormalQPair x q) (h1 : NonPole x q) (h2 : NonPole (x * q ^ l) q) (h3 : NonPole (-x) q)
    (h4 : NonPole ((-x) * q ^ l) q) :
    f (macMahonHatAux2 x q l) = macMahonHatAux2 (f x) (f q) l := by
  rw [macMahonHatAux2_def, map_mul, hf.map_macMahonAux2 l hx h1 h2,
    hf.map_macMahonAux2 l (isFormalQPair_neg hx) h3 h4, map_neg, macMahonHatAux2_def]
end IsMacMahonHom
end CompoundRatios

/-! ### 3. Shift identities and exact ratio algebra for Sections 1 and 4.2–4.5 -/
section RatioAlgebra
variable {σ : Type*}
/-- Relation between $\widetilde{\mathbf{M}}_1(q x^{-1}, q; l + 1)$ and
$\widetilde{\mathbf{M}}_0(x, q; l)$ (Section 1). -/
theorem macMahonTildeSub1_q_mul_inv_add_one {x q : FormalSeriesField σ} (l : ℤ)
    (hx : IsFormalQPair x q) (hxinv : IsFormalQPair x⁻¹ q) (hq0 : q ≠ 0)
    (hne₁ : ∀ n : ℕ, x * q ^ n ≠ 1) (hne₂ : ∀ n : ℕ, (q * x⁻¹) * q ^ n ≠ 1) :
    macMahonTildeSub1 (q * x⁻¹) q (l + 1) =
      macMahonTildeSub0 x q l * (qPochhammerInf x q / qPochhammerInf (q * x⁻¹) q) := by
  have hqinv : IsFormalQPair (q * x⁻¹) q := by
    rw [mul_comm]; simpa using isFormalQPair_mul_zpow hxinv 1
  have h1 := macMahon_eq_shift_inv_mul_qPochhammerInf hx hq0 hne₁
  have hqx_inv : (q * x⁻¹)⁻¹ = x * q⁻¹ := by rw [mul_inv_rev, inv_inv, mul_comm]
  have hpow : (q * x⁻¹)⁻¹ * q ^ (l + 1) = x * q ^ l := by
    rw [hqx_inv, ← zpow_neg_one, mul_assoc, ← zpow_add₀ hq0, show (-1 : ℤ) + (l + 1) = l by ring]
  have hmxq_ne : macMahon (x * q⁻¹) q ≠ 0 := by
    refine macMahon_ne_zero (by simpa only [zpow_neg_one] using isFormalQPair_mul_zpow hx (-1))
      fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [show (x * q⁻¹) * q ^ (m + 1) = x * q ^ m by rw [pow_succ']; field_simp [hq0]]; exact hne₁ m
  have hqx_ne := qPochhammerInf_ne_zero hx hne₁
  have hqqx_ne := qPochhammerInf_ne_zero hqinv hne₂
  rw [macMahonTildeSub1_def, macMahonTildeSub0_def, hpow, hqx_inv, zpow_add₀ hqqx_ne, zpow_one, h1]
  set A := macMahon (x * q⁻¹) q; set B := macMahon (x * q ^ l) q
  set P := qPochhammerInf x q; set Q := qPochhammerInf (q * x⁻¹) q
  clear h1 hpow hqx_inv hqinv hq0; field_simp
/-- Zero-shift evaluation $\mathbf{M}_2(x, q; 0) = 1$. -/
theorem macMahonAux2_zero {x q : FormalSeriesField σ} (hmx : macMahon x q ≠ 0) :
    macMahonAux2 x q 0 = 1 := by simp [div_self hmx]
/-- Negative-one shift $\mathbf{M}_2(x, q; -1) = 1$. -/
theorem macMahonAux2_neg_one {x q : FormalSeriesField σ} (hx : IsFormalQPair x q)
    (hq0 : q ≠ 0) (hne : ∀ n : ℕ, x * q ^ n ≠ 1) : macMahonAux2 x q (-1) = 1 := by
  have hshift := macMahon_eq_shift_inv_mul_qPochhammerInf hx hq0 hne
  have hmx_ne := macMahon_ne_zero hx (fun k _ ↦ hne k)
  have hqp_ne := qPochhammerInf_ne_zero hx hne
  rw [macMahonAux2_def, zpow_neg_one, zpow_neg_one, hshift,
    div_eq_one_iff_eq (mul_ne_zero (hshift ▸ hmx_ne) (inv_ne_zero hqp_ne)),
    mul_assoc (macMahon (x * q⁻¹) q), mul_inv_cancel₀ hqp_ne, mul_one]
/-- Zero-shift evaluation $\widetilde{\mathbf{M}}_0(x, q; 0) = 1$. -/
theorem macMahonTildeSub0_zero {x q : FormalSeriesField σ} (hmx : macMahon x q ≠ 0) :
    macMahonTildeSub0 x q 0 = 1 := by simp [div_self hmx]
/-- Zero-shift evaluation $\widetilde{\mathbf{M}}_1(x, q; 0) = 1$. -/
theorem macMahonTildeSub1_zero {x q : FormalSeriesField σ} (hmx : macMahon x⁻¹ q ≠ 0) :
    macMahonTildeSub1 x q 0 = 1 := by simp [div_self hmx]
/-- Zero-shift evaluation $\widehat{\mathbf{M}}_0(x, q; 0) = 1$. -/
theorem macMahonHatSub0_zero {x q : FormalSeriesField σ} (hmx : macMahon x q ≠ 0)
    (hmnx : macMahon (-x) q ≠ 0) : macMahonHatSub0 x q 0 = 1 := by
  rw [macMahonHatSub0_def, macMahonTildeSub0_zero hmx, macMahonTildeSub0_zero hmnx, mul_one]
/-- Zero-shift evaluation $\widehat{\mathbf{M}}_1(x, q; 0) = 1$. -/
theorem macMahonHatSub1_zero {x q : FormalSeriesField σ} (hmx : macMahon x⁻¹ q ≠ 0)
    (hmnx : macMahon (-x)⁻¹ q ≠ 0) : macMahonHatSub1 x q 0 = 1 := by
  rw [macMahonHatSub1_def, macMahonTildeSub1_zero hmx, macMahonTildeSub1_zero hmnx, mul_one]
/-- At $m = 0$, $\Phi(q_a, q_b, q_c, q; 0)$ reduces to the zero-leg ratio of Remark 4.33. -/
theorem phiRatio_zero {qa qb qc q : FormalSeriesField σ}
    (ha : macMahon qa q ≠ 0) (hna : macMahon (-qa) q ≠ 0)
    (hb : macMahon qb q ≠ 0) (hnb : macMahon (-qb) q ≠ 0)
    (hc : macMahon qc⁻¹ q ≠ 0) (hnc : macMahon (-qc)⁻¹ q ≠ 0)
    (hab : macMahon (qa * qb) q ≠ 0)
    (habc : macMahon (qa * qb * qc) q ≠ 0) (hnabc : macMahon (-(qa * qb * qc)) q ≠ 0) :
    phiRatio qa qb qc q 0 =
      macMahonHat qa q * macMahonHat qb q * macMahonHat qc q * macMahonHat (qa * qb * qc) q *
        macMahonTilde (qa * qb) q := by
  simp only [phiRatio_def, zero_add, Nat.reduceDiv, Nat.cast_zero, mul_zero,
    macMahonTildeSub_zero_idx, macMahonHatSub_zero_idx, macMahonHatSub_one_idx,
    macMahonTildeSub0_zero hab, macMahonHatSub0_zero ha hna, macMahonHatSub0_zero hb hnb,
    macMahonHatSub1_zero hc hnc, macMahonHatSub0_zero habc hnabc, mul_one, div_one]
/-- At $m = 0$, $\Upsilon(q_a, q_b, q_c, q; 0) = 1$. -/
theorem upsilonRatio_zero {qa qb qc q : FormalSeriesField σ}
    (hab : macMahon (qa * qb) q ≠ 0) (hna : macMahon (-qa) q ≠ 0)
    (hnb : macMahon (-qb) q ≠ 0) (hnc : macMahon (-qc)⁻¹ q ≠ 0)
    (hnabc : macMahon (-(qa * qb * qc)) q ≠ 0) :
    upsilonRatio qa qb qc q 0 = 1 := by
  simp only [upsilonRatio_def, zero_add, Nat.reduceDiv, Nat.cast_zero, mul_zero,
    macMahonTildeSub_zero_idx, macMahonTildeSub_one_idx, macMahonTildeSub0_zero hab,
    macMahonTildeSub1_zero hnc, macMahonTildeSub0_zero hna, macMahonTildeSub0_zero hnb,
    macMahonTildeSub0_zero hnabc, inv_one, mul_one, div_one]

private lemma z2z2_macMahon_monomial_ne_zero {e1 e2 e3 e4 : ℤ}
    (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) :
    macMahon (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) qProd ≠ 0 :=
  macMahon_ne_zero (isFormalQPair_z2z2_monomial e1 e2 e3 e4) fun k _ ↦ by
    simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq h k
private lemma z2z2_macMahon_neg_monomial_ne_zero (e1 e2 e3 e4 : ℤ) :
    macMahon (-(qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)) qProd ≠ 0 :=
  macMahon_ne_zero (isFormalQPair_neg_z2z2_monomial e1 e2 e3 e4) fun k _ ↦ by
    simpa [zpow_natCast] using neg_z2z2_monomial_mul_qProd_zpow_ne_one e1 e2 e3 e4 k
private lemma z2z2_macMahon_eq_ne_zero {x : FormalSeriesField Z2Z2} {e1 e2 e3 e4 : ℤ}
    (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) :
    macMahon x qProd ≠ 0 := hx ▸ z2z2_macMahon_monomial_ne_zero h
private lemma z2z2_macMahon_neg_eq_ne_zero {x : FormalSeriesField Z2Z2} {e1 e2 e3 e4 : ℤ}
    (hx : x = -(qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)) : macMahon x qProd ≠ 0 :=
  hx ▸ z2z2_macMahon_neg_monomial_ne_zero e1 e2 e3 e4
private lemma z2z2_macMahon_qProd_zpow_ne_zero (n : ℕ) : macMahon (qProd ^ (n : ℤ)) qProd ≠ 0 := by
  have h0 : IsFormalQPair 1 qProd := by simpa using isFormalQPair_z2z2_monomial 0 0 0 0
  refine macMahon_ne_zero (by simpa using isFormalQPair_mul_zpow h0 n) fun k hk ↦ ?_
  rw [← zpow_natCast qProd k, ← zpow_add₀ qProd_ne_zero]; exact qProd_zpow_ne_one (by omega)
private lemma z2z2_macMahonAux0_qProd_zpow_ne_zero (n : ℕ) :
    macMahonAux0 (qProd ^ (n : ℤ)) qProd ≠ 0 :=
  mul_ne_zero (z2z2_macMahon_qProd_zpow_ne_zero n) (z2z2_macMahon_neg_eq_ne_zero
    (e1 := n) (e2 := n) (e3 := n) (e4 := n) (by rw [qProd_def, mul_zpow, mul_zpow, mul_zpow]))
private lemma z2z2_macMahonAux0_eq_ne_zero (e1 e2 e3 e4 : ℤ) (x : FormalSeriesField Z2Z2)
    (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) :
    macMahonAux0 x qProd ≠ 0 :=
  hx ▸ mul_ne_zero (z2z2_macMahon_monomial_ne_zero h) (z2z2_macMahon_neg_monomial_ne_zero _ _ _ _)
private lemma z2z2_macMahonTilde_eq_ne_zero (e1 e2 e3 e4 : ℤ) (x : FormalSeriesField Z2Z2)
    (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) :
    macMahonTilde x qProd ≠ 0 := by
  rw [hx, macMahonTilde_def, z2z2_monomial_inv]
  exact mul_ne_zero (z2z2_macMahon_monomial_ne_zero h) (z2z2_macMahon_monomial_ne_zero (by omega))
private lemma z2z2_qPochhammerInf_monomial_ne_zero {e1 e2 e3 e4 : ℤ}
    (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) :
    qPochhammerInf (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) qProd ≠ 0 :=
  qPochhammerInf_ne_zero (isFormalQPair_z2z2_monomial e1 e2 e3 e4) fun k ↦ by
    simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq h k
private lemma z2z2_qPochhammerInf_neg_monomial_ne_zero (e1 e2 e3 e4 : ℤ) :
    qPochhammerInf (-(qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)) qProd ≠ 0 :=
  qPochhammerInf_ne_zero (isFormalQPair_neg_z2z2_monomial e1 e2 e3 e4) fun k ↦ by
    simpa [zpow_natCast] using neg_z2z2_monomial_mul_qProd_zpow_ne_one e1 e2 e3 e4 k
private lemma z2z2_macMahonTilde_div_q_monomial (e1 e2 e3 e4 : ℤ)
    (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) :
    let x := qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4
    macMahonTilde x qProd / macMahonTilde (qProd * x⁻¹) qProd =
      qPochhammerInf x qProd / qPochhammerInf (qProd * x⁻¹) qProd := by
  intro x; have hqx := z2z2_qProd_mul_monomial_inv e1 e2 e3 e4
  refine macMahonTilde_div_q_mul_inv (isFormalQPair_z2z2_monomial e1 e2 e3 e4)
    (by rw [z2z2_monomial_inv]; exact isFormalQPair_z2z2_monomial (-e1) (-e2) (-e3) (-e4))
    qProd_ne_zero
    (fun n ↦ by simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq h n)
    (fun n ↦ by rw [hqx]; simpa [zpow_natCast] using
      z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq (by omega) n)
private lemma z2z2_hatAux1_eq_aux0_div (x y q : FormalSeriesField σ) :
    macMahonHatAux1 x y q = macMahonAux0 x q / macMahonAux0 (x * y) q := by
  simp only [macMahonHatAux1_def, macMahonAux1_def, macMahonAux0_def, neg_mul]; ring
private lemma z2z2_shift_pos {e1 e2 e3 e4 : ℤ} (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) :
    let x := qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4
    macMahon x qProd = macMahon (x * qProd⁻¹) qProd * qPochhammerInf x qProd :=
  macMahon_eq_shift_inv_mul_qPochhammerInf (isFormalQPair_z2z2_monomial e1 e2 e3 e4) qProd_ne_zero
    fun n ↦ by simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq h n
private lemma z2z2_shift_neg (e1 e2 e3 e4 : ℤ) :
    let x := qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4
    macMahon (-x) qProd = macMahon (-x * qProd⁻¹) qProd * qPochhammerInf (-x) qProd :=
  macMahon_eq_shift_inv_mul_qPochhammerInf (isFormalQPair_neg_z2z2_monomial e1 e2 e3 e4)
    qProd_ne_zero fun n ↦ by simpa [zpow_natCast] using
      neg_z2z2_monomial_mul_qProd_zpow_ne_one e1 e2 e3 e4 n

private lemma aux2_shift_to_tildeSub0_core {x q : FormalSeriesField σ} (l : ℤ) (hq0 : q ≠ 0)
    (hshift : macMahon (q * x⁻¹) q = macMahon x⁻¹ q * qPochhammerInf (q * x⁻¹) q)
    (hmx : macMahon x q ≠ 0) (hmxi : macMahon x⁻¹ q ≠ 0)
    (hmxil : macMahon (x⁻¹ * q ^ l) q ≠ 0) (hqp : qPochhammerInf (q * x⁻¹) q ≠ 0) :
    macMahonAux2 (q * x⁻¹) q (l - 1) *
        (macMahon (x * q ^ l) q * macMahon x⁻¹ q ^ 2 / macMahon (x⁻¹ * q ^ l) q) =
      macMahonTilde x q * macMahonTildeSub0 x q l := by
  have hpow : q * x⁻¹ * q ^ (l - 1) = x⁻¹ * q ^ l := by
    rw [mul_comm q x⁻¹, mul_assoc, ← zpow_one_add₀ hq0, show (1 : ℤ) + (l - 1) = l by ring]
  rw [macMahonAux2_def, macMahonTilde_def, macMahonTildeSub0_def, hpow, hshift, zpow_sub₀ hqp,
    zpow_one]
  set A := macMahon x q; set B := macMahon x⁻¹ q; set C := macMahon (x * q ^ l) q
  set D := macMahon (x⁻¹ * q ^ l) q; set P := qPochhammerInf (q * x⁻¹) q
  clear hpow hshift hq0; field_simp
private lemma aux2_shift_to_tildeSub1_core {x q : FormalSeriesField σ} (k : ℤ)
    (hshift : macMahon x q = macMahon (x * q⁻¹) q * qPochhammerInf x q)
    (hmx : macMahon x q ≠ 0) (hmxi : macMahon x⁻¹ q ≠ 0)
    (hmxk : macMahon (x * q ^ k) q ≠ 0) (hqp : qPochhammerInf x q ≠ 0) :
    macMahonAux2 x q k * (macMahon (x * q⁻¹) q * macMahon (x⁻¹ * q ^ (k + 1)) q * macMahon x q /
        macMahon (x * q ^ k) q) = macMahonTilde x q * macMahonTildeSub1 x q (k + 1) := by
  rw [macMahonAux2_def, macMahonTilde_def, macMahonTildeSub1_def, zpow_add₀ hqp, zpow_one,
    eq_div_of_mul_eq hqp hshift.symm]
  set A := macMahon x q; set B := macMahon x⁻¹ q; set C := macMahon (x * q ^ k) q
  set D := macMahon (x⁻¹ * q ^ (k + 1)) q; set P := qPochhammerInf x q; clear hshift; field_simp
private lemma aux2_shift_to_tildeSub1_sq_core {x q : FormalSeriesField σ} (k : ℤ)
    (hshift : macMahon x q = macMahon (x * q⁻¹) q * qPochhammerInf x q)
    (hmx : macMahon x q ≠ 0) (hmxi : macMahon x⁻¹ q ≠ 0)
    (hmxk : macMahon (x * q ^ (k - 1)) q ≠ 0) (hqp : qPochhammerInf x q ≠ 0) :
    macMahonAux2 x q (k - 1) * (macMahon (x * q⁻¹) q ^ 2 * macMahon (x⁻¹ * q ^ (k + 1)) q /
        macMahon (x * q ^ (k - 1)) q) = macMahonTilde x q * macMahonTildeSub1 x q (k + 1) := by
  have hpow : qPochhammerInf x q ^ (k + 1) =
      qPochhammerInf x q ^ (k - 1) * qPochhammerInf x q ^ 2 := by
    rw [← zpow_natCast _ 2, ← zpow_add₀ hqp]; congr 1; ring
  rw [macMahonAux2_def, macMahonTilde_def, macMahonTildeSub1_def, hpow,
    eq_div_of_mul_eq hqp hshift.symm]
  set A := macMahon x q; set B := macMahon x⁻¹ q; set C := macMahon (x * q ^ (k - 1)) q
  set D := macMahon (x⁻¹ * q ^ (k + 1)) q; set P := qPochhammerInf x q
  clear hpow hshift; field_simp
private lemma aux2_to_tildeSub1_same_core {x q : FormalSeriesField σ} (n : ℤ)
    (hmx : macMahon x q ≠ 0) (hmxi : macMahon x⁻¹ q ≠ 0) (hmxn : macMahon (x * q ^ n) q ≠ 0) :
    macMahonAux2 x q n * (macMahon (x⁻¹ * q ^ n) q * macMahon x q ^ 2 / macMahon (x * q ^ n) q) =
      macMahonTilde x q * macMahonTildeSub1 x q n := by
  rw [macMahonAux2_def, macMahonTilde_def, macMahonTildeSub1_def]
  set A := macMahon x q; set B := macMahon x⁻¹ q; set C := macMahon (x * q ^ n) q
  set D := macMahon (x⁻¹ * q ^ n) q; set P := qPochhammerInf x q
  calc _ = (A * A⁻¹) * (C * C⁻¹) * (A * D / P ^ n) := by simp only [div_eq_mul_inv]; ring
    _ = (B * B⁻¹) * (A * D / P ^ n) := by
        rw [mul_inv_cancel₀ hmx, mul_inv_cancel₀ hmxi, mul_inv_cancel₀ hmxn]; ring
    _ = _ := by simp only [div_eq_mul_inv]; ring

private lemma z2z2_hat_combine {a1 a2 b1 b2 c1 c2 d1 d2 : FormalSeriesField Z2Z2}
    (h1 : a1 * b1 = c1 * d1) (h2 : a2 * b2 = c2 * d2) :
    (a1 * a2) * (b1 * b2) = (c1 * c2) * (d1 * d2) := by
  calc _ = (a1 * b1) * (a2 * b2) := by ring
    _ = (c1 * d1) * (c2 * d2) := by rw [h1, h2]
    _ = _ := by ring
private lemma z2z2_mon_aux (e1 e2 e3 e4 : ℤ) (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (l : ℤ) :
    let x := qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4
    macMahon x qProd ≠ 0 ∧ macMahon (-x) qProd ≠ 0 ∧ macMahon x⁻¹ qProd ≠ 0 ∧
    macMahon (-x)⁻¹ qProd ≠ 0 ∧ macMahon (x * qProd ^ l) qProd ≠ 0 ∧
    macMahon (-(x * qProd ^ l)) qProd ≠ 0 ∧ qPochhammerInf x qProd ≠ 0 ∧
    qPochhammerInf (-x) qProd ≠ 0 :=
  ⟨z2z2_macMahon_monomial_ne_zero h, z2z2_macMahon_neg_monomial_ne_zero e1 e2 e3 e4,
    z2z2_macMahon_eq_ne_zero (z2z2_monomial_inv ..) (by omega),
    z2z2_macMahon_neg_eq_ne_zero (by rw [inv_neg, z2z2_monomial_inv]),
    z2z2_macMahon_eq_ne_zero (z2z2_monomial_mul_qProd ..) (by omega),
    z2z2_macMahon_neg_eq_ne_zero (by rw [z2z2_monomial_mul_qProd]),
    z2z2_qPochhammerInf_monomial_ne_zero h, z2z2_qPochhammerInf_neg_monomial_ne_zero e1 e2 e3 e4⟩
private lemma aux2_shift_to_tildeSub0_z2z2 (e1 e2 e3 e4 : ℤ)
    (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (l : ℤ) :
    let x := qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4
    macMahonAux2 (qProd * x⁻¹) qProd (l - 1) * (macMahon (x * qProd ^ l) qProd *
        macMahon x⁻¹ qProd ^ 2 / macMahon (x⁻¹ * qProd ^ l) qProd) =
      macMahonTilde x qProd * macMahonTildeSub0 x qProd l := by
  intro x; have hqx := z2z2_qProd_mul_monomial_inv e1 e2 e3 e4
  have hshift := z2z2_shift_pos (e1 := 1 - e1) (e2 := 1 - e2) (e3 := 1 - e3) (e4 := 1 - e4)
    (by omega)
  dsimp only at hshift
  rw [← hqx, show qProd * x⁻¹ * qProd⁻¹ = x⁻¹ by field_simp [qProd_ne_zero]] at hshift
  exact aux2_shift_to_tildeSub0_core l qProd_ne_zero hshift (z2z2_macMahon_monomial_ne_zero h)
    (z2z2_macMahon_eq_ne_zero (z2z2_monomial_inv ..) (by omega))
    (z2z2_macMahon_eq_ne_zero (by rw [z2z2_monomial_inv, z2z2_monomial_mul_qProd]) (by omega))
    (hqx ▸ z2z2_qPochhammerInf_monomial_ne_zero (by omega))
private lemma hatAux2_to_hatSub0_z2z2 (e1 e2 e3 e4 : ℤ)
    (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (l : ℤ) :
    let x := qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4
    macMahonHatAux2 (qProd * x⁻¹) qProd (l - 1) * (macMahonAux0 (x * qProd ^ l) qProd *
        macMahonAux0 x⁻¹ qProd ^ 2 / macMahonAux0 (x⁻¹ * qProd ^ l) qProd) =
      (macMahonHat x qProd)⁻¹ * macMahonHatSub0 x qProd l := by
  intro x; have hqx := z2z2_qProd_mul_monomial_inv e1 e2 e3 e4
  have hneg_qx : qProd * (-x)⁻¹ = -(qProd * x⁻¹) := by rw [inv_neg, mul_neg]
  have hshift := z2z2_shift_neg (1 - e1) (1 - e2) (1 - e3) (1 - e4); dsimp only at hshift
  rw [← hqx, ← hneg_qx, show qProd * (-x)⁻¹ * qProd⁻¹ = (-x)⁻¹ by field_simp [qProd_ne_zero]]
    at hshift
  have hneg := aux2_shift_to_tildeSub0_core (x := -x) l qProd_ne_zero hshift
    (z2z2_macMahon_neg_monomial_ne_zero e1 e2 e3 e4)
    (z2z2_macMahon_neg_eq_ne_zero (by rw [inv_neg, z2z2_monomial_inv]))
    (z2z2_macMahon_neg_eq_ne_zero (by rw [inv_neg, neg_mul, z2z2_monomial_inv,
      z2z2_monomial_mul_qProd]))
    (by rw [hneg_qx, hqx]; exact z2z2_qPochhammerInf_neg_monomial_ne_zero _ _ _ _)
  rw [hneg_qx] at hneg
  have hmul := z2z2_hat_combine (aux2_shift_to_tildeSub0_z2z2 e1 e2 e3 e4 h l) hneg
  simp only [neg_mul, inv_neg] at hmul
  rw [macMahonHatAux2_def, macMahonAux0_def, macMahonAux0_def, macMahonAux0_def,
    macMahonHat_def, inv_inv, macMahonHatSub0_def, ← hmul]; ring
private lemma hatAux2_to_hatSub1_z2z2 (e1 e2 e3 e4 : ℤ)
    (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (k : ℤ) :
    let x := qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4
    macMahonHatAux2 x qProd k * (macMahonAux0 (x * qProd⁻¹) qProd *
        macMahonAux0 (x⁻¹ * qProd ^ (k + 1)) qProd * macMahonAux0 x qProd /
          macMahonAux0 (x * qProd ^ k) qProd) =
      (macMahonHat x qProd)⁻¹ * macMahonHatSub1 x qProd (k + 1) := by
  intro x; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := z2z2_mon_aux e1 e2 e3 e4 h k
  have hmul := z2z2_hat_combine (aux2_shift_to_tildeSub1_core k (z2z2_shift_pos h) h1 h3 h5 h7)
    (aux2_shift_to_tildeSub1_core (x := -x) k (z2z2_shift_neg ..) h2 h4
      (by simpa [neg_mul] using h6) h8)
  simp only [neg_mul, inv_neg] at hmul
  rw [macMahonHatAux2_def, macMahonAux0_def, macMahonAux0_def, macMahonAux0_def, macMahonAux0_def,
    macMahonHat_def, inv_inv, macMahonHatSub1_def, ← hmul]; ring
private lemma hatAux2_to_hatSub1_sq_z2z2 (e1 e2 e3 e4 : ℤ)
    (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (k : ℤ) :
    let x := qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4
    macMahonHatAux2 x qProd (k - 1) * (macMahonAux0 (x * qProd⁻¹) qProd ^ 2 *
        macMahonAux0 (x⁻¹ * qProd ^ (k + 1)) qProd / macMahonAux0 (x * qProd ^ (k - 1)) qProd) =
      (macMahonHat x qProd)⁻¹ * macMahonHatSub1 x qProd (k + 1) := by
  intro x; obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := z2z2_mon_aux e1 e2 e3 e4 h (k - 1)
  have hmul := z2z2_hat_combine (aux2_shift_to_tildeSub1_sq_core k (z2z2_shift_pos h) h1 h3 h5 h7)
    (aux2_shift_to_tildeSub1_sq_core (x := -x) k (z2z2_shift_neg ..) h2 h4
      (by simpa [neg_mul] using h6) h8)
  simp only [neg_mul, inv_neg] at hmul
  rw [macMahonHatAux2_def, macMahonAux0_def, macMahonAux0_def, macMahonAux0_def,
    macMahonHat_def, inv_inv, macMahonHatSub1_def, ← hmul]; ring
private lemma hatAux2_to_hatSub1_same_z2z2 (e1 e2 e3 e4 : ℤ)
    (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (n : ℤ) :
    let x := qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4
    macMahonHatAux2 x qProd n * (macMahonAux0 (x⁻¹ * qProd ^ n) qProd *
        macMahonAux0 x qProd ^ 2 / macMahonAux0 (x * qProd ^ n) qProd) =
      (macMahonHat x qProd)⁻¹ * macMahonHatSub1 x qProd n := by
  intro x; obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := z2z2_mon_aux e1 e2 e3 e4 h n
  have hmul := z2z2_hat_combine (aux2_to_tildeSub1_same_core n h1 h3 h5)
    (aux2_to_tildeSub1_same_core (x := -x) n h2 h4 (by simpa [neg_mul] using h6))
  simp only [neg_mul, inv_neg] at hmul
  rw [macMahonHatAux2_def, macMahonAux0_def, macMahonAux0_def, macMahonAux0_def,
    macMahonHat_def, inv_inv, macMahonHatSub1_def, ← hmul]; ring

private lemma field_c56_cancel {K : Type*} [Field K]
    {X1 Xqn Xac Xaci Xqac Xqaci Xqc Xqck Xqcki Xqak Xqbk Xq0k Xa Xb Xabc Ya Yb Yabc
      Ha Hb Hc H0 : K}
    (h1 : X1 ≠ 0) (hqn : Xqn ≠ 0) (hac : Xac ≠ 0) (haci : Xaci ≠ 0)
    (hqac : Xqac ≠ 0) (hqaci : Xqaci ≠ 0) :
    ((X1 / Xqn) ^ 2 * (Xac / Xqac) * (Xaci / Xqaci) * Yabc * Xqac * Ya * Xqn ^ 2 * Yb * Xqaci *
        Xqcki) * (H0 * Ha * Hb * Hc * (Xabc / Xq0k) * (Xa / Xqak) * (Xb / Xqbk) * (Xqc / Xqck) *
        (Xabc / X1) * (Xa / Xaci) * (Xb / Xac) * (Xqc / X1)) =
    Ha * (Ya * Xa ^ 2 / Xqak) * (Hb * (Yb * Xb ^ 2 / Xqbk)) *
      (Hc * (Xqcki * Xqc ^ 2 / Xqck)) * (H0 * (Yabc * Xabc ^ 2 / Xq0k)) := by
  calc _ = (X1 ^ 2 * (X1 ^ 2)⁻¹) * (Xqn ^ 2 * (Xqn ^ 2)⁻¹) * (Xac * Xac⁻¹) * (Xaci * Xaci⁻¹) *
          (Xqac * Xqac⁻¹) * (Xqaci * Xqaci⁻¹) * (Ha * (Ya * Xa ^ 2 / Xqak) *
            (Hb * (Yb * Xb ^ 2 / Xqbk)) * (Hc * (Xqcki * Xqc ^ 2 / Xqck)) *
            (H0 * (Yabc * Xabc ^ 2 / Xq0k))) := by simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 h1), mul_inv_cancel₀ (pow_ne_zero 2 hqn),
          mul_inv_cancel₀ hac, mul_inv_cancel₀ haci, mul_inv_cancel₀ hqac, mul_inv_cancel₀ hqaci]
                ring
private lemma field_c78_cancel {K : Type*} [Field K]
    {X1 Xqn Xqn1 X0b X0bi Xq0bk Xqack Xqak Xqbk Xq0ik1 Xqcik Xa Xb X0i Xci Xaq Xbq
      Yai Ybi Y0 Yc Ha Hb H0 Hc : K}
    (h1 : X1 ≠ 0) (hqn : Xqn ≠ 0) (hqn1 : Xqn1 ≠ 0) (h0b : X0b ≠ 0) (h0bi : X0bi ≠ 0)
    (hq0bk : Xq0bk ≠ 0) (hqack : Xqack ≠ 0) :
    ((Xbq / Xqbk) * (Xci / Xqcik) * (X0i / Xq0ik1) * (Xa / Xqak) * Hb * H0 * Hc * Ha *
        X1 ^ 2 * X0b * Xb * Xci * X0i * X0bi * Xaq) *
      ((X0bi / Xqack * (X1 / Xqn) * (X1 / Xqn1) * (X0b / Xq0bk))⁻¹ *
        (Xqn / Ybi * (Xqack / Yc) * (Xq0bk / Y0) * (Xqn1 / Yai))⁻¹) =
    Ha * (Xaq * Yai * Xa / Xqak) * (Hb * (Xbq * Ybi * Xb / Xqbk)) *
      (H0 * (Y0 * X0i ^ 2 / Xq0ik1)) * (Hc * (Xci ^ 2 * Yc / Xqcik)) := by
  calc _ = (X1 ^ 2 * (X1 ^ 2)⁻¹) * (Xqn * Xqn⁻¹) * (Xqn1 * Xqn1⁻¹) * (X0b * X0b⁻¹) *
          (X0bi * X0bi⁻¹) * (Xq0bk * Xq0bk⁻¹) * (Xqack * Xqack⁻¹) *
          (Ha * (Xaq * Yai * Xa / Xqak) * (Hb * (Xbq * Ybi * Xb / Xqbk)) *
            (H0 * (Y0 * X0i ^ 2 / Xq0ik1)) * (Hc * (Xci ^ 2 * Yc / Xqcik))) := by
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 h1), mul_inv_cancel₀ hqn, mul_inv_cancel₀ hqn1,
          mul_inv_cancel₀ h0b, mul_inv_cancel₀ h0bi, mul_inv_cancel₀ hq0bk, mul_inv_cancel₀ hqack]
                ring

/-- Factor $C_1(\{q_\star\}; m)$ from the proof of Lemma 4.23 (even $m$, line 2459). -/
noncomputable def lemma423FactorC1 (m : ℤ) : FormalSeriesField Z2Z2 :=
  macMahonAux1 1 (qProd ^ m) qProd * macMahon (qProd ^ m) qProd *
    macMahon (qProd ^ m * qa * qb) qProd
/-- Factor $C_2(\{q_\star\}; m)$ from the proof of Lemma 4.23 (even $m$, line 2470). -/
noncomputable def lemma423FactorC2 (m : ℤ) : FormalSeriesField Z2Z2 :=
  macMahonAux2 (q0 * qc) qProd (m - 1) * macMahonAux1 (qa * qb)⁻¹ (qProd ^ m) qProd *
    macMahonAux1 (qa * qb)⁻¹ (qa * qb) qProd
/-- Factor $C_3(\{q_\star\}; m)$ from the proof of Lemma 4.23 (odd $m$, line 2485). -/
noncomputable def lemma423FactorC3 (m : ℤ) : FormalSeriesField Z2Z2 :=
  macMahonAux1 (qProd⁻¹ * (qa * qb)) (qProd ^ m) qProd * macMahonAux2 (qa * qb) qProd (m - 1) *
    macMahon (qProd⁻¹ * (qa * qb)) qProd * macMahon 1 qProd
/-- Factor $C_4(\{q_\star\}; m)$ from the proof of Lemma 4.23 (odd $m$, line 2494). -/
noncomputable def lemma423FactorC4 (m : ℤ) : FormalSeriesField Z2Z2 :=
  (macMahonAux1 1 (qProd ^ m) qProd * macMahonAux1 (qProd ^ m) (q0 * qc) qProd)⁻¹
/-- Exact algebraic simplification in Lemma 4.23 (even $m = 2 l$):
$C_1(\{q_\star\}; 2 l) \cdot C_2(\{q_\star\}; 2 l) =
\widetilde{\mathbf{M}}(q_a q_b, q) \cdot \widetilde{\mathbf{M}}_0(q_a q_b, q; 2 l)$. -/
theorem lemma423FactorC1_mul_C2 (l : ℕ) :
    lemma423FactorC1 (2 * l : ℤ) * lemma423FactorC2 (2 * l : ℤ) =
      macMahonTilde (qa * qb) qProd * macMahonTildeSub0 (qa * qb) qProd (2 * l : ℤ) := by
  set m : ℤ := (2 * l : ℤ)
  have h1_ne : macMahon 1 qProd ≠ 0 := by simpa using z2z2_macMahon_qProd_zpow_ne_zero 0
  have hqm_ne : macMahon (qProd ^ m) qProd ≠ 0 := by
    simpa [m] using z2z2_macMahon_qProd_zpow_ne_zero (2 * l)
  have hq0c : q0 * qc = qProd * (qa * qb)⁻¹ := by
    rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero]
  have hkey := aux2_shift_to_tildeSub0_z2z2 1 1 0 0 (by omega) m
  simp only [zpow_one, zpow_zero, mul_one] at hkey
  rw [← hkey]; simp only [lemma423FactorC1, lemma423FactorC2, macMahonAux1_def, one_mul,
    inv_mul_cancel₀ (mul_ne_zero qa_ne_zero qb_ne_zero), hq0c,
    show qProd ^ m * qa * qb = qa * qb * qProd ^ m by ring]
  calc _ = (macMahon 1 qProd * (macMahon 1 qProd)⁻¹) *
          (macMahon (qProd ^ m) qProd * (macMahon (qProd ^ m) qProd)⁻¹) *
          (macMahonAux2 (qProd * (qa * qb)⁻¹) qProd (m - 1) *
            (macMahon (qa * qb * qProd ^ m) qProd * macMahon (qa * qb)⁻¹ qProd ^ 2 /
              macMahon ((qa * qb)⁻¹ * qProd ^ m) qProd)) := by simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [mul_inv_cancel₀ h1_ne, mul_inv_cancel₀ hqm_ne]; ring
/-- Exact algebraic simplification in Lemma 4.23 (odd $m = 2 l + 1$):
$C_3(\{q_\star\}; 2 l + 1) \cdot C_4(\{q_\star\}; 2 l + 1) =
\widetilde{\mathbf{M}}(q_a q_b, q) \cdot \widetilde{\mathbf{M}}_1(q_a q_b, q; 2 l + 2)$. -/
theorem lemma423FactorC3_mul_C4 (l : ℕ) :
    lemma423FactorC3 (2 * l + 1 : ℤ) * lemma423FactorC4 (2 * l + 1 : ℤ) =
      macMahonTilde (qa * qb) qProd * macMahonTildeSub1 (qa * qb) qProd (2 * l + 2 : ℤ) := by
  set m : ℤ := (2 * l + 1 : ℤ)
  have h1_ne : macMahon 1 qProd ≠ 0 := by simpa using z2z2_macMahon_qProd_zpow_ne_zero 0
  have hqm_ne : macMahon (qProd ^ m) qProd ≠ 0 := by
    simpa [m] using z2z2_macMahon_qProd_zpow_ne_zero (2 * l + 1)
  have harg1 : qa * qb * qProd⁻¹ * qProd ^ m = qa * qb * qProd ^ (m - 1) := by
    rw [mul_assoc, ← zpow_neg_one, ← zpow_add₀ qProd_ne_zero, show (-1 : ℤ) + m = m - 1 by ring]
  have harg2 : qProd ^ m * (q0 * qc) = (qa * qb)⁻¹ * qProd ^ (m + 1) := by
    rw [show q0 * qc = qProd * (qa * qb)⁻¹ by rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero],
      show qProd ^ m * (qProd * (qa * qb)⁻¹) = (qa * qb)⁻¹ * (qProd ^ m * qProd ^ (1 : ℤ)) by
        rw [zpow_one]; ring, ← zpow_add₀ qProd_ne_zero]
  have hshift := z2z2_shift_pos (e1 := 1) (e2 := 1) (e3 := 0) (e4 := 0) (by omega)
  obtain ⟨h1, -, h3, -, h5, -, h7, -⟩ := z2z2_mon_aux 1 1 0 0 (by omega) (m - 1)
  simp only [zpow_one, zpow_zero, mul_one] at hshift h1 h3 h5 h7
  rw [show (2 * l + 2 : ℤ) = m + 1 by omega, ← aux2_shift_to_tildeSub1_sq_core m hshift h1 h3 h5 h7]
  simp only [lemma423FactorC3, lemma423FactorC4, macMahonAux1_def, one_mul,
    mul_comm qProd⁻¹ (qa * qb), harg1, harg2]
  calc _ = (macMahon 1 qProd * (macMahon 1 qProd)⁻¹) *
          (macMahon (qProd ^ m) qProd * (macMahon (qProd ^ m) qProd)⁻¹) *
          (macMahonAux2 (qa * qb) qProd (m - 1) * (macMahon (qa * qb * qProd⁻¹) qProd ^ 2 *
            macMahon ((qa * qb)⁻¹ * qProd ^ (m + 1)) qProd /
            macMahon (qa * qb * qProd ^ (m - 1)) qProd)) := by
        simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
    _ = _ := by rw [mul_inv_cancel₀ h1_ne, mul_inv_cancel₀ hqm_ne]; ring
/-- Factor $C_5(\{q_\star\}; 2 k)$ from the proof of Lemma 4.30 (even $m = 2 k$,
lines 2685–2687). -/
noncomputable def lemma430FactorC5 (k : ℤ) : FormalSeriesField Z2Z2 :=
  macMahonHatAux1 1 (qProd ^ k) qProd ^ 2 * macMahonHatAux1 (qa * qc) (qProd ^ k) qProd *
    macMahonHatAux1 (qa * qc)⁻¹ (qProd ^ k) qProd * macMahonAux0 (qProd ^ k * qa * qb * qc) qProd *
    macMahonAux0 (qProd ^ k * qa * qc) qProd * macMahonAux0 (qProd ^ k * qa) qProd *
    macMahonAux0 (qProd ^ k) qProd ^ 2 * macMahonAux0 (qProd ^ k * qb) qProd *
    macMahonAux0 (qProd ^ k * (qa * qc)⁻¹) qProd * macMahonAux0 (qProd ^ k * qc⁻¹) qProd
theorem lemma430FactorC5_def (k : ℤ) : lemma430FactorC5 k =
    macMahonHatAux1 1 (qProd ^ k) qProd ^ 2 * macMahonHatAux1 (qa * qc) (qProd ^ k) qProd *
      macMahonHatAux1 (qa * qc)⁻¹ (qProd ^ k) qProd *
      macMahonAux0 (qProd ^ k * qa * qb * qc) qProd * macMahonAux0 (qProd ^ k * qa * qc) qProd *
      macMahonAux0 (qProd ^ k * qa) qProd * macMahonAux0 (qProd ^ k) qProd ^ 2 *
      macMahonAux0 (qProd ^ k * qb) qProd * macMahonAux0 (qProd ^ k * (qa * qc)⁻¹) qProd *
      macMahonAux0 (qProd ^ k * qc⁻¹) qProd := rfl
/-- Factor $C_6(\{q_\star\}; 2 k)$ from the proof of Lemma 4.30 (even $m = 2 k$,
lines 2695–2697). -/
noncomputable def lemma430FactorC6 (k : ℤ) : FormalSeriesField Z2Z2 :=
  macMahonHatAux2 q0 qProd (k - 1) * macMahonHatAux2 (qProd * qa⁻¹) qProd (k - 1) *
    macMahonHatAux2 (qProd * qb⁻¹) qProd (k - 1) * macMahonHatAux2 qc qProd k *
    macMahonHatAux1 (q0 * qProd⁻¹) (qProd ^ k) qProd * macMahonHatAux1 qa⁻¹ (qProd ^ k) qProd *
    macMahonHatAux1 qb⁻¹ (qProd ^ k) qProd * macMahonHatAux1 qc (qProd ^ k) qProd *
    macMahonHatAux1 (q0 * qProd⁻¹) (qProd * q0⁻¹) qProd * macMahonHatAux1 qa⁻¹ qc⁻¹ qProd *
    macMahonHatAux1 qb⁻¹ (qProd * q0⁻¹) qProd * macMahonHatAux1 qc qc⁻¹ qProd
theorem lemma430FactorC6_def (k : ℤ) : lemma430FactorC6 k =
    macMahonHatAux2 q0 qProd (k - 1) * macMahonHatAux2 (qProd * qa⁻¹) qProd (k - 1) *
      macMahonHatAux2 (qProd * qb⁻¹) qProd (k - 1) * macMahonHatAux2 qc qProd k *
      macMahonHatAux1 (q0 * qProd⁻¹) (qProd ^ k) qProd * macMahonHatAux1 qa⁻¹ (qProd ^ k) qProd *
      macMahonHatAux1 qb⁻¹ (qProd ^ k) qProd * macMahonHatAux1 qc (qProd ^ k) qProd *
      macMahonHatAux1 (q0 * qProd⁻¹) (qProd * q0⁻¹) qProd * macMahonHatAux1 qa⁻¹ qc⁻¹ qProd *
      macMahonHatAux1 qb⁻¹ (qProd * q0⁻¹) qProd * macMahonHatAux1 qc qc⁻¹ qProd := rfl
/-- Exact algebraic simplification in Lemma 4.30 (even $m = 2 k$):
$(C_5(\{q_\star\}; 2 k) \cdot C_6(\{q_\star\}; 2 k))^{-1}$ equals the exact ratio of
$\widehat{\mathbf{M}}$ and $\widehat{\mathbf{M}}_0, \widehat{\mathbf{M}}_1$ factors on
line 2667. -/
theorem lemma430FactorC5_mul_C6_inv (k : ℕ) :
    (lemma430FactorC5 (k : ℤ) * lemma430FactorC6 (k : ℤ))⁻¹ =
      (macMahonHat qa qProd * macMahonHat qb qProd * macMahonHat qc qProd *
          macMahonHat (qa * qb * qc) qProd) /
        (macMahonHatSub0 qa qProd k * macMahonHatSub0 qb qProd k *
          macMahonHatSub1 qc qProd k * macMahonHatSub0 (qa * qb * qc) qProd k) := by
  set n : ℤ := (k : ℤ)
  have h1 : macMahonAux0 1 qProd ≠ 0 := by simpa using z2z2_macMahonAux0_qProd_zpow_ne_zero 0
  have hqn : macMahonAux0 (qProd ^ n) qProd ≠ 0 := z2z2_macMahonAux0_qProd_zpow_ne_zero k
  let ha0 := z2z2_macMahonAux0_eq_ne_zero
  have hac := ha0 1 0 1 0 (qa * qc) (by simp) (by omega)
  have hac_inv := ha0 (-1) 0 (-1) 0 (qa * qc)⁻¹ (by simp [mul_comm]) (by omega)
  have hqac := ha0 (1 + n) (0 + n) (1 + n) (0 + n) (qa * qProd ^ n * qc)
    (by rw [← z2z2_monomial_mul_qProd]; simp; ring) (by omega)
  have hqac_inv := ha0 (-1 + n) (0 + n) (-1 + n) (0 + n) (qProd ^ n * (qa * qc)⁻¹)
    (by rw [← z2z2_monomial_mul_qProd]; simp [mul_comm]) (by omega)
  have hqa_pair := hatAux2_to_hatSub0_z2z2 1 0 0 0 (by omega) n
  have hqb_pair := hatAux2_to_hatSub0_z2z2 0 1 0 0 (by omega) n
  have hqc_pair := hatAux2_to_hatSub1_same_z2z2 0 0 1 0 (by omega) n
  have habc_pair := hatAux2_to_hatSub0_z2z2 1 1 1 0 (by omega) n
  simp only [zpow_one, zpow_zero, mul_one, one_mul] at hqa_pair hqb_pair hqc_pair habc_pair
  rw [show qProd * (qa * qb * qc)⁻¹ = q0 by
    rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero]] at habc_pair
  have habc_inv : q0 * qProd⁻¹ = (qa * qb * qc)⁻¹ := by
    rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero, q0_ne_zero]
  have hprod : lemma430FactorC5 n * lemma430FactorC6 n =
      (macMahonHat qa qProd)⁻¹ * macMahonHatSub0 qa qProd n *
        ((macMahonHat qb qProd)⁻¹ * macMahonHatSub0 qb qProd n) *
        ((macMahonHat qc qProd)⁻¹ * macMahonHatSub1 qc qProd n) *
        ((macMahonHat (qa * qb * qc) qProd)⁻¹ * macMahonHatSub0 (qa * qb * qc) qProd n) := by
    rw [← hqa_pair, ← hqb_pair, ← hqc_pair, ← habc_pair, lemma430FactorC5, lemma430FactorC6]
    simp only [z2z2_hatAux1_eq_aux0_div, habc_inv, one_mul]
    rw [show qa * qc * qProd ^ n = qa * qProd ^ n * qc by ring,
      mul_comm (qa * qc)⁻¹ (qProd ^ n),
      show (qa * qb * qc)⁻¹ * (qProd * q0⁻¹) = 1 by
        rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero, q0_ne_zero],
      show qa⁻¹ * qc⁻¹ = (qa * qc)⁻¹ by rw [mul_inv_rev, mul_comm],
      show qb⁻¹ * (qProd * q0⁻¹) = qa * qc by rw [qProd_def]; field_simp [qb_ne_zero, q0_ne_zero],
      mul_inv_cancel₀ qc_ne_zero, mul_comm (qProd ^ n) qa, mul_comm (qProd ^ n) qb,
      mul_comm (qProd ^ n) qc⁻¹, show qa * qProd ^ n * qb * qc = qa * qb * qc * qProd ^ n by ring]
    exact field_c56_cancel h1 hqn hac hac_inv hqac hqac_inv
  rw [hprod]; simp only [mul_inv_rev, inv_inv]; ring
/-- Factor $C_7(\{q_\star\}; 2 k + 1)$ from the proof of Lemma 4.30 (odd $m = 2 k + 1$,
using the exact Lemma 4.25 shift $k - 1$ on the $q q_c^{-1}$ factor). -/
noncomputable def lemma430FactorC7 (k : ℤ) : FormalSeriesField Z2Z2 :=
  macMahonHatAux1 (qb * qProd⁻¹) (qProd ^ (k + 1)) qProd * macMahonHatAux1 qc⁻¹ (qProd ^ k) qProd *
    macMahonHatAux1 q0⁻¹ (qProd ^ (k + 1)) qProd * macMahonHatAux1 qa (qProd ^ k) qProd *
    macMahonHatAux2 qb qProd k * macMahonHatAux2 (qProd * q0⁻¹) qProd k *
    macMahonHatAux2 (qProd * qc⁻¹) qProd (k - 1) * macMahonHatAux2 qa qProd k *
    macMahonAux0 1 qProd ^ 2 * macMahonAux0 (q0 * qb) qProd * macMahonAux0 qb qProd *
    macMahonAux0 qc⁻¹ qProd * macMahonAux0 q0⁻¹ qProd * macMahonAux0 (q0 * qb)⁻¹ qProd *
    macMahonAux0 (qProd⁻¹ * qa) qProd
theorem lemma430FactorC7_def (k : ℤ) : lemma430FactorC7 k =
    macMahonHatAux1 (qb * qProd⁻¹) (qProd ^ (k + 1)) qProd *
      macMahonHatAux1 qc⁻¹ (qProd ^ k) qProd * macMahonHatAux1 q0⁻¹ (qProd ^ (k + 1)) qProd *
      macMahonHatAux1 qa (qProd ^ k) qProd * macMahonHatAux2 qb qProd k *
      macMahonHatAux2 (qProd * q0⁻¹) qProd k * macMahonHatAux2 (qProd * qc⁻¹) qProd (k - 1) *
      macMahonHatAux2 qa qProd k * macMahonAux0 1 qProd ^ 2 * macMahonAux0 (q0 * qb) qProd *
      macMahonAux0 qb qProd * macMahonAux0 qc⁻¹ qProd * macMahonAux0 q0⁻¹ qProd *
      macMahonAux0 (q0 * qb)⁻¹ qProd * macMahonAux0 (qProd⁻¹ * qa) qProd := rfl
/-- Factor $C_8(\{q_\star\}; 2 k + 1)$ from the proof of Lemma 4.30 (odd $m = 2 k + 1$,
lines 2722–2723). -/
noncomputable def lemma430FactorC8 (k : ℤ) : FormalSeriesField Z2Z2 :=
  (macMahonHatAux1 (q0 * qb)⁻¹ (qProd ^ (k + 1)) qProd * macMahonHatAux1 1 (qProd ^ k) qProd *
      macMahonHatAux1 1 (qProd ^ (k + 1)) qProd * macMahonHatAux1 (q0 * qb) (qProd ^ k) qProd)⁻¹ *
    (macMahonHatAux1 (qProd ^ k) (qProd * qb⁻¹) qProd *
      macMahonHatAux1 (qProd ^ k * qa * qc) qa⁻¹ qProd *
      macMahonHatAux1 (qProd ^ k * q0 * qb) (qProd * qb⁻¹) qProd *
      macMahonHatAux1 (qProd ^ (k + 1)) qa⁻¹ qProd)⁻¹
theorem lemma430FactorC8_def (k : ℤ) : lemma430FactorC8 k =
    (macMahonHatAux1 (q0 * qb)⁻¹ (qProd ^ (k + 1)) qProd * macMahonHatAux1 1 (qProd ^ k) qProd *
        macMahonHatAux1 1 (qProd ^ (k + 1)) qProd * macMahonHatAux1 (q0 * qb) (qProd ^ k) qProd)⁻¹ *
      (macMahonHatAux1 (qProd ^ k) (qProd * qb⁻¹) qProd *
        macMahonHatAux1 (qProd ^ k * qa * qc) qa⁻¹ qProd *
        macMahonHatAux1 (qProd ^ k * q0 * qb) (qProd * qb⁻¹) qProd *
        macMahonHatAux1 (qProd ^ (k + 1)) qa⁻¹ qProd)⁻¹ := rfl
/-- Exact algebraic simplification in Lemma 4.30 (odd $m = 2 k + 1$):
$(C_7(\{q_\star\}; 2 k + 1) \cdot C_8(\{q_\star\}; 2 k + 1))^{-1}$ equals the exact ratio of
$\widehat{\mathbf{M}}$ and $\widehat{\mathbf{M}}_0, \widehat{\mathbf{M}}_1$ factors on
line 2672. -/
theorem lemma430FactorC7_mul_C8_inv (k : ℕ) :
    (lemma430FactorC7 (k : ℤ) * lemma430FactorC8 (k : ℤ))⁻¹ =
      (macMahonHat qa qProd * macMahonHat qb qProd * macMahonHat q0 qProd *
          macMahonHat (qa * qb * q0) qProd) /
        (macMahonHatSub1 qa qProd (k + 1 : ℤ) * macMahonHatSub1 qb qProd (k + 1 : ℤ) *
          macMahonHatSub0 q0 qProd (k + 1 : ℤ) *
          macMahonHatSub1 (qa * qb * q0) qProd (k + 1 : ℤ)) := by
  set n : ℤ := (k : ℤ)
  have h1 : macMahonAux0 1 qProd ≠ 0 := by simpa using z2z2_macMahonAux0_qProd_zpow_ne_zero 0
  have hqn : macMahonAux0 (qProd ^ n) qProd ≠ 0 := z2z2_macMahonAux0_qProd_zpow_ne_zero k
  have hqn1 : macMahonAux0 (qProd ^ (n + 1)) qProd ≠ 0 := by
    simpa [n] using z2z2_macMahonAux0_qProd_zpow_ne_zero (k + 1)
  let ha0 := z2z2_macMahonAux0_eq_ne_zero
  have h0b := ha0 0 1 0 1 (q0 * qb) (by simp [mul_comm]) (by omega)
  have h0b_inv := ha0 0 (-1) 0 (-1) (q0 * qb)⁻¹ (by simp [mul_comm]) (by omega)
  have hq0b_k := ha0 (0 + n) (1 + n) (0 + n) (1 + n) (qProd ^ n * q0 * qb)
    (by rw [← z2z2_monomial_mul_qProd]; simp; ring) (by omega)
  have hqac_k := ha0 (1 + n) (0 + n) (1 + n) (0 + n) (qProd ^ n * qa * qc)
    (by rw [← z2z2_monomial_mul_qProd]; simp; ring) (by omega)
  have hqa_pair := hatAux2_to_hatSub1_z2z2 1 0 0 0 (by omega) n
  have hqb_pair := hatAux2_to_hatSub1_z2z2 0 1 0 0 (by omega) n
  have hq0_pair := hatAux2_to_hatSub0_z2z2 0 0 0 1 (by omega) (n + 1)
  have hab0_pair := hatAux2_to_hatSub1_sq_z2z2 1 1 0 1 (by omega) n
  simp only [zpow_one, zpow_zero, mul_one, one_mul, add_sub_cancel_right]
    at hqa_pair hqb_pair hq0_pair hab0_pair
  have hab0_eq : qa * qb * q0 = qProd * qc⁻¹ := by rw [qProd_def]; field_simp [qc_ne_zero]
  rw [show qa * qb * q0 * qProd⁻¹ = qc⁻¹ by
      rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero, q0_ne_zero],
    show qa * qb * q0 * qProd ^ (n - 1) = qc⁻¹ * qProd ^ n by
      rw [hab0_eq, mul_comm qProd qc⁻¹, mul_assoc, ← zpow_one_add₀ qProd_ne_zero, add_sub_cancel],
    show (qa * qb * q0)⁻¹ * qProd ^ (n + 1) = qc * qProd ^ n by
      rw [hab0_eq, mul_inv_rev, inv_inv, zpow_add_one₀ qProd_ne_zero]; field_simp [qProd_ne_zero]]
    at hab0_pair
  have hprod : lemma430FactorC7 n * lemma430FactorC8 n =
      (macMahonHat qa qProd)⁻¹ * macMahonHatSub1 qa qProd (n + 1) *
        ((macMahonHat qb qProd)⁻¹ * macMahonHatSub1 qb qProd (n + 1)) *
        ((macMahonHat q0 qProd)⁻¹ * macMahonHatSub0 q0 qProd (n + 1)) *
        ((macMahonHat (qa * qb * q0) qProd)⁻¹ * macMahonHatSub1 (qa * qb * q0) qProd (n + 1)) := by
    rw [← hqa_pair, ← hqb_pair, ← hq0_pair, ← hab0_pair, hab0_eq,
      lemma430FactorC7, lemma430FactorC8]
    simp only [z2z2_hatAux1_eq_aux0_div, one_mul,
      show qb * qProd⁻¹ * qProd ^ (n + 1) = qb * qProd ^ n by
        rw [zpow_add_one₀ qProd_ne_zero]; field_simp [qProd_ne_zero],
      show (q0 * qb)⁻¹ * qProd ^ (n + 1) = qProd ^ n * qa * qc by
        rw [zpow_add_one₀ qProd_ne_zero, qProd_def]; field_simp [q0_ne_zero, qb_ne_zero],
      show qProd ^ n * (qProd * qb⁻¹) = qb⁻¹ * qProd ^ (n + 1) by
        rw [zpow_add_one₀ qProd_ne_zero]; ring,
      show qProd ^ n * qa * qc * qa⁻¹ = qc * qProd ^ n by field_simp [qa_ne_zero],
      show qProd ^ n * q0 * qb * (qProd * qb⁻¹) = q0 * qProd ^ (n + 1) by
        rw [zpow_add_one₀ qProd_ne_zero]; field_simp [qb_ne_zero],
      mul_comm (qProd ^ (n + 1)) qa⁻¹, show q0 * qb * qProd ^ n = qProd ^ n * q0 * qb by ring,
      mul_comm qProd⁻¹ qa]
    exact field_c78_cancel h1 hqn hqn1 h0b h0b_inv hq0b_k hqac_k
  rw [hprod]; simp only [mul_inv_rev, inv_inv]; ring
/-- Symmetry of `z4ZeroLegFormula q0 qb qc qa` under exchanging `qa ↔ qb`. -/
theorem z4ZeroLegFormula_swap_ab (q0 qa qb qc : FormalSeriesField σ) :
    z4ZeroLegFormula q0 qa qc qb = z4ZeroLegFormula q0 qb qc qa := by
  rw [z4ZeroLegFormula_def, z4ZeroLegFormula_def, show q0 * qa * qc * qb = q0 * qb * qc * qa by
    ring, show qa * qc * qb = qb * qc * qa by ring, mul_comm qa qc, mul_comm qc qb]; ring
/-- Orbifold zero-leg ratio identity from the proof of Lemma 4.34 (lines 2868–2869). -/
theorem z4ZeroLegFormula_orbifold_ratio :
    (z4ZeroLegFormula q0 qb qc qa * z4ZeroLegFormula qc qa q0 qb) /
        (z4ZeroLegFormula qb qc qa q0 * z4ZeroLegFormula qa q0 qb qc) =
      (qPochhammerInf qa qProd / qPochhammerInf (qProd * qa⁻¹) qProd) *
        (qPochhammerInf qb qProd / qPochhammerInf (qProd * qb⁻¹) qProd) *
        (qPochhammerInf (qProd * qc⁻¹) qProd / qPochhammerInf qc qProd) *
        (qPochhammerInf (qa * qb * qc) qProd /
          qPochhammerInf (qProd * (qa * qb * qc)⁻¹) qProd) := by
  have hqa_r := z2z2_macMahonTilde_div_q_monomial 1 0 0 0 (by omega)
  have hqb_r := z2z2_macMahonTilde_div_q_monomial 0 1 0 0 (by omega)
  have hqc_r' := z2z2_macMahonTilde_div_q_monomial 0 0 1 0 (by omega)
  have habc_r := z2z2_macMahonTilde_div_q_monomial 1 1 1 0 (by omega)
  simp only [zpow_one, zpow_zero, mul_one, one_mul] at hqa_r hqb_r hqc_r' habc_r
  have hqc_r : macMahonTilde (qProd * qc⁻¹) qProd / macMahonTilde qc qProd =
      qPochhammerInf (qProd * qc⁻¹) qProd / qPochhammerInf qc qProd := by
    simpa only [inv_div] using congrArg Inv.inv hqc_r'
  rw [← hqa_r, ← hqb_r, ← hqc_r, ← habc_r]
  have h1_ne : macMahon 1 qProd ≠ 0 := by simpa using z2z2_macMahon_qProd_zpow_ne_zero 0
  simp only [z4ZeroLegFormula_def]
  rw [show q0 * qb * qc * qa = qProd by rw [qProd_def]; ring,
    show qc * qa * q0 * qb = qProd by rw [qProd_def]; ring,
    show qb * qc * qa * q0 = qProd by rw [qProd_def]; ring,
    show qa * q0 * qb * qc = qProd by rw [qProd_def]; ring,
    show qb * qc * qa = qa * qb * qc by ring,
    show qa * q0 * qb = qProd * qc⁻¹ by rw [qProd_def]; field_simp [qc_ne_zero],
    show qc * qa * q0 = qProd * qb⁻¹ by rw [qProd_def]; field_simp [qb_ne_zero],
    show q0 * qb * qc = qProd * qa⁻¹ by rw [qProd_def]; field_simp [qa_ne_zero],
    show qProd * (qa * qb * qc)⁻¹ = q0 by
      rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero]]
  let T := fun x ↦ macMahonTilde x qProd
  have hc (e1 e2 e3 e4 : ℤ) (x) (hx) (h) : T x * (T x)⁻¹ = 1 :=
    mul_inv_cancel₀ (z2z2_macMahonTilde_eq_ne_zero e1 e2 e3 e4 x hx h)
  calc _ = (macMahon 1 qProd ^ 8 * (macMahon 1 qProd ^ 8)⁻¹) * (T qa * (T qa)⁻¹) *
          (T qb * (T qb)⁻¹) * (T qc * (T qc)⁻¹) * (T q0 * (T q0)⁻¹) *
          (T (qb * qc) * (T (qb * qc))⁻¹) * (T (qc * qa) * (T (qc * qa))⁻¹) *
          (T (qa * q0) * (T (qa * q0))⁻¹) * (T (q0 * qb) * (T (q0 * qb))⁻¹) *
          ((T qa / T (qProd * qa⁻¹)) * (T qb / T (qProd * qb⁻¹)) *
            (T (qProd * qc⁻¹) / T qc) * (T (qa * qb * qc) / T q0)) := by
        simp only [T, div_eq_mul_inv, mul_inv_rev]; ring
    _ = _ := by
        rw [mul_inv_cancel₀ (pow_ne_zero 8 h1_ne), hc 1 0 0 0 qa (by simp) (by omega),
          hc 0 1 0 0 qb (by simp) (by omega), hc 0 0 1 0 qc (by simp) (by omega),
          hc 0 0 0 1 q0 (by simp) (by omega), hc 0 1 1 0 (qb * qc) (by simp) (by omega),
          hc 1 0 1 0 (qc * qa) (by simp [mul_comm]) (by omega),
          hc 1 0 0 1 (qa * q0) (by simp) (by omega),
          hc 0 1 0 1 (q0 * qb) (by simp [mul_comm]) (by omega)]; ring
/-- Single-factor identity combining the orbifold $q$-Pochhammer ratio and $\mathbf{M}_2(x, q; l)$
into $\widetilde{\mathbf{M}}_0(x, q; l)$ (used in Lemma 4.34). -/
theorem orbifold_hook_to_tildeSub0 {x q : FormalSeriesField σ} (l : ℤ)
    (hqp : qPochhammerInf x q ≠ 0) :
    (qPochhammerInf x q / qPochhammerInf (q * x⁻¹) q) ^ l * macMahonAux2 x q l =
      macMahonTildeSub0 x q l := by
  rw [macMahonAux2_def, macMahonTildeSub0_def, div_zpow]
  set P := qPochhammerInf x q; set Q := qPochhammerInf (q * x⁻¹) q
  set M1 := macMahon (x * q ^ l) q; set M2 := macMahon x q; field_simp
/-- Single-factor identity combining the inverse orbifold $q$-Pochhammer ratio and
$\mathbf{M}_2(q x^{-1}, q; l - 1)$ into $\widetilde{\mathbf{M}}_1(x, q; l)$ (used in Lemma 4.34). -/
theorem orbifold_hook_to_tildeSub1 {x q : FormalSeriesField σ} (l : ℤ)
    (hxinv : IsFormalQPair x⁻¹ q) (hq0 : q ≠ 0) (hne_qx : ∀ n : ℕ, (q * x⁻¹) * q ^ n ≠ 1) :
    (qPochhammerInf (q * x⁻¹) q / qPochhammerInf x q) ^ l * macMahonAux2 (q * x⁻¹) q (l - 1) =
      macMahonTildeSub1 x q l := by
  have hqx_pair : IsFormalQPair (q * x⁻¹) q := by
    rw [mul_comm]; simpa using isFormalQPair_mul_zpow hxinv 1
  have hshift := macMahon_eq_shift_inv_mul_qPochhammerInf hqx_pair hq0 hne_qx
  rw [show (q * x⁻¹) * q⁻¹ = x⁻¹ by field_simp [hq0]] at hshift
  have hpow : (q * x⁻¹) * q ^ (l - 1) = x⁻¹ * q ^ l := by
    rw [mul_comm q x⁻¹, mul_assoc, ← zpow_one_add₀ hq0, show (1 : ℤ) + (l - 1) = l by ring]
  have hqp_ne := qPochhammerInf_ne_zero hqx_pair hne_qx
  rw [macMahonAux2_def, macMahonTildeSub1_def, hpow, hshift, div_zpow, zpow_sub₀ hqp_ne, zpow_one]
  set P := qPochhammerInf x q; set Q := qPochhammerInf (q * x⁻¹) q
  set M1 := macMahon (x⁻¹ * q ^ l) q; set M2 := macMahon x⁻¹ q
  clear hqx_pair hshift hpow hq0; field_simp
/-- Zero-leg cancellation from Remark 4.31: multiplying `z4ZeroLegFormula q0 qb qc qa` by the four
$\widehat{\mathbf{M}}$ factors yields `pyramidZeroLegFormula q0 qa qb qc`. -/
theorem z4ZeroLegFormula_mul_hat_eq_pyramid {q0 qa qb qc : FormalSeriesField σ}
    (ha : macMahonTilde qa (q0 * qa * qb * qc) ≠ 0)
    (hb : macMahonTilde qb (q0 * qa * qb * qc) ≠ 0)
    (hc : macMahonTilde qc (q0 * qa * qb * qc) ≠ 0)
    (habc : macMahonTilde (qa * qb * qc) (q0 * qa * qb * qc) ≠ 0) :
    let q := q0 * qa * qb * qc
    z4ZeroLegFormula q0 qb qc qa * (macMahonHat qa q * macMahonHat qb q * macMahonHat qc q *
        macMahonHat (qa * qb * qc) q) = pyramidZeroLegFormula q0 qa qb qc := by
  intro q; let T := fun x ↦ macMahonTilde x q
  simp only [z4ZeroLegFormula_def, pyramidZeroLegFormula_def, macMahonHat_def]
  rw [show q0 * qb * qc * qa = q by ring, show qb * qc * qa = qa * qb * qc by ring, mul_comm qc qa]
  calc _ = (T qa * (T qa)⁻¹) * (T qb * (T qb)⁻¹) * (T qc * (T qc)⁻¹) *
          (T (qa * qb * qc) * (T (qa * qb * qc))⁻¹) * (macMahon 1 q ^ 4 *
            ((T (qa * qc) * T (qb * qc)) / (T (-qa) * T (-qb) * T (-qc) * T (-(qa * qb * qc))))) :=
        by simp only [T, div_eq_mul_inv, mul_inv_rev]; ring
    _ = _ := by
        rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_inv_cancel₀ hc, mul_inv_cancel₀ habc]; ring
/-- Zero-leg cancellation from Remark 4.33: multiplying `z4ZeroLegFormula q0 qb qc qa` by the four
$\widehat{\mathbf{M}}$ factors and $\widetilde{\mathbf{M}}(q_a q_b, q)$ yields
`z2z2ZeroLegFormula q0 qa qb qc`. -/
theorem z4ZeroLegFormula_mul_hat_tilde_eq_z2z2 {q0 qa qb qc : FormalSeriesField σ}
    (ha : macMahonTilde qa (q0 * qa * qb * qc) ≠ 0)
    (hb : macMahonTilde qb (q0 * qa * qb * qc) ≠ 0)
    (hc : macMahonTilde qc (q0 * qa * qb * qc) ≠ 0)
    (habc : macMahonTilde (qa * qb * qc) (q0 * qa * qb * qc) ≠ 0) :
    let q := q0 * qa * qb * qc
    z4ZeroLegFormula q0 qb qc qa * (macMahonHat qa q * macMahonHat qb q * macMahonHat qc q *
        macMahonHat (qa * qb * qc) q * macMahonTilde (qa * qb) q) =
      z2z2ZeroLegFormula q0 qa qb qc := by
  intro q; have hp := z4ZeroLegFormula_mul_hat_eq_pyramid ha hb hc habc
  calc _ = (z4ZeroLegFormula q0 qb qc qa * (macMahonHat qa q * macMahonHat qb q *
          macMahonHat qc q * macMahonHat (qa * qb * qc) q)) * macMahonTilde (qa * qb) q := by ring
    _ = pyramidZeroLegFormula q0 qa qb qc * macMahonTilde (qa * qb) q := by rw [hp]
    _ = _ := by simp only [pyramidZeroLegFormula_def, z2z2ZeroLegFormula_def]; ring
private lemma field_cancel_four {K : Type*} [Field K]
    {Z H Sa Sb Sc Sabc Sna Snb Snc Snabc : K}
    (hsa : Sa ≠ 0) (hsb : Sb ≠ 0) (hsc : Sc ≠ 0) (hsabc : Sabc ≠ 0) :
    (Z * Sc * Sa * Sb * Sabc) * (H / (Sa * Sna * (Sb * Snb) * (Sc * Snc) * (Sabc * Snabc))) =
      (Z * H) * Snc⁻¹ / (Sna * Snb * Snabc) := by
  calc _ = (Sa * Sa⁻¹) * (Sb * Sb⁻¹) * (Sc * Sc⁻¹) * (Sabc * Sabc⁻¹) *
          ((Z * H) * Snc⁻¹ / (Sna * Snb * Snabc)) := by
        simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = _ := by
        rw [mul_inv_cancel₀ hsa, mul_inv_cancel₀ hsb, mul_inv_cancel₀ hsc, mul_inv_cancel₀ hsabc]
        ring
/-- Algebraic cancellation in Theorem 4.35: combining Lemma 4.34's
$\widetilde{\mathbf{M}}_\bullet$ product with $\Phi(q_a, q_b, q_c, q; m)$ yields
`z2z2ZeroLegFormula q0 qa qb qc * upsilonRatio qa qb qc q m`. -/
theorem thm435_phi_cancel {q0 qa qb qc : FormalSeriesField σ} (m : ℕ)
    (ha : macMahonTilde qa (q0 * qa * qb * qc) ≠ 0)
    (hb : macMahonTilde qb (q0 * qa * qb * qc) ≠ 0)
    (hc : macMahonTilde qc (q0 * qa * qb * qc) ≠ 0)
    (habc : macMahonTilde (qa * qb * qc) (q0 * qa * qb * qc) ≠ 0)
    (hsa : macMahonTildeSub m qa (q0 * qa * qb * qc) (((m + 1) / 2 : ℕ) : ℤ) ≠ 0)
    (hsb : macMahonTildeSub m qb (q0 * qa * qb * qc) (((m + 1) / 2 : ℕ) : ℤ) ≠ 0)
    (hsc : macMahonTildeSub (m + 1) qc (q0 * qa * qb * qc) (((m + 1) / 2 : ℕ) : ℤ) ≠ 0)
    (hsabc : macMahonTildeSub m (qa * qb * qc) (q0 * qa * qb * qc) (((m + 1) / 2 : ℕ) : ℤ) ≠ 0) :
    let q := q0 * qa * qb * qc
    let l : ℤ := ((m + 1) / 2 : ℕ)
    (z4ZeroLegFormula q0 qb qc qa * macMahonTildeSub (m + 1) qc q l * macMahonTildeSub m qa q l *
        macMahonTildeSub m qb q l * macMahonTildeSub m (qa * qb * qc) q l) *
      phiRatio qa qb qc q m = z2z2ZeroLegFormula q0 qa qb qc * upsilonRatio qa qb qc q m := by
  intro q l; dsimp only [q, l]
  have hzero := z4ZeroLegFormula_mul_hat_tilde_eq_z2z2 ha hb hc habc; dsimp only at hzero
  rw [phiRatio_def, upsilonRatio_def, macMahonHatSub_eq_mul, macMahonHatSub_eq_mul,
    macMahonHatSub_eq_mul, macMahonHatSub_eq_mul, ← hzero,
    field_cancel_four hsa hsb hsc hsabc]; ring
/-- Algebraic cancellation in Corollary 4.36: combining Lemma 4.30
with Lemma 4.34 yields the closed-form ratio over `pyramidZeroLegFormula`. -/
theorem cor436_rpc_cancel {q0 qa qb qc : FormalSeriesField σ} (m : ℕ)
    (ha : macMahonTilde qa (q0 * qa * qb * qc) ≠ 0)
    (hb : macMahonTilde qb (q0 * qa * qb * qc) ≠ 0)
    (hc : macMahonTilde qc (q0 * qa * qb * qc) ≠ 0)
    (habc : macMahonTilde (qa * qb * qc) (q0 * qa * qb * qc) ≠ 0)
    (hsa : macMahonTildeSub m qa (q0 * qa * qb * qc) (((m + 1) / 2 : ℕ) : ℤ) ≠ 0)
    (hsb : macMahonTildeSub m qb (q0 * qa * qb * qc) (((m + 1) / 2 : ℕ) : ℤ) ≠ 0)
    (hsc : macMahonTildeSub (m + 1) qc (q0 * qa * qb * qc) (((m + 1) / 2 : ℕ) : ℤ) ≠ 0)
    (hsabc : macMahonTildeSub m (qa * qb * qc) (q0 * qa * qb * qc) (((m + 1) / 2 : ℕ) : ℤ) ≠ 0) :
    let q := q0 * qa * qb * qc
    let l : ℤ := ((m + 1) / 2 : ℕ)
    ((z4ZeroLegFormula q0 qb qc qa * macMahonTildeSub (m + 1) qc q l * macMahonTildeSub m qa q l *
          macMahonTildeSub m qb q l * macMahonTildeSub m (qa * qb * qc) q l) *
        macMahonHat qa q * macMahonHat qb q * macMahonHat qc q * macMahonHat (qa * qb * qc) q) /
      (macMahonHatSub m qa q l * macMahonHatSub m qb q l *
        macMahonHatSub (m + 1) qc q l * macMahonHatSub m (qa * qb * qc) q l) =
      (pyramidZeroLegFormula q0 qa qb qc * (macMahonTildeSub (m + 1) (-qc) q l)⁻¹) /
        (macMahonTildeSub m (-qa) q l * macMahonTildeSub m (-qb) q l *
          macMahonTildeSub m (-(qa * qb * qc)) q l) := by
  intro q l; dsimp only [q, l]
  have hzero := z4ZeroLegFormula_mul_hat_eq_pyramid ha hb hc habc; dsimp only at hzero
  rw [macMahonHatSub_eq_mul, macMahonHatSub_eq_mul, macMahonHatSub_eq_mul, macMahonHatSub_eq_mul,
    ← hzero, ← field_cancel_four hsa hsb hsc hsabc]; simp only [div_eq_mul_inv]; ring
/-- Intended-domain non-vacuity check: on the canonical `Z2Z2` indeterminates `q0, qa, qb, qc`,
all four `macMahonTilde` factors and all `macMahonTildeSub` factors at shift `⌊(m + 1)/2⌋` are
simultaneously nonzero, so `thm435_phi_cancel` and `cor436_rpc_cancel` apply unconditionally. -/
theorem z2z2_nonvanishing_for_cancel (m : ℕ) :
    let l : ℤ := ((m + 1) / 2 : ℕ)
    macMahonTilde qa qProd ≠ 0 ∧ macMahonTilde qb qProd ≠ 0 ∧
      macMahonTilde qc qProd ≠ 0 ∧ macMahonTilde (qa * qb * qc) qProd ≠ 0 ∧
      macMahonTildeSub m qa qProd l ≠ 0 ∧ macMahonTildeSub m qb qProd l ≠ 0 ∧
      macMahonTildeSub (m + 1) qc qProd l ≠ 0 ∧
      macMahonTildeSub m (qa * qb * qc) qProd l ≠ 0 := by
  intro l; let ht := z2z2_macMahonTilde_eq_ne_zero
  have hsub : ∀ (e1 e2 e3 e4 : ℤ) {x}, x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4 →
      ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4) → ∀ idx : ℕ, macMahonTildeSub idx x qProd l ≠ 0 := by
    intro e1 e2 e3 e4 x hx hne idx; rw [hx, macMahonTildeSub_def]; split_ifs
    · rw [macMahonTildeSub0_def, z2z2_monomial_mul_qProd, z2z2_qProd_mul_monomial_inv]
      exact div_ne_zero (z2z2_macMahon_monomial_ne_zero (by omega))
        (mul_ne_zero (z2z2_macMahon_monomial_ne_zero hne)
          (zpow_ne_zero _ (z2z2_qPochhammerInf_monomial_ne_zero (by omega))))
    · rw [macMahonTildeSub1_def, z2z2_monomial_inv, z2z2_monomial_mul_qProd]
      exact div_ne_zero (z2z2_macMahon_monomial_ne_zero (by omega))
        (mul_ne_zero (z2z2_macMahon_monomial_ne_zero (by omega))
          (zpow_ne_zero _ (z2z2_qPochhammerInf_monomial_ne_zero hne)))
  exact ⟨ht 1 0 0 0 qa (by simp) (by omega), ht 0 1 0 0 qb (by simp) (by omega),
    ht 0 0 1 0 qc (by simp) (by omega), ht 1 1 1 0 (qa * qb * qc) (by simp) (by omega),
    hsub 1 0 0 0 (by simp) (by omega) m, hsub 0 1 0 0 (by simp) (by omega) m,
    hsub 0 0 1 0 (by simp) (by omega) (m + 1), hsub 1 1 1 0 (by simp) (by omega) m⟩
end RatioAlgebra
end Papers.arxiv_2512_24196
