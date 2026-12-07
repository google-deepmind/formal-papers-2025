module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Orzel, "Computing the Elementary
   Symmetric Polynomials in Positive Characteristics", arXiv:2509.05009v3,
   https://arxiv.org/abs/2509.05009v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2509_05009.AffineDim

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Algebraic Formula Peeling and Lower Bounds

Formalization of Appendix B and Lemma 2.1 of Ian Orzel, *"Computing the Elementary Symmetric
Polynomials in Positive Characteristics"* (`arXiv:2509.05009v3`):

* Proposition B.1 (`prop:formula_vertex_pick`, `formula_vertex_pick`): finding a subformula of
  formal degree in `[t, 2t - 1]` and linear decomposition `Φ = h · Φᵥ + f`.
* Proposition B.2 (`prop:formal_dgree_reduce`, `formal_degree_reduce`): decomposing a formula into
  a formula of formal degree `< d'` plus a sum of `k` products of constant-free polynomials with
  `k · d' ≤ 3 · |Φ|`.
* Lemma 2.1 (`lem:formula_lower_bound`, `formula_lower_bound`): formula size lower bound
  `d · (n - r) ≤ 6 · |Φ|` for homogeneous degree-`d` (`d ≥ 3`) polynomials with
  `dim V₂(f) ≤ r`, together with a concrete counterexample
  (`formula_lower_bound_counterexample_nonhomogeneous`) showing that the homogeneity hypothesis
  (omitted in `main.tex:337–342`) is necessary.
-/

public section

namespace Papers.arxiv_2509_05009

open MvPolynomial Cslib.Circuits

/-! ### Proposition B.1 (`prop:formula_vertex_pick`) -/

/-- **Proposition B.1** (`prop:formula_vertex_pick`, `main.tex`, L1115–1130; CKSV22 Lemma 5.11):
for every arithmetic formula `Φ` and every `t` with `1 ≤ t ≤ formalDegree Φ`, there exist a
subformula `Ψ` with `t ≤ formalDegree Ψ ≤ 2t - 1` and `Ψ.leafSize ≤ Φ.leafSize`, and polynomials
`h, f` such that `formulaPoly Φ = h * formulaPoly Ψ + f` and for every `γ : F`, `h * C γ + f`
is computed by a formula of leaf size at most `Φ.leafSize - Ψ.leafSize`. -/
theorem formula_vertex_pick {F : Type*} [CommRing F] {n : ℕ}
    (Φ : Formula (arithSignature F) n) {t : ℕ} (ht1 : 1 ≤ t) (htd : t ≤ formalDegree Φ) :
    ∃ (Ψ : Formula (arithSignature F) n) (h f : MvPolynomial (Fin n) F),
      t ≤ formalDegree Ψ ∧ formalDegree Ψ ≤ 2 * t - 1 ∧
      Ψ.leafSize ≤ Φ.leafSize ∧
      formulaPoly Φ = h * formulaPoly Ψ + f ∧
      ∀ γ : F, ∃ Φγ : Formula (arithSignature F) n,
        formulaPoly Φγ = h * C γ + f ∧ Φγ.leafSize ≤ Φ.leafSize - Ψ.leafSize := by
  induction Φ with
  | input i =>
    refine ⟨.input i, 1, 0, htd, by simp; omega, le_rfl, by simp, fun γ ↦ ?_⟩
    exact ⟨formulaConst γ, by simp, by simp⟩
  | gate op args ih =>
    by_cases hle : formalDegree (.gate op args) ≤ 2 * t - 1
    · refine ⟨.gate op args, 1, 0, htd, hle, le_rfl, by simp, fun γ ↦ ?_⟩
      exact ⟨formulaConst γ, by simp, by simp⟩
    · have hgt : 2 * t - 1 < formalDegree (.gate op args) := not_le.mp hle
      cases op with
      | const c =>
        simp only [formalDegree_const] at htd
        omega
      | add =>
        simp only [formalDegree_add] at hgt htd
        have hleaf : (Formula.gate (σ := arithSignature F) ArithOp.add args).leafSize =
            (args 0).leafSize + (args 1).leafSize := by
          simp [Fin.sum_univ_two]
        rcases le_total (formalDegree (args 0)) (formalDegree (args 1)) with hcmp | hcmp
        · have ht1' : t ≤ formalDegree (args 1) := by
            rwa [max_eq_right hcmp] at htd
          obtain ⟨Ψ, h, f, hΨ1, hΨ2, hΨsz, hpoly, hsub⟩ := ih 1 ht1'
          refine ⟨Ψ, h, formulaPoly (args 0) + f, hΨ1, hΨ2,
            hΨsz.trans (by rw [hleaf]; exact Nat.le_add_left _ _), ?_, fun γ ↦ ?_⟩
          · rw [formulaPoly_add, hpoly]; ring
          · obtain ⟨Φγ, hΦγ_poly, hΦγ_sz⟩ := hsub γ
            refine ⟨formulaAdd (args 0) Φγ, ?_, ?_⟩
            · rw [formulaPoly_formulaAdd, hΦγ_poly]; ring
            · rw [leafSize_formulaAdd, hleaf]; omega
        · have ht0' : t ≤ formalDegree (args 0) := by
            rwa [max_eq_left hcmp] at htd
          obtain ⟨Ψ, h, f, hΨ1, hΨ2, hΨsz, hpoly, hsub⟩ := ih 0 ht0'
          refine ⟨Ψ, h, f + formulaPoly (args 1), hΨ1, hΨ2,
            hΨsz.trans (by rw [hleaf]; exact Nat.le_add_right _ _), ?_, fun γ ↦ ?_⟩
          · rw [formulaPoly_add, hpoly]; ring
          · obtain ⟨Φγ, hΦγ_poly, hΦγ_sz⟩ := hsub γ
            refine ⟨formulaAdd Φγ (args 1), ?_, ?_⟩
            · rw [formulaPoly_formulaAdd, hΦγ_poly]; ring
            · rw [leafSize_formulaAdd, hleaf]; omega
      | mul =>
        simp only [formalDegree_mul] at hgt htd
        have hleaf : (Formula.gate (σ := arithSignature F) ArithOp.mul args).leafSize =
            (args 0).leafSize + (args 1).leafSize := by
          simp [Fin.sum_univ_two]
        by_cases h0 : t ≤ formalDegree (args 0)
        · obtain ⟨Ψ, h, f, hΨ1, hΨ2, hΨsz, hpoly, hsub⟩ := ih 0 h0
          refine ⟨Ψ, h * formulaPoly (args 1), f * formulaPoly (args 1), hΨ1, hΨ2,
            hΨsz.trans (by rw [hleaf]; exact Nat.le_add_right _ _), ?_, fun γ ↦ ?_⟩
          · rw [formulaPoly_mul, hpoly]; ring
          · obtain ⟨Φγ, hΦγ_poly, hΦγ_sz⟩ := hsub γ
            refine ⟨formulaMul Φγ (args 1), ?_, ?_⟩
            · rw [formulaPoly_formulaMul, hΦγ_poly]; ring
            · rw [leafSize_formulaMul, hleaf]; omega
        · have h1 : t ≤ formalDegree (args 1) := by omega
          obtain ⟨Ψ, h, f, hΨ1, hΨ2, hΨsz, hpoly, hsub⟩ := ih 1 h1
          refine ⟨Ψ, formulaPoly (args 0) * h, formulaPoly (args 0) * f, hΨ1, hΨ2,
            hΨsz.trans (by rw [hleaf]; exact Nat.le_add_left _ _), ?_, fun γ ↦ ?_⟩
          · rw [formulaPoly_mul, hpoly]; ring
          · obtain ⟨Φγ, hΦγ_poly, hΦγ_sz⟩ := hsub γ
            refine ⟨formulaMul (args 0) Φγ, ?_, ?_⟩
            · rw [formulaPoly_formulaMul, hΦγ_poly]; ring
            · rw [leafSize_formulaMul, hleaf]; omega

/-! ### Proposition B.2 (`prop:formal_dgree_reduce`) -/

/-- **Proposition B.2** (`prop:formal_dgree_reduce`, `main.tex`, L1136–1164; CKSV22 Lemma 5.12):
for every arithmetic formula `Φ` and every `d' ≥ 3`, there exist a formula `Φ'` of formal degree
strictly less than `d'`, an integer `k`, and constant-free polynomials `f₁,…,fₖ, g₁,…,gₖ` such that
`formulaPoly Φ = formulaPoly Φ' + ∑ i, fᵢ * gᵢ` and `k * d' ≤ 3 * Φ.leafSize`. -/
theorem formal_degree_reduce {F : Type*} [CommRing F] {n : ℕ}
    (Φ : Formula (arithSignature F) n) {d' : ℕ} (hd' : 3 ≤ d') :
    ∃ (k : ℕ) (Φ' : Formula (arithSignature F) n) (fᵢ gᵢ : Fin k → MvPolynomial (Fin n) F),
      formulaPoly Φ = formulaPoly Φ' + ∑ i : Fin k, fᵢ i * gᵢ i ∧
      formalDegree Φ' < d' ∧
      (∀ i, constantCoeff (fᵢ i) = 0 ∧ constantCoeff (gᵢ i) = 0) ∧
      k * d' ≤ 3 * Φ.leafSize := by
  -- Strong induction on `s = Φ.leafSize`.
  suffices ∀ (s : ℕ) (Φ : Formula (arithSignature F) n), Φ.leafSize ≤ s →
      ∃ (k : ℕ) (Φ' : Formula (arithSignature F) n) (fᵢ gᵢ : Fin k → MvPolynomial (Fin n) F),
        formulaPoly Φ = formulaPoly Φ' + ∑ i : Fin k, fᵢ i * gᵢ i ∧
        formalDegree Φ' < d' ∧
        (∀ i, constantCoeff (fᵢ i) = 0 ∧ constantCoeff (gᵢ i) = 0) ∧
        k * d' ≤ 3 * Φ.leafSize by
    exact this Φ.leafSize Φ le_rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro Φ hΦs
    by_cases hlt : formalDegree Φ < d'
    · exact ⟨0, Φ, Fin.elim0, Fin.elim0, by simp, hlt, fun i ↦ i.elim0, by simp⟩
    · have hge : d' ≤ formalDegree Φ := not_lt.mp hlt
      -- Choose `t = (d' + 2) / 3`: satisfies `1 ≤ t`, `d' ≤ 3 * t`, and `2 * t - 1 < d'`.
      let t := (d' + 2) / 3
      have ht1 : 1 ≤ t := by omega
      have h3t : d' ≤ 3 * t := by omega
      have h2t : 2 * t - 1 < d' := by omega
      have htd : t ≤ formalDegree Φ := by omega
      obtain ⟨Ψ, h, f, hΨ1, hΨ2, hΨsz, hpoly, hsub⟩ := formula_vertex_pick Φ ht1 htd
      have hΨ_leaf_ge : t ≤ Ψ.leafSize := hΨ1.trans (formalDegree_le_leafSize Ψ)
      have hΨ_pos : 0 < Ψ.leafSize := by omega
      -- Split `h = h' + C α` and `formulaPoly Ψ = g' + C β` with `h', g'` constant-free.
      let α : F := constantCoeff h
      let β : F := constantCoeff (formulaPoly Ψ)
      let h' : MvPolynomial (Fin n) F := h - C α
      let g' : MvPolynomial (Fin n) F := formulaPoly Ψ - C β
      have hh'0 : constantCoeff h' = 0 := by simp [h', α]
      have hg'0 : constantCoeff g' = 0 := by simp [g', β]
      -- Peel `Ψ` by substituting `β`, obtaining a strictly smaller formula for `h * C β + f`.
      obtain ⟨Φβ, hΦβ_poly, hΦβ_sz⟩ := hsub β
      have hΦβ_lt : Φβ.leafSize < s := by omega
      obtain ⟨k, Φ', fᵢ, gᵢ, hΦ'_poly, hΦ'_deg, hcf, hk⟩ := ih Φβ.leafSize hΦβ_lt Φβ le_rfl
      -- Assemble `Φ'' = C α * (Ψ - C β) + Φ'` and append `(h', g')`.
      let Φα : Formula (arithSignature F) n :=
        formulaMul (formulaConst α) (formulaAdd Ψ (formulaConst (-β)))
      let Φ'' : Formula (arithSignature F) n := formulaAdd Φα Φ'
      refine ⟨k + 1, Φ'', Fin.snoc fᵢ h', Fin.snoc gᵢ g', ?_, ?_, ?_, ?_⟩
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, formulaPoly_formulaAdd,
          formulaPoly_formulaMul, formulaPoly_formulaConst, Φ'', Φα]
        have hsum : formulaPoly Φ' + ∑ i : Fin k, fᵢ i * gᵢ i = h * C β + f :=
          hΦ'_poly.symm.trans hΦβ_poly
        rw [hpoly]
        simp only [h', g', map_neg]
        linear_combination -hsum
      · simp only [Φ'', Φα, formalDegree_formulaAdd, formalDegree_formulaMul,
          formalDegree_formulaConst, zero_add, Nat.max_zero]
        exact max_lt (lt_of_le_of_lt hΨ2 h2t) hΦ'_deg
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [hh'0, hg'0]
        · intro j
          simpa using hcf j
      · have h3Ψ : d' ≤ 3 * Ψ.leafSize := h3t.trans (Nat.mul_le_mul_left 3 hΨ_leaf_ge)
        calc (k + 1) * d' = k * d' + d' := by ring
          _ ≤ 3 * Φβ.leafSize + 3 * Ψ.leafSize := Nat.add_le_add hk h3Ψ
          _ ≤ 3 * (Φ.leafSize - Ψ.leafSize) + 3 * Ψ.leafSize :=
              Nat.add_le_add_right (Nat.mul_le_mul_left 3 hΦβ_sz) _
          _ = 3 * Φ.leafSize := by omega

/-! ### Lemma 2.1 (`lem:formula_lower_bound`) and non-homogeneous counterexample -/

/-- **Lemma 2.1** (`lem:formula_lower_bound`, `main.tex`, L337–342 & L1168–1185; CKSV22):
if `f ∈ F[x₁,…,xₙ]` is homogeneous of degree `d ≥ 3` and computed by a formula `Φ`, and
`orderTwoDim f ≤ r`, then `d * (n - r) ≤ 6 * Φ.leafSize`.

Note: `main.tex:337–342` omits the homogeneity hypothesis on `f`, which is required by Lemma 1.5
(`lem:kumar_lemma`) and shown necessary by `formula_lower_bound_counterexample_nonhomogeneous`. -/
theorem formula_lower_bound {F : Type*} [Field F] {n d r : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d) (hd : 3 ≤ d)
    (Φ : Formula (arithSignature F) n) (hΦ : formulaPoly Φ = f)
    (hdim : orderTwoDim f ≤ r) :
    d * (n - r) ≤ 6 * Φ.leafSize := by
  obtain ⟨k, Φ', fᵢ, gᵢ, hdecomp, hdeg, hcf, hk⟩ := formal_degree_reduce Φ hd
  rw [hΦ] at hdecomp
  have hlow : ∀ m ∈ (formulaPoly Φ').support, m.degree < d := fun m hm ↦
    (le_totalDegree hm).trans_lt ((totalDegree_formulaPoly_le_formalDegree Φ').trans_lt hdeg)
  have hkum := kumar_lemma hf hlow fᵢ gᵢ (fun i ↦ (hcf i).1) (fun i ↦ (hcf i).2)
    (by rw [hdecomp, add_comm])
  have hnr : n ≤ r + 2 * k := by
    have h1 : (n : WithBot ℕ∞) ≤ (r : WithBot ℕ∞) + (2 * k : ℕ) :=
      hkum.trans (add_le_add hdim le_rfl)
    exact_mod_cast h1
  have hsub : n - r ≤ 2 * k := by omega
  calc d * (n - r) ≤ d * (2 * k) := Nat.mul_le_mul_left d hsub
    _ = 2 * (k * d) := by ring
    _ ≤ 2 * (3 * Φ.leafSize) := Nat.mul_le_mul_left 2 hk
    _ = 6 * Φ.leafSize := by ring

/-- Classical `affineDim (orderTwoZeroSet f)` form of Lemma 2.1 (`lem:formula_lower_bound`) over
an algebraically closed field `F`. -/
theorem formula_lower_bound_affineDim {F : Type*} [Field F] [IsAlgClosed F] {n d r : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d) (hd : 3 ≤ d)
    (Φ : Formula (arithSignature F) n) (hΦ : formulaPoly Φ = f)
    (hdim : affineDim (orderTwoZeroSet f) ≤ r) :
    d * (n - r) ≤ 6 * Φ.leafSize :=
  formula_lower_bound hf hd Φ hΦ ((affineDim_orderTwoZeroSet_eq_orderTwoDim f).symm.trans_le hdim)

/-- Real-valued form of Lemma 2.1 (`lem:formula_lower_bound`):
`(d / 6) * (n - r) ≤ Φ.leafSize` whenever `f` is homogeneous of degree `d ≥ 3` and
`orderTwoDim f ≤ r`. -/
theorem formula_lower_bound_real {F : Type*} [Field F] {n d r : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d) (hd : 3 ≤ d)
    (Φ : Formula (arithSignature F) n) (hΦ : formulaPoly Φ = f)
    (hdim : orderTwoDim f ≤ r) (hr : r ≤ n) :
    ((d : ℝ) / 6) * ((n : ℝ) - (r : ℝ)) ≤ (Φ.leafSize : ℝ) := by
  have hnat : ((d * (n - r) : ℕ) : ℝ) ≤ ((6 * Φ.leafSize : ℕ) : ℝ) := by
    exact_mod_cast formula_lower_bound hf hd Φ hΦ hdim
  rw [Nat.cast_mul, Nat.cast_sub hr, Nat.cast_mul, Nat.cast_ofNat] at hnat
  linarith

/-- Helper constructing a formula of leaf size `m` computing `X i ^ m`. -/
private def formulaPowX {F : Type*} [CommSemiring F] {n : ℕ} (i : Fin n) :
    ℕ → Formula (arithSignature F) n
  | 0 => formulaConst 1
  | m + 1 => formulaMul (.input i) (formulaPowX i m)

private theorem formulaPoly_formulaPowX {F : Type*} [CommSemiring F] {n : ℕ} (i : Fin n) (m : ℕ) :
    formulaPoly (formulaPowX (F := F) i m) = X i ^ m := by
  induction m with
  | zero => simp [formulaPowX]
  | succ m ih => simp [formulaPowX, ih, pow_succ']

private theorem leafSize_formulaPowX {F : Type*} [CommSemiring F] {n : ℕ} (i : Fin n) (m : ℕ) :
    (formulaPowX (F := F) i m).leafSize = m := by
  induction m with
  | zero => simp [formulaPowX]
  | succ m ih => simp [formulaPowX, ih, add_comm]

/-- Helper summing `k` formulas via a right-nested `formulaAdd` chain. -/
private def formulaSum {F : Type*} [CommSemiring F] {n : ℕ} :
    {k : ℕ} → (Fin k → Formula (arithSignature F) n) → Formula (arithSignature F) n
  | 0, _ => formulaConst 0
  | _ + 1, gs => formulaAdd (gs 0) (formulaSum fun j ↦ gs j.succ)

private theorem formulaPoly_formulaSum {F : Type*} [CommSemiring F] {n k : ℕ}
    (gs : Fin k → Formula (arithSignature F) n) :
    formulaPoly (formulaSum gs) = ∑ i : Fin k, formulaPoly (gs i) := by
  induction k with
  | zero => simp [formulaSum]
  | succ k ih =>
    simp [formulaSum, ih, Fin.sum_univ_succ]

private theorem leafSize_formulaSum {F : Type*} [CommSemiring F] {n k : ℕ}
    (gs : Fin k → Formula (arithSignature F) n) :
    (formulaSum gs).leafSize = ∑ i : Fin k, (gs i).leafSize := by
  induction k with
  | zero => simp [formulaSum]
  | succ k ih =>
    simp [formulaSum, ih, Fin.sum_univ_succ]

/-- **Counterexample to literal non-homogeneous Lemma 2.1** (`main.tex`, L337–342):
over `ℂ`, the non-homogeneous polynomial `f = X₀¹⁸ + ∑_{i=1}^{16} Xᵢ² ∈ ℂ[x₀,…,x₁₆]` has
degree `18 ≥ 3`, order-2 zero set `{0}` (`orderTwoDim f = 0`, `affineDim (orderTwoZeroSet f) = 0`),
and is computed by an algebraic formula `Φ` of size `50`, violating `d · (n - dim V₂(f)) ≤ 6 · |Φ|`
since `18 · 17 = 306 > 300 = 6 · 50`. -/
theorem formula_lower_bound_counterexample_nonhomogeneous :
    let f : MvPolynomial (Fin 17) ℂ :=
      X 0 ^ 18 + ∑ i : Fin 16, X i.succ ^ 2
    f.totalDegree = 18 ∧
    orderTwoZeroSet f = {0} ∧
    orderTwoDim f = 0 ∧
    affineDim (orderTwoZeroSet f) = 0 ∧
    ∃ Φ : Formula (arithSignature ℂ) 17,
      formulaPoly Φ = f ∧ 6 * Φ.leafSize < f.totalDegree * 17 := by
  intro f
  have hdeg_le : f.totalDegree ≤ 18 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_pow _ _).trans (by simp [totalDegree_X])
    · have hsum : ∀ s : Finset (Fin 16),
          (∑ i ∈ s, (X i.succ ^ 2 : MvPolynomial (Fin 17) ℂ)).totalDegree ≤ 18 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have ha2 : (X a.succ ^ 2 : MvPolynomial (Fin 17) ℂ).totalDegree ≤ 2 :=
            (totalDegree_pow _ _).trans (by simp [totalDegree_X])
          exact (totalDegree_add _ _).trans (max_le (ha2.trans (by omega)) ih)
      exact hsum Finset.univ
  have hcoeff18 : f.coeff (Finsupp.single (0 : Fin 17) 18) = 1 := by
    have hX0 : (X (0 : Fin 17) ^ 18 : MvPolynomial (Fin 17) ℂ) =
        monomial (Finsupp.single 0 18) 1 := by
      rw [X_pow_eq_monomial]
    have hsum0 : (∑ i : Fin 16, (X i.succ ^ 2 : MvPolynomial (Fin 17) ℂ)).coeff
        (Finsupp.single (0 : Fin 17) 18) = 0 := by
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [X_pow_eq_monomial, coeff_monomial]
      have hne : Finsupp.single i.succ 2 ≠ Finsupp.single (0 : Fin 17) 18 := by
        intro heq
        have h0 := congrArg (fun g : Fin 17 →₀ ℕ ↦ g 0) heq
        simp [Fin.succ_ne_zero] at h0
      simp [hne]
    change (lcoeff ℂ (Finsupp.single (0 : Fin 17) 18))
      (X 0 ^ 18 + ∑ i : Fin 16, X i.succ ^ 2) = 1
    rw [map_add]
    change (X (0 : Fin 17) ^ 18 : MvPolynomial (Fin 17) ℂ).coeff (Finsupp.single 0 18) +
      (∑ i : Fin 16, (X i.succ ^ 2 : MvPolynomial (Fin 17) ℂ)).coeff (Finsupp.single 0 18) = 1
    rw [hX0, coeff_monomial, hsum0]
    simp
  have hdeg_ge : 18 ≤ f.totalDegree := by
    have hmem : Finsupp.single (0 : Fin 17) 18 ∈ f.support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff18]; exact one_ne_zero)
    simpa [Finsupp.degree_single] using le_totalDegree hmem
  have hdeg : f.totalDegree = 18 := le_antisymm hdeg_le hdeg_ge
  have hp0 : pderiv (0 : Fin 17) f = C (18 : ℂ) * X 0 ^ 17 := by
    simp only [f, map_add, map_sum, pderiv_pow, pderiv_X_self, mul_one]
    have hrest : ∀ x : Fin 16, pderiv (0 : Fin 17) (X x.succ : MvPolynomial (Fin 17) ℂ) = 0 :=
      fun x ↦ pderiv_X_of_ne (Fin.succ_ne_zero x)
    simp only [hrest, mul_zero, Finset.sum_const_zero, add_zero]
    norm_num
    rfl
  have hpi : ∀ i : Fin 16, pderiv i.succ f = C (2 : ℂ) * X i.succ := fun i ↦ by
    simp only [f, map_add, map_sum, pderiv_pow]
    rw [pderiv_X_of_ne (Fin.succ_ne_zero i).symm, mul_zero, zero_add, Finset.sum_eq_single i]
    · rw [pderiv_X_self, mul_one]; norm_num; rfl
    · intro k _ hki
      have hne : k.succ ≠ i.succ := fun h ↦ hki (Fin.succ_injective _ h)
      rw [pderiv_X_of_ne hne, mul_zero]
    · intro hni; exact (hni (Finset.mem_univ i)).elim
  -- Compute `orderTwoZeroSet f = {0}`.
  have hV2 : orderTwoZeroSet f = {0} := by
    ext a
    rw [mem_orderTwoZeroSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hpd⟩
      funext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · have h0 := hpd 0
        rw [hp0, map_mul, eval_C, map_pow, eval_X] at h0
        have ha0 : a 0 ^ 17 = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
        exact eq_zero_of_pow_eq_zero ha0
      · have hi := hpd i.succ
        rw [hpi i, map_mul, eval_C, eval_X] at hi
        exact (mul_eq_zero.mp hi).resolve_left (by norm_num)
    · rintro rfl
      refine ⟨by simp [f], fun j ↦ ?_⟩
      simp [f, map_add, map_sum]
  -- Compute `affineDim {0} = 0` and `orderTwoDim f = 0`.
  have haff : affineDim (orderTwoZeroSet f) = 0 := by
    rw [hV2, affineDim_eq_ringKrullDim_quotient]
    have hvan : MvPolynomial.vanishingIdeal ℂ ({(0 : Fin 17 → ℂ)} : Set (Fin 17 → ℂ)) =
        RingHom.ker (MvPolynomial.eval (0 : Fin 17 → ℂ)) := by
      ext p
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker, MvPolynomial.aeval_def,
        Algebra.algebraMap_self, MvPolynomial.eval₂_id]
    rw [hvan]
    have hsurj : Function.Surjective (MvPolynomial.eval (0 : Fin 17 → ℂ)) :=
      fun r ↦ ⟨C r, eval_C r⟩
    rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj),
      ringKrullDim_eq_zero_of_field]
  have hdim : orderTwoDim f = 0 := by
    refine le_antisymm ?_ (by rw [← haff]; exact affineDim_orderTwoZeroSet_le_orderTwoDim f)
    rw [orderTwoDim_eq_ringKrullDim_quotient, ← ringKrullDim_quotient_radical]
    have hX_rad : ∀ j : Fin 17, (X j : MvPolynomial (Fin 17) ℂ) ∈ (orderTwoIdeal f).radical := by
      intro j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · refine ⟨17, ?_⟩
        have hmem := pderiv_mem_orderTwoIdeal f 0
        rw [hp0] at hmem
        have hmul := (orderTwoIdeal f).mul_mem_left (C ((18 : ℂ)⁻¹)) hmem
        simpa [← mul_assoc, ← map_mul] using hmul
      · refine ⟨1, ?_⟩
        have hmem := pderiv_mem_orderTwoIdeal f i.succ
        rw [hpi i] at hmem
        have hmul := (orderTwoIdeal f).mul_mem_left (C ((2 : ℂ)⁻¹)) hmem
        simpa [pow_one, ← mul_assoc, ← map_mul] using hmul
    have hker_le : RingHom.ker (MvPolynomial.eval (0 : Fin 17 → ℂ)) ≤
        (orderTwoIdeal f).radical := by
      have hsub : ∀ p : MvPolynomial (Fin 17) ℂ,
          p - C (eval (0 : Fin 17 → ℂ) p) ∈ (orderTwoIdeal f).radical := by
        intro p
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p₁ p₂ ih₁ ih₂ =>
          have : p₁ + p₂ - C (eval 0 (p₁ + p₂)) =
              (p₁ - C (eval 0 p₁)) + (p₂ - C (eval 0 p₂)) := by
            simp [map_add]; ring
          rw [this]
          exact Ideal.add_mem _ ih₁ ih₂
        | mul_X p₁ j _ =>
          have : p₁ * X j - C (eval (0 : Fin 17 → ℂ) (p₁ * X j)) = p₁ * X j := by simp
          rw [this]
          exact Ideal.mul_mem_left _ p₁ (hX_rad j)
      intro p hp
      rw [RingHom.mem_ker] at hp
      have h := hsub p
      rw [hp, map_zero, sub_zero] at h
      exact h
    have hsurj : Function.Surjective (MvPolynomial.eval (0 : Fin 17 → ℂ)) :=
      fun r ↦ ⟨C r, eval_C r⟩
    calc ringKrullDim (MvPolynomial (Fin 17) ℂ ⧸ (orderTwoIdeal f).radical)
        ≤ ringKrullDim (MvPolynomial (Fin 17) ℂ ⧸
            RingHom.ker (MvPolynomial.eval (0 : Fin 17 → ℂ))) :=
          ringKrullDim_quotient_anti hker_le
      _ = 0 := by
          rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj),
            ringKrullDim_eq_zero_of_field]
  -- Construct `Φ` explicitly of leaf size `18 + 2 * 16 = 50`.
  let Φ : Formula (arithSignature ℂ) 17 :=
    formulaAdd (formulaPowX 0 18) (formulaSum fun i : Fin 16 ↦ formulaPowX i.succ 2)
  refine ⟨hdeg, hV2, hdim, haff, Φ, ?_, ?_⟩
  · simp [Φ, f, formulaPoly_formulaSum, formulaPoly_formulaPowX]
  · simp only [Φ, leafSize_formulaAdd, leafSize_formulaPowX, leafSize_formulaSum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hdeg]
    omega

/-! ### Note on algebraic closure (`main.tex`, L235–239) -/

/-- **Note on algebraic closure** (`main.tex`, L235–239), real case:
for `f = (x₁² + … + xₙ²)² ∈ ℝ[x₁,…,xₙ]`, `V₂(f) = {0}` over `ℝ`, so `affineDim (V₂(f)) = 0`. -/
theorem note_algClosed_necessary_real (n : ℕ) :
    let f : MvPolynomial (Fin n) ℝ := (∑ i : Fin n, X i ^ 2) ^ 2
    orderTwoZeroSet f = {0} ∧ affineDim (orderTwoZeroSet f) = 0 := by
  intro f
  have hset : orderTwoZeroSet f = {0} := by
    ext a
    rw [mem_orderTwoZeroSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hf0, _⟩
      have hsq : (∑ i : Fin n, a i ^ 2) ^ 2 = 0 := by
        simpa [f, map_pow, map_sum] using hf0
      have hsum : ∑ i : Fin n, a i ^ 2 = 0 := sq_eq_zero_iff.mp hsq
      funext i
      have hi : a i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (a j)).mp hsum i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    · rintro rfl
      refine ⟨by simp [f], fun i ↦ ?_⟩
      simp [f, map_mul, map_sum]
  refine ⟨hset, ?_⟩
  rw [hset, affineDim_eq_ringKrullDim_quotient]
  have hvan : MvPolynomial.vanishingIdeal ℝ ({(0 : Fin n → ℝ)} : Set (Fin n → ℝ)) =
      RingHom.ker (MvPolynomial.eval (0 : Fin n → ℝ)) := by
    ext p
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker, MvPolynomial.aeval_def,
      Algebra.algebraMap_self, MvPolynomial.eval₂_id]
  rw [hvan]
  have hsurj : Function.Surjective (MvPolynomial.eval (0 : Fin n → ℝ)) :=
    fun r ↦ ⟨C r, eval_C r⟩
  rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj),
    ringKrullDim_eq_zero_of_field]

/-- **Note on algebraic closure** (`main.tex`, L235–239), complex case:
for `f = (x₁² + … + xₙ²)² ∈ ℂ[x₁,…,xₙ]`, Lemma 1.5 gives `n ≤ affineDim (V₂(f)) + 2`. -/
theorem note_algClosed_necessary_complex (n : ℕ) :
    let f : MvPolynomial (Fin n) ℂ := (∑ i : Fin n, X i ^ 2) ^ 2
    (n : WithBot ℕ∞) ≤ affineDim (orderTwoZeroSet f) + 2 := by
  intro f
  by_cases hn : n < 2
  · have h0mem : (0 : Fin n → ℂ) ∈ orderTwoZeroSet f := by
      rw [mem_orderTwoZeroSet_iff]
      refine ⟨by simp [f], fun i ↦ ?_⟩
      simp [f, map_mul, map_sum]
    have hne_top : MvPolynomial.vanishingIdeal ℂ (orderTwoZeroSet f) ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈
          MvPolynomial.vanishingIdeal ℂ (orderTwoZeroSet f) :=
        htop ▸ Submodule.mem_top
      have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp h1) 0 h0mem
      simp at h0
    have : Nontrivial (MvPolynomial (Fin n) ℂ ⧸
        MvPolynomial.vanishingIdeal ℂ (orderTwoZeroSet f)) :=
      Ideal.Quotient.nontrivial_iff.mpr hne_top
    have hnonneg : (0 : WithBot ℕ∞) ≤ affineDim (orderTwoZeroSet f) :=
      ringKrullDim_nonneg_of_nontrivial
    have hn2 : (n : WithBot ℕ∞) ≤ (2 : WithBot ℕ∞) := by
      exact_mod_cast (by omega : n ≤ 2)
    calc (n : WithBot ℕ∞) ≤ 0 + 2 := by simpa using hn2
      _ ≤ affineDim (orderTwoZeroSet f) + 2 := add_le_add hnonneg le_rfl
  · push Not at hn
    let m := n - 2
    let S : MvPolynomial (Fin m) ℂ := ∑ j : Fin m, X j ^ 2
    let g : Fin n → MvPolynomial (Fin m) ℂ := fun i ↦
      if h0 : i.val = 0 then C (2⁻¹ : ℂ) * (1 - S)
      else if h1 : i.val = 1 then C (Complex.I * 2⁻¹) * (1 + S)
      else X ⟨i.val - 2, by omega⟩
    let ψ : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin m) ℂ := (aeval g).toRingHom
    have hsurj : Function.Surjective ψ := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c => exact ⟨C c, by simp [ψ]⟩
      | add r₁ r₂ ih₁ ih₂ =>
        obtain ⟨p₁, rfl⟩ := ih₁
        obtain ⟨p₂, rfl⟩ := ih₂
        exact ⟨p₁ + p₂, map_add ψ p₁ p₂⟩
      | mul_X r₁ j ih =>
        obtain ⟨p₁, rfl⟩ := ih
        refine ⟨p₁ * X ⟨j.val + 2, by omega⟩, ?_⟩
        rw [map_mul]
        congr 1
        simp only [ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, g]
        have h1 : j.val + 2 ≠ 1 := by omega
        simp [h1]
    have hvan_le : MvPolynomial.vanishingIdeal ℂ (orderTwoZeroSet f) ≤ RingHom.ker ψ := by
      intro p hp
      rw [RingHom.mem_ker, MvPolynomial.funext_iff]
      intro y
      have heval_ψ : ∀ q : MvPolynomial (Fin n) ℂ,
          eval y (ψ q) = eval (fun i ↦ eval y (g i)) q := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp [ψ]
        | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | mul_X q₁ i ih =>
          rw [map_mul, map_mul, map_mul, ih]
          simp [ψ]
      rw [heval_ψ p, map_zero]
      have ha_mem : (fun i ↦ eval y (g i)) ∈ orderTwoZeroSet f := by
        rw [mem_orderTwoZeroSet_iff]
        let s : ℂ := ∑ j : Fin m, y j ^ 2
        have hS_eval : eval y S = s := by simp [S, s, map_sum, map_pow]
        have hsum_zero : ∑ i : Fin n, (eval y (g i)) ^ 2 = 0 := by
          let i0 : Fin n := ⟨0, by omega⟩
          let i1 : Fin n := ⟨1, by omega⟩
          have hi01 : i0 ≠ i1 := by
            intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
          have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, (eval y (g i)) ^ 2 = s := by
            refine Finset.sum_bij (fun i hi ↦ ⟨i.val - 2, by
                have hi0 : i.val ≠ 0 := fun h ↦
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
                have hi1 : i.val ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
                omega⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun a ha b hb hab ↦ ?_)
              (fun j _ ↦ ⟨⟨j.val + 2, by omega⟩, ?_, ?_⟩)
              (fun i hi ↦ ?_)
            · have ha0 : a.val ≠ 0 := fun h ↦
                (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
              have ha1 : a.val ≠ 1 := fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h)
              have hb0 : b.val ≠ 0 := fun h ↦
                (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h)
              have hb1 : b.val ≠ 1 := fun h ↦ (Finset.mem_erase.mp hb).1 (Fin.ext h)
              have hv := congrArg Fin.val hab
              dsimp at hv
              exact Fin.ext (by omega)
            · refine Finset.mem_erase.mpr ⟨fun h ↦ by
                have := congrArg Fin.val h; dsimp [i1] at this; omega,
                Finset.mem_erase.mpr ⟨fun h ↦ by
                  have := congrArg Fin.val h; dsimp [i0] at this; omega, Finset.mem_univ _⟩⟩
            · exact Fin.ext (by simp)
            · have hi0 : i.val ≠ 0 := fun h ↦
                (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
              have hi1 : i.val ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
              simp [g, hi0, hi1]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩),
            hrest]
          have hg0 : eval y (g i0) = (2⁻¹ : ℂ) * (1 - s) := by
            simp [g, i0, hS_eval]
          have hg1 : eval y (g i1) = (Complex.I * 2⁻¹) * (1 + s) := by
            simp [g, i1, hS_eval]
          rw [hg0, hg1]
          have hI : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination ((1 + s) ^ 2 * (2⁻¹ : ℂ) ^ 2) * hI
        have hq0 : eval (fun i ↦ eval y (g i)) (∑ i : Fin n, X i ^ 2) = 0 := by
          simpa [map_sum, map_pow] using hsum_zero
        refine ⟨by simp [f, hq0], fun i ↦ ?_⟩
        simp [f, hq0]
      have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hp) _ ha_mem
      simpa [aeval_eq_eval] using h0
    have hm_le : (m : WithBot ℕ∞) ≤ affineDim (orderTwoZeroSet f) := by
      calc (m : WithBot ℕ∞)
          = ringKrullDim (MvPolynomial (Fin m) ℂ) := (ringKrullDim_mvPolynomial_fin ℂ m).symm
        _ = ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ RingHom.ker ψ) :=
            (ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)).symm
        _ ≤ affineDim (orderTwoZeroSet f) := ringKrullDim_quotient_anti hvan_le
    have hnm : (n : WithBot ℕ∞) = (m : WithBot ℕ∞) + 2 := by
      have : n = m + 2 := by omega
      exact_mod_cast this
    rw [hnm]
    exact add_le_add hm_le le_rfl

end Papers.arxiv_2509_05009
