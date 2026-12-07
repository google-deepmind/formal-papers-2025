module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v4), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00913.SurveyAdvantage

/-!
# Sudoku Graph Laplacian Spectrum, Condition Number, and Quantum Advantage (`S.5.A.1 (3)`)

This module formalizes the exact 4-coordinate commuting projector decomposition of the Sudoku
graph Laplacian `sudokuGraph n` from Supplemental Material Section S.5.A.1 (3) and Table II of
Shetty et al., *"Do quantum linear solvers offer advantage for networks-based system of linear
equations?"* (`arXiv:2509.00913v4`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00913.sudokuToFin4`:
  canonical bijection `(Fin n × Fin n) × (Fin n × Fin n) ≃ (Fin 4 → Fin n)`.
* `Papers.arxiv_2509_00913.sudokuEigenvalue`:
  closed-form eigenvalue expression for `sudokuGraph n` indexed by `S : Finset (Fin 4)`.
* `Papers.arxiv_2509_00913.sudokuGraph_lapMatrix_eigenvalue_bounds`:
  every nonzero eigenvalue of `(sudokuGraph n).lapMatrix ℝ` (`2 ≤ n`) lies in `[n^2, 3n^2 - n]`.
* `Papers.arxiv_2509_00913.finiteConditionNumber_lapMatrix_sudokuGraph_eq`,
  `Papers.arxiv_2509_00913.finiteConditionNumber_lapMatrix_sudokuGraph_le`:
  exact finite condition number $\kappa(L(\mathrm{Sudoku}(n))) = (3n - 1) / n \le 3$.
* `Papers.arxiv_2509_00913.sudokuGraph_advantage`:
  unconditional HHL, CKS(1)/AQC(1), and Dream QLS advantage for `sudokuGraph` (Table II).

## Source correspondence

* Table II and Section S.5.A.1 (item (3)).
-/

public section

open scoped Matrix
open Filter SimpleGraph

namespace Papers.arxiv_2509_00913

/-! ### Exact Sudoku Graph Laplacian Spectrum and Unconditional Advantage (`S.5.A.1 (3)`) -/

section SudokuSpectrum

/-- Canonical identification of `SudokuVertex n = (Fin n × Fin n) × (Fin n × Fin n)` with
4-tuples `Fin 4 → Fin n` (`0 ↦ boxRow, 1 ↦ boxCol, 2 ↦ inRow, 3 ↦ inCol`). -/
@[expose, nolint defsWithUnderscore] def sudokuToFin4 (n : ℕ) :
    SudokuVertex n ≃ (Fin 4 → Fin n) where
  toFun u := ![u.1.1, u.1.2, u.2.1, u.2.2]
  invFun x := ((x 0, x 1), (x 2, x 3))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv x := funext fun i ↦ by fin_cases i <;> rfl

/-- Theoretical eigenvalue of `(sudokuGraph n).lapMatrix ℝ` indexed by active coordinate subsets
`S : Finset (Fin 4)`. -/
@[expose, nolint defsWithUnderscore] def sudokuEigenvalue (n : ℕ) (S : Finset (Fin 4)) : ℝ :=
  let δ : Fin 4 → ℝ := fun i ↦ if i ∈ S then 0 else 1
  (3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) -
    (n : ℝ) ^ 2 * (δ 2 * δ 3 + δ 1 * δ 3 + δ 0 * δ 2) + (n : ℝ) * (δ 3 + δ 2)

private lemma coordAvgOp_mul_subsetProj {n m : ℕ} (hn : 1 ≤ n) (i : Fin m)
    (S : Finset (Fin m)) :
    coordAvgOp n m i * subsetProj n m S =
      (if i ∈ S then (0 : ℝ) else 1) • subsetProj n m S := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, zero_smul]
    rw [subsetProj_def, ← mul_assoc,
      ← Finset.mul_noncommProd_erase S hi (coordProjOp n m)
        (fun a _ b _ _ ↦ commute_coordProjOp n m a b),
      ← mul_assoc, coordAvgOp_mul_coordProjOp hn i, zero_mul, zero_mul]
  · simp only [hi, ↓reduceIte, one_smul]
    have hic : i ∈ Sᶜ := Finset.mem_compl.mpr hi
    have hcomm : Commute (coordAvgOp n m i)
        (S.noncommProd (coordProjOp n m) (fun a _ b _ _ ↦ commute_coordProjOp n m a b)) :=
      Finset.noncommProd_commute _ _ _ _ fun a _ ↦ (commute_coordProjOp_coordAvgOp n m a i).symm
    rw [subsetProj_def, ← mul_assoc, hcomm.eq, mul_assoc,
      ← Finset.mul_noncommProd_erase Sᶜ hic (coordAvgOp n m)
        (fun a _ b _ _ ↦ commute_coordAvgOp n m a b),
      ← mul_assoc (coordAvgOp n m i), coordAvgOp_mul_self hn i]

private lemma toLin'_reindex_sudokuGraph_apply {n : ℕ}
    (M : Matrix (Fin 4 → Fin n) (Fin 4 → Fin n) ℝ)
    (hM : M = Matrix.reindex (sudokuToFin4 n) (sudokuToFin4 n) ((sudokuGraph n).lapMatrix ℝ))
    (f : (Fin 4 → Fin n) → ℝ) (x : Fin 4 → Fin n) :
    Matrix.toLin' M f x = ((sudokuGraph n).lapMatrix ℝ *ᵥ (f ∘ sudokuToFin4 n))
      ((sudokuToFin4 n).symm x) := by
  let e := sudokuToFin4 n
  rw [hM, Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
  simp_rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm
    (fun y ↦ (sudokuGraph n).lapMatrix ℝ (e.symm x) (e.symm y) * f y)
    (fun v ↦ (sudokuGraph n).lapMatrix ℝ (e.symm x) v * (f ∘ e) v)
    fun y ↦ by simp [e]

private lemma toLin'_reindex_sudokuGraph {n : ℕ} (hn : 1 ≤ n) :
    let M := Matrix.reindex (sudokuToFin4 n) (sudokuToFin4 n) ((sudokuGraph n).lapMatrix ℝ)
    Matrix.toLin' M =
      (3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) • (1 : ((Fin 4 → Fin n) → ℝ) →ₗ[ℝ] ((Fin 4 → Fin n) → ℝ)) -
        (n : ℝ) ^ 2 • (coordAvgOp n 4 2 * coordAvgOp n 4 3 +
          coordAvgOp n 4 1 * coordAvgOp n 4 3 + coordAvgOp n 4 0 * coordAvgOp n 4 2) +
        (n : ℝ) • (coordAvgOp n 4 3 + coordAvgOp n 4 2) := by
  intro M
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  let e := sudokuToFin4 n
  let u : SudokuVertex n := e.symm x
  rw [toLin'_reindex_sudokuGraph_apply M rfl f x, lapMatrix_mulVec_apply']
  have hdeg : ((sudokuGraph n).neighborFinset u).card = 3 * n ^ 2 - 2 * n - 1 := by
    rw [card_neighborFinset_eq_degree]
    exact isRegularOfDegree_sudokuGraph hn u
  have hsplit : ∑ v ∈ (sudokuGraph n).neighborFinset u, (f (e u) - f (e v)) =
      ((3 * n ^ 2 - 2 * n - 1 : ℕ) : ℝ) * f x -
        ∑ v ∈ (sudokuGraph n).neighborFinset u, f (e v) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hdeg, nsmul_eq_mul,
      show e u = x from e.apply_symm_apply x]
  have hinsert : ∑ v ∈ (sudokuGraph n).neighborFinset u, f (e v) =
      (∑ v ∈ insert u ((sudokuGraph n).neighborFinset u), f (e v)) - f x := by
    rw [Finset.sum_insert (notMem_neighborFinset_self (sudokuGraph n) u),
      show e u = x from e.apply_symm_apply x]
    ring
  let B : Finset (SudokuVertex n) := Finset.univ.filter fun v ↦ v.1 = u.1
  let R : Finset (SudokuVertex n) := Finset.univ.filter fun v ↦ v.1.1 = u.1.1 ∧ v.2.1 = u.2.1
  let C : Finset (SudokuVertex n) := Finset.univ.filter fun v ↦ v.1.2 = u.1.2 ∧ v.2.2 = u.2.2
  let BR : Finset (SudokuVertex n) := B ∩ R
  let BC : Finset (SudokuVertex n) := B ∩ C
  have hpt : ∀ v : SudokuVertex n,
      (if v ∈ insert u ((sudokuGraph n).neighborFinset u) then f (e v) else 0) =
        (if v ∈ B then f (e v) else 0) + (if v ∈ R then f (e v) else 0) +
          (if v ∈ C then f (e v) else 0) -
          (if v ∈ BR then f (e v) else 0) - (if v ∈ BC then f (e v) else 0) := by
    intro v
    have hm_ins : v ∈ insert u ((sudokuGraph n).neighborFinset u) ↔
        v ∈ B ∨ v ∈ R ∨ v ∈ C := by
      simp only [Finset.mem_insert, mem_neighborFinset, sudokuGraph_adj, B, R, C,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hvu : v = u
      · subst hvu; simp
      · simp [hvu, ne_comm (a := u), eq_comm (a := u.1), eq_comm (a := u.1.1),
          eq_comm (a := u.2.1), eq_comm (a := u.1.2), eq_comm (a := u.2.2)]
    have hrc : ¬ (v ∈ R ∧ v ∈ C) ∨ v = u := by
      by_cases hvu : v = u
      · exact Or.inr hvu
      · left; intro ⟨hr, hc⟩
        simp only [R, C, Finset.mem_filter, Finset.mem_univ, true_and] at hr hc
        exact hvu (Prod.ext (Prod.ext hr.1 hc.1) (Prod.ext hr.2 hc.2))
    by_cases hB : v ∈ B <;> by_cases hR : v ∈ R <;> by_cases hC : v ∈ C
    · have hBR : v ∈ BR := Finset.mem_inter.mpr ⟨hB, hR⟩
      have hBC : v ∈ BC := Finset.mem_inter.mpr ⟨hB, hC⟩
      have hU : v ∈ insert u ((sudokuGraph n).neighborFinset u) := hm_ins.mpr (Or.inl hB)
      simp [hU, hB, hR, hC, hBR, hBC]
    · have hBR : v ∈ BR := Finset.mem_inter.mpr ⟨hB, hR⟩
      have hBC : v ∉ BC := fun h ↦ hC (Finset.mem_inter.mp h).2
      have hU : v ∈ insert u ((sudokuGraph n).neighborFinset u) := hm_ins.mpr (Or.inl hB)
      simp [hU, hB, hR, hC, hBR, hBC]
    · have hBR : v ∉ BR := fun h ↦ hR (Finset.mem_inter.mp h).2
      have hBC : v ∈ BC := Finset.mem_inter.mpr ⟨hB, hC⟩
      have hU : v ∈ insert u ((sudokuGraph n).neighborFinset u) := hm_ins.mpr (Or.inl hB)
      simp [hU, hB, hR, hC, hBR, hBC]
    · have hBR : v ∉ BR := fun h ↦ hR (Finset.mem_inter.mp h).2
      have hBC : v ∉ BC := fun h ↦ hC (Finset.mem_inter.mp h).2
      have hU : v ∈ insert u ((sudokuGraph n).neighborFinset u) := hm_ins.mpr (Or.inl hB)
      simp [hU, hB, hR, hC, hBR, hBC]
    · exfalso
      rcases hrc with hno | rfl
      · exact hno ⟨hR, hC⟩
      · exact hB (by simp [B])
    · have hBR : v ∉ BR := fun h ↦ hB (Finset.mem_inter.mp h).1
      have hBC : v ∉ BC := fun h ↦ hB (Finset.mem_inter.mp h).1
      have hU : v ∈ insert u ((sudokuGraph n).neighborFinset u) := hm_ins.mpr (Or.inr (Or.inl hR))
      simp [hU, hB, hR, hC, hBR, hBC]
    · have hBR : v ∉ BR := fun h ↦ hB (Finset.mem_inter.mp h).1
      have hBC : v ∉ BC := fun h ↦ hB (Finset.mem_inter.mp h).1
      have hU : v ∈ insert u ((sudokuGraph n).neighborFinset u) := hm_ins.mpr (Or.inr (Or.inr hC))
      simp [hU, hB, hR, hC, hBR, hBC]
    · have hBR : v ∉ BR := fun h ↦ hB (Finset.mem_inter.mp h).1
      have hBC : v ∉ BC := fun h ↦ hB (Finset.mem_inter.mp h).1
      have hU : v ∉ insert u ((sudokuGraph n).neighborFinset u) := by
        rw [hm_ins]; tauto
      simp [hU, hB, hR, hC, hBR, hBC]
  have hsum_ins : ∑ v ∈ insert u ((sudokuGraph n).neighborFinset u), f (e v) =
      (∑ v ∈ B, f (e v)) + (∑ v ∈ R, f (e v)) + (∑ v ∈ C, f (e v)) -
        (∑ v ∈ BR, f (e v)) - (∑ v ∈ BC, f (e v)) := by
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (SudokuVertex n))) rfl
      fun v _ ↦ hpt v
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.univ_inter] at hs
    exact hs
  have hB_eq : ∑ v ∈ B, f (e v) = (n : ℝ) ^ 2 * ((coordAvgOp n 4 2 * coordAvgOp n 4 3) f x) := by
    have hsum1 : ∑ v ∈ B, f (e v) = ∑ p : Fin n × Fin n, f ![x 0, x 1, p.1, p.2] := by
      refine Finset.sum_bij (fun v _ ↦ (v.2.1, v.2.2)) (fun _ _ ↦ Finset.mem_univ _)
        (fun ⟨a₁, c₁, d₁⟩ hv₁ ⟨a₂, c₂, d₂⟩ hv₂ h ↦ by
          have hb₁ := (Finset.mem_filter.mp hv₁).2
          have hb₂ := (Finset.mem_filter.mp hv₂).2
          obtain ⟨hc, hd⟩ := Prod.mk.inj h
          exact Prod.ext (hb₁.trans hb₂.symm) (Prod.ext hc hd))
        (fun p _ ↦ ⟨(u.1, p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        fun v hv ↦ by
          have hb := (Finset.mem_filter.mp hv).2
          change f ![v.1.1, v.1.2, v.2.1, v.2.2] = _
          rw [show v.1.1 = x 0 from congrArg Prod.fst hb,
            show v.1.2 = x 1 from congrArg Prod.snd hb]
    have hsum2 : (coordAvgOp n 4 2 * coordAvgOp n 4 3) f x =
        ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * ∑ p : Fin n × Fin n, f ![x 0, x 1, p.1, p.2] := by
      simp only [mul_apply_eq_comp, coordAvgOp_apply, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      have hupd : Function.update (Function.update x 2 c) 3 d = ![x 0, x 1, c, d] := by
        ext i; fin_cases i <;> rfl
      rw [hupd]; ring
    rw [hsum1, hsum2]; field_simp [hn0]
  have hR_eq : ∑ v ∈ R, f (e v) = (n : ℝ) ^ 2 * ((coordAvgOp n 4 1 * coordAvgOp n 4 3) f x) := by
    have hsum1 : ∑ v ∈ R, f (e v) = ∑ p : Fin n × Fin n, f ![x 0, p.1, x 2, p.2] := by
      refine Finset.sum_bij (fun v _ ↦ (v.1.2, v.2.2)) (fun _ _ ↦ Finset.mem_univ _)
        (fun ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ hv₁ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ hv₂ h ↦ by
          have hr₁ := (Finset.mem_filter.mp hv₁).2
          have hr₂ := (Finset.mem_filter.mp hv₂).2
          obtain ⟨hb, hd⟩ := Prod.mk.inj h
          exact Prod.ext (Prod.ext (hr₁.1.trans hr₂.1.symm) hb)
            (Prod.ext (hr₁.2.trans hr₂.2.symm) hd))
        (fun p _ ↦ ⟨((u.1.1, p.1), (u.2.1, p.2)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, rfl⟩⟩, rfl⟩)
        fun v hv ↦ by
          have hr := (Finset.mem_filter.mp hv).2
          change f ![v.1.1, v.1.2, v.2.1, v.2.2] = _
          rw [show v.1.1 = x 0 from hr.1, show v.2.1 = x 2 from hr.2]
    have hsum2 : (coordAvgOp n 4 1 * coordAvgOp n 4 3) f x =
        ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * ∑ p : Fin n × Fin n, f ![x 0, p.1, x 2, p.2] := by
      simp only [mul_apply_eq_comp, coordAvgOp_apply, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      have hupd : Function.update (Function.update x 1 b) 3 d = ![x 0, b, x 2, d] := by
        ext i; fin_cases i <;> rfl
      rw [hupd]; ring
    rw [hsum1, hsum2]; field_simp [hn0]
  have hC_eq : ∑ v ∈ C, f (e v) = (n : ℝ) ^ 2 * ((coordAvgOp n 4 0 * coordAvgOp n 4 2) f x) := by
    have hsum1 : ∑ v ∈ C, f (e v) = ∑ p : Fin n × Fin n, f ![p.1, x 1, p.2, x 3] := by
      refine Finset.sum_bij (fun v _ ↦ (v.1.1, v.2.1)) (fun _ _ ↦ Finset.mem_univ _)
        (fun ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ hv₁ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ hv₂ h ↦ by
          have hc₁ := (Finset.mem_filter.mp hv₁).2
          have hc₂ := (Finset.mem_filter.mp hv₂).2
          obtain ⟨ha, hc⟩ := Prod.mk.inj h
          exact Prod.ext (Prod.ext ha (hc₁.1.trans hc₂.1.symm))
            (Prod.ext hc (hc₁.2.trans hc₂.2.symm)))
        (fun p _ ↦ ⟨((p.1, u.1.2), (p.2, u.2.2)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, rfl⟩⟩, rfl⟩)
        fun v hv ↦ by
          have hc := (Finset.mem_filter.mp hv).2
          change f ![v.1.1, v.1.2, v.2.1, v.2.2] = _
          rw [show v.1.2 = x 1 from hc.1, show v.2.2 = x 3 from hc.2]
    have hsum2 : (coordAvgOp n 4 0 * coordAvgOp n 4 2) f x =
        ((n : ℝ)⁻¹ * (n : ℝ)⁻¹) * ∑ p : Fin n × Fin n, f ![p.1, x 1, p.2, x 3] := by
      simp only [mul_apply_eq_comp, coordAvgOp_apply, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      have hupd : Function.update (Function.update x 0 a) 2 c = ![a, x 1, c, x 3] := by
        ext i; fin_cases i <;> rfl
      rw [hupd]; ring
    rw [hsum1, hsum2]; field_simp [hn0]
  have hBR_eq : ∑ v ∈ BR, f (e v) = (n : ℝ) * ((coordAvgOp n 4 3 f) x) := by
    have hsum1 : ∑ v ∈ BR, f (e v) = ∑ d : Fin n, f ![x 0, x 1, x 2, d] := by
      refine Finset.sum_bij (fun v _ ↦ v.2.2) (fun _ _ ↦ Finset.mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ h ↦ by
          have h1 := Finset.mem_inter.mp hv₁; have h2 := Finset.mem_inter.mp hv₂
          have hb₁ := (Finset.mem_filter.mp h1.1).2; have hb₂ := (Finset.mem_filter.mp h2.1).2
          have hr₁ := (Finset.mem_filter.mp h1.2).2; have hr₂ := (Finset.mem_filter.mp h2.2).2
          exact Prod.ext (hb₁.trans hb₂.symm) (Prod.ext (hr₁.2.trans hr₂.2.symm) h))
        (fun d _ ↦ ⟨(u.1, (u.2.1, d)), Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, rfl⟩⟩⟩, rfl⟩)
        fun v hv ↦ by
          have h1 := Finset.mem_inter.mp hv
          have hb := (Finset.mem_filter.mp h1.1).2; have hr := (Finset.mem_filter.mp h1.2).2
          change f ![v.1.1, v.1.2, v.2.1, v.2.2] = _
          rw [show v.1.1 = x 0 from congrArg Prod.fst hb,
            show v.1.2 = x 1 from congrArg Prod.snd hb, show v.2.1 = x 2 from hr.2]
    have hsum2 : (coordAvgOp n 4 3 f) x =
        (n : ℝ)⁻¹ * ∑ d : Fin n, f ![x 0, x 1, x 2, d] := by
      simp only [coordAvgOp_apply]; congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hupd : Function.update x 3 d = ![x 0, x 1, x 2, d] := by
        ext i; fin_cases i <;> rfl
      rw [hupd]
    rw [hsum1, hsum2]; field_simp [hn0]
  have hBC_eq : ∑ v ∈ BC, f (e v) = (n : ℝ) * ((coordAvgOp n 4 2 f) x) := by
    have hsum1 : ∑ v ∈ BC, f (e v) = ∑ c : Fin n, f ![x 0, x 1, c, x 3] := by
      refine Finset.sum_bij (fun v _ ↦ v.2.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ h ↦ by
          have h1 := Finset.mem_inter.mp hv₁; have h2 := Finset.mem_inter.mp hv₂
          have hb₁ := (Finset.mem_filter.mp h1.1).2; have hb₂ := (Finset.mem_filter.mp h2.1).2
          have hc₁ := (Finset.mem_filter.mp h1.2).2; have hc₂ := (Finset.mem_filter.mp h2.2).2
          exact Prod.ext (hb₁.trans hb₂.symm) (Prod.ext h (hc₁.2.trans hc₂.2.symm)))
        (fun c _ ↦ ⟨(u.1, (c, u.2.2)), Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, rfl⟩⟩⟩, rfl⟩)
        fun v hv ↦ by
          have h1 := Finset.mem_inter.mp hv
          have hb := (Finset.mem_filter.mp h1.1).2; have hc := (Finset.mem_filter.mp h1.2).2
          change f ![v.1.1, v.1.2, v.2.1, v.2.2] = _
          rw [show v.1.1 = x 0 from congrArg Prod.fst hb,
            show v.1.2 = x 1 from congrArg Prod.snd hb, show v.2.2 = x 3 from hc.2]
    have hsum2 : (coordAvgOp n 4 2 f) x =
        (n : ℝ)⁻¹ * ∑ c : Fin n, f ![x 0, x 1, c, x 3] := by
      simp only [coordAvgOp_apply]; congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hupd : Function.update x 2 c = ![x 0, x 1, c, x 3] := by
        ext i; fin_cases i <;> rfl
      rw [hupd]
    rw [hsum1, hsum2]; field_simp [hn0]
  have h1le : 1 + 2 * n ≤ 3 * n ^ 2 := by nlinarith
  have hnat : ((3 * n ^ 2 - 2 * n - 1 : ℕ) : ℝ) + 1 = 3 * (n : ℝ) ^ 2 - 2 * (n : ℝ) := by
    have hcast : ((3 * n ^ 2 - 2 * n - 1 : ℕ) : ℝ) = (3 * (n : ℝ) ^ 2 - 2 * (n : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    linarith
  have h1f : (1 : ((Fin 4 → Fin n) → ℝ) →ₗ[ℝ] ((Fin 4 → Fin n) → ℝ)) f = f := rfl
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, h1f, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change ∑ v ∈ (sudokuGraph n).neighborFinset u, (f (e u) - f (e v)) = _
  rw [hsplit, hinsert, hsum_ins, hB_eq, hR_eq, hC_eq, hBR_eq, hBC_eq]
  linear_combination f x * hnat

private lemma sudokuEigenvalue_bounds {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin 4)) :
    (S = ∅ → sudokuEigenvalue n S = 0) ∧
    (S ≠ ∅ → (n : ℝ) ^ 2 ≤ sudokuEigenvalue n S ∧
      sudokuEigenvalue n S ≤ 3 * (n : ℝ) ^ 2 - (n : ℝ)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  constructor
  · intro hS; simp [sudokuEigenvalue, hS]; ring
  · intro hne
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S
    all_goals simp only [sudokuEigenvalue, h0, h1, h2, h3, ↓reduceIte]
    all_goals first
      | (constructor <;> nlinarith)
      | (exfalso; exact hne (Finset.eq_empty_iff_forall_notMem.mpr fun i ↦ by
          fin_cases i
          · exact h0
          · exact h1
          · exact h2
          · exact h3))

/-- Every nonzero eigenvalue of `(sudokuGraph n).lapMatrix ℝ` (`2 ≤ n`) lies in
`[n^2, 3 * n^2 - n]`. -/
theorem sudokuGraph_lapMatrix_eigenvalue_bounds {n : ℕ} (hn : 2 ≤ n) {μ : ℝ}
    (hμ : μ ∈ nonzeroAbsSpectrum ((sudokuGraph n).lapMatrix ℝ)) :
    (n : ℝ) ^ 2 ≤ μ ∧ μ ≤ 3 * (n : ℝ) ^ 2 - (n : ℝ) := by
  rw [nonzeroAbsSpectrum_def] at hμ
  obtain ⟨lam, ⟨hspec, hlam0⟩, rfl⟩ := hμ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff,
    ← Matrix.exists_mulVec_eq_zero_iff] at hspec
  obtain ⟨v, hv0, hLv⟩ := hspec
  have hLv_eq : (sudokuGraph n).lapMatrix ℝ *ᵥ v = lam • v := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at hLv
    exact hLv.symm
  let e := sudokuToFin4 n
  let M := Matrix.reindex e e ((sudokuGraph n).lapMatrix ℝ)
  let w : (Fin 4 → Fin n) → ℝ := v ∘ e.symm
  have hw0 : w ≠ 0 := fun h ↦ hv0 (funext fun u ↦ by
    have := congrFun h (e u); simpa [w] using this)
  have hMw : Matrix.toLin' M w = lam • w := by
    ext x
    have h1 := toLin'_reindex_sudokuGraph_apply M rfl w x
    have hcomp : w ∘ e = v := funext fun u ↦ by simp [w, e]
    rw [h1, hcomp, hLv_eq, Pi.smul_apply, smul_eq_mul]; rfl
  have hw_sum : ∑ S : Finset (Fin 4), subsetProj n 4 S w = w := by
    have h1 := DFunLike.congr_fun (sum_subsetProj_eq_one n 4) w
    have hid : (1 : ((Fin 4 → Fin n) → ℝ) →ₗ[ℝ] ((Fin 4 → Fin n) → ℝ)) w = w := rfl
    rw [LinearMap.sum_apply, hid] at h1
    exact h1
  have hex : ∃ S : Finset (Fin 4), subsetProj n 4 S w ≠ 0 := by
    by_contra hall; push Not at hall
    rw [Finset.sum_eq_zero fun S _ ↦ hall S] at hw_sum
    exact hw0 hw_sum.symm
  obtain ⟨S, hSw⟩ := hex
  have hcomm : Commute (Matrix.toLin' M) (subsetProj n 4 S) := by
    rw [toLin'_reindex_sudokuGraph (by omega)]
    have hc : ∀ i : Fin 4, Commute (coordAvgOp n 4 i) (subsetProj n 4 S) := fun i ↦ by
      rw [subsetProj_def]
      refine Commute.mul_right ?_ ?_
      · exact Finset.noncommProd_commute _ _ _ _ fun j _ ↦
          (commute_coordProjOp_coordAvgOp n 4 j i).symm
      · exact Finset.noncommProd_commute _ _ _ _ fun j _ ↦ commute_coordAvgOp n 4 i j
    refine Commute.add_left (Commute.sub_left (Commute.smul_left (Commute.one_left _) _)
      (Commute.smul_left (Commute.add_left (Commute.add_left ((hc 2).mul_left (hc 3))
        ((hc 1).mul_left (hc 3))) ((hc 0).mul_left (hc 2))) _))
      (Commute.smul_left (Commute.add_left (hc 3) (hc 2)) _)
  have heig_S : Matrix.toLin' M * subsetProj n 4 S =
      sudokuEigenvalue n S • subsetProj n 4 S := by
    rw [toLin'_reindex_sudokuGraph (by omega)]
    have h1 : (1 : ((Fin 4 → Fin n) → ℝ) →ₗ[ℝ] _) * subsetProj n 4 S = subsetProj n 4 S :=
      one_mul _
    have hc (i : Fin 4) := coordAvgOp_mul_subsetProj (m := 4) (by omega : 1 ≤ n) i S
    have hcc (i j : Fin 4) : coordAvgOp n 4 i * coordAvgOp n 4 j * subsetProj n 4 S =
        ((if i ∈ S then (0 : ℝ) else 1) * (if j ∈ S then (0 : ℝ) else 1)) •
          subsetProj n 4 S := by
      rw [mul_assoc, hc j, Algebra.mul_smul_comm, hc i, smul_smul, mul_comm]
    rw [add_mul, sub_mul, Algebra.smul_mul_assoc, h1, Algebra.smul_mul_assoc, add_mul, add_mul,
      hcc 2 3, hcc 1 3, hcc 0 2, Algebra.smul_mul_assoc, add_mul, hc 3, hc 2]
    refine LinearMap.ext fun g ↦ funext fun x ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sudokuEigenvalue]
    ring
  have hmul : (Matrix.toLin' M) (subsetProj n 4 S w) =
      sudokuEigenvalue n S • subsetProj n 4 S w :=
    DFunLike.congr_fun heig_S w
  have hcomm_w : (Matrix.toLin' M) (subsetProj n 4 S w) = lam • subsetProj n 4 S w := by
    have heq := DFunLike.congr_fun hcomm.eq w
    simp only [mul_apply_eq_comp] at heq
    rw [heq, hMw, map_smul]
  have hlam : lam = sudokuEigenvalue n S :=
    (smul_left_injective ℝ hSw) (hcomm_w.symm.trans hmul)
  have hSne : S ≠ ∅ := by
    intro hS; rw [hS, (sudokuEigenvalue_bounds hn ∅).1 rfl] at hlam
    exact hlam0 hlam
  have hbd := (sudokuEigenvalue_bounds hn S).2 hSne
  rw [← hlam] at hbd
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [abs_of_nonneg (by nlinarith [hbd.1])]
  exact hbd

private lemma toLin'_reindex_sudokuGraph_single {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 ∈ nonzeroAbsSpectrum ((sudokuGraph n).lapMatrix ℝ) ∧
    (3 * (n : ℝ) ^ 2 - (n : ℝ)) ∈ nonzeroAbsSpectrum ((sudokuGraph n).lapMatrix ℝ) := by
  let e := sudokuToFin4 n
  let f : Fin n → ℝ := fun k ↦ if k.val = 0 then 1 else if k.val = 1 then -1 else 0
  let v1 : (Fin 4 → Fin n) → ℝ := fun x ↦ f (x 0)
  let v2 : (Fin 4 → Fin n) → ℝ := fun x ↦ f (x 0) * f (x 3)
  let M := Matrix.reindex e e ((sudokuGraph n).lapMatrix ℝ)
  have havg_zero : ∀ (f : Fin n → ℝ) (i : Fin 4) (g : (Fin 4 → Fin n) → ℝ),
      (∀ x, g x = f (x i) * g (Function.update x i ⟨0, by omega⟩)) →
      (f ⟨0, by omega⟩ + f ⟨1, by omega⟩ = 0) →
      (∀ k : Fin n, 2 ≤ k.val → f k = 0) →
      coordAvgOp n 4 i g = 0 := by
    intro f i g hg h01 hrest
    ext x; simp only [coordAvgOp_apply, Pi.zero_apply, mul_eq_zero]; right
    let c₀ : Fin n := ⟨0, by omega⟩
    let c₁ : Fin n := ⟨1, by omega⟩
    have hc01 : c₀ ≠ c₁ := fun h ↦ by have := congrArg Fin.val h; simp [c₀, c₁] at this
    have hg' : ∀ c : Fin n, g (Function.update x i c) =
        f c * g (Function.update x i c₀) := fun c ↦ by
      have h := hg (Function.update x i c)
      simpa [Function.update_idem] using h
    rw [Finset.sum_congr rfl fun c _ ↦ hg' c, ← Finset.sum_mul]
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ c₀)
    have hc₁_mem : c₁ ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hc01.symm, Finset.mem_univ _⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase c₀) f hc₁_mem
    have hrest' : ∑ c ∈ (Finset.univ.erase c₀).erase c₁, f c = 0 :=
      Finset.sum_eq_zero fun c hc ↦ hrest c (by
        have hnc1 : c ≠ c₁ := (Finset.mem_erase.mp hc).1
        have hnc0 : c ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        have hv0 : c.val ≠ 0 := fun hv ↦ hnc0 (Fin.ext hv)
        have hv1 : c.val ≠ 1 := fun hv ↦ hnc1 (Fin.ext hv)
        omega)
    rw [← h1, ← h2, hrest', add_zero, h01, zero_mul]
  have havg_const : ∀ (i : Fin 4) (g : (Fin 4 → Fin n) → ℝ),
      (∀ x c, g (Function.update x i c) = g x) → coordAvgOp n 4 i g = g := by
    intro i g hc; ext x; simp only [coordAvgOp_apply, hc]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hf01 : f ⟨0, by omega⟩ + f ⟨1, by omega⟩ = 0 := by simp [f]
  have hf0 : f ⟨0, by omega⟩ = 1 := by simp [f]
  have hfrest : ∀ k : Fin n, 2 ≤ k.val → f k = 0 := fun k hk ↦ by
    dsimp [f]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  have hv1_0 : coordAvgOp n 4 0 v1 = 0 := havg_zero f 0 v1 (fun x ↦ by simp [v1, f]) hf01 hfrest
  have hv1_1 : coordAvgOp n 4 1 v1 = v1 := havg_const 1 v1 (fun _ _ ↦ by simp [v1])
  have hv1_2 : coordAvgOp n 4 2 v1 = v1 := havg_const 2 v1 (fun _ _ ↦ by simp [v1])
  have hv1_3 : coordAvgOp n 4 3 v1 = v1 := havg_const 3 v1 (fun _ _ ↦ by simp [v1])
  have hv2_0 : coordAvgOp n 4 0 v2 = 0 := havg_zero f 0 v2 (fun x ↦ by
    dsimp [v2]
    rw [Function.update_self, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), hf0, one_mul])
    hf01 hfrest
  have hv2_3 : coordAvgOp n 4 3 v2 = 0 := havg_zero f 3 v2 (fun x ↦ by
    dsimp [v2]
    rw [Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3), Function.update_self, hf0, mul_one,
      mul_comm])
    hf01 hfrest
  have hv2_1 : coordAvgOp n 4 1 v2 = v2 := havg_const 1 v2 (fun _ _ ↦ by simp [v2])
  have hv2_2 : coordAvgOp n 4 2 v2 = v2 := havg_const 2 v2 (fun _ _ ↦ by simp [v2])
  have hv1_eig : Matrix.toLin' M v1 = ((n : ℝ) ^ 2) • v1 := by
    rw [toLin'_reindex_sudokuGraph (by omega)]
    ext x
    have h23 : (coordAvgOp n 4 2 * coordAvgOp n 4 3) v1 = v1 := by
      simp [mul_apply_eq_comp, hv1_3, hv1_2]
    have h13 : (coordAvgOp n 4 1 * coordAvgOp n 4 3) v1 = v1 := by
      simp [mul_apply_eq_comp, hv1_3, hv1_1]
    have h02 : (coordAvgOp n 4 0 * coordAvgOp n 4 2) v1 = 0 := by
      simp [mul_apply_eq_comp, hv1_2, hv1_0]
    have h1v1 : (1 : ((Fin 4 → Fin n) → ℝ) →ₗ[ℝ] ((Fin 4 → Fin n) → ℝ)) v1 = v1 := rfl
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, h1v1, h23, h13,
      h02, hv1_3, hv1_2, add_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hv2_eig : Matrix.toLin' M v2 = (3 * (n : ℝ) ^ 2 - (n : ℝ)) • v2 := by
    rw [toLin'_reindex_sudokuGraph (by omega)]
    ext x
    have h23 : (coordAvgOp n 4 2 * coordAvgOp n 4 3) v2 = 0 := by
      simp [mul_apply_eq_comp, hv2_3]
    have h13 : (coordAvgOp n 4 1 * coordAvgOp n 4 3) v2 = 0 := by
      simp [mul_apply_eq_comp, hv2_3]
    have h02 : (coordAvgOp n 4 0 * coordAvgOp n 4 2) v2 = 0 := by
      simp [mul_apply_eq_comp, hv2_2, hv2_0]
    have h1v2 : (1 : ((Fin 4 → Fin n) → ℝ) →ₗ[ℝ] ((Fin 4 → Fin n) → ℝ)) v2 = v2 := rfl
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, h1v2, h23, h13,
      h02, hv2_3, hv2_2, add_zero, zero_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul]
    ring
  have hback : ∀ (w : (Fin 4 → Fin n) → ℝ) (μ : ℝ),
      w ≠ 0 → 0 < μ → Matrix.toLin' M w = μ • w →
      μ ∈ nonzeroAbsSpectrum ((sudokuGraph n).lapMatrix ℝ) := by
    intro w μ hw hμ_pos heig
    have hne : w ∘ e ≠ 0 := fun h ↦ hw (funext fun x ↦ by simpa [e] using congrFun h (e.symm x))
    have heigL : (sudokuGraph n).lapMatrix ℝ *ᵥ (w ∘ e) = μ • (w ∘ e) := by
      ext u
      have hx := congrFun heig (e u)
      have hlhs : (Matrix.toLin' M w) (e u) = ((sudokuGraph n).lapMatrix ℝ *ᵥ (w ∘ e)) u := by
        simpa [e] using toLin'_reindex_sudokuGraph_apply M rfl w (e u)
      rw [← hlhs]; exact hx
    have hspec : μ ∈ spectrum ℝ ((sudokuGraph n).lapMatrix ℝ) := by
      rw [← Matrix.spectrum_toLin']
      exact Module.End.HasEigenvalue.mem_spectrum (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_genEigenspace_one.mpr (by simpa [Matrix.toLin'_apply] using heigL), hne⟩)
    exact ⟨μ, ⟨hspec, hμ_pos.ne'⟩, abs_of_pos hμ_pos⟩
  have hv1_ne : v1 ≠ 0 := fun h ↦ by
    have := congrFun h (fun _ ↦ ⟨0, by omega⟩); simp [v1, f] at this
  have hv2_ne : v2 ≠ 0 := fun h ↦ by
    have := congrFun h (fun _ ↦ ⟨0, by omega⟩); simp [v2, f] at this
  have hpos1 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hpos2 : (0 : ℝ) < 3 * (n : ℝ) ^ 2 - (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  exact ⟨hback v1 _ hv1_ne hpos1 hv1_eig, hback v2 _ hv2_ne hpos2 hv2_eig⟩

/-- **Exact finite condition number of `sudokuGraph n`** (`2 ≤ n`):
$\kappa(L(\mathrm{Sudoku}(n))) = (3n - 1) / n$. -/
theorem finiteConditionNumber_lapMatrix_sudokuGraph_eq {n : ℕ} (hn : 2 ≤ n) :
    finiteConditionNumber ((sudokuGraph n).lapMatrix ℝ) = (3 * (n : ℝ) - 1) / (n : ℝ) := by
  obtain ⟨hlow, hhigh⟩ := toLin'_reindex_sudokuGraph_single hn
  rw [finiteConditionNumber_eq_div_of_bounds hlow hhigh
    (fun _ hx ↦ sudokuGraph_lapMatrix_eigenvalue_bounds hn hx)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- Constant condition-number bound `κ ≤ 3` for `sudokuGraph n` (`2 ≤ n`). -/
theorem finiteConditionNumber_lapMatrix_sudokuGraph_le {n : ℕ} (hn : 2 ≤ n) :
    finiteConditionNumber ((sudokuGraph n).lapMatrix ℝ) ≤ 3 := by
  rw [finiteConditionNumber_lapMatrix_sudokuGraph_eq hn]
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hnpos]
  linarith

/-- **Table II (`sudokuGraph`)**: unconditionally under standard Lean axioms, `sudokuGraph` offers
advantage for HHL, CKS(1)/AQC(1), and Dream QLS. -/
theorem sudokuGraph_advantage :
    let N := fun n : ℕ ↦ (systemSize ((sudokuGraph (n + 2)).lapMatrix ℝ) : ℝ)
    let s := fun n : ℕ ↦ (matrixSparsity ((sudokuGraph (n + 2)).lapMatrix ℝ) : ℝ)
    let κ := fun n : ℕ ↦ finiteConditionNumber ((sudokuGraph (n + 2)).lapMatrix ℝ)
    HasHhlAdvantage N s κ ∧ HasCksOneAdvantage N s κ ∧ HasDreamQlsAdvantage N s κ :=
  sudokuGraph_hasHhlAdvantage_of_polylog (C := 3) 0 (by norm_num)
    (Eventually.of_forall fun n ↦ by
      rw [pow_zero, mul_one]
      exact finiteConditionNumber_lapMatrix_sudokuGraph_le (by omega))

end SudokuSpectrum

end Papers.arxiv_2509_00913

end
