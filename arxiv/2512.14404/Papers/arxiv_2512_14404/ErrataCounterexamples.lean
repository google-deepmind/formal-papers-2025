module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangjun Cho, Fabio V. G. Amaral, Andrei A.
   Klishin, Cassio M. Oishi, Steven L. Brunton, "From STLS to Projection-based Dictionary
   Selection in Sparse Regression for System Identification", arXiv:2512.14404 (v1),
   https://arxiv.org/abs/2512.14404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14404.Alignment
public import Papers.arxiv_2512_14404.TrajectoryRecovery

/-!
# Errata Counterexamples for `arXiv:2512.14404v1`

Formal counterexamples refuting the literal compiled statements with mathematical discrepancies in
`arxiv_main.tex` (`arXiv:2512.14404v1`) under all standing and local hypotheses of the paper
(full column rank, unit-norm columns, nonzero target `y`), with zero `sorry`s and standard Lean
axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `counterexample_kaszas_haller_literal`: refutes the literal `L²` Kaszás–Haller bound
  Eq. `(B.1)` in Appendix B (`‖xε t - x0 t‖ ≤ ε * (∫ Λ_s^t + δ) * ‖g(x0)‖_{L²}`).
* `counterexample_szedmak_swapped_inclusion`: refutes the swapped subspace-inclusion direction
  in Appendix C (Lemma 4 / Szedmák Theorem 8).
* `counterexample_score_strict_ineq`: refutes the strict inequality Eq. `(3.3)`.
* `counterexample_ideal_erase_rhs_typo`: refutes the ideal-case erasure formula missing the
  index deletion on the right-hand projection.
* `counterexample_prop3_literal`: refutes literal Proposition 3 (`Eq. (4.3)` with `ℓ` instead of
  `√ℓ`) on an explicit `4 × 4` upper-triangular unit-column dictionary.
* `counterexample_thm1_literal_disjoint_sets`: refutes the literal `J^{k-1} = A_{n-k}` equality
  in Theorem 1 even when both repaired Proposition 3 and Eq. `(4.4)` hold (`J 0` and `A 1` are
  disjoint).
* `counterexample_thm1_literal_remark_and_stepcount`: refutes the literal `k`-step remark
  `{j 0, ..., j (k - 1)} = [n] \ S⁰` and `k`-step equality `J^{k-1} = A_{n-k}` when `k < n - k`.
* `counterexample_thm1_literal_2k_minus_1`: refutes the literal `(2k - 1)` gap condition in
  Eq. `(4.4)` even for the repaired step count `n - k` and repaired conclusion `J^{n - k - 1} = S⁰`.

## Source correspondence

* Appendix B (Eq. `(B.1)`, lines 1156–1157): `counterexample_kaszas_haller_literal`.
* Appendix C (lines 1201–1204): `counterexample_szedmak_swapped_inclusion`.
* Section 3.1 (Eq. `(3.3)`, lines 489–491): `counterexample_score_strict_ineq`.
* Section 4.2 (lines 661–662): `counterexample_ideal_erase_rhs_typo`.
* Section 4.3 (Proposition 3, Eq. `(4.3)`, lines 689–702): `counterexample_prop3_literal`.
* Section 4.3 (Theorem 1, Eq. `(4.4)`, Remark, lines 708–718):
  `counterexample_thm1_literal_disjoint_sets`,
  `counterexample_thm1_literal_remark_and_stepcount`,
  `counterexample_thm1_literal_2k_minus_1`.
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2512_14404

section Helpers

private lemma one_fullColumnRank (n : Type*) [Fintype n] [DecidableEq n] :
    FullColumnRank (1 : Matrix n n ℝ) := by
  rw [fullColumnRank_iff]
  intro x y h
  simpa using h

private lemma one_colVec_orthonormal (n : Type*) [Fintype n] [DecidableEq n] :
    Orthonormal ℝ (colVec (1 : Matrix n n ℝ)) := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, colVec_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  · intro b _ hbi
    simp [hbi]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma one_colVec_norm (n : Type*) [Fintype n] [DecidableEq n] (j : n) :
    ‖colVec (1 : Matrix n n ℝ) j‖ = 1 :=
  (one_colVec_orthonormal n).1 j

private lemma toEuclideanLin_toLp_eq_sum_aux {m n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix m n ℝ) (c : n → ℝ) :
    D.toEuclideanLin (WithLp.toLp 2 c) = ∑ i : n, c i • colVec D i := by
  ext r
  rw [toEuclideanLin_toLp, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  have hmap := map_sum (WithLp.linearEquiv 2 ℝ (m → ℝ)) (fun i ↦ c i • colVec D i) Finset.univ
  have hvec : (∑ i : n, c i • colVec D i).ofLp r = ∑ i : n, c i * D r i := by
    calc (∑ i : n, c i • colVec D i).ofLp r
        = (WithLp.linearEquiv 2 ℝ (m → ℝ)) (∑ i : n, c i • colVec D i) r := rfl
      _ = (∑ i : n, (WithLp.linearEquiv 2 ℝ (m → ℝ)) (c i • colVec D i)) r :=
          congr_fun hmap r
      _ = ∑ i : n, c i * D r i := by simp [WithLp.linearEquiv, colVec_apply]
  rw [hvec]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma toLp_subDict_mulVec_eq_sum_aux {m n : Type*} (D : Matrix m n ℝ) (S : Finset n)
    (x : ↥S → ℝ) :
    WithLp.toLp 2 (subDict D S *ᵥ x) = ∑ i : ↥S, x i • colVec D i.1 := by
  ext r
  rw [PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  have hmap := map_sum (WithLp.linearEquiv 2 ℝ (m → ℝ)) (fun i : ↥S ↦ x i • colVec D i.1)
    Finset.univ
  have hvec : (∑ i : ↥S, x i • colVec D i.1).ofLp r = ∑ i : ↥S, x i * D r i.1 := by
    calc (∑ i : ↥S, x i • colVec D i.1).ofLp r
        = (WithLp.linearEquiv 2 ℝ (m → ℝ)) (∑ i : ↥S, x i • colVec D i.1) r := rfl
      _ = (∑ i : ↥S, (WithLp.linearEquiv 2 ℝ (m → ℝ)) (x i • colVec D i.1)) r :=
          congr_fun hmap r
      _ = ∑ i : ↥S, x i * D r i.1 := by simp [WithLp.linearEquiv, colVec_apply]
  rw [hvec]
  simp only [subDict_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma one_toEuclideanLin_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) :
    v = ∑ j : n, v j • colVec (1 : Matrix n n ℝ) j := by
  have h1 : (1 : Matrix n n ℝ).toEuclideanLin v = v := by
    ext i
    simp [Matrix.toEuclideanLin]
  calc v = (1 : Matrix n n ℝ).toEuclideanLin (WithLp.toLp 2 v.ofLp) := h1.symm
    _ = ∑ j : n, v j • colVec (1 : Matrix n n ℝ) j :=
        toEuclideanLin_toLp_eq_sum_aux (1 : Matrix n n ℝ) v.ofLp

private lemma one_fullProj_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) :
    fullProj (1 : Matrix n n ℝ) v = v := by
  rw [fullProj_def, Submodule.starProjection_eq_self_iff, Matrix.mem_colSubspace_iff]
  exact ⟨v.ofLp, by simp [Matrix.one_mulVec]⟩

private lemma one_dictProj_apply {n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset n) (v : EuclideanSpace ℝ n) :
    dictProj (1 : Matrix n n ℝ) S v = ∑ j ∈ S, v j • colVec (1 : Matrix n n ℝ) j := by
  rw [dictProj_def]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [colSubspace_subDict_eq_span]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · intro w hw
    rw [colSubspace_subDict_eq_span] at hw
    refine Submodule.span_induction
      (p := fun z _ ↦ ⟪v - ∑ j ∈ S, v j • colVec (1 : Matrix n n ℝ) j, z⟫_ℝ = 0)
      ?_ (inner_zero_right _)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun a _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
    rintro _ ⟨i, hi, rfl⟩
    have horth := one_colVec_orthonormal n
    have hvi : ⟪v, colVec (1 : Matrix n n ℝ) i⟫_ℝ = v i := by
      conv_lhs => rw [one_toEuclideanLin_eq_sum v]
      rw [sum_inner, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, horth.1 i, one_pow, mul_one]
      · intro j _ hji
        rw [real_inner_smul_left, horth.inner_eq_zero hji, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ i))
    have hsumi : ⟪∑ j ∈ S, v j • colVec (1 : Matrix n n ℝ) j,
        colVec (1 : Matrix n n ℝ) i⟫_ℝ = v i := by
      rw [sum_inner, Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, horth.1 i, one_pow, mul_one]
      · intro j _ hji
        rw [real_inner_smul_left, horth.inner_eq_zero hji, mul_zero]
      · intro hnot
        exact False.elim (hnot hi)
    rw [inner_sub_left, hvi, hsumi, sub_self]

private lemma one_projDiff_apply {n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset n) (v : EuclideanSpace ℝ n) :
    (fullProj (1 : Matrix n n ℝ) - dictProj (1 : Matrix n n ℝ) (Finset.univ \ S)) v =
      ∑ j ∈ S, v j • colVec (1 : Matrix n n ℝ) j := by
  rw [sub_apply, one_fullProj_apply, one_dictProj_apply]
  have hpart := (Finset.sum_sdiff (Finset.subset_univ S)
    (f := fun j : n ↦ v j • colVec (1 : Matrix n n ℝ) j)).symm
  rw [← one_toEuclideanLin_eq_sum v] at hpart
  exact sub_eq_of_eq_add' hpart

private lemma norm_sq_sum_one_colVec {n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset n) (a : n → ℝ) :
    ‖∑ j ∈ S, a j • colVec (1 : Matrix n n ℝ) j‖ ^ 2 = ∑ j ∈ S, a j ^ 2 := by
  have horth := one_colVec_orthonormal n
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [real_inner_smul_left, inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, horth.1 i]
    ring
  · intro j _ hji
    rw [real_inner_smul_right, horth.inner_eq_zero hji.symm, mul_zero]
  · intro hnot
    exact False.elim (hnot hi)

private lemma one_norm_projDiff_sq {n : Type*} [Fintype n] [DecidableEq n]
    (S : Finset n) (v : EuclideanSpace ℝ n) :
    ‖(fullProj (1 : Matrix n n ℝ) - dictProj (1 : Matrix n n ℝ) (Finset.univ \ S)) v‖ ^ 2 =
      ∑ j ∈ S, v j ^ 2 := by
  rw [one_projDiff_apply, norm_sq_sum_one_colVec]

private lemma dictProj_zero_of_orth {m n : Type*} [Fintype m]
    (D : Matrix m n ℝ) (S : Finset n) (v : EuclideanSpace ℝ m)
    (h : ∀ j ∈ S, ⟪v, colVec D j⟫_ℝ = 0) :
    dictProj D S v = 0 := by
  rw [dictProj_def]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
  intro w hw
  rw [sub_zero]
  rw [colSubspace_subDict_eq_span] at hw
  refine Submodule.span_induction (p := fun z _ ↦ ⟪v, z⟫_ℝ = 0)
    ?_ (inner_zero_right _)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun a _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
  rintro _ ⟨j, hj, rfl⟩
  exact h j hj

private lemma dictProj_singleton_eq {m n : Type*} [Fintype m]
    (D : Matrix m n ℝ) (u : n) (v : EuclideanSpace ℝ m) (a : ℝ)
    (hu : ⟪v - a • colVec D u, colVec D u⟫_ℝ = 0) :
    dictProj D {u} v = a • colVec D u := by
  rw [dictProj_def]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [colSubspace_subDict_eq_span]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, Finset.mem_singleton_self u, rfl⟩)
  · intro w hw
    rw [colSubspace_subDict_eq_span] at hw
    refine Submodule.span_induction
      (p := fun z _ ↦ ⟪v - a • colVec D u, z⟫_ℝ = 0)
      ?_ (inner_zero_right _)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun t _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hw
    rintro _ ⟨j, hj, rfl⟩
    rw [Finset.mem_singleton.mp hj]
    exact hu

private lemma dictProj_pair_eq {m n : Type*} [Fintype m] [DecidableEq n]
    (D : Matrix m n ℝ) (u w : n) (v : EuclideanSpace ℝ m) (a b : ℝ)
    (hu : ⟪v - (a • colVec D u + b • colVec D w), colVec D u⟫_ℝ = 0)
    (hw : ⟪v - (a • colVec D u + b • colVec D w), colVec D w⟫_ℝ = 0) :
    dictProj D {u, w} v = a • colVec D u + b • colVec D w := by
  rw [dictProj_def]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [colSubspace_subDict_eq_span]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, by simp, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, by simp, rfl⟩))
  · intro z hz
    rw [colSubspace_subDict_eq_span] at hz
    refine Submodule.span_induction
      (p := fun q _ ↦ ⟪v - (a • colVec D u + b • colVec D w), q⟫_ℝ = 0)
      ?_ (inner_zero_right _)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun t _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero]) hz
    rintro _ ⟨j, hj, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hu
    · exact hw

end Helpers

section SzedmakAndScoreAndIdeal

/-- Counterexample to the swapped subspace-inclusion direction in Appendix C
(Lemma 4 / Szedmák Theorem 8, `arxiv_main.tex:1202–1204`): exhibits subspaces
`U ≤ V` with `U ≠ ⊥` and `U ≠ V` in `EuclideanSpace ℝ (Fin 2)` such that
`U.starProjection - V.starProjection` is not idempotent. -/
theorem counterexample_szedmak_swapped_inclusion :
    ∃ U V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      U ≤ V ∧ U ≠ ⊥ ∧ U ≠ V ∧ ¬ IsIdempotentElem (U.starProjection - V.starProjection) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
  have he0_ne : e₀ ≠ 0 := by
    intro h0
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [e₀] at this
  have hU_ne_bot : U ≠ ⊥ := by
    intro hbot
    have hmem : e₀ ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
      hbot ▸ Submodule.mem_span_singleton_self e₀
    exact he0_ne ((Submodule.mem_bot ℝ).mp hmem)
  have he1_not_U : e₁ ∉ U := by
    intro hmem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ha
    simp [e₀, e₁] at h1
  have hU_ne_V : U ≠ V := by
    intro heq
    exact he1_not_U (heq ▸ Submodule.mem_top)
  have hnot_idem : ¬ IsIdempotentElem (U.starProjection - V.starProjection) := by
    rw [starProjection_sub_isIdempotentElem_iff]
    intro hle
    exact he1_not_U (hle Submodule.mem_top)
  exact ⟨U, V, le_top, hU_ne_bot, hU_ne_V, hnot_idem⟩

/-- Counterexample to the strict inequality Eq. `(3.3)` (`arxiv_main.tex:490`):
on the normalized full-column-rank dictionary `D = 1` in `Fin 2`, with `y = e₀`, `S = Finset.univ`
(`S.card = 2`), and `i = 0 ∈ S`, we have `itemScore D i y = dictScore D S y`. -/
theorem counterexample_score_strict_ineq :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 2))
      (S : Finset (Fin 2)) (i : Fin 2),
      FullColumnRank D ∧ (∀ j, ‖colVec D j‖ = 1) ∧ y ≠ 0 ∧ i ∈ S ∧ 2 ≤ S.card ∧
        itemScore D i y = dictScore D S y ∧ ¬ (itemScore D i y < dictScore D S y) := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := 1
  let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let S : Finset (Fin 2) := Finset.univ
  have hy_ne : y ≠ 0 := by
    intro h0
    have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [y] at this
  have hitem : ‖(fullProj D - dictProj D (Finset.univ \ {0})) y‖ ^ 2 = 1 := by
    rw [one_norm_projDiff_sq, Finset.sum_singleton]
    simp [y]
  have hdict : ‖(fullProj D - dictProj D (Finset.univ \ S)) y‖ ^ 2 = 1 := by
    rw [one_norm_projDiff_sq, Fin.sum_univ_two]
    simp [y]
  have hnorm_eq : ‖(fullProj D - dictProj D (Finset.univ \ {0})) y‖ =
      ‖(fullProj D - dictProj D (Finset.univ \ S)) y‖ := by
    nlinarith [norm_nonneg ((fullProj D - dictProj D (Finset.univ \ {0})) y),
      norm_nonneg ((fullProj D - dictProj D (Finset.univ \ S)) y)]
  have heq : itemScore D 0 y = dictScore D S y := by
    rw [itemScore_def, dictScore_def, dictScore_def, hnorm_eq]
  exact ⟨D, y, S, 0, one_fullColumnRank (Fin 2), one_colVec_norm (Fin 2), hy_ne,
    Finset.mem_univ 0, by decide, heq, not_lt_of_ge heq.symm.le⟩

/-- Counterexample to the ideal-case erasure formula (`arxiv_main.tex:661–662`) where the right-hand
projection omits `\ {d_{i₀}}`: on `D = 1` in `Fin 2`, `S_sub = {0}`, `c = ![1, 0]`, `i₀ = 0`, and
`y = colVec D 0`, the left-hand side equals `1` while the literal right-hand side equals `0`. -/
theorem counterexample_ideal_erase_rhs_typo :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (S_sub : Finset (Fin 2))
      (c : Fin 2 → ℝ) (y : EuclideanSpace ℝ (Fin 2)) (i₀ : Fin 2),
      FullColumnRank D ∧ (∀ j, ‖colVec D j‖ = 1) ∧ i₀ ∈ S_sub ∧ c i₀ ≠ 0 ∧
        (∀ j ∈ S_sub, c j ≠ 0) ∧ S_sub.card < 2 ∧
        y = ∑ j ∈ S_sub, c j • colVec D j ∧
        ‖(fullProj D - dictProj D (S_sub \ {i₀})) y‖ = 1 ∧
        |c i₀| * ‖colVec D i₀ - dictProj D S_sub (colVec D i₀)‖ = 0 ∧
        ‖(fullProj D - dictProj D (S_sub \ {i₀})) y‖ ≠
          |c i₀| * ‖colVec D i₀ - dictProj D S_sub (colVec D i₀)‖ := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S_sub : Finset (Fin 2) := {0}
  let c : Fin 2 → ℝ := ![1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := colVec D 0
  have hlhs : ‖(fullProj D - dictProj D (S_sub \ {0})) y‖ = 1 := by
    have hs : S_sub \ {0} = ∅ := by decide
    rw [hs, dictProj_empty, sub_zero, one_fullProj_apply]
    exact one_colVec_norm (Fin 2) 0
  have hrhs : |c 0| * ‖colVec D 0 - dictProj D S_sub (colVec D 0)‖ = 0 := by
    have hfix : dictProj D S_sub (colVec D 0) = colVec D 0 := by
      rw [dictProj_def, Submodule.starProjection_eq_self_iff, colSubspace_subDict_eq_span]
      exact Submodule.subset_span ⟨0, Finset.mem_singleton_self 0, rfl⟩
    rw [hfix, sub_self, norm_zero, mul_zero]
  refine ⟨D, S_sub, c, y, 0, one_fullColumnRank (Fin 2), one_colVec_norm (Fin 2),
    Finset.mem_singleton_self 0, by norm_num [c], fun j hj ↦ ?_, by decide, ?_, hlhs, hrhs, ?_⟩
  · rw [Finset.mem_singleton.mp hj]
    norm_num [c]
  · simp [S_sub, c, y]
  · rw [hlhs, hrhs]
    norm_num

end SzedmakAndScoreAndIdeal

section PropThreeCounterexample

private def prop3D : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 3 / 5, 0], ![0, 1, 0, -4 / 9], ![0, 0, 4 / 5, 8 / 9], ![0, 0, 0, 1 / 9]]

private def prop3C : Fin 4 → ℝ := ![1, 1, 1 / 5, 1 / 5]

private def prop3S₀ : Finset (Fin 4) := {0, 1}

private def prop3Y : EuclideanSpace ℝ (Fin 4) := prop3D.toEuclideanLin (WithLp.toLp 2 prop3C)

private lemma prop3D_fullColumnRank : FullColumnRank prop3D := by
  rw [fullColumnRank_iff]
  intro x z hxz
  have hsub : prop3D *ᵥ (x - z) = 0 := by
    rw [Matrix.mulVec_sub, hxz, sub_self]
  have h0 := congr_fun hsub 0
  have h1 := congr_fun hsub 1
  have h2 := congr_fun hsub 2
  have h3 := congr_fun hsub 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, prop3D, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
    Pi.sub_apply] at h0 h1 h2 h3
  have hx3 : x 3 - z 3 = 0 := by linarith
  have hx2 : x 2 - z 2 = 0 := by linarith
  have hx1 : x 1 - z 1 = 0 := by linarith
  have hx0 : x 0 - z 0 = 0 := by linarith
  ext i
  match i with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith
  | 3 => linarith

private lemma prop3D_col_norm (i : Fin 4) : ‖colVec prop3D i‖ = 1 := by
  have hsq : ‖colVec prop3D i‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, colVec_apply, Fin.sum_univ_four]
    fin_cases i <;> simp [prop3D, Matrix.of_apply] <;> norm_num
  nlinarith [norm_nonneg (colVec prop3D i)]

private lemma prop3D_dictProj_23_w :
    dictProj prop3D {2, 3} (colVec prop3D 0 + colVec prop3D 1) =
      (265 / 143 : ℝ) • colVec prop3D 2 + (-252 / 143 : ℝ) • colVec prop3D 3 := by
  apply dictProj_pair_eq
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, colVec_apply, Fin.sum_univ_four, prop3D, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, colVec_apply, Fin.sum_univ_four, prop3D, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

private lemma prop3D_dictProj_23_y :
    dictProj prop3D {2, 3} prop3Y =
      (1468 / 715 : ℝ) • colVec prop3D 2 + (-1117 / 715 : ℝ) • colVec prop3D 3 := by
  apply dictProj_pair_eq
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, colVec_apply, Fin.sum_univ_four, prop3Y,
      toEuclideanLin_toLp, Matrix.mulVec, dotProduct, prop3C, prop3D,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, colVec_apply, Fin.sum_univ_four, prop3Y,
      toEuclideanLin_toLp, Matrix.mulVec, dotProduct, prop3C, prop3D,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

private lemma prop3D_dictProj_01_y :
    dictProj prop3D {0, 1} prop3Y =
      (28 / 25 : ℝ) • colVec prop3D 0 + (41 / 45 : ℝ) • colVec prop3D 1 := by
  apply dictProj_pair_eq
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, colVec_apply, Fin.sum_univ_four, prop3Y,
      toEuclideanLin_toLp, Matrix.mulVec, dotProduct, prop3C, prop3D,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, colVec_apply, Fin.sum_univ_four, prop3Y,
      toEuclideanLin_toLp, Matrix.mulVec, dotProduct, prop3C, prop3D,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num

private lemma prop3D_dictProj_13_0 : dictProj prop3D {1, 3} (colVec prop3D 0) = 0 := by
  apply dictProj_zero_of_orth
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl <;>
    · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, colVec_apply,
        Fin.sum_univ_four, prop3D, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num

private lemma prop3D_dictProj_02_1 : dictProj prop3D {0, 2} (colVec prop3D 1) = 0 := by
  apply dictProj_zero_of_orth
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl <;>
    · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, colVec_apply,
        Fin.sum_univ_four, prop3D, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num

private lemma prop3D_dictProj_12_0 :
    dictProj prop3D {1, 2} (colVec prop3D 0) = (3 / 5 : ℝ) • colVec prop3D 2 := by
  simpa using dictProj_pair_eq prop3D 1 2 (colVec prop3D 0) 0 (3 / 5)
    (by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, colVec_apply, Fin.sum_univ_four, prop3D, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num)
    (by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, colVec_apply, Fin.sum_univ_four, prop3D, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num)

private lemma prop3D_dictProj_03_1 :
    dictProj prop3D {0, 3} (colVec prop3D 1) = (-4 / 9 : ℝ) • colVec prop3D 3 := by
  simpa using dictProj_pair_eq prop3D 0 3 (colVec prop3D 1) 0 (-4 / 9)
    (by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, colVec_apply, Fin.sum_univ_four, prop3D, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num)
    (by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, colVec_apply, Fin.sum_univ_four, prop3D, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num)

/-- Counterexample to literal Proposition 3 (Eq. `(4.3)` with `ℓ` in place of
`√ℓ`, `arxiv_main.tex:689–702`): on the `4 × 4` unit-column full-column-rank dictionary `prop3D`
with `S₀ = {0, 1}` (`k = 2`), `c = ![1, 1, 1/5, 1/5]`, `λ₁ = 1`, `λ₂ = 1/5`, and `ε = 0`,
the literal strict Eq. `(4.3)` holds for every `2`-element `T` with `1 ≤ |T ∩ S₀|`, yet
`dictScore prop3D {0, 1} prop3Y < dictScore prop3D (univ \ S₀) prop3Y`, so `univ \ S₀` is not
an ESR removal set and `D₂ ≠ S₀`. -/
theorem counterexample_prop3_literal :
    ∃ (D : Matrix (Fin 4) (Fin 4) ℝ) (y e : EuclideanSpace ℝ (Fin 4))
      (c : Fin 4 → ℝ) (S₀ : Finset (Fin 4)) (lam1 lam2 ε : ℝ),
      FullColumnRank D ∧
      (∀ i : Fin 4, ‖colVec D i‖ = 1) ∧
      0 < lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ ε ∧
      fullProj D y = D.toEuclideanLin (WithLp.toLp 2 c) ∧
      y = fullProj D y + e ∧
      ‖e‖ ≤ ε ∧
      S₀.card = 2 ∧ (2 : ℕ) < Fintype.card (Fin 4) ∧
      (∀ i, i ∈ S₀ ↔ lam1 ≤ |c i|) ∧
      (∀ i, i ∉ S₀ ↔ |c i| ≤ lam2) ∧
      (∀ T : Finset (Fin 4), T.card = Fintype.card (Fin 4) - 2 → 1 ≤ (T ∩ S₀).card →
        (2 * (Fintype.card (Fin 4) - 2) - (T ∩ S₀).card : ℝ) * lam2 + 2 * ε <
          ((T ∩ S₀).card : ℝ) *
            Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀)
              (fun i : ↥(T ∩ S₀) ↦ c i.1)) * lam1) ∧
      dictScore D ({0, 1} : Finset (Fin 4)) y < dictScore D (Finset.univ \ S₀) y ∧
      ¬ IsEsrRemovalSet D y (Fintype.card (Fin 4) - 2) (Finset.univ \ S₀) ∧
      ∀ A : Finset (Fin 4), IsEsrRemovalSet D y (Fintype.card (Fin 4) - 2) A →
        Finset.univ \ A ≠ S₀ := by
  have hy_full : fullProj prop3D prop3Y = prop3Y := by
    rw [fullProj_def, Submodule.starProjection_eq_self_iff, Matrix.mem_colSubspace_iff]
    exact ⟨prop3C, by simp [prop3Y]⟩
  have hy_ne : prop3Y ≠ 0 := by
    intro h0
    have h3 := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) h0
    simp only [prop3Y, toEuclideanLin_toLp, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, prop3D, prop3C, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply] at h3
    norm_num at h3
  have hscore_lt :
      dictScore prop3D ({0, 1} : Finset (Fin 4)) prop3Y <
        dictScore prop3D (Finset.univ \ prop3S₀) prop3Y := by
    have hcomp1 : (Finset.univ \ ({0, 1} : Finset (Fin 4))) = {2, 3} := by decide
    have hcomp2 : Finset.univ \ (Finset.univ \ prop3S₀) = ({0, 1} : Finset (Fin 4)) := by decide
    have hn1_sq : ‖(fullProj prop3D - dictProj prop3D {2, 3}) prop3Y‖ ^ 2 = 15 / 143 := by
      rw [sub_apply, hy_full, prop3D_dictProj_23_y, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, colVec_apply, Fin.sum_univ_four, prop3Y, toEuclideanLin_toLp,
        Matrix.mulVec, dotProduct, prop3C, prop3D, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hn2_sq : ‖(fullProj prop3D - dictProj prop3D {0, 1}) prop3Y‖ ^ 2 = 5801 / 50625 := by
      rw [sub_apply, hy_full, prop3D_dictProj_01_y, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, colVec_apply, Fin.sum_univ_four, prop3Y, toEuclideanLin_toLp,
        Matrix.mulVec, dotProduct, prop3C, prop3D, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hn_lt : ‖(fullProj prop3D - dictProj prop3D {2, 3}) prop3Y‖ <
        ‖(fullProj prop3D - dictProj prop3D {0, 1}) prop3Y‖ := by
      nlinarith [norm_nonneg ((fullProj prop3D - dictProj prop3D {2, 3}) prop3Y),
        norm_nonneg ((fullProj prop3D - dictProj prop3D {0, 1}) prop3Y)]
    rw [dictScore_def, dictScore_def, hcomp1, hcomp2]
    exact div_lt_div_of_pos_right hn_lt (norm_pos_iff.mpr hy_ne)
  have hnot_esr : ¬ IsEsrRemovalSet prop3D prop3Y (Fintype.card (Fin 4) - 2)
      (Finset.univ \ prop3S₀) := by
    intro hA
    rw [isEsrRemovalSet_def] at hA
    exact (not_le_of_gt hscore_lt) (hA.2 {0, 1} rfl)
  refine ⟨prop3D, prop3Y, 0, prop3C, prop3S₀, 1, 1 / 5, 0, prop3D_fullColumnRank,
    prop3D_col_norm, by norm_num, by norm_num, le_rfl, hy_full, by rw [hy_full, add_zero],
    by simp, by decide, by decide, ?_, ?_, ?_, hscore_lt, hnot_esr, ?_⟩
  · intro i
    fin_cases i <;> simp [prop3S₀, prop3C] <;> norm_num
  · intro i
    fin_cases i <;> simp [prop3S₀, prop3C] <;> norm_num
  · intro T hTc hTint
    have hcases :
        T = {0, 1} ∨ T = {0, 2} ∨ T = {0, 3} ∨ T = {1, 2} ∨ T = {1, 3} := by
      revert T
      decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have hℓ : (({0, 1} : Finset (Fin 4)) ∩ prop3S₀).card = 2 := by decide
      have hcomp : (Finset.univ \ ({0, 1} : Finset (Fin 4))) = {2, 3} := by decide
      let x : ↥(({0, 1} : Finset (Fin 4)) ∩ prop3S₀) → ℝ := fun i ↦ prop3C i.1
      have hw : WithLp.toLp 2 (subDict prop3D ({0, 1} ∩ prop3S₀) *ᵥ x) =
          colVec prop3D 0 + colVec prop3D 1 := by
        rw [toLp_subDict_mulVec_eq_sum_aux]
        have huniv : (Finset.univ : Finset ↥(({0, 1} : Finset (Fin 4)) ∩ prop3S₀)) =
            {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
        rw [huniv, Finset.sum_pair (by decide)]
        simp [x, prop3C]
      have hquad : x ⬝ᵥ (projectedGram prop3D {0, 1} prop3S₀ *ᵥ x) = 15 / 143 := by
        rw [← norm_sq_orth_subDict_eq_dotProduct_projectedGram, hw, hcomp, prop3D_dictProj_23_w,
          PiLp.norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, colVec_apply, Fin.sum_univ_four, prop3D, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      have hden : x ⬝ᵥ x = 2 := by
        have huniv : (Finset.univ : Finset ↥(({0, 1} : Finset (Fin 4)) ∩ prop3S₀)) =
            {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
        rw [dotProduct, huniv, Finset.sum_pair (by decide)]
        simp [x, prop3C]
        norm_num
      have hR : Matrix.rayleighQuotient (projectedGram prop3D {0, 1} prop3S₀) x = 15 / 286 := by
        rw [Matrix.rayleighQuotient_def, hquad, hden]
        norm_num
      rw [Fintype.card_fin, hℓ]
      change (2 * (4 - 2) - 2 : ℝ) * (1 / 5) + 2 * 0 <
        2 * Real.sqrt (Matrix.rayleighQuotient (projectedGram prop3D {0, 1} prop3S₀) x) * 1
      rw [hR]
      have hsq : (1 / 5 : ℝ) < Real.sqrt (15 / 286) :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      linarith
    · have hℓ : (({0, 2} : Finset (Fin 4)) ∩ prop3S₀).card = 1 := by decide
      have hcomp : (Finset.univ \ ({0, 2} : Finset (Fin 4))) = {1, 3} := by decide
      let x : ↥(({0, 2} : Finset (Fin 4)) ∩ prop3S₀) → ℝ := fun i ↦ prop3C i.1
      have hw : WithLp.toLp 2 (subDict prop3D ({0, 2} ∩ prop3S₀) *ᵥ x) = colVec prop3D 0 := by
        rw [toLp_subDict_mulVec_eq_sum_aux]
        have huniv : (Finset.univ : Finset ↥(({0, 2} : Finset (Fin 4)) ∩ prop3S₀)) =
            {⟨0, by decide⟩} := by decide
        rw [huniv, Finset.sum_singleton]
        simp [x, prop3C]
      have hquad : x ⬝ᵥ (projectedGram prop3D {0, 2} prop3S₀ *ᵥ x) = 1 := by
        rw [← norm_sq_orth_subDict_eq_dotProduct_projectedGram, hw, hcomp, prop3D_dictProj_13_0,
          sub_zero, prop3D_col_norm 0, one_pow]
      have hden : x ⬝ᵥ x = 1 := by
        have huniv : (Finset.univ : Finset ↥(({0, 2} : Finset (Fin 4)) ∩ prop3S₀)) =
            {⟨0, by decide⟩} := by decide
        rw [dotProduct, huniv, Finset.sum_singleton]
        simp [x, prop3C]
      have hR : Matrix.rayleighQuotient (projectedGram prop3D {0, 2} prop3S₀) x = 1 := by
        rw [Matrix.rayleighQuotient_def, hquad, hden, div_one]
      rw [Fintype.card_fin, hℓ, hR, Real.sqrt_one]
      norm_num
    · have hℓ : (({0, 3} : Finset (Fin 4)) ∩ prop3S₀).card = 1 := by decide
      have hcomp : (Finset.univ \ ({0, 3} : Finset (Fin 4))) = {1, 2} := by decide
      let x : ↥(({0, 3} : Finset (Fin 4)) ∩ prop3S₀) → ℝ := fun i ↦ prop3C i.1
      have hw : WithLp.toLp 2 (subDict prop3D ({0, 3} ∩ prop3S₀) *ᵥ x) = colVec prop3D 0 := by
        rw [toLp_subDict_mulVec_eq_sum_aux]
        have huniv : (Finset.univ : Finset ↥(({0, 3} : Finset (Fin 4)) ∩ prop3S₀)) =
            {⟨0, by decide⟩} := by decide
        rw [huniv, Finset.sum_singleton]
        simp [x, prop3C]
      have hquad : x ⬝ᵥ (projectedGram prop3D {0, 3} prop3S₀ *ᵥ x) = 16 / 25 := by
        rw [← norm_sq_orth_subDict_eq_dotProduct_projectedGram, hw, hcomp, prop3D_dictProj_12_0,
          PiLp.norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          colVec_apply, Fin.sum_univ_four, prop3D, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      have hden : x ⬝ᵥ x = 1 := by
        have huniv : (Finset.univ : Finset ↥(({0, 3} : Finset (Fin 4)) ∩ prop3S₀)) =
            {⟨0, by decide⟩} := by decide
        rw [dotProduct, huniv, Finset.sum_singleton]
        simp [x, prop3C]
      have hR : Matrix.rayleighQuotient (projectedGram prop3D {0, 3} prop3S₀) x = 16 / 25 := by
        rw [Matrix.rayleighQuotient_def, hquad, hden, div_one]
      rw [Fintype.card_fin, hℓ, hR, show (16 / 25 : ℝ) = (4 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    · have hℓ : (({1, 2} : Finset (Fin 4)) ∩ prop3S₀).card = 1 := by decide
      have hcomp : (Finset.univ \ ({1, 2} : Finset (Fin 4))) = {0, 3} := by decide
      let x : ↥(({1, 2} : Finset (Fin 4)) ∩ prop3S₀) → ℝ := fun i ↦ prop3C i.1
      have hw : WithLp.toLp 2 (subDict prop3D ({1, 2} ∩ prop3S₀) *ᵥ x) = colVec prop3D 1 := by
        rw [toLp_subDict_mulVec_eq_sum_aux]
        have huniv : (Finset.univ : Finset ↥(({1, 2} : Finset (Fin 4)) ∩ prop3S₀)) =
            {⟨1, by decide⟩} := by decide
        rw [huniv, Finset.sum_singleton]
        simp [x, prop3C]
      have hquad : x ⬝ᵥ (projectedGram prop3D {1, 2} prop3S₀ *ᵥ x) = 65 / 81 := by
        rw [← norm_sq_orth_subDict_eq_dotProduct_projectedGram, hw, hcomp, prop3D_dictProj_03_1,
          PiLp.norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          colVec_apply, Fin.sum_univ_four, prop3D, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      have hden : x ⬝ᵥ x = 1 := by
        have huniv : (Finset.univ : Finset ↥(({1, 2} : Finset (Fin 4)) ∩ prop3S₀)) =
            {⟨1, by decide⟩} := by decide
        rw [dotProduct, huniv, Finset.sum_singleton]
        simp [x, prop3C]
      have hR : Matrix.rayleighQuotient (projectedGram prop3D {1, 2} prop3S₀) x = 65 / 81 := by
        rw [Matrix.rayleighQuotient_def, hquad, hden, div_one]
      rw [Fintype.card_fin, hℓ, hR]
      have hsq : (3 / 5 : ℝ) < Real.sqrt (65 / 81) :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      norm_num at hsq ⊢
      linarith
    · have hℓ : (({1, 3} : Finset (Fin 4)) ∩ prop3S₀).card = 1 := by decide
      have hcomp : (Finset.univ \ ({1, 3} : Finset (Fin 4))) = {0, 2} := by decide
      let x : ↥(({1, 3} : Finset (Fin 4)) ∩ prop3S₀) → ℝ := fun i ↦ prop3C i.1
      have hw : WithLp.toLp 2 (subDict prop3D ({1, 3} ∩ prop3S₀) *ᵥ x) = colVec prop3D 1 := by
        rw [toLp_subDict_mulVec_eq_sum_aux]
        have huniv : (Finset.univ : Finset ↥(({1, 3} : Finset (Fin 4)) ∩ prop3S₀)) =
            {⟨1, by decide⟩} := by decide
        rw [huniv, Finset.sum_singleton]
        simp [x, prop3C]
      have hquad : x ⬝ᵥ (projectedGram prop3D {1, 3} prop3S₀ *ᵥ x) = 1 := by
        rw [← norm_sq_orth_subDict_eq_dotProduct_projectedGram, hw, hcomp, prop3D_dictProj_02_1,
          sub_zero, prop3D_col_norm 1, one_pow]
      have hden : x ⬝ᵥ x = 1 := by
        have huniv : (Finset.univ : Finset ↥(({1, 3} : Finset (Fin 4)) ∩ prop3S₀)) =
            {⟨1, by decide⟩} := by decide
        rw [dotProduct, huniv, Finset.sum_singleton]
        simp [x, prop3C]
      have hR : Matrix.rayleighQuotient (projectedGram prop3D {1, 3} prop3S₀) x = 1 := by
        rw [Matrix.rayleighQuotient_def, hquad, hden, div_one]
      rw [Fintype.card_fin, hℓ, hR, Real.sqrt_one]
      norm_num
  · intro A hA heq
    have hA_eq : A = Finset.univ \ prop3S₀ := by
      rw [← heq, Finset.sdiff_sdiff_eq_self (Finset.subset_univ A)]
    exact hnot_esr (hA_eq ▸ hA)

end PropThreeCounterexample

section TheoremOneCounterexamples

/-- Counterexample to the literal equality `J^{k-1} = A_{n-k}` in Theorem 1
(`arxiv_main.tex:708–718`): on `D = 1` in `Fin 2` (`n = 2`, `k = 1`) with `S₀ = {0}`,
`c = ![2, 1/4]`, `λ₁ = 2`, `λ₂ = 1/4`, `ε = 0`, and `ω = 1/2`, every hypothesis of both
repaired Proposition 3 and literal Theorem 1 holds, yet the unique ESR
removal set `A = {1}` and every GBSR terminal set `J 0 = {0} = S₀` are disjoint. -/
theorem counterexample_thm1_literal_disjoint_sets :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (y e : EuclideanSpace ℝ (Fin 2))
      (c : Fin 2 → ℝ) (S₀ : Finset (Fin 2)) (lam1 lam2 ε ω : ℝ),
      FullColumnRank D ∧
      (∀ i : Fin 2, ‖colVec D i‖ = 1) ∧
      0 < lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ ε ∧ 0 < ω ∧
      fullProj D y = D.toEuclideanLin (WithLp.toLp 2 c) ∧
      y = fullProj D y + e ∧ ‖e‖ ≤ ε ∧
      S₀.card = 1 ∧ (1 : ℕ) < Fintype.card (Fin 2) ∧
      (∀ i, i ∈ S₀ ↔ lam1 ≤ |c i|) ∧
      (∀ i, i ∉ S₀ → |c i| ≤ lam2) ∧
      (∀ T : Finset (Fin 2), T.card = Fintype.card (Fin 2) - 1 → 1 ≤ (T ∩ S₀).card →
        (2 * (Fintype.card (Fin 2) - 1) - (T ∩ S₀).card : ℝ) * lam2 + 2 * ε <
          Real.sqrt ((T ∩ S₀).card : ℝ) *
            Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀)
              (fun i : ↥(T ∩ S₀) ↦ c i.1)) * lam1) ∧
      (∀ i : Fin 2, ω < ‖colVec D i - dictProj D (Finset.univ \ {i}) (colVec D i)‖) ∧
      (2 * 1 - 1 : ℝ) * lam2 + 2 * ε ≤ lam1 * ω ∧
      IsEsrRemovalSet D y (Fintype.card (Fin 2) - 1) ({1} : Finset (Fin 2)) ∧
      (∃ j : ℕ → Fin 2, ∃ J : ℕ → Finset (Fin 2), IsGbsrRun D y 1 j J) ∧
      (∀ (j : ℕ → Fin 2) (J : ℕ → Finset (Fin 2)), IsGbsrRun D y 1 j J →
        ∀ A : Finset (Fin 2), IsEsrRemovalSet D y (Fintype.card (Fin 2) - 1) A →
          J 0 = S₀ ∧ Disjoint (J (1 - 1)) A ∧ J (1 - 1) ≠ A) := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := 1
  let c : Fin 2 → ℝ := ![2, 1 / 4]
  let S₀ : Finset (Fin 2) := {0}
  let y : EuclideanSpace ℝ (Fin 2) := D.toEuclideanLin (WithLp.toLp 2 c)
  have hy_val : ∀ i : Fin 2, y i = c i := by
    intro i
    simp [y, D]
  have hy_ne : y ≠ 0 := by
    intro h0
    have h0' := hy_val 0
    rw [h0, PiLp.zero_apply] at h0'
    norm_num [c] at h0'
  have hy_full : fullProj D y = D.toEuclideanLin (WithLp.toLp 2 c) := by
    rw [one_fullProj_apply]
  have hscore_lt : itemScore D 1 y < itemScore D 0 y := by
    have h1 : ‖(fullProj D - dictProj D (Finset.univ \ {1})) y‖ ^ 2 = (1 / 4 : ℝ) ^ 2 := by
      rw [one_norm_projDiff_sq, Finset.sum_singleton, hy_val 1]
      norm_num [c]
    have h0 : ‖(fullProj D - dictProj D (Finset.univ \ {0})) y‖ ^ 2 = (2 : ℝ) ^ 2 := by
      rw [one_norm_projDiff_sq, Finset.sum_singleton, hy_val 0]
      norm_num [c]
    have hlt_norm : ‖(fullProj D - dictProj D (Finset.univ \ {1})) y‖ <
        ‖(fullProj D - dictProj D (Finset.univ \ {0})) y‖ := by
      nlinarith [norm_nonneg ((fullProj D - dictProj D (Finset.univ \ {1})) y),
        norm_nonneg ((fullProj D - dictProj D (Finset.univ \ {0})) y)]
    rw [itemScore_def, dictScore_def, itemScore_def, dictScore_def]
    exact div_lt_div_of_pos_right hlt_norm (norm_pos_iff.mpr hy_ne)
  have hesr_unique :
      ∀ A : Finset (Fin 2), IsEsrRemovalSet D y (Fintype.card (Fin 2) - 1) A ↔ A = {1} := by
    have hdict_lt : dictScore D {1} y < dictScore D {0} y := by
      simpa only [itemScore_def] using hscore_lt
    intro A
    refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
    · rw [isEsrRemovalSet_def] at hA
      have hsub : ∀ B : Finset (Fin 2), B.card = 1 → B = {0} ∨ B = {1} := by decide
      rcases hsub A hA.1 with rfl | rfl
      · exact False.elim ((not_le_of_gt hdict_lt) (hA.2 {1} (by decide)))
      · rfl
    · subst hA
      rw [isEsrRemovalSet_def]
      refine ⟨by decide, fun T hT ↦ ?_⟩
      have hsub : ∀ B : Finset (Fin 2), B.card = 1 → B = {0} ∨ B = {1} := by decide
      rcases hsub T hT with rfl | rfl
      · exact hdict_lt.le
      · exact le_rfl
  refine ⟨D, y, 0, c, S₀, 2, 1 / 4, 0, 1 / 2, one_fullColumnRank (Fin 2),
    one_colVec_norm (Fin 2), by norm_num, by norm_num, le_rfl, by norm_num, hy_full,
    by rw [hy_full, add_zero], by simp, by decide, by decide, ?_, ?_, ?_, ?_, ?_,
    (hesr_unique {1}).mpr rfl, exists_isGbsrRun D y (by decide) (by decide), ?_⟩
  · intro i
    fin_cases i <;> simp [S₀, c]; norm_num
  · intro i hi
    fin_cases i <;> simp [S₀, c] at hi ⊢
  · intro T hTc hTint
    have hT_eq : T = {0} := by
      revert T
      decide
    subst hT_eq
    have hℓ : (({0} : Finset (Fin 2)) ∩ S₀).card = 1 := by decide
    have hx_ne : (fun i : ↥(({0} : Finset (Fin 2)) ∩ S₀) ↦ c i.1) ≠ 0 := by
      intro h0
      have := congr_fun h0 ⟨0, by decide⟩
      simp [c] at this
    have hR : Matrix.rayleighQuotient (projectedGram D {0} S₀)
        (fun i : ↥(({0} : Finset (Fin 2)) ∩ S₀) ↦ c i.1) = 1 :=
      (orthonormal_projectedGram_eq_one (one_colVec_orthonormal (Fin 2)) {0} S₀).2 _ hx_ne
    rw [Fintype.card_fin, hℓ, hR, Real.sqrt_one]
    norm_num
  · intro i
    have hdiff : dictProj D (Finset.univ \ {i}) (colVec D i) = 0 := by
      apply dictProj_zero_of_orth
      intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hj
      exact (one_colVec_orthonormal (Fin 2)).inner_eq_zero (ne_comm.mp hj)
    rw [hdiff, sub_zero, one_colVec_norm]
    norm_num
  · norm_num
  · intro j J hrun A hA
    have hj0_eq : j 0 = 1 := by
      have hmin := hrun.base_min 1
      have h0_cases : j 0 = 0 ∨ j 0 = 1 := by
        generalize j 0 = x
        revert x
        decide
      rcases h0_cases with h0 | h0
      · rw [h0] at hmin
        exact False.elim ((not_le_of_gt hscore_lt) hmin)
      · exact h0
    have hJ0 : J 0 = S₀ := by
      rw [hrun.base_set, hj0_eq]
      decide
    have hA1 : A = {1} := (hesr_unique A).mp hA
    rw [Nat.sub_self, hJ0, hA1]
    refine ⟨rfl, by decide, by decide⟩

/-- Counterexample to the literal `k`-step Remark (`{j 0, ..., j (k - 1)} = [n] \ S⁰`,
`arxiv_main.tex:717`) and literal `k`-step equality `J^{k-1} = A_{n-k}` when `k < n - k`:
on `D = 1` in `Fin 3` (`n = 3`, `k = 1`, `n - k = 2`), even when BOTH repaired Proposition
Proposition 3 and repaired Eq. `(4.4)` hold, any `k`-step GBSR run (`k = 1`) removes at most
one element and therefore satisfies `(Finset.range 1).image j ≠ Finset.univ \ S₀`,
`J (1 - 1) ≠ S₀`, and `J (1 - 1) ≠ A` for every ESR removal set `A` of size `n - k = 2`. -/
theorem counterexample_thm1_literal_remark_and_stepcount :
    ∃ (D : Matrix (Fin 3) (Fin 3) ℝ) (y e : EuclideanSpace ℝ (Fin 3))
      (c : Fin 3 → ℝ) (S₀ : Finset (Fin 3)) (lam1 lam2 ε ω : ℝ),
      FullColumnRank D ∧
      (∀ i : Fin 3, ‖colVec D i‖ = 1) ∧
      0 < lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ ε ∧ 0 < ω ∧
      fullProj D y = D.toEuclideanLin (WithLp.toLp 2 c) ∧
      y = fullProj D y + e ∧ ‖e‖ ≤ ε ∧
      S₀.card = 1 ∧ (1 : ℕ) < Fintype.card (Fin 3) ∧
      (∀ i, i ∈ S₀ ↔ lam1 ≤ |c i|) ∧
      (∀ i, i ∉ S₀ → |c i| ≤ lam2) ∧
      (∀ T : Finset (Fin 3), T.card = Fintype.card (Fin 3) - 1 → 1 ≤ (T ∩ S₀).card →
        (2 * (Fintype.card (Fin 3) - 1) - (T ∩ S₀).card : ℝ) * lam2 + 2 * ε <
          Real.sqrt ((T ∩ S₀).card : ℝ) *
            Real.sqrt (Matrix.rayleighQuotient (projectedGram D T S₀)
              (fun i : ↥(T ∩ S₀) ↦ c i.1)) * lam1) ∧
      (∀ i : Fin 3, ω < ‖colVec D i - dictProj D (Finset.univ \ {i}) (colVec D i)‖) ∧
      (2 * (Fintype.card (Fin 3) - 1) - 1 : ℝ) * lam2 + 2 * ε ≤ lam1 * ω ∧
      IsEsrRemovalSet D y (Fintype.card (Fin 3) - 1) ({1, 2} : Finset (Fin 3)) ∧
      (∃ j : ℕ → Fin 3, ∃ J : ℕ → Finset (Fin 3), IsGbsrRun D y 1 j J) ∧
      (∀ (j : ℕ → Fin 3) (J : ℕ → Finset (Fin 3)), IsGbsrRun D y 1 j J →
        (Finset.range 1).image j ≠ Finset.univ \ S₀ ∧
          J (1 - 1) ≠ S₀ ∧
          ∀ A : Finset (Fin 3), IsEsrRemovalSet D y (Fintype.card (Fin 3) - 1) A →
            J (1 - 1) ≠ A) := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := 1
  let c : Fin 3 → ℝ := ![2, 1 / 4, 1 / 4]
  let S₀ : Finset (Fin 3) := {0}
  let y : EuclideanSpace ℝ (Fin 3) := D.toEuclideanLin (WithLp.toLp 2 c)
  have hy_val : ∀ i : Fin 3, y i = c i := by
    intro i
    simp [y, D]
  have hy_ne : y ≠ 0 := by
    intro h0
    have h0' := hy_val 0
    rw [h0, PiLp.zero_apply] at h0'
    norm_num [c] at h0'
  have hy_full : fullProj D y = D.toEuclideanLin (WithLp.toLp 2 c) := by
    rw [one_fullProj_apply]
  have hesr_unique :
      ∀ A : Finset (Fin 3), IsEsrRemovalSet D y (Fintype.card (Fin 3) - 1) A ↔ A = {1, 2} := by
    intro A
    refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
    · rw [isEsrRemovalSet_def] at hA
      have hsub : ∀ B : Finset (Fin 3), B.card = 2 → B = {0, 1} ∨ B = {0, 2} ∨ B = {1, 2} := by
        decide
      rcases hsub A hA.1 with rfl | rfl | rfl
      · exfalso
        have h12 : ‖(fullProj D - dictProj D (Finset.univ \ ({1, 2} : Finset (Fin 3)))) y‖ ^ 2 =
            1 / 8 := by
          rw [one_norm_projDiff_sq, Finset.sum_pair (by decide), hy_val 1, hy_val 2]
          norm_num [c]
        have h01 : ‖(fullProj D - dictProj D (Finset.univ \ ({0, 1} : Finset (Fin 3)))) y‖ ^ 2 =
            65 / 16 := by
          rw [one_norm_projDiff_sq, Finset.sum_pair (by decide), hy_val 0, hy_val 1]
          norm_num [c]
        have hlt : dictScore D {1, 2} y < dictScore D {0, 1} y := by
          rw [dictScore_def, dictScore_def]
          refine div_lt_div_of_pos_right ?_ (norm_pos_iff.mpr hy_ne)
          nlinarith [norm_nonneg ((fullProj D - dictProj D (Finset.univ \ {1, 2})) y),
            norm_nonneg ((fullProj D - dictProj D (Finset.univ \ {0, 1})) y)]
        exact (not_le_of_gt hlt) (hA.2 {1, 2} (by decide))
      · exfalso
        have h12 : ‖(fullProj D - dictProj D (Finset.univ \ ({1, 2} : Finset (Fin 3)))) y‖ ^ 2 =
            1 / 8 := by
          rw [one_norm_projDiff_sq, Finset.sum_pair (by decide), hy_val 1, hy_val 2]
          norm_num [c]
        have h02 : ‖(fullProj D - dictProj D (Finset.univ \ ({0, 2} : Finset (Fin 3)))) y‖ ^ 2 =
            65 / 16 := by
          rw [one_norm_projDiff_sq, Finset.sum_pair (by decide), hy_val 0, hy_val 2]
          norm_num [c]
        have hlt : dictScore D {1, 2} y < dictScore D {0, 2} y := by
          rw [dictScore_def, dictScore_def]
          refine div_lt_div_of_pos_right ?_ (norm_pos_iff.mpr hy_ne)
          nlinarith [norm_nonneg ((fullProj D - dictProj D (Finset.univ \ {1, 2})) y),
            norm_nonneg ((fullProj D - dictProj D (Finset.univ \ {0, 2})) y)]
        exact (not_le_of_gt hlt) (hA.2 {1, 2} (by decide))
      · rfl
    · subst hA
      rw [isEsrRemovalSet_def]
      refine ⟨by decide, fun T hT ↦ ?_⟩
      have hsub : ∀ B : Finset (Fin 3), B.card = 2 → B = {0, 1} ∨ B = {0, 2} ∨ B = {1, 2} := by
        decide
      have h12 : ‖(fullProj D - dictProj D (Finset.univ \ ({1, 2} : Finset (Fin 3)))) y‖ ^ 2 =
          1 / 8 := by
        rw [one_norm_projDiff_sq, Finset.sum_pair (by decide), hy_val 1, hy_val 2]
        norm_num [c]
      rcases hsub T hT with rfl | rfl | rfl
      · have h01 : ‖(fullProj D - dictProj D (Finset.univ \ ({0, 1} : Finset (Fin 3)))) y‖ ^ 2 =
            65 / 16 := by
          rw [one_norm_projDiff_sq, Finset.sum_pair (by decide), hy_val 0, hy_val 1]
          norm_num [c]
        rw [dictScore_def, dictScore_def]
        refine div_le_div_of_nonneg_right ?_ (norm_nonneg y)
        nlinarith [norm_nonneg ((fullProj D - dictProj D (Finset.univ \ {1, 2})) y),
          norm_nonneg ((fullProj D - dictProj D (Finset.univ \ {0, 1})) y)]
      · have h02 : ‖(fullProj D - dictProj D (Finset.univ \ ({0, 2} : Finset (Fin 3)))) y‖ ^ 2 =
            65 / 16 := by
          rw [one_norm_projDiff_sq, Finset.sum_pair (by decide), hy_val 0, hy_val 2]
          norm_num [c]
        rw [dictScore_def, dictScore_def]
        refine div_le_div_of_nonneg_right ?_ (norm_nonneg y)
        nlinarith [norm_nonneg ((fullProj D - dictProj D (Finset.univ \ {1, 2})) y),
          norm_nonneg ((fullProj D - dictProj D (Finset.univ \ {0, 2})) y)]
      · exact le_rfl
  refine ⟨D, y, 0, c, S₀, 2, 1 / 4, 0, 1 / 2, one_fullColumnRank (Fin 3),
    one_colVec_norm (Fin 3), by norm_num, by norm_num, le_rfl, by norm_num, hy_full,
    by rw [hy_full, add_zero], by simp, by decide, by decide, ?_, ?_, ?_, ?_, ?_,
    (hesr_unique {1, 2}).mpr rfl, exists_isGbsrRun D y (K := 1) (by decide) (by decide), ?_⟩
  · intro i
    fin_cases i <;> simp [S₀, c] <;> norm_num
  · intro i hi
    fin_cases i <;> simp [S₀, c] at hi ⊢
  · intro T hTc hTint
    have hcases : T = {0, 1} ∨ T = {0, 2} := by
      revert T
      decide
    rcases hcases with rfl | rfl
    · have hℓ : (({0, 1} : Finset (Fin 3)) ∩ S₀).card = 1 := by decide
      have hx_ne : (fun i : ↥(({0, 1} : Finset (Fin 3)) ∩ S₀) ↦ c i.1) ≠ 0 := by
        intro h0
        have := congr_fun h0 ⟨0, by decide⟩
        simp [c] at this
      have hR : Matrix.rayleighQuotient (projectedGram D {0, 1} S₀)
          (fun i : ↥(({0, 1} : Finset (Fin 3)) ∩ S₀) ↦ c i.1) = 1 :=
        (orthonormal_projectedGram_eq_one (one_colVec_orthonormal (Fin 3)) {0, 1} S₀).2 _ hx_ne
      rw [Fintype.card_fin, hℓ, hR, Real.sqrt_one]
      norm_num
    · have hℓ : (({0, 2} : Finset (Fin 3)) ∩ S₀).card = 1 := by decide
      have hx_ne : (fun i : ↥(({0, 2} : Finset (Fin 3)) ∩ S₀) ↦ c i.1) ≠ 0 := by
        intro h0
        have := congr_fun h0 ⟨0, by decide⟩
        simp [c] at this
      have hR : Matrix.rayleighQuotient (projectedGram D {0, 2} S₀)
          (fun i : ↥(({0, 2} : Finset (Fin 3)) ∩ S₀) ↦ c i.1) = 1 :=
        (orthonormal_projectedGram_eq_one (one_colVec_orthonormal (Fin 3)) {0, 2} S₀).2 _ hx_ne
      rw [Fintype.card_fin, hℓ, hR, Real.sqrt_one]
      norm_num
  · intro i
    have hdiff : dictProj D (Finset.univ \ {i}) (colVec D i) = 0 := by
      apply dictProj_zero_of_orth
      intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hj
      exact (one_colVec_orthonormal (Fin 3)).inner_eq_zero (ne_comm.mp hj)
    rw [hdiff, sub_zero, one_colVec_norm]
    norm_num
  · simp only [Fintype.card_fin]
    norm_num
  · intro j J hrun
    have hcard_img : ((Finset.range 1).image j).card ≤ 1 := by
      rw [Finset.range_one, Finset.image_singleton, Finset.card_singleton]
    have hcard_compl : (Finset.univ \ S₀).card = 2 := by decide
    have himg_ne : (Finset.range 1).image j ≠ Finset.univ \ S₀ := by
      intro heq
      rw [heq, hcard_compl] at hcard_img
      omega
    have hcard_J0 : (J 0).card = 2 := by
      rw [hrun.base_set, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, Finset.card_singleton]
    have hJ0_ne : J (1 - 1) ≠ S₀ := by
      intro heq
      rw [Nat.sub_self] at heq
      have hS₀_card : S₀.card = 1 := by decide
      rw [heq, hS₀_card] at hcard_J0
      omega
    refine ⟨himg_ne, hJ0_ne, fun A hA ↦ ?_⟩
    have hA_eq : A = {1, 2} := (hesr_unique A).mp hA
    have h0_mem : 0 ∈ J 0 ∨ 0 = j 0 := by
      rw [hrun.base_set]
      by_cases h : (0 : Fin 3) = j 0
      · exact Or.inr h
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h]⟩)
    intro heq
    rw [Nat.sub_self, hA_eq] at heq
    have hj0_eq : j 0 = 0 := by
      rcases h0_mem with h0J | h0j
      · rw [heq] at h0J
        exact False.elim ((by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))) h0J)
      · exact h0j.symm
    have hmin := hrun.base_min 1
    rw [hj0_eq] at hmin
    have hs0 : ‖(fullProj D - dictProj D (Finset.univ \ {0})) y‖ ^ 2 = 4 := by
      rw [one_norm_projDiff_sq, Finset.sum_singleton, hy_val 0]
      norm_num [c]
    have hs1 : ‖(fullProj D - dictProj D (Finset.univ \ {1})) y‖ ^ 2 = 1 / 16 := by
      rw [one_norm_projDiff_sq, Finset.sum_singleton, hy_val 1]
      norm_num [c]
    have hlt : itemScore D 1 y < itemScore D 0 y := by
      rw [itemScore_def, dictScore_def, itemScore_def, dictScore_def]
      refine div_lt_div_of_pos_right ?_ (norm_pos_iff.mpr hy_ne)
      nlinarith [norm_nonneg ((fullProj D - dictProj D (Finset.univ \ {1})) y),
        norm_nonneg ((fullProj D - dictProj D (Finset.univ \ {0})) y)]
    exact (not_le_of_gt hlt) hmin

private def thm1D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, -3 / 5], ![0, 1, 0], ![0, 0, 4 / 5]]

private def thm1C : Fin 3 → ℝ := ![1, 7 / 10, 7 / 10]

private def thm1S₀ : Finset (Fin 3) := {0}

private def thm1Y : EuclideanSpace ℝ (Fin 3) := thm1D.toEuclideanLin (WithLp.toLp 2 thm1C)

private lemma thm1D_fullColumnRank : FullColumnRank thm1D := by
  rw [fullColumnRank_iff]
  intro x z hxz
  have hsub : thm1D *ᵥ (x - z) = 0 := by
    rw [Matrix.mulVec_sub, hxz, sub_self]
  have h0 := congr_fun hsub 0
  have h1 := congr_fun hsub 1
  have h2 := congr_fun hsub 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, thm1D, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply,
    Pi.sub_apply] at h0 h1 h2
  have hx2 : x 2 - z 2 = 0 := by linarith
  have hx1 : x 1 - z 1 = 0 := by linarith
  have hx0 : x 0 - z 0 = 0 := by linarith
  ext i
  match i with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith

private lemma thm1D_col_norm (i : Fin 3) : ‖colVec thm1D i‖ = 1 := by
  have hsq : ‖colVec thm1D i‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, colVec_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [thm1D, Matrix.of_apply]; norm_num
  nlinarith [norm_nonneg (colVec thm1D i)]

private lemma thm1D_dictProj_12_0 :
    dictProj thm1D {1, 2} (colVec thm1D 0) = (-3 / 5 : ℝ) • colVec thm1D 2 := by
  simpa using dictProj_pair_eq thm1D 1 2 (colVec thm1D 0) 0 (-3 / 5)
    (by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, colVec_apply, Fin.sum_univ_three, thm1D, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num)
    (by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, colVec_apply, Fin.sum_univ_three, thm1D, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num)

private lemma thm1D_dictProj_02_1 : dictProj thm1D {0, 2} (colVec thm1D 1) = 0 := by
  apply dictProj_zero_of_orth
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl <;>
    · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, colVec_apply,
        Fin.sum_univ_three, thm1D, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      norm_num

private lemma thm1D_dictProj_01_2 :
    dictProj thm1D {0, 1} (colVec thm1D 2) = (-3 / 5 : ℝ) • colVec thm1D 0 := by
  simpa using dictProj_pair_eq thm1D 0 1 (colVec thm1D 2) (-3 / 5) 0
    (by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, colVec_apply, Fin.sum_univ_three, thm1D, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num)
    (by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, colVec_apply, Fin.sum_univ_three, thm1D, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num)

private lemma thm1D_dictProj_1_y :
    dictProj thm1D {1} thm1Y = (7 / 10 : ℝ) • colVec thm1D 1 := by
  apply dictProj_singleton_eq
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, colVec_apply, Fin.sum_univ_three, thm1Y, toEuclideanLin_toLp,
    Matrix.mulVec, dotProduct, thm1C, thm1D, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma thm1D_dictProj_0_y :
    dictProj thm1D {0} thm1Y = (29 / 50 : ℝ) • colVec thm1D 0 := by
  apply dictProj_singleton_eq
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, colVec_apply, Fin.sum_univ_three, thm1Y, toEuclideanLin_toLp,
    Matrix.mulVec, dotProduct, thm1C, thm1D, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Counterexample refuting the literal `(2k - 1)` gap condition in Eq. `(4.4)`
(`arxiv_main.tex:712`) even for the repaired step count `n - k` and repaired conclusion
`J^{n - k - 1} = S⁰` (and `{j 0, ..., j (n - k - 1)} = [n] \ S⁰`): on the normalized
full-column-rank `3 × 3` dictionary `thm1D` (`n = 3`, `k = 1`, `n - k = 2`) with `S₀ = {0}`,
`c = ![1, 7/10, 7/10]`, `λ₁ = 1`, `λ₂ = 7/10`, `ε = 0`, and `ω = 3/4`, we have `ω < ω_i` for
all `i` and `(2 * 1 - 1) * λ₂ + 2 * ε ≤ λ₁ * ω`, yet every `2`-step GBSR run removes `0 ∈ S₀`
at step `1` and terminates at `J 1 = {1} ≠ S₀`. -/
theorem counterexample_thm1_literal_2k_minus_1 :
    ∃ (D : Matrix (Fin 3) (Fin 3) ℝ) (y e : EuclideanSpace ℝ (Fin 3))
      (c : Fin 3 → ℝ) (S₀ : Finset (Fin 3)) (lam1 lam2 ε ω : ℝ),
      FullColumnRank D ∧
      (∀ i : Fin 3, ‖colVec D i‖ = 1) ∧
      0 < lam1 ∧ 0 ≤ lam2 ∧ 0 ≤ ε ∧ 0 < ω ∧
      fullProj D y = D.toEuclideanLin (WithLp.toLp 2 c) ∧
      y = fullProj D y + e ∧ ‖e‖ ≤ ε ∧
      S₀.card = 1 ∧ (1 : ℕ) < Fintype.card (Fin 3) ∧
      (∀ i, i ∈ S₀ ↔ lam1 ≤ |c i|) ∧
      (∀ i, i ∉ S₀ → |c i| ≤ lam2) ∧
      (∀ i : Fin 3, ω < ‖colVec D i - dictProj D (Finset.univ \ {i}) (colVec D i)‖) ∧
      (2 * 1 - 1 : ℝ) * lam2 + 2 * ε ≤ lam1 * ω ∧
      (∃ j : ℕ → Fin 3, ∃ J : ℕ → Finset (Fin 3),
        IsGbsrRun D y (Fintype.card (Fin 3) - 1) j J) ∧
      (∀ (j : ℕ → Fin 3) (J : ℕ → Finset (Fin 3)),
        IsGbsrRun D y (Fintype.card (Fin 3) - 1) j J →
          j 1 = 0 ∧ J (Fintype.card (Fin 3) - 1 - 1) ≠ S₀ ∧
            (Finset.range (Fintype.card (Fin 3) - 1)).image j ≠ Finset.univ \ S₀) := by
  have hy_full : fullProj thm1D thm1Y = thm1Y := by
    rw [fullProj_def, Submodule.starProjection_eq_self_iff, Matrix.mem_colSubspace_iff]
    exact ⟨thm1C, by simp [thm1Y]⟩
  have hy_ne : thm1Y ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
    simp only [thm1Y, toEuclideanLin_toLp, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, thm1D, thm1C, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply] at h1
    norm_num at h1
  have hy_pos : 0 < ‖thm1Y‖ := norm_pos_iff.mpr hy_ne
  have hω_0 : ‖colVec thm1D 0 - dictProj thm1D (Finset.univ \ {0}) (colVec thm1D 0)‖ = 4 / 5 := by
    have hcomp : (Finset.univ \ ({0} : Finset (Fin 3))) = {1, 2} := by decide
    rw [hcomp, thm1D_dictProj_12_0]
    have hsq : ‖colVec thm1D 0 - (-3 / 5 : ℝ) • colVec thm1D 2‖ ^ 2 = (4 / 5 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        colVec_apply, Fin.sum_univ_three, thm1D, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    nlinarith [norm_nonneg (colVec thm1D 0 - (-3 / 5 : ℝ) • colVec thm1D 2)]
  have hω_1 : ‖colVec thm1D 1 - dictProj thm1D (Finset.univ \ {1}) (colVec thm1D 1)‖ = 1 := by
    have hcomp : (Finset.univ \ ({1} : Finset (Fin 3))) = {0, 2} := by decide
    rw [hcomp, thm1D_dictProj_02_1, sub_zero, thm1D_col_norm 1]
  have hω_2 : ‖colVec thm1D 2 - dictProj thm1D (Finset.univ \ {2}) (colVec thm1D 2)‖ = 4 / 5 := by
    have hcomp : (Finset.univ \ ({2} : Finset (Fin 3))) = {0, 1} := by decide
    rw [hcomp, thm1D_dictProj_01_2]
    have hsq : ‖colVec thm1D 2 - (-3 / 5 : ℝ) • colVec thm1D 0‖ ^ 2 = (4 / 5 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        colVec_apply, Fin.sum_univ_three, thm1D, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    nlinarith [norm_nonneg (colVec thm1D 2 - (-3 / 5 : ℝ) • colVec thm1D 0)]
  have hs0 : ‖(fullProj thm1D - dictProj thm1D (Finset.univ \ {0})) thm1Y‖ = 4 / 5 := by
    have hdec := projDiff_decomp_of_add_err thm1D thm1C 0 thm1Y (by simp [thm1Y]) {0}
    simp only [sub_apply, map_zero, add_zero, Finset.sum_singleton] at hdec ⊢
    rw [hdec, norm_smul, Real.norm_eq_abs, hω_0]
    norm_num [thm1C]
  have hs1 : ‖(fullProj thm1D - dictProj thm1D (Finset.univ \ {1})) thm1Y‖ = 7 / 10 := by
    have hdec := projDiff_decomp_of_add_err thm1D thm1C 0 thm1Y (by simp [thm1Y]) {1}
    simp only [sub_apply, map_zero, add_zero, Finset.sum_singleton] at hdec ⊢
    rw [hdec, norm_smul, Real.norm_eq_abs, hω_1]
    norm_num [thm1C]
  have hs2 : ‖(fullProj thm1D - dictProj thm1D (Finset.univ \ {2})) thm1Y‖ = 14 / 25 := by
    have hdec := projDiff_decomp_of_add_err thm1D thm1C 0 thm1Y (by simp [thm1Y]) {2}
    simp only [sub_apply, map_zero, add_zero, Finset.sum_singleton] at hdec ⊢
    rw [hdec, norm_smul, Real.norm_eq_abs, hω_2]
    norm_num [thm1C]
  have h20_sq : ‖(fullProj thm1D - dictProj thm1D (Finset.univ \ ({2} ∪ {0}))) thm1Y‖ ^ 2 =
      13 / 20 := by
    have hcomp : Finset.univ \ (({2} : Finset (Fin 3)) ∪ {0}) = {1} := by decide
    rw [sub_apply, hy_full, hcomp, thm1D_dictProj_1_y, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      colVec_apply, Fin.sum_univ_three, thm1Y, toEuclideanLin_toLp,
      Matrix.mulVec, dotProduct, thm1C, thm1D, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have h21_sq : ‖(fullProj thm1D - dictProj thm1D (Finset.univ \ ({2} ∪ {1}))) thm1Y‖ ^ 2 =
      2009 / 2500 := by
    have hcomp : Finset.univ \ (({2} : Finset (Fin 3)) ∪ {1}) = {0} := by decide
    rw [sub_apply, hy_full, hcomp, thm1D_dictProj_0_y, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      colVec_apply, Fin.sum_univ_three, thm1Y, toEuclideanLin_toLp,
      Matrix.mulVec, dotProduct, thm1C, thm1D, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hscore_20_21 : dictScore thm1D ({2} ∪ {0}) thm1Y < dictScore thm1D ({2} ∪ {1}) thm1Y := by
    rw [dictScore_def, dictScore_def]
    refine div_lt_div_of_pos_right ?_ hy_pos
    nlinarith [norm_nonneg ((fullProj thm1D - dictProj thm1D (Finset.univ \ ({2} ∪ {0}))) thm1Y),
      norm_nonneg ((fullProj thm1D - dictProj thm1D (Finset.univ \ ({2} ∪ {1}))) thm1Y)]
  refine ⟨thm1D, thm1Y, 0, thm1C, thm1S₀, 1, 7 / 10, 0, 3 / 4, thm1D_fullColumnRank,
    thm1D_col_norm, by norm_num, by norm_num, le_rfl, by norm_num, hy_full,
    by rw [hy_full, add_zero], by simp, by decide, by decide, ?_, ?_, ?_, by norm_num,
    exists_isGbsrRun thm1D thm1Y (by decide) (by decide), ?_⟩
  · intro i
    fin_cases i <;> simp [thm1S₀, thm1C] <;> norm_num
  · intro i hi
    fin_cases i <;> simp [thm1S₀, thm1C] at hi ⊢ <;> norm_num
  · intro i
    match i with
    | 0 => rw [hω_0]; norm_num
    | 1 => rw [hω_1]; norm_num
    | 2 => rw [hω_2]; norm_num
  · intro j J hrun
    have hj0 : j 0 = 2 := by
      have hmin2 := hrun.base_min 2
      have h0_cases : j 0 = 0 ∨ j 0 = 1 ∨ j 0 = 2 := by
        generalize j 0 = x; revert x; decide
      rcases h0_cases with h0 | h0 | h0
      · exfalso
        rw [h0, itemScore_def, dictScore_def, itemScore_def, dictScore_def, hs0, hs2] at hmin2
        have hle := (div_le_div_iff_of_pos_right hy_pos).mp hmin2
        norm_num at hle
      · exfalso
        rw [h0, itemScore_def, dictScore_def, itemScore_def, dictScore_def, hs1, hs2] at hmin2
        have hle := (div_le_div_iff_of_pos_right hy_pos).mp hmin2
        norm_num at hle
      · exact h0
    have hJ0 : J 0 = {0, 1} := by
      rw [hrun.base_set, hj0]
      decide
    have hj1_mem : j 1 ∈ ({0, 1} : Finset (Fin 3)) := by
      rw [← hJ0]
      exact hrun.step_mem 0 (by simp)
    have hj1 : j 1 = 0 := by
      have hmin := hrun.step_min 0 (by simp) 0 (by rw [hJ0]; decide)
      have hcompl0 : Finset.univ \ J 0 = {2} := by rw [hJ0]; decide
      rw [hcompl0] at hmin
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj1_mem
      rcases hj1_mem with h0 | h1
      · exact h0
      · exfalso
        rw [h1] at hmin
        exact (not_le_of_gt hscore_20_21) hmin
    have hJ1 : J 1 = {1} := by
      rw [hrun.step_set 0 (by simp), hJ0, hj1]
      decide
    refine ⟨hj1, ?_, ?_⟩
    · rw [Fintype.card_fin]
      change J 1 ≠ thm1S₀
      rw [hJ1]
      decide
    · intro heq
      have h0_mem : (0 : Fin 3) ∈ (Finset.range (Fintype.card (Fin 3) - 1)).image j :=
        Finset.mem_image.mpr ⟨1, by simp, hj1⟩
      rw [heq] at h0_mem
      exact (by decide : (0 : Fin 3) ∉ Finset.univ \ thm1S₀) h0_mem

end TheoremOneCounterexamples

section KaszasHallerCounterexample

/-- Explicit counterexample refuting the literal `L²` Kaszás–Haller bound Eq. `(B.1)`
(`arxiv_main.tex:1156–1157`): on `E = EuclideanSpace ℝ (Fin 1)` with `f = 0` (`C^1` and
`0`-Lipschitz), unit constant perturbation `g = fun _ ↦ EuclideanSpace.single 0 1`
(`0`-Lipschitz), `t₀ = 0`, `t = 1 / 4`, `x₀ = 0`, and `δ = 1 / 8`, for every `ε₀ > 0` there exist
`0 < ε < ε₀` and exact trajectories `x0, xε` on `[0, 1 / 4]` whose terminal difference satisfies
`‖xε (1 / 4) - x0 (1 / 4)‖ = ε / 4`, strictly exceeding the literal right-hand side
`ε * ((∫ s in 0..(1/4), Λ_s^t(x0 s)) + δ) * √(∫ s in 0..(1/4), ‖g (x0 s)‖^2) = (3 / 16) * ε`. -/
theorem counterexample_kaszas_haller_literal :
    ContDiff ℝ 1 (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) ∧
      LipschitzWith 0 (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) ∧
      LipschitzWith 0
        (fun _ : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∧
      ∀ ε₀ : ℝ, 0 < ε₀ → ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧
        ∃ x0 xε : ℝ → EuclideanSpace ℝ (Fin 1),
          x0 0 = 0 ∧ xε 0 = 0 ∧
          (∀ s ∈ Set.Icc (0 : ℝ) (1 / 4),
            HasDerivAt x0
              ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (x0 s)) s) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) (1 / 4),
            HasDerivAt xε
              ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (xε s) +
                ε • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) s) ∧
          ε * ((∫ s in (0 : ℝ)..(1 / 4),
              gramMaxEigenvalue (fundamentalMatrix
                (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
                (1 / 4) s (x0 s))) + (1 / 8 : ℝ)) *
          Real.sqrt (∫ s in (0 : ℝ)..(1 / 4),
              ‖(fun _ : EuclideanSpace ℝ (Fin 1) ↦
                EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (x0 s)‖ ^ 2) <
            ‖xε (1 / 4) - x0 (1 / 4)‖ := by
  have hf_lip : LipschitzWith 0 (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) :=
    fun x y ↦ by simp
  have hg_lip : LipschitzWith 0
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
    fun x y ↦ by simp
  refine ⟨contDiff_zero_fun, hf_lip, hg_lip, fun ε₀ hε₀ ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  let ε : ℝ := min 1 (ε₀ / 2)
  have hε_pos : 0 < ε := lt_min one_pos (half_pos hε₀)
  have hε_lt : ε < ε₀ := (min_le_right _ _).trans_lt (half_lt_self hε₀)
  let x0 : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let xε : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ (ε * s) • e₀
  refine ⟨ε, hε_pos, hε_lt, x0, xε, rfl, by simp [xε], ?_, ?_, ?_⟩
  · intro s _
    simpa [x0] using hasDerivAt_const s (0 : EuclideanSpace ℝ (Fin 1))
  · intro s _
    have hd : HasDerivAt (fun u : ℝ ↦ (ε * u) • e₀) ((ε * 1) • e₀) s :=
      ((hasDerivAt_id' s).const_mul ε).smul_const e₀
    simpa [xε, e₀] using hd
  · have haut : ∀ r y, ODE.autFlow (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) r y =
        y := fun r y ↦ Eq.symm <| ODE.eq_autFlow_of_hasDerivAt hf_lip rfl
      (fun u ↦ by simpa using hasDerivAt_const u y) r
    have hgram : ∀ s : ℝ,
        gramMaxEigenvalue (fundamentalMatrix
          (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (1 / 4) s (x0 s)) = 1 := by
      intro s
      rw [gramMaxEigenvalue_eq_opNorm_sq, fundamentalMatrix_def]
      have hid : ODE.autFlow (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          ((1 / 4 : ℝ) - s) = fun y ↦ y := funext (haut _)
      rw [hid, fderiv_fun_id, ContinuousLinearMap.norm_id, one_pow]
    have hint1 : ∫ s in (0 : ℝ)..(1 / 4 : ℝ),
        gramMaxEigenvalue (fundamentalMatrix
          (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (1 / 4) s (x0 s)) = 1 / 4 := by
      have hfn : (fun s : ℝ ↦ gramMaxEigenvalue (fundamentalMatrix
          (0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (1 / 4) s (x0 s))) =
          fun _ ↦ 1 := funext hgram
      rw [hfn, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    have hint2 : ∫ s in (0 : ℝ)..(1 / 4 : ℝ), ‖e₀‖ ^ 2 = 1 / 4 := by
      simp [he₀, intervalIntegral.integral_const]
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [one_div, Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        ← one_div]
    have hnorm : ‖xε (1 / 4) - x0 (1 / 4)‖ = ε / 4 := by
      simp [xε, x0, norm_smul, he₀, abs_of_pos hε_pos]
      ring
    rw [hint1, hint2, hsqrt, hnorm]
    linarith

end KaszasHallerCounterexample

end Papers.arxiv_2512_14404
