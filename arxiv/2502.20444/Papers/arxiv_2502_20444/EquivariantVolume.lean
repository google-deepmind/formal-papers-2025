module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cassia, Kiril Hristov, "Constant maps
   in equivariant topological strings and geometric modeling of fluxes", arXiv:2502.20444 (v4),
   https://arxiv.org/abs/2502.20444v4, DOI: https://doi.org/10.1088/1751-8121/ae22ac. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20444.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.LinearAlgebra.Lagrange

/-!
# Equivariant Volumes, Contour Integrals, Divisor Operators, and Intersection Series

Formalizes Section 2.1 and the first part of Section 2.2 of Luca Cassia and Kiril Hristov,
*Constant maps in equivariant topological strings and geometric modeling of fluxes*
(`arXiv:2502.20444v4`):

- Classical symplectic volume derivative extraction and genus-one
  second Chern expansion.
- Jeffrey–Kirwan residue linearity, pole Chern-root vanishing, rank-0 and rank-1 pole
  characterization, and the rank-1 Cauchy contour-integral bridge.
- Lemma 2.1, divisor-operator Chern-root insertions, equivalence of the two
  definitions in Definition 2.2,
  permutation symmetry of intersection numbers, and the convergent power-series expansions.

## Main declarations

- `Papers.arxiv_2502_20444.classicalConstMapZero_eq_classicalVolume`,
  `Papers.arxiv_2502_20444.classicalConstMapOne_secondChernNumber`,
  `Papers.arxiv_2502_20444.iteratedPartialDeriv_classicalVolume`
- `Papers.arxiv_2502_20444.equivChernRoot_polePoint_eq_zero`,
  `Papers.arxiv_2502_20444.jkResidue_rank_zero`,
  `Papers.arxiv_2502_20444.mem_jkPoles_rank_one_pos`,
  `Papers.arxiv_2502_20444.mem_jkPoles_rank_one_neg`,
  `Papers.arxiv_2502_20444.poleResidueTerm_rank_one`,
  `Papers.arxiv_2502_20444.circleIntegral_rank_one_eq_equivariantVolume`
- `Papers.arxiv_2502_20444.exp_dot_equivariantVolume_eq_genFun`,
  `Papers.arxiv_2502_20444.iteratedDivisorOp_equivariantVolume_zero`,
  `Papers.arxiv_2502_20444.hasSum_equivariantIntersectionHomog`,
  `Papers.arxiv_2502_20444.hasSum_iteratedDivisorOp_equivariantVolume`,
  `Papers.arxiv_2502_20444.equivConstMapZero_eq_homog_three`,
  `Papers.arxiv_2502_20444.equivConstMapZero_eq_jkResidue`

## Source correspondence

- `main.tex` (`arXiv:2502.20444v4`, Sections 2.1–2.2):
  `\label{eq:importantidentity}`, Lemma 2.1,
  Definition 2.2, `\label{eq:maineqforcalculationglamparametrization}`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2502_20444

open AlgebraicTopology Finset Matrix

/-! ### 1. Classical Constant-Map Identities (Section 2.1) -/

/-- Classical genus-zero constant map equals `classicalVolume` on `C (a 0) (a 1) (a 2)`. -/
theorem classicalConstMapZero_eq_classicalVolume {r : ℕ} (C : Fin r → Fin r → Fin r → ℝ)
    (t : Fin r → ℝ) : classicalConstMapZero C t =
      classicalVolume (fun a : Fin 3 → Fin r ↦ C (a 0) (a 1) (a 2)) t := by
  rw [classicalConstMapZero_def, classicalVolume_def]
  let e : (Fin 3 → Fin r) ≃ Fin r × Fin r × Fin r := ⟨fun a ↦ (a 0, a 1, a 2),
    fun p ↦ ![p.1, p.2.1, p.2.2], fun _ ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  rw [Fintype.sum_equiv e _ (fun p ↦ C p.1 p.2.1 p.2.2 * t p.1 * t p.2.1 * t p.2.2)
    (fun _ ↦ by simp [e, Fin.prod_univ_three, mul_assoc])]
  simp only [Fintype.sum_prod_type]; norm_num [Nat.factorial]

/-- Expansion of `classicalConstMapOne (secondChernNumber C c2) t`. -/
theorem classicalConstMapOne_secondChernNumber {r : ℕ} (C : Fin r → Fin r → Fin r → ℝ)
    (c2 : Matrix (Fin r) (Fin r) ℝ) (t : Fin r → ℝ) :
    classicalConstMapOne (secondChernNumber C c2) t =
      (1 / 48 : ℝ) * ∑ a : Fin r, ∑ b : Fin r, ∑ c : Fin r, C a b c * c2 b c * t a := by
  rw [classicalConstMapOne_def]; simp only [secondChernNumber_def, Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Scalar linearity of `partialDeriv` for a differentiable function. -/
theorem partialDeriv_const_mul {k : ℕ} (i : Fin k) (c : ℝ) {F : (Fin k → ℝ) → ℝ}
    {x : Fin k → ℝ} (hF : DifferentiableAt ℝ F x) :
    partialDeriv i (fun y ↦ c * F y) x = c * partialDeriv i F x := by
  rw [partialDeriv_def, partialDeriv_def, fderiv_const_mul hF]; rfl

private def consEmb {m d : ℕ} (f : Fin m ↪ Fin d) {s : Fin d}
    (hs : s ∉ univ.image f) : Fin (m + 1) ↪ Fin d :=
  ⟨Fin.cons (α := fun _ ↦ Fin d) s f, fun u v huv ↦ by
    induction u using Fin.cases <;> induction v using Fin.cases <;>
      simp only [Fin.cons_zero, Fin.cons_succ] at huv
    · rfl
    · exact absurd (mem_image_of_mem f (mem_univ _)) (huv ▸ hs)
    · exact absurd (mem_image_of_mem f (mem_univ _)) (huv.symm ▸ hs)
    · exact congrArg Fin.succ (f.injective huv)⟩

private lemma consEmb_apply {m d : ℕ} (f : Fin m ↪ Fin d) {s : Fin d} (hs : s ∉ univ.image f)
    (u : Fin (m + 1)) : consEmb f hs u = Fin.cons (α := fun _ ↦ Fin d) s f u := rfl

private lemma iteratedPartialDeriv_sum_prod {r d : ℕ} (C : (Fin d → Fin r) → ℝ) :
    ∀ {m : ℕ} (idx : Fin m → Fin r) (t : Fin r → ℝ),
      iteratedPartialDeriv idx (fun x ↦ ∑ a : Fin d → Fin r, C a * ∏ s : Fin d, x (a s)) t =
        ∑ f : Fin m ↪ Fin d, ∑ a : Fin d → Fin r, if ∀ u, a (f u) = idx u then
          C a * ∏ s ∈ univ \ univ.image f, t (a s) else 0
  | 0, _, _ => by
    rw [iteratedPartialDeriv_zero, Fintype.sum_eq_single (⟨Fin.elim0, fun u ↦ u.elim0⟩ :
      Fin 0 ↪ Fin d)]
    · simp
    · exact fun f hf ↦ absurd (by ext u; exact u.elim0) hf
  | m + 1, idx, t => by
    classical
    have hfd : HasFDerivAt (fun x : Fin r → ℝ ↦ ∑ f : Fin m ↪ Fin d, ∑ a : Fin d → Fin r,
        if ∀ u, a (f u) = idx u.succ then C a * ∏ s ∈ univ \ univ.image f, x (a s) else 0)
        (∑ f : Fin m ↪ Fin d, ∑ a : Fin d → Fin r, if ∀ u, a (f u) = idx u.succ then C a •
          ∑ s ∈ univ \ univ.image f, (∏ k ∈ (univ \ univ.image f).erase s, t (a k)) •
            ContinuousLinearMap.proj (R := ℝ) (a s) else 0) t :=
      HasFDerivAt.fun_sum fun f _ ↦ HasFDerivAt.fun_sum fun a _ ↦ by
        split_ifs
        · exact (HasFDerivAt.finsetProd fun s _ ↦ (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin r ↦ ℝ) (a s)).hasFDerivAt).const_mul (C a)
        · exact hasFDerivAt_const _ _
    rw [iteratedPartialDeriv_succ, show iteratedPartialDeriv (fun s ↦ idx s.succ) _ = fun x ↦
        ∑ f : Fin m ↪ Fin d, ∑ a : Fin d → Fin r, if ∀ u, a (f u) = idx u.succ then
          C a * ∏ s ∈ univ \ univ.image f, x (a s) else 0 from
      funext fun x ↦ iteratedPartialDeriv_sum_prod C _ x, partialDeriv_def, hfd.fderiv, sum_apply]
    have hstep (f : Fin m ↪ Fin d) : (∑ a : Fin d → Fin r, ((if ∀ u, a (f u) = idx u.succ then
        C a • ∑ s ∈ univ \ univ.image f, (∏ k ∈ (univ \ univ.image f).erase s, t (a k)) •
          ContinuousLinearMap.proj (R := ℝ) (a s) else 0) : (Fin r → ℝ) →L[ℝ] ℝ))
          (Pi.single (idx 0) 1) = ∑ s ∈ univ \ univ.image f, ∑ a : Fin d → Fin r,
          if a s = idx 0 ∧ ∀ u, a (f u) = idx u.succ then
            C a * ∏ k ∈ univ \ insert s (univ.image f), t (a k) else 0 := by
      rw [sum_apply, Finset.sum_comm]; refine sum_congr rfl fun a _ ↦ ?_; split_ifs with hf
      · simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          Pi.single_apply, Finset.mul_sum]; refine sum_congr rfl fun s _ ↦ ?_
        rw [show (univ \ univ.image f).erase s = univ \ insert s (univ.image f) from by
          ext k; simp only [mem_erase, mem_sdiff, mem_univ, mem_insert, true_and, not_or]]
        by_cases hs : a s = idx 0 <;> simp [hs, hf]
      · simp [hf]
    simp_rw [hstep]; rw [Finset.sum_sigma']
    refine sum_bij' (fun p hp ↦ consEmb p.1 (mem_sdiff.mp (mem_sigma.mp hp).2).2)
      (fun g _ ↦ ⟨⟨fun u ↦ g u.succ, fun u v h ↦ Fin.succ_injective _ (g.injective h)⟩, g 0⟩)
      (fun _ _ ↦ mem_univ _) (fun g _ ↦ mem_sigma.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨mem_univ _,
        fun h ↦ by obtain ⟨u, _, hu⟩ := mem_image.mp h
                   exact Fin.succ_ne_zero u (g.injective hu)⟩⟩)
      (fun p _ ↦ by rcases p with ⟨f, s⟩; exact Sigma.ext (by ext u; rfl) (heq_of_eq rfl))
      (fun g _ ↦ by ext u; induction u using Fin.cases <;> rfl) (fun p hp ↦ by
        rw [show univ.image (consEmb p.1 (mem_sdiff.mp (mem_sigma.mp hp).2).2) =
          insert p.2 (univ.image p.1) from by
            ext x; simp [consEmb_apply, Fin.exists_fin_succ, eq_comm]]
        exact sum_congr rfl fun a _ ↦ by simp only [consEmb_apply, Fin.forall_fin_succ]; rfl)

/-- Iterated partial derivatives of `classicalVolume C` recover symmetric `C`. -/
theorem iteratedPartialDeriv_classicalVolume {r d : ℕ} {C : (Fin d → Fin r) → ℝ}
    (hC : ∀ (σ : Equiv.Perm (Fin d)) (a : Fin d → Fin r), C (a ∘ σ) = C a)
    (idx : Fin d → Fin r) (t : Fin r → ℝ) :
    iteratedPartialDeriv idx (classicalVolume C) t = C idx := by
  classical
  rw [show classicalVolume C = fun x ↦ ∑ a : Fin d → Fin r, (((d.factorial : ℝ))⁻¹ * C a) *
      ∏ s : Fin d, x (a s) from funext fun x ↦ by
        rw [classicalVolume_def, Finset.mul_sum]; simp [mul_assoc], iteratedPartialDeriv_sum_prod]
  let e : (Fin d ↪ Fin d) ≃ Equiv.Perm (Fin d) :=
    ⟨fun f ↦ Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective),
      fun σ ↦ σ.toEmbedding, fun _ ↦ by ext _; rfl, fun _ ↦ by ext _; rfl⟩
  simp_rw [show ∀ f : Fin d ↪ Fin d, univ \ univ.image f = ∅ from fun f ↦ by
    ext s; simpa using (Finite.injective_iff_bijective.mp f.injective).2 s, prod_empty, mul_one]
  rw [Fintype.sum_equiv e (fun f : Fin d ↪ Fin d ↦ ∑ a : Fin d → Fin r,
      if ∀ u, a (f u) = idx u then ((d.factorial : ℝ))⁻¹ * C a else 0)
    (fun σ ↦ ∑ a : Fin d → Fin r,
      if ∀ u, a (σ u) = idx u then ((d.factorial : ℝ))⁻¹ * C a else 0) (fun _ ↦ rfl)]
  have hterm (σ : Equiv.Perm (Fin d)) : (∑ a : Fin d → Fin r, if ∀ u, a (σ u) = idx u then
      ((d.factorial : ℝ))⁻¹ * C a else 0) = ((d.factorial : ℝ))⁻¹ * C idx := by
    rw [sum_eq_single (fun s ↦ idx (σ.symm s))]
    · have h1 := hC σ.symm idx; dsimp [Function.comp_def] at h1; simp [h1]
    · exact fun a _ ha ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (funext fun u ↦ by simpa using h (σ.symm u)) ha
    · simp
  simp_rw [hterm, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr (Nat.factorial_ne_zero d)),
    one_mul]

/-- Specialization of `iteratedPartialDeriv_classicalVolume` at `t = 0`. -/
theorem iteratedPartialDeriv_classicalVolume_zero {r d : ℕ} {C : (Fin d → Fin r) → ℝ}
    (hC : ∀ (σ : Equiv.Perm (Fin d)) (a : Fin d → Fin r), C (a ∘ σ) = C a) (idx : Fin d → Fin r) :
    iteratedPartialDeriv idx (classicalVolume C) 0 = C idx :=
  iteratedPartialDeriv_classicalVolume hC idx 0

/-! ### 2. Pole Vanishing, JK Residue API, and Rank-0/Rank-1 Characterization -/

section JKAPI
variable {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)

/-- At `polePoint Q I hI ε` of an invertible submatrix, every Chern root in `I` vanishes. -/
theorem equivChernRoot_polePoint_eq_zero (I : Finset (Fin n)) (hI : I.card = r)
    (hdet : (poleSubmatrix Q I hI).det ≠ 0) (ε : Fin n → ℝ) {i : Fin n} (hi : i ∈ I) :
    equivChernRoot Q ε (polePoint Q I hI ε) i = 0 := by
  rw [equivChernRoot_def, polePoint_def]
  let b : Fin r := (I.orderIsoOfFin hI).symm ⟨i, hi⟩
  have hb : (I.orderIsoOfFin hI b).1 = i :=
    congrArg Subtype.val ((I.orderIsoOfFin hI).apply_symm_apply ⟨i, hi⟩)
  have hmul : (poleSubmatrix Q I hI)ᵀ * (poleSubmatrix Q I hI)ᵀ⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by simpa [Matrix.det_transpose] using hdet))
  let v : Fin r → ℝ := fun c ↦ ε (I.orderIsoOfFin hI c).1
  rw [show (∑ a : Fin r, (-((poleSubmatrix Q I hI)ᵀ⁻¹.mulVec v)) a * Q a i) = -ε i from by
    calc _ = -(((poleSubmatrix Q I hI)ᵀ * (poleSubmatrix Q I hI)ᵀ⁻¹).mulVec v b) := by
          rw [← Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, hb, mul_comm]
      _ = -ε i := by rw [hmul, Matrix.one_mulVec]; simp only [v, hb], add_neg_cancel]

/-- Additivity of `jkResidue` in the integrand. -/
theorem jkResidue_add (f g : (Fin r → ℝ) → ℝ) (ε : Fin n → ℝ) :
    jkResidue Q η (fun φ ↦ f φ + g φ) ε = jkResidue Q η f ε + jkResidue Q η g ε := by
  simp only [jkResidue_def, poleResidueTerm_def, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [add_div]

/-- Scalar homogeneity of `jkResidue` in the integrand. -/
theorem jkResidue_smul (c : ℝ) (f : (Fin r → ℝ) → ℝ) (ε : Fin n → ℝ) :
    jkResidue Q η (fun φ ↦ c * f φ) ε = c * jkResidue Q η f ε := by
  simp only [jkResidue_def, poleResidueTerm_def, Finset.mul_sum]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_div_assoc]

/-- Finite sum linearity of `jkResidue` in the integrand. -/
theorem jkResidue_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin r → ℝ) → ℝ) (ε : Fin n → ℝ) :
    jkResidue Q η (fun φ ↦ ∑ i ∈ s, f i φ) ε = ∑ i ∈ s, jkResidue Q η (f i) ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jkResidue_def, poleResidueTerm_def]
  | insert _ _ ha ih => simp_rw [sum_insert ha, jkResidue_add, ih]

end JKAPI

/-- Congruence of `jkResidue` for pointwise equal integrands. -/
theorem jkResidue_congr {r n : ℕ} {Q : Matrix (Fin r) (Fin n) ℝ} {η : Fin r → ℝ}
    {f g : (Fin r → ℝ) → ℝ} {ε : Fin n → ℝ} (h : ∀ φ, f φ = g φ) :
    jkResidue Q η f ε = jkResidue Q η g ε := by
  simp only [jkResidue_def, poleResidueTerm_def]
  exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [h]

/-- In rank $r = 0$, the unique Jeffrey–Kirwan pole is `∅`. -/
theorem jkPoles_rank_zero {n : ℕ} (Q : Matrix (Fin 0) (Fin n) ℝ) (η : Fin 0 → ℝ) :
    jkPoles Q η = {∅} := by
  ext I; rw [mem_jkPoles_iff, isJKPole_iff, mem_singleton]
  exact ⟨fun ⟨hI, _⟩ ↦ card_eq_zero.mp hI,
    fun h ↦ h ▸ ⟨rfl, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun b ↦ Fin.elim0 b⟩⟩

/-- In rank $r = 0$, `jkResidue Q η f ε = f 0 / ∏ j, ε j`. -/
theorem jkResidue_rank_zero {n : ℕ} (Q : Matrix (Fin 0) (Fin n) ℝ) (η : Fin 0 → ℝ)
    (f : (Fin 0 → ℝ) → ℝ) (ε : Fin n → ℝ) : jkResidue Q η f ε = f 0 / ∏ j : Fin n, ε j := by
  rw [jkResidue_def, jkPoles_rank_zero, sum_singleton, poleResidueTerm_of_card_eq Q card_empty f ε,
    show polePoint Q ∅ card_empty ε = 0 from funext fun a ↦ Fin.elim0 a,
    Matrix.det_isEmpty, abs_one, one_mul, sdiff_empty]; simp only [equivChernRoot_zero_phi]

private lemma poleSubmatrix_rank_one_apply {n : ℕ} (Q : Matrix (Fin 1) (Fin n) ℝ) (i : Fin n)
    (hI : ({i} : Finset (Fin n)).card = 1) (a b : Fin 1) : poleSubmatrix Q {i} hI a b = Q 0 i := by
  rcases Fin.eq_zero a with rfl; rcases Fin.eq_zero b with rfl
  rw [poleSubmatrix_apply, mem_singleton.mp (({i} : Finset (Fin n)).orderIsoOfFin hI 0).2]

private lemma poleSubmatrix_rank_one_inv {n : ℕ} (Q : Matrix (Fin 1) (Fin n) ℝ) (i : Fin n)
    (hq : Q 0 i ≠ 0) : (poleSubmatrix Q {i} (card_singleton i))⁻¹ 0 0 = (Q 0 i)⁻¹ := by
  have hdet : (poleSubmatrix Q {i} (card_singleton i)).det ≠ 0 := by
    rw [Matrix.det_fin_one, poleSubmatrix_rank_one_apply]; exact hq
  have hm := congrFun (congrFun (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)) 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, poleSubmatrix_rank_one_apply, Matrix.one_apply_eq] at hm
  exact eq_inv_of_mul_eq_one_right hm

private lemma mem_jkPoles_rank_one_iff {n : ℕ} (Q : Matrix (Fin 1) (Fin n) ℝ) (η : Fin 1 → ℝ)
    (I : Finset (Fin n)) :
    I ∈ jkPoles Q η ↔ ∃ i : Fin n, Q 0 i ≠ 0 ∧ 0 < η 0 / Q 0 i ∧ I = {i} := by
  rw [mem_jkPoles_iff, isJKPole_iff]; refine ⟨fun ⟨hI, hdet, hpos⟩ ↦ ?_, fun ⟨i, hq, h0, hI⟩ ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hI
    have hq : Q 0 i ≠ 0 := by simpa [Matrix.det_fin_one, poleSubmatrix_rank_one_apply] using hdet
    have h0 := hpos 0; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      poleSubmatrix_rank_one_inv Q i hq, mul_comm, ← div_eq_mul_inv] at h0; exact ⟨i, hq, h0, rfl⟩
  · subst hI; refine ⟨card_singleton i, by
      rw [Matrix.det_fin_one, poleSubmatrix_rank_one_apply]; exact hq, fun b ↦ ?_⟩
    rcases Fin.eq_zero b with rfl; rwa [Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      poleSubmatrix_rank_one_inv Q i hq, mul_comm, ← div_eq_mul_inv]

/-- Positive-chamber characterization of rank-1 poles (`0 < η 0`). -/
theorem mem_jkPoles_rank_one_pos {n : ℕ} (Q : Matrix (Fin 1) (Fin n) ℝ) {η : Fin 1 → ℝ}
    (hη : 0 < η 0) (I : Finset (Fin n)) : I ∈ jkPoles Q η ↔ ∃ i : Fin n, 0 < Q 0 i ∧ I = {i} := by
  rw [mem_jkPoles_rank_one_iff]; exact ⟨fun ⟨i, _, h0, hI⟩ ↦ ⟨i, (div_pos_iff_of_pos_left hη).mp h0,
    hI⟩, fun ⟨i, hq, hI⟩ ↦ ⟨i, hq.ne', div_pos hη hq, hI⟩⟩

/-- Negative-chamber characterization of rank-1 poles (`η 0 < 0`). -/
theorem mem_jkPoles_rank_one_neg {n : ℕ} (Q : Matrix (Fin 1) (Fin n) ℝ) {η : Fin 1 → ℝ}
    (hη : η 0 < 0) (I : Finset (Fin n)) : I ∈ jkPoles Q η ↔ ∃ i : Fin n, Q 0 i < 0 ∧ I = {i} := by
  rw [mem_jkPoles_rank_one_iff]; exact ⟨fun ⟨i, hq, h0, hI⟩ ↦ ⟨i, lt_of_not_ge fun hle ↦
    (div_neg_of_neg_of_pos hη (lt_of_le_of_ne hle hq.symm)).not_ge h0.le, hI⟩,
    fun ⟨i, hq, hI⟩ ↦ ⟨i, hq.ne, div_pos_of_neg_of_neg hη hq, hI⟩⟩

/-- Explicit coordinate `-ε i / Q 0 i` for the rank-1 pole `{i}`. -/
theorem polePoint_rank_one {n : ℕ} (Q : Matrix (Fin 1) (Fin n) ℝ) (i : Fin n)
    (hq : Q 0 i ≠ 0) (ε : Fin n → ℝ) :
    polePoint Q {i} (card_singleton i) ε 0 = -ε i / Q 0 i := by
  rw [polePoint_def, show (poleSubmatrix Q {i} (card_singleton i))ᵀ =
      poleSubmatrix Q {i} (card_singleton i) from by
    ext a b; rw [Matrix.transpose_apply, poleSubmatrix_rank_one_apply,
      poleSubmatrix_rank_one_apply], Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    poleSubmatrix_rank_one_inv Q i hq,
    mem_singleton.mp (({i} : Finset (Fin n)).orderIsoOfFin (card_singleton i) 0).2]; ring

/-- Explicit residue term at a rank-1 pole `{i}`. -/
theorem poleResidueTerm_rank_one {n : ℕ} (Q : Matrix (Fin 1) (Fin n) ℝ) (i : Fin n)
    (hq : Q 0 i ≠ 0) (f : (Fin 1 → ℝ) → ℝ) (ε : Fin n → ℝ) :
    poleResidueTerm Q {i} f ε = f (fun _ ↦ -ε i / Q 0 i) /
      (|Q 0 i| * ∏ j ∈ univ.erase i, (ε j - ε i * Q 0 j / Q 0 i)) := by
  rw [poleResidueTerm_of_card_eq _ (card_singleton i), Matrix.det_fin_one,
    poleSubmatrix_rank_one_apply, sdiff_singleton_eq_erase,
    show polePoint Q {i} (card_singleton i) ε = fun _ ↦ -ε i / Q 0 i from
      funext fun a ↦ by rcases Fin.eq_zero a with rfl; exact polePoint_rank_one Q i hq ε]
  congr 2; exact prod_congr rfl fun j _ ↦ by rw [equivChernRoot_def, Fin.sum_univ_one]; ring

private lemma lagrange_partial_fractions {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (p : ι → ℂ) (hp : Set.InjOn p s) (hs : s.Nonempty) {z : ℂ} (hz : ∀ i ∈ s, z ≠ p i) :
    (∏ i ∈ s, (z - p i))⁻¹ = ∑ i ∈ s, (∏ k ∈ s.erase i, (p i - p k))⁻¹ * (z - p i)⁻¹ := by
  have heval := congrArg (Polynomial.eval z) (Lagrange.sum_basis hp hs)
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at heval; rw [← one_div, ← heval, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_; rw [Lagrange.basis, Polynomial.eval_prod]
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, prod_mul_distrib]
  rw [← mul_prod_erase s (fun k ↦ z - p k) hi, div_eq_mul_inv, mul_inv, mul_comm (z - p i)⁻¹,
    ← mul_assoc, mul_assoc (∏ k ∈ s.erase i, (p i - p k)⁻¹), mul_inv_cancel₀
      (prod_ne_zero_iff.mpr fun k hk ↦ sub_ne_zero.mpr (hz k (mem_of_mem_erase hk))),
    mul_one, prod_inv_distrib]

/-- Rank-1 Cauchy contour integral bridge for `equivariantVolume`. -/
theorem circleIntegral_rank_one_eq_equivariantVolume {n : ℕ}
    (Q : Matrix (Fin 1) (Fin n) ℝ) (η : Fin 1 → ℝ) (t : Fin 1 → ℝ) (ε : Fin n → ℝ)
    (c : ℂ) (R : ℝ) (hη : 0 < η 0) (hR : 0 ≤ R) (hQ : ∀ i : Fin n, Q 0 i ≠ 0)
    (hpos : ∀ i : Fin n, 0 < Q 0 i → ((-ε i / Q 0 i : ℝ) : ℂ) ∈ Metric.ball c R)
    (hneg : ∀ i : Fin n, Q 0 i < 0 → ((-ε i / Q 0 i : ℝ) : ℂ) ∉ Metric.closedBall c R)
    (hdist : ∀ i j : Fin n, 0 < Q 0 i → 0 < Q 0 j → i ≠ j → -ε i / Q 0 i ≠ -ε j / Q 0 j) :
    ((2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(c, R),
      Complex.exp (z * (t 0 : ℂ)) / ∏ i : Fin n, ((ε i : ℂ) + (Q 0 i : ℂ) * z)) =
      (equivariantVolume Q η t ε : ℂ) := by
  classical
  let P := univ.filter fun i : Fin n ↦ 0 < Q 0 i; let N := univ.filter fun i : Fin n ↦ Q 0 i < 0
  let p : Fin n → ℂ := fun i ↦ ((-ε i / Q 0 i : ℝ) : ℂ)
  let g : ℂ → ℂ := fun z ↦ Complex.exp (z * (t 0 : ℂ)) / ∏ j ∈ N, ((ε j : ℂ) + (Q 0 j : ℂ) * z)
  have hpart : Disjoint P N ∧ P ∪ N = univ := ⟨disjoint_filter.mpr fun _ _ ↦ lt_asymm,
    by ext i; simpa [P, N] using lt_or_gt_of_ne (hQ i).symm⟩
  have hgnz : ∀ z ∈ Metric.closedBall c R, (∏ j ∈ N, ((ε j : ℂ) + (Q 0 j : ℂ) * z)) ≠ 0 := by
    intro z hz hprod; obtain ⟨j, hjN, hjz⟩ := prod_eq_zero_iff.mp hprod
    have hjq : Q 0 j < 0 := (mem_filter.mp hjN).2
    exact hneg j hjq (by rwa [show z = p j from by
      rw [← one_mul z, ← inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hjq.ne), mul_assoc,
        eq_neg_of_add_eq_zero_right hjz]; simp [p, div_eq_mul_inv, mul_comm]] at hz)
  have hgdiff : DifferentiableOn ℂ g (Metric.closedBall c R) := fun z hz ↦
    ((Complex.differentiableAt_exp.comp z (differentiableAt_id.mul (differentiableAt_const _))).div
      (by simpa [Finset.prod_fn] using DifferentiableAt.finsetProd (𝕜 := ℂ) fun j _ ↦
        (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
      (hgnz z hz)).differentiableWithinAt
  have hpoles_eq : (equivariantVolume Q η t ε : ℂ) = ∑ i ∈ P, Complex.exp (p i * (t 0 : ℂ)) /
      ((Q 0 i : ℂ) * ∏ j ∈ univ.erase i,
        ((ε j : ℂ) - (ε i : ℂ) * (Q 0 j : ℂ) / (Q 0 i : ℂ))) := by
    rw [equivariantVolume_def, jkResidue_def, Complex.ofReal_sum]
    refine (sum_bij (fun i _ ↦ {i}) (fun i hi ↦ (mem_jkPoles_rank_one_pos Q hη {i}).mpr
        ⟨i, (mem_filter.mp hi).2, rfl⟩) (fun _ _ _ _ h ↦ singleton_injective h)
      (fun I hI ↦ by obtain ⟨i, hq, rfl⟩ := (mem_jkPoles_rank_one_pos Q hη I).mp hI
                     exact ⟨i, mem_filter.mpr ⟨mem_univ _, hq⟩, rfl⟩)
      (fun i hi ↦ by have hqi : 0 < Q 0 i := (mem_filter.mp hi).2
                     rw [poleResidueTerm_rank_one Q i hqi.ne' _ ε]
                     simp [abs_of_pos hqi, p, mul_comm])).symm
  rw [hpoles_eq]; rcases P.eq_empty_or_nonempty with hP | hP
  · rw [show (fun z ↦ Complex.exp (z * (t 0 : ℂ)) / ∏ i : Fin n, ((ε i : ℂ) + (Q 0 i : ℂ) * z)) =
        g from funext fun z ↦ by dsimp [g]; rw [← hpart.2, prod_union hpart.1, hP]; simp,
      (hgdiff.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR,
      mul_zero, hP, sum_empty]
  · have hp_inj : Set.InjOn p P := fun i hi j hj h ↦ by
      by_contra hij; exact hdist i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 hij
        (Complex.ofReal_injective h)
    have hfactor (z : ℂ) : (∏ i : Fin n, ((ε i : ℂ) + (Q 0 i : ℂ) * z)) = (∏ j ∈ N,
        ((ε j : ℂ) + (Q 0 j : ℂ) * z)) * ((∏ i ∈ P, (Q 0 i : ℂ)) * (∏ i ∈ P, (z - p i))) := by
      rw [← hpart.2, prod_union hpart.1, mul_comm (∏ i ∈ P, _), ← prod_mul_distrib]
      congr 1; refine prod_congr rfl fun i hi ↦ ?_
      have hqi : (Q 0 i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_filter.mp hi).2.ne'
      simp only [p, Complex.ofReal_div, Complex.ofReal_neg]; field_simp [hqi]; ring
    let cTerm : Fin n → ℂ := fun i ↦
      (Q 0 i : ℂ)⁻¹ * (∏ k ∈ P.erase i, ((ε k : ℂ) + (Q 0 k : ℂ) * p i))⁻¹
    have hcongr : Set.EqOn
        (fun z ↦ Complex.exp (z * (t 0 : ℂ)) / ∏ i : Fin n, ((ε i : ℂ) + (Q 0 i : ℂ) * z))
        (fun z ↦ ∑ i ∈ P, cTerm i * ((z - p i)⁻¹ * g z)) (Metric.sphere c R) := fun z hz ↦ by
      have hzp : ∀ i ∈ P, z ≠ p i := fun i hi heq ↦ by
        have h1 := Metric.mem_ball.mp (hpos i (mem_filter.mp hi).2)
        have h2 := Metric.mem_sphere.mp hz; rw [heq] at h2; linarith
      dsimp only; rw [hfactor z, div_eq_mul_inv, mul_inv, mul_inv, lagrange_partial_fractions P p
        hp_inj hP hzp, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      have hc : (∏ k ∈ P, (Q 0 k : ℂ))⁻¹ * (∏ k ∈ P.erase i, (p i - p k))⁻¹ = cTerm i := by
        rw [← mul_prod_erase P (fun k ↦ (Q 0 k : ℂ)) hi, mul_inv, mul_assoc,
          ← mul_inv (∏ k ∈ P.erase i, (Q 0 k : ℂ)), ← prod_mul_distrib]
        congr 2; refine prod_congr rfl fun k hk ↦ ?_
        have hqk : (Q 0 k : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mem_filter.mp (mem_of_mem_erase hk)).2.ne'
        simp only [p, Complex.ofReal_div, Complex.ofReal_neg]; field_simp [hqk]; ring
      rw [← hc]; dsimp only [g]; rw [div_eq_mul_inv]; ring
    have hint_i (i : Fin n) (hi : i ∈ P) :
        CircleIntegrable (fun z ↦ cTerm i * ((z - p i)⁻¹ * g z)) c R :=
      (continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).inv₀ fun z hz h ↦ by
        dsimp at h; have h1 := Metric.mem_ball.mp (hpos i (mem_filter.mp hi).2)
        have h2 := Metric.mem_sphere.mp hz; rw [sub_eq_zero.mp h] at h2; linarith).mul
        (hgdiff.continuousOn.mono Metric.sphere_subset_closedBall))).circleIntegrable hR
    rw [circleIntegral.integral_congr hR hcongr, circleIntegral.integral_fun_sum hint_i,
      Finset.mul_sum]; refine sum_congr rfl fun i hi ↦ ?_
    have hci := hgdiff.circleIntegral_sub_inv_smul (hpos i (mem_filter.mp hi).2)
    simp only [smul_eq_mul] at hci; rw [circleIntegral.integral_const_mul, hci]
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [show (2 * Real.pi * Complex.I : ℂ)⁻¹ * (cTerm i * (2 * Real.pi * Complex.I * g (p i))) =
      cTerm i * g (p i) from by field_simp [h2pi]]
    have hsplit : univ.erase i = P.erase i ∪ N := by
      ext j; simp only [mem_erase, mem_univ, and_true, mem_union, P, N, mem_filter, true_and]
      exact ⟨fun hji ↦ (lt_or_gt_of_ne (hQ j).symm).elim (fun hgt ↦ Or.inl ⟨hji, hgt⟩) Or.inr,
        fun h ↦ h.elim And.left fun hlt heq ↦ lt_asymm (mem_filter.mp hi).2 (heq ▸ hlt)⟩
    dsimp only [cTerm, g]; rw [hsplit, prod_union (Disjoint.mono_left (erase_subset i P) hpart.1)]
    simp_rw [show ∀ j, (ε j : ℂ) + (Q 0 j : ℂ) * p i = (ε j : ℂ) - (ε i : ℂ) * (Q 0 j : ℂ) /
      (Q 0 i : ℂ) from fun j ↦ by simp only [p, Complex.ofReal_div, Complex.ofReal_neg]; ring]
    simp only [div_eq_mul_inv, mul_inv]; ring

/-! ### 3. Generating Functions, Divisor Operators, and Constant-Map Series -/

section GenFunAndSeries
variable {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)

/-- Fréchet derivative of a parameterized Jeffrey–Kirwan residue `jkResidue Q η (g * F · y) ε`. -/
theorem hasFDerivAt_jkResidue_comp {k : ℕ} (g : (Fin r → ℝ) → ℝ)
    (F : (Fin r → ℝ) → (Fin k → ℝ) → ℝ) (F' : (Fin r → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ)
    (ε : Fin n → ℝ) (x : Fin k → ℝ) (hF : ∀ φ, HasFDerivAt (F φ) (F' φ) x) :
    HasFDerivAt (fun y ↦ jkResidue Q η (fun φ ↦ g φ * F φ y) ε) (∑ I ∈ jkPoles Q η,
      if hI : I.card = r then poleResidueTerm Q I g ε • F' (polePoint Q I hI ε) else 0) x := by
  have hfun : (fun y ↦ jkResidue Q η (fun φ ↦ g φ * F φ y) ε) = fun y ↦ ∑ I ∈ jkPoles Q η,
      if hI : I.card = r then poleResidueTerm Q I g ε * F (polePoint Q I hI ε) y else 0 := by
    ext y
    simp only [jkResidue_def, poleResidueTerm_def]
    exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  rw [hfun]
  exact HasFDerivAt.fun_sum fun I _ ↦ by
    split_ifs with hI
    · exact (hF _).const_mul _
    · exact hasFDerivAt_const _ _

/-- Coordinate partial derivative under `jkResidue`. -/
theorem partialDeriv_jkResidue_comp {k : ℕ} (g : (Fin r → ℝ) → ℝ)
    (F : (Fin r → ℝ) → (Fin k → ℝ) → ℝ) (F' : (Fin r → ℝ) → (Fin k → ℝ) →L[ℝ] ℝ)
    (ε : Fin n → ℝ) (j : Fin k) (x : Fin k → ℝ) (hF : ∀ φ, HasFDerivAt (F φ) (F' φ) x) :
    partialDeriv j (fun y ↦ jkResidue Q η (fun φ ↦ g φ * F φ y) ε) x =
      jkResidue Q η (fun φ ↦ g φ * F' φ (Pi.single j 1)) ε := by
  rw [partialDeriv_def, (hasFDerivAt_jkResidue_comp Q η g F F' ε x hF).fderiv, sum_apply,
    jkResidue_def]
  refine sum_congr rfl fun I _ ↦ ?_; rw [poleResidueTerm_def]; split_ifs with hI
  · simp only [smul_apply, smul_eq_mul, poleResidueTerm_of_card_eq _ hI]; ring
  · simp [poleResidueTerm_def, hI]

/-- Fréchet derivative of `y ↦ exp (∑ i, w i * y i)`. -/
theorem hasFDerivAt_exp_lin {k : ℕ} (w : Fin k → ℝ) (x : Fin k → ℝ) :
    HasFDerivAt (fun y : Fin k → ℝ ↦ Real.exp (∑ i : Fin k, w i * y i))
      (Real.exp (∑ i : Fin k, w i * x i) •
        ∑ i : Fin k, w i • ContinuousLinearMap.proj (R := ℝ) i) x := by
  let L : (Fin k → ℝ) →L[ℝ] ℝ := ∑ i : Fin k, w i • ContinuousLinearMap.proj (R := ℝ) i
  exact (L.hasFDerivAt (x := x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp [L]) |>.exp

private lemma partialDeriv_jkResidue_exp {k : ℕ} (g : (Fin r → ℝ) → ℝ)
    (w : (Fin r → ℝ) → Fin k → ℝ) (ε : Fin n → ℝ) (j : Fin k) (x : Fin k → ℝ) :
    partialDeriv j (fun y ↦ jkResidue Q η (fun φ ↦ g φ * Real.exp (∑ i : Fin k, w φ i * y i)) ε)
        x = jkResidue Q η (fun φ ↦ (w φ j * g φ) * Real.exp (∑ i : Fin k, w φ i * x i)) ε := by
  rw [partialDeriv_jkResidue_comp Q η g _ _ ε j x (fun φ ↦ hasFDerivAt_exp_lin (w φ) x)]
  exact jkResidue_congr fun φ ↦ by
    simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]; ring

private lemma iteratedPartialDeriv_jkResidue_exp {k : ℕ} (w : (Fin r → ℝ) → Fin k → ℝ)
    (ε : Fin n → ℝ) {m : ℕ} (idx : Fin m → Fin k) (g : (Fin r → ℝ) → ℝ) (x : Fin k → ℝ) :
    iteratedPartialDeriv idx
        (fun y ↦ jkResidue Q η (fun φ ↦ g φ * Real.exp (∑ i : Fin k, w φ i * y i)) ε) x =
      jkResidue Q η
        (fun φ ↦ ((∏ s : Fin m, w φ (idx s)) * g φ) * Real.exp (∑ i : Fin k, w φ i * x i)) ε := by
  induction m generalizing g x with
  | zero => simp
  | succ m ih =>
    rw [iteratedPartialDeriv_succ, show iteratedPartialDeriv (fun s : Fin m ↦ idx s.succ) _ =
        fun y ↦ jkResidue Q η (fun φ ↦ ((∏ s : Fin m, w φ (idx s.succ)) * g φ) *
          Real.exp (∑ i : Fin k, w φ i * y i)) ε from funext fun y ↦ ih _ g y,
      partialDeriv_jkResidue_exp]
    exact jkResidue_congr fun φ ↦ by rw [Fin.prod_univ_succ]; ring

/-- Relation between $\mathrm{vol}_X(t, \epsilon)$ and $\mathbb{V}_X(\lambda, \epsilon)$
(Lemma 2.1). -/
theorem exp_dot_equivariantVolume_eq_genFun (lam ε : Fin n → ℝ) :
    Real.exp (∑ i : Fin n, ε i * lam i) *
        equivariantVolume Q η (fun a ↦ ∑ i : Fin n, Q a i * lam i) ε =
      equivariantIntersectionGenFun Q η lam ε := by
  rw [equivariantVolume_def, equivariantIntersectionGenFun_def, ← jkResidue_smul]
  refine jkResidue_congr fun φ ↦ ?_; rw [← Real.exp_add]; congr 1
  simp only [equivChernRoot_def, add_mul, sum_add_distrib, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]; congr 1; exact Finset.sum_comm

/-- Iterated partial derivatives of `equivariantIntersectionGenFun` insert Chern roots. -/
theorem iteratedPartialDeriv_genFun {m : ℕ} (idx : Fin m → Fin n) (lam ε : Fin n → ℝ) :
    iteratedPartialDeriv idx (fun l ↦ equivariantIntersectionGenFun Q η l ε) lam =
      jkResidue Q η (fun φ ↦ (∏ s : Fin m, equivChernRoot Q ε φ (idx s)) *
        Real.exp (∑ i : Fin n, equivChernRoot Q ε φ i * lam i)) ε := by
  rw [show (fun l ↦ equivariantIntersectionGenFun Q η l ε) = fun l ↦ jkResidue Q η
      (fun φ ↦ (1 : ℝ) * Real.exp (∑ i : Fin n, equivChernRoot Q ε φ i * l i)) ε from
    funext fun l ↦ by simp [equivariantIntersectionGenFun_def], iteratedPartialDeriv_jkResidue_exp]
  exact jkResidue_congr fun φ ↦ by ring

/-- Explicit Jeffrey–Kirwan residue formula for `equivariantIntersectionNumber`. -/
theorem equivariantIntersectionNumber_eq_jkResidue {m : ℕ} (idx : Fin m → Fin n) (ε : Fin n → ℝ) :
    equivariantIntersectionNumber Q η idx ε =
      jkResidue Q η (fun φ ↦ ∏ s : Fin m, equivChernRoot Q ε φ (idx s)) ε := by
  rw [equivariantIntersectionNumber_def, iteratedPartialDeriv_genFun]
  exact jkResidue_congr fun φ ↦ by simp

/-- Iterated divisor operators acting on `equivariantVolume` insert equivariant Chern roots. -/
theorem iteratedDivisorOp_equivariantVolume {m : ℕ} (idx : Fin m → Fin n) (t : Fin r → ℝ)
    (ε : Fin n → ℝ) :
    iteratedDivisorOp Q ε idx (fun s ↦ equivariantVolume Q η s ε) t =
      jkResidue Q η (fun φ ↦ (∏ s : Fin m, equivChernRoot Q ε φ (idx s)) *
        Real.exp (∑ a : Fin r, φ a * t a)) ε := by
  suffices hgen : ∀ {k : ℕ} (jdx : Fin k → Fin n) (g : (Fin r → ℝ) → ℝ) (s : Fin r → ℝ),
      iteratedDivisorOp Q ε jdx
          (fun u ↦ jkResidue Q η (fun φ ↦ g φ * Real.exp (∑ a : Fin r, φ a * u a)) ε) s =
        jkResidue Q η (fun φ ↦ ((∏ u : Fin k, equivChernRoot Q ε φ (jdx u)) * g φ) *
          Real.exp (∑ a : Fin r, φ a * s a)) ε by
    rw [show (fun s ↦ equivariantVolume Q η s ε) = fun s ↦ jkResidue Q η
        (fun φ ↦ (1 : ℝ) * Real.exp (∑ a : Fin r, φ a * s a)) ε from
      funext fun s ↦ by simp [equivariantVolume_def], hgen]
    exact jkResidue_congr fun φ ↦ by ring
  intro k; induction k with
  | zero => intro _ _ _; simp
  | succ k ih =>
    intro jdx g s
    rw [iteratedDivisorOp_succ, show iteratedDivisorOp Q ε (fun u ↦ jdx u.succ) _ = fun u ↦
        jkResidue Q η (fun φ ↦ ((∏ v : Fin k, equivChernRoot Q ε φ (jdx v.succ)) * g φ) *
          Real.exp (∑ a : Fin r, φ a * u a)) ε from funext fun u ↦ ih _ g u, divisorOp_def]
    simp_rw [partialDeriv_jkResidue_exp, ← jkResidue_smul, ← jkResidue_sum, ← jkResidue_add]
    refine jkResidue_congr fun φ ↦ ?_; rw [Fin.prod_univ_succ, equivChernRoot_def]
    simp only [mul_assoc, add_mul, Finset.sum_mul]; congr 1; exact sum_congr rfl fun _ _ ↦ by ring

/-- Equivariant intersection numbers via iterated divisor operators
(Definition 2.2). -/
theorem iteratedDivisorOp_equivariantVolume_zero {m : ℕ} (idx : Fin m → Fin n) (ε : Fin n → ℝ) :
    iteratedDivisorOp Q ε idx (fun t ↦ equivariantVolume Q η t ε) 0 =
      equivariantIntersectionNumber Q η idx ε := by
  rw [iteratedDivisorOp_equivariantVolume, equivariantIntersectionNumber_eq_jkResidue]
  exact jkResidue_congr fun φ ↦ by simp

/-- Single-divisor intersection identity. -/
theorem divisorOp_equivariantVolume_zero (i : Fin n) (ε : Fin n → ℝ) :
    divisorOp Q ε i (fun t ↦ equivariantVolume Q η t ε) 0 =
      partialDeriv i (fun lam ↦ equivariantIntersectionGenFun Q η lam ε) 0 := by
  simpa [iteratedDivisorOp_succ, iteratedDivisorOp_zero, iteratedPartialDeriv_succ,
    iteratedPartialDeriv_zero, equivariantIntersectionNumber_def] using
    iteratedDivisorOp_equivariantVolume_zero Q η ![i] ε

/-- Permutation symmetry of `equivariantIntersectionNumber`. -/
theorem equivariantIntersectionNumber_comp_equiv {m : ℕ} (σ : Equiv.Perm (Fin m))
    (idx : Fin m → Fin n) (ε : Fin n → ℝ) :
    equivariantIntersectionNumber Q η (idx ∘ σ) ε = equivariantIntersectionNumber Q η idx ε := by
  simp only [equivariantIntersectionNumber_eq_jkResidue]
  exact jkResidue_congr fun φ ↦ Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- Left transposition symmetry $C_{i, j, k}(\epsilon) = C_{j, i, k}(\epsilon)$. -/
theorem tripleEquivIntersection_swap_left (i j k : Fin n) (ε : Fin n → ℝ) :
    tripleEquivIntersection Q η i j k ε = tripleEquivIntersection Q η j i k ε := by
  simp only [tripleEquivIntersection_def, equivariantIntersectionNumber_eq_jkResidue,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact jkResidue_congr fun φ ↦ by dsimp; ring

/-- Right transposition symmetry $C_{i, j, k}(\epsilon) = C_{i, k, j}(\epsilon)$. -/
theorem tripleEquivIntersection_swap_right (i j k : Fin n) (ε : Fin n → ℝ) :
    tripleEquivIntersection Q η i j k ε = tripleEquivIntersection Q η i k j ε := by
  simp only [tripleEquivIntersection_def, equivariantIntersectionNumber_eq_jkResidue,
    Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact jkResidue_congr fun φ ↦ by dsimp; ring

private lemma equivariantIntersectionHomog_eq_jkResidue (m : ℕ) (lam ε : Fin n → ℝ) :
    equivariantIntersectionHomog Q η m lam ε = jkResidue Q η
      (fun φ ↦ (∑ i : Fin n, equivChernRoot Q ε φ i * lam i) ^ m / (m.factorial : ℝ)) ε := by
  rw [equivariantIntersectionHomog_def]
  simp_rw [equivariantIntersectionNumber_eq_jkResidue, mul_comm _ (∏ s, lam _), ← jkResidue_smul]
  rw [← jkResidue_sum, ← jkResidue_smul]; refine jkResidue_congr fun φ ↦ ?_
  rw [div_eq_inv_mul, sum_pow']; congr 1
  exact sum_congr rfl fun _ _ ↦ by rw [prod_mul_distrib, mul_comm]

/-- Power-series expansion of $\mathbb{V}_X(\lambda, \epsilon)$. -/
theorem hasSum_equivariantIntersectionHomog (lam ε : Fin n → ℝ) :
    HasSum (fun m : ℕ ↦ equivariantIntersectionHomog Q η m lam ε)
      (equivariantIntersectionGenFun Q η lam ε) := by
  simp_rw [equivariantIntersectionHomog_eq_jkResidue, jkResidue_def, poleResidueTerm_def]
  rw [equivariantIntersectionGenFun_def, jkResidue_def]
  refine hasSum_sum fun I _ ↦ ?_; rw [poleResidueTerm_def]; split_ifs with hI
  · have hexp : HasSum (fun m : ℕ ↦ (∑ i : Fin n, equivChernRoot Q ε (polePoint Q I hI ε) i *
        lam i) ^ m / (m.factorial : ℝ))
        (Real.exp (∑ i : Fin n, equivChernRoot Q ε (polePoint Q I hI ε) i * lam i)) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
    simpa [div_eq_mul_inv, mul_comm] using hexp.mul_left ((|(poleSubmatrix Q I hI).det| *
      ∏ j ∈ univ \ I, equivChernRoot Q ε (polePoint Q I hI ε) j)⁻¹)
  · exact hasSum_zero

/-- Divisor-operator series. -/
theorem hasSum_iteratedDivisorOp_equivariantVolume (lam ε : Fin n → ℝ) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℝ))⁻¹ * ∑ idx : Fin m → Fin n, (∏ s : Fin m, lam (idx s))
        * iteratedDivisorOp Q ε idx (fun t ↦ equivariantVolume Q η t ε) 0)
      (equivariantIntersectionGenFun Q η lam ε) := by
  refine (hasSum_equivariantIntersectionHomog Q η lam ε).congr_fun fun m ↦ ?_
  rw [equivariantIntersectionHomog_def]; congr 1
  exact sum_congr rfl fun _ _ ↦ by rw [iteratedDivisorOp_equivariantVolume_zero, mul_comm]

/-- Identification $N_{0,0}(\lambda, \epsilon) = \mathbb{V}^{(3)}(\lambda, \epsilon)$. -/
theorem equivConstMapZero_eq_homog_three (lam ε : Fin n → ℝ) :
    equivConstMapZero Q η lam ε = equivariantIntersectionHomog Q η 3 lam ε := by
  have hidx (idx : Fin 3 → Fin n) : ![idx 0, idx 1, idx 2] = idx := by ext s; fin_cases s <;> rfl
  rw [equivConstMapZero_def, equivariantIntersectionHomog_def]
  let e : (Fin 3 → Fin n) ≃ Fin n × Fin n × Fin n :=
    ⟨fun idx ↦ (idx 0, idx 1, idx 2), fun p ↦ ![p.1, p.2.1, p.2.2], hidx, fun ⟨_, _, _⟩ ↦ rfl⟩
  rw [Fintype.sum_equiv e _ (fun p ↦ tripleEquivIntersection Q η p.1 p.2.1 p.2.2 ε *
    lam p.1 * lam p.2.1 * lam p.2.2) (fun idx ↦ by
      simp only [e, Equiv.coe_fn_mk, tripleEquivIntersection_def, Fin.prod_univ_three, hidx,
        mul_assoc])]
  simp only [Fintype.sum_prod_type]; norm_num [Nat.factorial]

/-- Residue expression for $N_{0,0}(\lambda, \epsilon)$. -/
theorem equivConstMapZero_eq_jkResidue (lam ε : Fin n → ℝ) :
    equivConstMapZero Q η lam ε = (1 / 6 : ℝ) *
      jkResidue Q η (fun φ ↦ (∑ i : Fin n, equivChernRoot Q ε φ i * lam i) ^ 3) ε := by
  rw [equivConstMapZero_eq_homog_three, equivariantIntersectionHomog_eq_jkResidue]
  simp_rw [div_eq_inv_mul, jkResidue_smul]; norm_num [Nat.factorial]

end GenFunAndSeries

end Papers.arxiv_2502_20444
