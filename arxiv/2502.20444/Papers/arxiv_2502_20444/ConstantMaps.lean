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

public import Papers.arxiv_2502_20444.EquivariantVolume

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Shift Invariance, Higher-Genus Constant Maps, Mesonic Twist, and Geometric R-Charges

Formalizes Lemmas 2.2 and 2.3, the genus-one and higher-genus constant-map theorems, Section 2.3
(Calabi–Yau cones, mesonic twist, and mesonic constraint), and Section 6.1 (Sasakian volume,
master volume, and geometric R-charges) of Luca Cassia and Kiril Hristov, *Constant maps in
equivariant topological strings and geometric modeling of fluxes* (`arXiv:2502.20444v4`).

## Main declarations

- `Papers.arxiv_2502_20444.equivariantIntersectionGenFun_shift_eps`,
  `Papers.arxiv_2502_20444.sum_mul_partialDeriv_eps_genFun_eq_zero`,
  `Papers.arxiv_2502_20444.existsUnique_reducedGenFun`
- `Papers.arxiv_2502_20444.sum_mul_divisorOp_equivariantVolume`,
  `Papers.arxiv_2502_20444.sum_mul_partialDeriv_genFun`,
  `Papers.arxiv_2502_20444.sum_mul_partialDeriv_reducedGenFun`
- `Papers.arxiv_2502_20444.equivConstMapOne_eq_jkResidue_chernClass`,
  `Papers.arxiv_2502_20444.equivConstMapOne_eq_altEquivConstMapOne_of_threefold`,
  `Papers.arxiv_2502_20444.equivConstMapHigher_eq_jkResidue_chernClass`,
  `Papers.arxiv_2502_20444.jkResidue_chernClass_top_eq_orbifoldEulerNumber`,
  `Papers.arxiv_2502_20444.equivConstMapHigher_eq_classical_of_threefold`
- `Papers.arxiv_2502_20444.equivConstMapZero_of_isMesonicTwist`,
  `Papers.arxiv_2502_20444.equivConstMapOne_of_isMesonicTwist`,
  `Papers.arxiv_2502_20444.isMesonicEquivConstraint_iff_jkResidue`,
  `Papers.arxiv_2502_20444.reducedMesonicEps`,
  `Papers.arxiv_2502_20444.effectiveEquivParam_reducedMesonicEps`
- `Papers.arxiv_2502_20444.sasakianVolume`,
  `Papers.arxiv_2502_20444.sasakianDivisorVolume`,
  `Papers.arxiv_2502_20444.masterVolume`,
  `Papers.arxiv_2502_20444.geometricRCharge`,
  `Papers.arxiv_2502_20444.geometricRCharge_eq_eps_mul`

## Source correspondence

- `main.tex` (`arXiv:2502.20444v4`, Sections 2.2, 2.3 & 6.1):
  Lemma 2.2, Lemma 2.3, `\label{eq:mesonicconstraint}` (and Footnote 6),
  `\label{eq:importantrelation}`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2502_20444

open AlgebraicTopology Finset Matrix

/-! ### 1. Shift Invariance, Reduced Lift, and Cokernel Identities (Lemmas 2.2 & 2.3) -/

private lemma polePoint_shift_eps {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ)
    (I : Finset (Fin n)) (hI : I.card = r) (hdet : (poleSubmatrix Q I hI).det ≠ 0)
    (ε : Fin n → ℝ) (φ₀ : Fin r → ℝ) :
    polePoint Q I hI (fun i ↦ ε i + ∑ a : Fin r, φ₀ a * Q a i) = polePoint Q I hI ε - φ₀ := by
  rw [polePoint_def, polePoint_def]
  have hinv : (poleSubmatrix Q I hI)ᵀ⁻¹ * (poleSubmatrix Q I hI)ᵀ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by simpa [Matrix.det_transpose] using hdet))
  rw [show (fun b : Fin r ↦ ε (I.orderIsoOfFin hI b).1 + ∑ a : Fin r, φ₀ a *
      Q a (I.orderIsoOfFin hI b).1) = (fun b ↦ ε (I.orderIsoOfFin hI b).1) +
        (poleSubmatrix Q I hI)ᵀ.mulVec φ₀ from by
      ext b; simp [Matrix.mulVec, dotProduct, mul_comm],
    Matrix.mulVec_add, neg_add, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]; rfl

section ShiftAndCokernel
variable {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)

/-- Finite shift invariance of `equivariantIntersectionGenFun`
(Lemma 2.2). -/
theorem equivariantIntersectionGenFun_shift_eps (lam ε : Fin n → ℝ) (φ₀ : Fin r → ℝ) :
    equivariantIntersectionGenFun Q η lam (fun i ↦ ε i + ∑ a : Fin r, φ₀ a * Q a i) =
      equivariantIntersectionGenFun Q η lam ε := by
  simp only [equivariantIntersectionGenFun_def, jkResidue_def, poleResidueTerm_def]
  refine sum_congr rfl fun I hI' ↦ ?_; split_ifs with hI
  · have hroot (j : Fin n) : equivChernRoot Q (fun i ↦ ε i + ∑ a : Fin r, φ₀ a * Q a i)
        (polePoint Q I hI (fun i ↦ ε i + ∑ a : Fin r, φ₀ a * Q a i)) j =
        equivChernRoot Q ε (polePoint Q I hI ε) j := by
      rw [polePoint_shift_eps Q I hI ((mem_jkPoles_iff.mp hI').2.1) ε φ₀, equivChernRoot_def,
        equivChernRoot_def]; simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]; ring
    simp_rw [hroot]
  · rfl

/-- Regularity of `ε` guarantees differentiability of `equivariantIntersectionGenFun Q η lam`. -/
theorem differentiableAt_equivariantIntersectionGenFun (lam : Fin n → ℝ) {ε : Fin n → ℝ}
    (hreg : IsRegularEquivParam Q η ε) :
    DifferentiableAt ℝ (equivariantIntersectionGenFun Q η lam) ε := by
  rw [show equivariantIntersectionGenFun Q η lam = fun x ↦ ∑ I ∈ jkPoles Q η,
      if hI : I.card = r then Real.exp (∑ i : Fin n, equivChernRoot Q x (polePoint Q I hI x) i *
        lam i) * (|(poleSubmatrix Q I hI).det| *
          ∏ j ∈ univ \ I, equivChernRoot Q x (polePoint Q I hI x) j)⁻¹ else 0 from funext fun x ↦ by
      simp [equivariantIntersectionGenFun_def, jkResidue_def, poleResidueTerm_def, div_eq_mul_inv]]
  refine DifferentiableAt.fun_sum fun I hI' ↦ ?_; split_ifs with hI
  · have hroot (j : Fin n) : DifferentiableAt ℝ
        (fun x : Fin n → ℝ ↦ equivChernRoot Q x (polePoint Q I hI x) j) ε := by
      rw [show (fun x : Fin n → ℝ ↦ equivChernRoot Q x (polePoint Q I hI x) j) = fun x ↦ x j +
          ∑ a : Fin r, -(∑ b : Fin r, (poleSubmatrix Q I hI)ᵀ⁻¹ a b *
            x (I.orderIsoOfFin hI b).1) * Q a j from
        funext fun x ↦ by simp [equivChernRoot_def, polePoint_def, Matrix.mulVec, dotProduct]]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).differentiableAt.add
        (DifferentiableAt.fun_sum fun a _ ↦ ((DifferentiableAt.fun_sum fun b _ ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
            _).differentiableAt).const_mul _).neg).mul (differentiableAt_const _))
    exact ((HasFDerivAt.fun_sum fun i _ ↦ (hroot i).hasFDerivAt.mul_const (lam i)).exp
        ).differentiableAt.fun_mul
      ((((HasFDerivAt.finsetProd fun j _ ↦ (hroot j).hasFDerivAt).const_mul _).differentiableAt
        ).fun_inv (mul_ne_zero (abs_ne_zero.mpr (mem_jkPoles_iff.mp hI').2.1)
          (prod_ne_zero_iff.mpr fun j hj ↦ hreg I hI' hI j hj)))
  · exact differentiableAt_const _

/-- Differential shift invariance $\sum_i Q_i^a \partial_{\epsilon_i} \mathbb{V}_X = 0$
(Lemma 2.2). -/
theorem sum_mul_partialDeriv_eps_genFun_eq_zero (lam : Fin n → ℝ) {ε : Fin n → ℝ}
    (hreg : IsRegularEquivParam Q η ε) (a : Fin r) :
    ∑ i : Fin n, Q a i * partialDeriv i (equivariantIntersectionGenFun Q η lam) ε = 0 := by
  classical
  let γ : ℝ → Fin n → ℝ := fun s i ↦ ε i + s * Q a i
  have hconst : (fun s ↦ equivariantIntersectionGenFun Q η lam (γ s)) =
      fun _ ↦ equivariantIntersectionGenFun Q η lam ε := funext fun s ↦ by
    rw [show γ s = fun i ↦ ε i + ∑ b : Fin r, (Pi.single a s : Fin r → ℝ) b * Q b i from
      funext fun i ↦ by dsimp [γ]; simp [Pi.single_apply],
      equivariantIntersectionGenFun_shift_eps]
  have hγ_der : HasDerivAt γ (fun i ↦ Q a i) (0 : ℝ) := by
    rw [show γ = fun s ↦ ε + s • (fun i ↦ Q a i) from funext fun s ↦ funext fun i ↦ by simp [γ]]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fun i : Fin n ↦ Q a i)).const_add ε
  have h0 : γ 0 = ε := funext fun i ↦ by simp [γ]
  have hcomp := (h0 ▸ (differentiableAt_equivariantIntersectionGenFun Q η lam hreg).hasFDerivAt
    ).comp_hasDerivAt (0 : ℝ) hγ_der
  dsimp only [Function.comp_def] at hcomp; rw [hconst] at hcomp
  have hzero := HasDerivAt.unique hcomp (hasDerivAt_const (0 : ℝ) _)
  rw [show (fun i ↦ Q a i) = ∑ i : Fin n, (Q a i) • Pi.single i (1 : ℝ) from
    funext fun j ↦ by simp [Pi.single_apply], map_sum, h0] at hzero
  simpa [partialDeriv_def] using hzero

/-- Existence and uniqueness of the reduced lift $\tilde{\mathbb{V}}_X(\lambda, \nu)$
(`main.tex` line 611). -/
theorem existsUnique_reducedGenFun {d : ℕ} (v : Matrix (Fin n) (Fin d) ℝ)
    (hsurj : Function.Surjective (effectiveEquivParam v)) (hker : ∀ ε : Fin n → ℝ,
      effectiveEquivParam v ε = 0 →
        ∃ φ₀ : Fin r → ℝ, ∀ i : Fin n, ε i = ∑ a : Fin r, φ₀ a * Q a i) :
    ∃! Btilde : (Fin n → ℝ) → (Fin d → ℝ) → ℝ,
      ∀ lam ε, Btilde lam (effectiveEquivParam v ε) = equivariantIntersectionGenFun Q η lam ε := by
  have hfib (lam : Fin n → ℝ) {ε₁ ε₂ : Fin n → ℝ}
      (heq : effectiveEquivParam v ε₁ = effectiveEquivParam v ε₂) :
      equivariantIntersectionGenFun Q η lam ε₁ = equivariantIntersectionGenFun Q η lam ε₂ := by
    obtain ⟨φ₀, hφ₀⟩ := hker (ε₁ - ε₂) (by
      ext α; have hα := congrFun heq α; simp only [effectiveEquivParam_apply, Pi.sub_apply, mul_sub,
        sum_sub_distrib, Pi.zero_apply] at hα ⊢; linarith)
    rw [show ε₁ = fun i ↦ ε₂ i + ∑ a : Fin r, φ₀ a * Q a i from
      funext fun i ↦ by have := hφ₀ i; simp only [Pi.sub_apply] at this; linarith,
      equivariantIntersectionGenFun_shift_eps]
  refine ⟨fun lam ν ↦ equivariantIntersectionGenFun Q η lam (Function.surjInv hsurj ν),
    fun lam ε ↦ hfib lam (Function.surjInv_eq hsurj _), fun B' hB' ↦ ?_⟩
  ext lam ν; obtain ⟨ε, rfl⟩ := hsurj ν; rw [hB' lam ε, hfib lam (Function.surjInv_eq hsurj _)]

end ShiftAndCokernel

/-- Shift invariance of `effectiveEquivParam v` under `IsFanCokernel Q v`. -/
theorem effectiveEquivParam_shift_eps {r n d : ℕ} {Q : Matrix (Fin r) (Fin n) ℝ}
    {v : Matrix (Fin n) (Fin d) ℝ} (hv : IsFanCokernel Q v) (ε : Fin n → ℝ) (φ₀ : Fin r → ℝ) :
    effectiveEquivParam v (fun i ↦ ε i + ∑ a : Fin r, φ₀ a * Q a i) = effectiveEquivParam v ε := by
  ext α; simp only [effectiveEquivParam_apply, mul_add, sum_add_distrib, Finset.mul_sum]
  rw [add_eq_left, Finset.sum_comm]; refine sum_eq_zero fun a _ ↦ ?_
  rw [show (∑ i : Fin n, v i α * (φ₀ a * Q a i)) = φ₀ a * ∑ i : Fin n, Q a i * v i α from by
    rw [Finset.mul_sum]; exact sum_congr rfl fun i _ ↦ by ring, hv a α, mul_zero]

private lemma sum_mul_equivChernRoot_of_isFanCokernel {r n d : ℕ} {Q : Matrix (Fin r) (Fin n) ℝ}
    {v : Matrix (Fin n) (Fin d) ℝ} (hv : IsFanCokernel Q v) (α : Fin d) (ε : Fin n → ℝ)
    (φ : Fin r → ℝ) :
    ∑ i : Fin n, v i α * equivChernRoot Q ε φ i = effectiveEquivParam v ε α := by
  simp only [equivChernRoot_def, mul_add, sum_add_distrib, effectiveEquivParam_apply,
    Finset.mul_sum]
  rw [add_eq_left, Finset.sum_comm]; refine sum_eq_zero fun a _ ↦ ?_
  rw [show (∑ i : Fin n, v i α * (φ a * Q a i)) = φ a * ∑ i : Fin n, Q a i * v i α from by
    rw [Finset.mul_sum]; exact sum_congr rfl fun i _ ↦ by ring, hv a α, mul_zero]

/-- Cokernel divisor identity $v^i_\alpha \mathcal{D}_i \mathrm{vol}_X = \nu_\alpha \mathrm{vol}_X$
(Lemma 2.3, `main.tex` line 623). -/
theorem sum_mul_divisorOp_equivariantVolume {r n d : ℕ} {Q : Matrix (Fin r) (Fin n) ℝ}
    {v : Matrix (Fin n) (Fin d) ℝ} (hv : IsFanCokernel Q v) (η : Fin r → ℝ) (α : Fin d)
    (t : Fin r → ℝ) (ε : Fin n → ℝ) :
    ∑ i : Fin n, v i α * divisorOp Q ε i (fun s ↦ equivariantVolume Q η s ε) t =
      effectiveEquivParam v ε α * equivariantVolume Q η t ε := by
  have hdiv (i : Fin n) : divisorOp Q ε i (fun s ↦ equivariantVolume Q η s ε) t =
      jkResidue Q η (fun φ ↦ equivChernRoot Q ε φ i * Real.exp (∑ a : Fin r, φ a * t a)) ε := by
    simpa [iteratedDivisorOp_succ, iteratedDivisorOp_zero] using
      iteratedDivisorOp_equivariantVolume Q η ![i] t ε
  simp_rw [hdiv, ← jkResidue_smul]; rw [← jkResidue_sum, equivariantVolume_def, ← jkResidue_smul]
  exact jkResidue_congr fun φ ↦ by
    simp_rw [← mul_assoc, ← Finset.sum_mul, sum_mul_equivChernRoot_of_isFanCokernel hv]

/-- Cokernel derivative identity
$v^i_\alpha \partial_{\lambda^i} \mathbb{V}_X = \nu_\alpha \mathbb{V}_X$
(Lemma 2.3). -/
theorem sum_mul_partialDeriv_genFun {r n d : ℕ} {Q : Matrix (Fin r) (Fin n) ℝ}
    {v : Matrix (Fin n) (Fin d) ℝ} (hv : IsFanCokernel Q v) (η : Fin r → ℝ) (α : Fin d)
    (lam ε : Fin n → ℝ) :
    ∑ i : Fin n, v i α * partialDeriv i (fun l ↦ equivariantIntersectionGenFun Q η l ε) lam =
      effectiveEquivParam v ε α * equivariantIntersectionGenFun Q η lam ε := by
  have hder (i : Fin n) : partialDeriv i (fun l ↦ equivariantIntersectionGenFun Q η l ε) lam =
      jkResidue Q η (fun φ ↦ equivChernRoot Q ε φ i *
        Real.exp (∑ j : Fin n, equivChernRoot Q ε φ j * lam j)) ε := by
    simpa [iteratedPartialDeriv_succ, iteratedPartialDeriv_zero] using
      iteratedPartialDeriv_genFun Q η ![i] lam ε
  simp_rw [hder, ← jkResidue_smul]
  rw [← jkResidue_sum, equivariantIntersectionGenFun_def, ← jkResidue_smul]
  exact jkResidue_congr fun φ ↦ by
    simp_rw [← mul_assoc, ← Finset.sum_mul, sum_mul_equivChernRoot_of_isFanCokernel hv]

/-- Reduced cokernel identity
$v^i_\alpha \partial_{\lambda^i} \tilde{\mathbb{V}}_X = \nu_\alpha \tilde{\mathbb{V}}_X$
(Lemma 2.3, `main.tex` line 630). -/
theorem sum_mul_partialDeriv_reducedGenFun {r n d : ℕ} {Q : Matrix (Fin r) (Fin n) ℝ}
    {v : Matrix (Fin n) (Fin d) ℝ} (hv : IsFanCokernel Q v) (η : Fin r → ℝ)
    {Btilde : (Fin n → ℝ) → (Fin d → ℝ) → ℝ}
    (hB : ∀ lam ε, Btilde lam (effectiveEquivParam v ε) = equivariantIntersectionGenFun Q η lam ε)
    (α : Fin d) (lam : Fin n → ℝ) {ν : Fin d → ℝ} {ε : Fin n → ℝ}
    (hν : ν = effectiveEquivParam v ε) :
    ∑ i : Fin n, v i α * partialDeriv i (fun l ↦ Btilde l ν) lam = ν α * Btilde lam ν := by
  subst hν; rw [show (fun l ↦ Btilde l (effectiveEquivParam v ε)) =
    fun l ↦ equivariantIntersectionGenFun Q η l ε from funext fun l ↦ hB l ε, hB lam ε]
  exact sum_mul_partialDeriv_genFun hv η α lam ε

/-- Calabi–Yau specialization of the cokernel derivative identity at $\lambda = 0$. -/
theorem sum_partialDeriv_genFun_zero_of_isCalabiYauCharge {r n : ℕ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (hCY : IsCalabiYauCharge Q) (η : Fin r → ℝ) (ε : Fin n → ℝ) :
    ∑ i : Fin n, partialDeriv i (fun l ↦ equivariantIntersectionGenFun Q η l ε) 0 =
      (∑ i : Fin n, ε i) * mesonicEquivVolume Q η ε := by
  let v : Matrix (Fin n) (Fin 1) ℝ := fun _ _ ↦ 1
  have h := sum_mul_partialDeriv_genFun (v := v) (fun a _ ↦ by simpa [v] using hCY a) η 0 0 ε
  have hgen0 : equivariantIntersectionGenFun Q η 0 ε = mesonicEquivVolume Q η ε := by
    have h0 := (exp_dot_equivariantVolume_eq_genFun Q η 0 ε).symm
    simpa [mesonicEquivVolume_def, show (fun _ : Fin r ↦ (0 : ℝ)) = 0 from rfl] using h0
  rw [effectiveEquivParam_apply] at h; simpa [v, hgen0] using h

/-! ### 2. Genus-1, Higher-Genus, Scaling, and Euler-Characteristic Theorems -/

/-- Second elementary symmetric sum `chernClass x 2` as an ordered pair sum. -/
theorem chernClass_two_eq_sum_filter {n : ℕ} (x : Fin n → ℝ) :
    chernClass x 2 = ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), x i * x j := by
  rw [chernClass_eq_sum_powersetCard]; symm; rw [Finset.sum_sigma']
  refine sum_bij (fun p _ ↦ {p.1, p.2})
    (fun p hp ↦ by
      have h : p.1 < p.2 := by simpa using (mem_sigma.mp hp).2
      simp [mem_powersetCard, card_pair h.ne])
    (fun p₁ hp₁ p₂ hp₂ h ↦ by
      rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
      have h1 : a₁ < b₁ := by simpa using (mem_sigma.mp hp₁).2
      have h2 : a₂ < b₂ := by simpa using (mem_sigma.mp hp₂).2
      have ha : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := h ▸ mem_insert_self _ _
      have hb : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      have hc : a₂ ∈ ({a₁, b₁} : Finset (Fin n)) := h.symm ▸ mem_insert_self _ _
      rw [Fin.lt_def] at h1 h2; simp only [mem_insert, mem_singleton, Fin.ext_iff] at ha hb hc
      have ea : a₁ = a₂ := Fin.ext (by omega); have eb : b₁ = b₂ := Fin.ext (by omega)
      subst ea; subst eb; rfl)
    (fun t ht ↦ by obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
                   exact (lt_or_gt_of_ne hab).elim (fun h ↦ ⟨⟨a, b⟩, by simp [h], rfl⟩)
                     fun h ↦ ⟨⟨b, a⟩, by simp [h], pair_comm b a⟩)
    (fun p hp ↦ (prod_pair (by simpa using (mem_sigma.mp hp).2 : p.1 < p.2).ne).symm)

/-- Third elementary symmetric sum `chernClass x 3` as an ordered triple sum. -/
theorem chernClass_three_eq_sum_filter {n : ℕ} (x : Fin n → ℝ) :
    chernClass x 3 = ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·),
      ∑ k ∈ univ.filter (j < ·), x i * x j * x k := by
  rw [chernClass_eq_sum_powersetCard]; symm; rw [Finset.sum_sigma', Finset.sum_sigma']
  refine sum_bij (fun p _ ↦ {p.1.1, p.1.2, p.2})
    (fun p hp ↦ by
      have h12 : p.1.1 < p.1.2 := by simpa using (mem_sigma.mp (mem_sigma.mp hp).1).2
      have h23 : p.1.2 < p.2 := by simpa using (mem_sigma.mp hp).2
      rw [mem_powersetCard]; refine ⟨subset_univ _, ?_⟩
      rw [card_insert_of_notMem (by simp [h12.ne, (h12.trans h23).ne]), card_pair h23.ne])
    (fun p₁ hp₁ p₂ hp₂ h ↦ by
      rcases p₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases p₂ with ⟨⟨a₂, b₂⟩, c₂⟩
      have h12 : a₁ < b₁ := by simpa using (mem_sigma.mp (mem_sigma.mp hp₁).1).2
      have h23 : b₁ < c₁ := by simpa using (mem_sigma.mp hp₁).2
      have k12 : a₂ < b₂ := by simpa using (mem_sigma.mp (mem_sigma.mp hp₂).1).2
      have k23 : b₂ < c₂ := by simpa using (mem_sigma.mp hp₂).2
      have hm1 : a₁ ∈ ({a₂, b₂, c₂} : Finset (Fin n)) := h ▸ mem_insert_self _ _
      have hm2 : b₁ ∈ ({a₂, b₂, c₂} : Finset (Fin n)) := h ▸ mem_insert_of_mem (mem_insert_self _ _)
      have hm3 : c₁ ∈ ({a₂, b₂, c₂} : Finset (Fin n)) :=
        h ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      have hn1 : a₂ ∈ ({a₁, b₁, c₁} : Finset (Fin n)) := h.symm ▸ mem_insert_self _ _
      have hn3 : c₂ ∈ ({a₁, b₁, c₁} : Finset (Fin n)) :=
        h.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
      simp only [mem_insert, mem_singleton, Fin.ext_iff] at hm1 hm2 hm3 hn1 hn3
      rw [Fin.lt_def] at h12 h23 k12 k23
      have ea : a₁ = a₂ := Fin.ext (by omega); have eb : b₁ = b₂ := Fin.ext (by omega)
      have ec : c₁ = c₂ := Fin.ext (by omega); subst ea; subst eb; subst ec; rfl)
    (fun t ht ↦ by
      have hlen : (t.sort (· ≤ ·)).length = 3 := by
        rw [Finset.length_sort, (mem_powersetCard.mp ht).2]
      obtain ⟨a, b, c, habc⟩ : ∃ a b c, t.sort (· ≤ ·) = [a, b, c] := by
        match t.sort (· ≤ ·), hlen with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
      have hs := t.pairwise_sort (· ≤ ·); have hn := t.sort_nodup (· ≤ ·); rw [habc] at hs hn
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.nodup_cons, not_or] at hs hn
      refine ⟨⟨⟨a, b⟩, c⟩, by simp [lt_of_le_of_ne hs.1.1 hn.1.1, lt_of_le_of_ne hs.2.1 hn.2.1], ?_⟩
      ext z; simp only [mem_insert, mem_singleton]; rw [← Finset.mem_sort (· ≤ ·), habc]; simp)
    (fun p hp ↦ by
      have h12 : p.1.1 < p.1.2 := by simpa using (mem_sigma.mp (mem_sigma.mp hp).1).2
      have h23 : p.1.2 < p.2 := by simpa using (mem_sigma.mp hp).2
      rw [prod_insert (by simp [h12.ne, (h12.trans h23).ne]), prod_pair h23.ne, mul_assoc])

section ConstantMapAndEuler
variable {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)

/-- Genus-one equivariant constant map $N_{1,0}(\lambda, \epsilon)$ as a residue. -/
theorem equivConstMapOne_eq_jkResidue_chernClass (lam ε : Fin n → ℝ) :
    equivConstMapOne Q η lam ε = (1 / 24 : ℝ) * jkResidue Q η
      (fun φ ↦ chernClass (equivChernRoot Q ε φ) 2 * ∑ k : Fin n, equivChernRoot Q ε φ k * lam k)
      ε := by
  rw [equivConstMapOne_def]; congr 1
  simp_rw [tripleEquivIntersection_def, equivariantIntersectionNumber_eq_jkResidue,
    Fin.prod_univ_three, mul_comm _ (lam _), ← jkResidue_smul, ← jkResidue_sum]
  refine jkResidue_congr fun φ ↦ ?_; rw [chernClass_two_eq_sum_filter, Finset.sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
  exact sum_congr rfl fun k _ ↦ by
    have h2 : (![i, j, k] : Fin 3 → Fin n) 2 = k := rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2]; ring

/-- Evaluation of the alternative genus-one integral `altEquivConstMapOne` at $t = 0$
for complex dimension $d = n - r \ge 1$. -/
theorem altEquivConstMapOne_zero_eq_jkResidue (hd : 1 ≤ n - r) (ε : Fin n → ℝ) :
    altEquivConstMapOne Q η 0 ε = (1 / 24 : ℝ) *
      jkResidue Q η (fun φ ↦ chernClass (equivChernRoot Q ε φ) (n - r - 1)) ε := by
  simp [altEquivConstMapOne_of_le Q η hd]

/-- First partial derivative of `altEquivConstMapOne` with respect to $t^a$ at $t = 0$
for complex dimension $d = n - r \ge 1$. -/
theorem partialDeriv_altEquivConstMapOne_zero (hd : 1 ≤ n - r) (a : Fin r) (ε : Fin n → ℝ) :
    partialDeriv a (fun t ↦ altEquivConstMapOne Q η t ε) 0 = (1 / 24 : ℝ) *
      jkResidue Q η (fun φ ↦ φ a * chernClass (equivChernRoot Q ε φ) (n - r - 1)) ε := by
  let g : (Fin r → ℝ) → ℝ := fun φ ↦ chernClass (equivChernRoot Q ε φ) (n - r - 1)
  have hfun : (fun t ↦ altEquivConstMapOne Q η t ε) = fun t ↦ (1 / 24 : ℝ) *
      jkResidue Q η (fun φ ↦ g φ * Real.exp (∑ b : Fin r, φ b * t b)) ε := funext fun t ↦ by
    rw [altEquivConstMapOne_of_le Q η hd]; congr 1
    exact jkResidue_congr fun φ ↦ mul_comm _ _
  have hfd := hasFDerivAt_jkResidue_comp Q η g _ _ ε 0 fun φ ↦ hasFDerivAt_exp_lin φ 0
  rw [hfun, partialDeriv_const_mul a _ hfd.differentiableAt,
    partialDeriv_jkResidue_comp Q η g _ _ ε a 0 fun φ ↦ hasFDerivAt_exp_lin φ 0]
  congr 1; refine jkResidue_congr fun φ ↦ ?_
  simp only [g, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply,
    Pi.zero_apply, mul_zero, sum_const_zero, Real.exp_zero, mul_ite, mul_one, sum_ite_eq',
    mem_univ, ↓reduceIte, one_mul]; ring

/-- Bridge between the two genus-one equivariant constant-map definitions `\label{eq:F1equiv}`
and `\label{eq:g1equimap}` on a toric threefold ($d = n - r = 3$). -/
theorem equivConstMapOne_eq_altEquivConstMapOne_of_threefold (hnr : n - r = 3)
    (lam ε : Fin n → ℝ) :
    equivConstMapOne Q η lam ε =
      (∑ k : Fin n, ε k * lam k) * altEquivConstMapOne Q η 0 ε +
        ∑ a : Fin r, (∑ k : Fin n, Q a k * lam k) *
          partialDeriv a (fun t ↦ altEquivConstMapOne Q η t ε) 0 := by
  have hd : 1 ≤ n - r := by omega
  have hsub : n - r - 1 = 2 := by omega
  rw [equivConstMapOne_eq_jkResidue_chernClass, altEquivConstMapOne_zero_eq_jkResidue Q η hd, hsub]
  simp_rw [partialDeriv_altEquivConstMapOne_zero Q η hd, hsub, ← mul_assoc,
    mul_comm _ (1 / 24 : ℝ), mul_assoc, ← Finset.mul_sum, ← mul_add]
  congr 1
  simp_rw [← jkResidue_smul, ← jkResidue_sum, ← jkResidue_add]
  refine jkResidue_congr fun φ ↦ ?_
  have hdot : (∑ k : Fin n, equivChernRoot Q ε φ k * lam k) =
      (∑ k : Fin n, ε k * lam k) + ∑ a : Fin r, (∑ k : Fin n, Q a k * lam k) * φ a := by
    simp only [equivChernRoot_def, add_mul, sum_add_distrib, Finset.sum_mul]
    congr 1; rw [Finset.sum_comm]; refine sum_congr rfl fun a _ ↦ ?_
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hdot, mul_add]
  congr 1
  · ring
  · rw [Finset.mul_sum]
    exact sum_congr rfl fun a _ ↦ by ring

/-- Under a mesonic twist on a toric threefold ($d = n - r = 3$), `equivConstMapOne` reduces to
$(\sum_k \epsilon_k \lambda^k) N_{1,0}^{\mathrm{alt}}(0, \epsilon)$. -/
theorem equivConstMapOne_of_isMesonicTwist_eq_altEquivConstMapOne (hnr : n - r = 3)
    {lam : Fin n → ℝ} (hlam : IsMesonicTwist Q lam) (ε : Fin n → ℝ) :
    equivConstMapOne Q η lam ε =
      (∑ k : Fin n, ε k * lam k) * altEquivConstMapOne Q η 0 ε := by
  rw [equivConstMapOne_eq_altEquivConstMapOne_of_threefold Q η hnr lam ε]
  have h0 : (∑ a : Fin r, (∑ k : Fin n, Q a k * lam k) *
      partialDeriv a (fun t ↦ altEquivConstMapOne Q η t ε) 0) = 0 :=
    sum_eq_zero fun a _ ↦ by rw [hlam a, zero_mul]
  rw [h0, add_zero]

/-- Higher-genus equivariant constant map $N_{\mathfrak{g}, 0}(\epsilon)$ as a residue. -/
theorem equivConstMapHigher_eq_jkResidue_chernClass (g : ℕ) (ε : Fin n → ℝ) :
    equivConstMapHigher Q η g ε =
      ((-1 : ℝ) ^ g / 2) * jkResidue Q η (fun φ ↦ chernClass (equivChernRoot Q ε φ) 3) ε *
        hodgeIntegralCube g := by
  rw [equivConstMapHigher_def]; congr 2
  simp_rw [tripleEquivIntersection_def, equivariantIntersectionNumber_eq_jkResidue,
    Fin.prod_univ_three, ← jkResidue_sum]
  refine jkResidue_congr fun φ ↦ ?_; rw [chernClass_three_eq_sum_filter]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp

/-- Summary Bernoulli-number form of $N_{\mathfrak{g},0}(\epsilon)$ for $\mathfrak{g} \ge 2$. -/
theorem equivConstMapHigher_eq_summary {g : ℕ} (hg : 2 ≤ g) (ε : Fin n → ℝ) :
    equivConstMapHigher Q η g ε = (|(bernoulli (2 * g) : ℝ)| / (4 * (g : ℝ))) *
      (|(bernoulli (2 * g - 2) : ℝ)| / ((2 * g - 2 : ℕ) : ℝ)) *
      ((-1 : ℝ) ^ g / (((2 * g - 2).factorial : ℝ))) * ∑ i : Fin n,
        ∑ j ∈ univ.filter (i < ·), ∑ k ∈ univ.filter (j < ·),
          iteratedPartialDeriv ![i, j, k]
            (fun lam ↦ equivariantIntersectionGenFun Q η lam ε) 0 := by
  have hsub : ((2 * g - 2 : ℕ) : ℝ) = 2 * (g : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [equivConstMapHigher_def, hodgeIntegralCube_def, hsub]
  simp_rw [tripleEquivIntersection_def, equivariantIntersectionNumber_def]; ring

/-- Rescaling homogeneity $C_{i,j,k}(c \epsilon) = c^{3 - (n - r)} C_{i,j,k}(\epsilon)$
(`main.tex` line 744). -/
theorem tripleEquivIntersection_smul (hr : r ≤ n) (i j k : Fin n) {c : ℝ} (hc : c ≠ 0)
    (ε : Fin n → ℝ) : tripleEquivIntersection Q η i j k (c • ε) =
      c ^ ((3 : ℤ) - ((n : ℤ) - (r : ℤ))) * tripleEquivIntersection Q η i j k ε := by
  simp_rw [tripleEquivIntersection_def, equivariantIntersectionNumber_eq_jkResidue, jkResidue_def,
    poleResidueTerm_def, Finset.mul_sum]
  refine sum_congr rfl fun I _ ↦ ?_; split_ifs with hI
  · have hpt : polePoint Q I hI (c • ε) = c • polePoint Q I hI ε := by
      rw [polePoint_def, polePoint_def]; ext a
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    have hroot (m : Fin n) : equivChernRoot Q (c • ε) (polePoint Q I hI (c • ε)) m =
        c * equivChernRoot Q ε (polePoint Q I hI ε) m := by
      rw [hpt, equivChernRoot_def, equivChernRoot_def]; simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_add, Finset.mul_sum]; congr 1; exact sum_congr rfl fun _ _ ↦ by ring
    have h2 : (![i, j, k] : Fin 3 → Fin n) 2 = k := rfl
    have hden : (∏ m ∈ univ \ I, equivChernRoot Q (c • ε) (polePoint Q I hI (c • ε)) m) =
        c ^ (n - r) * ∏ m ∈ univ \ I, equivChernRoot Q ε (polePoint Q I hI ε) m := by
      simp_rw [hroot, prod_mul_distrib, prod_const, card_sdiff]; simp [hI]
    rw [hden, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2, hroot]
    rw [show (c : ℝ) ^ ((3 : ℤ) - ((n : ℤ) - (r : ℤ))) = c ^ 3 / c ^ (n - r) from by
      rw [← Int.ofNat_sub hr, zpow_sub₀ hc, zpow_natCast]; simp]
    field_simp [hc, pow_ne_zero (n - r) hc]
  · rw [mul_zero]

/-- Topological Euler-characteristic identity for `chernClass (equivChernRoot Q ε φ) (n - r)`. -/
theorem jkResidue_chernClass_top_eq_orbifoldEulerNumber {ε : Fin n → ℝ}
    (hreg : IsRegularEquivParam Q η ε) :
    jkResidue Q η (fun φ ↦ chernClass (equivChernRoot Q ε φ) (n - r)) ε =
      orbifoldEulerNumber Q η := by
  classical
  rw [jkResidue_def, orbifoldEulerNumber_def]
  refine sum_congr rfl fun I hI' ↦ ?_; rw [poleResidueTerm_def]; split_ifs with hI
  · have hdet : (poleSubmatrix Q I hI).det ≠ 0 := (mem_jkPoles_iff.mp hI').2.1
    have hcard : (univ \ I).card = n - r := by rw [card_sdiff]; simp [hI]
    have hchern : chernClass (equivChernRoot Q ε (polePoint Q I hI ε)) (n - r) =
        ∏ j ∈ univ \ I, equivChernRoot Q ε (polePoint Q I hI ε) j := by
      rw [chernClass_eq_sum_powersetCard, sum_eq_single (univ \ I)]
      · intro T hT hne; obtain ⟨j, hjT, hjnot⟩ := not_subset.mp fun hsub ↦
          hne (eq_of_subset_of_card_le hsub (by rw [hcard, (mem_powersetCard.mp hT).2]))
        exact prod_eq_zero hjT
          (equivChernRoot_polePoint_eq_zero Q I hI hdet ε (by simpa using hjnot))
      · exact fun hmem ↦ absurd (mem_powersetCard.mpr ⟨subset_univ _, hcard⟩) hmem
    have hnz : (∏ j ∈ univ \ I, equivChernRoot Q ε (polePoint Q I hI ε) j) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj ↦ hreg I hI' hI j hj
    rw [hchern, mul_comm |(poleSubmatrix Q I hI).det|, div_mul_eq_div_div, div_self hnz, one_div]
  · rfl

/-- Threefold Euler-characteristic corollary ($n - r = 3$, `main.tex` line 740). -/
theorem sum_tripleEquivIntersection_eq_orbifoldEulerNumber (hnr : n - r = 3)
    {ε : Fin n → ℝ} (hreg : IsRegularEquivParam Q η ε) :
    (∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), ∑ k ∈ univ.filter (j < ·),
        tripleEquivIntersection Q η i j k ε) = orbifoldEulerNumber Q η := by
  have h := jkResidue_chernClass_top_eq_orbifoldEulerNumber Q η hreg; rw [hnr] at h; rw [← h]
  simp_rw [tripleEquivIntersection_def, equivariantIntersectionNumber_eq_jkResidue,
    Fin.prod_univ_three, ← jkResidue_sum]
  refine jkResidue_congr fun φ ↦ ?_; rw [chernClass_three_eq_sum_filter]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by simp

/-- Threefold higher-genus constant-map corollary ($n - r = 3$). -/
theorem equivConstMapHigher_eq_classical_of_threefold (hnr : n - r = 3) (g : ℕ)
    {ε : Fin n → ℝ} (hreg : IsRegularEquivParam Q η ε) :
    equivConstMapHigher Q η g ε = classicalConstMapHigher (orbifoldEulerNumber Q η) g := by
  rw [equivConstMapHigher_def, classicalConstMapHigher_def,
    sum_tripleEquivIntersection_eq_orbifoldEulerNumber Q η hnr hreg]; ring

private lemma iteratedPartialDeriv_genFun_two (ε : Fin n → ℝ) (i j : Fin n) :
    iteratedPartialDeriv ![i, j] (fun lam ↦ equivariantIntersectionGenFun Q η lam ε) 0 =
      jkResidue Q η (fun φ ↦ equivChernRoot Q ε φ i * equivChernRoot Q ε φ j) ε := by
  rw [← equivariantIntersectionNumber_def, equivariantIntersectionNumber_eq_jkResidue]
  exact jkResidue_congr fun φ ↦ by simp [Fin.prod_univ_two]

/-- Twofold Euler-characteristic corollary ($n - r = 2$, `main.tex` line 869). -/
theorem sum_secondPartialDeriv_genFun_eq_orbifoldEulerNumber (hnr : n - r = 2)
    {ε : Fin n → ℝ} (hreg : IsRegularEquivParam Q η ε) :
    (∑ i : Fin n, ∑ j ∈ univ.filter (i < ·),
        iteratedPartialDeriv ![i, j] (fun lam ↦ equivariantIntersectionGenFun Q η lam ε) 0) =
      orbifoldEulerNumber Q η := by
  have h := jkResidue_chernClass_top_eq_orbifoldEulerNumber Q η hreg; rw [hnr] at h; rw [← h]
  simp_rw [iteratedPartialDeriv_genFun_two, ← jkResidue_sum]
  exact jkResidue_congr fun φ ↦ (chernClass_two_eq_sum_filter _).symm

end ConstantMapAndEuler

/-! ### 3. Mesonic Twist, Constant Maps, Master Volume, and R-Charge Identities -/

/-- Fan cokernel combinations `mesonicLambda v μ` satisfy `IsMesonicTwist`. -/
theorem isMesonicTwist_mesonicLambda {r n d : ℕ} {Q : Matrix (Fin r) (Fin n) ℝ}
    {v : Matrix (Fin n) (Fin d) ℝ} (hv : IsFanCokernel Q v) (μ : Fin d → ℝ) :
    IsMesonicTwist Q (mesonicLambda v μ) := fun a ↦ by
  simp_rw [mesonicLambda_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine sum_eq_zero fun α _ ↦ ?_
  rw [show (∑ i : Fin n, Q a i * (v i α * μ α)) = (∑ i : Fin n, Q a i * v i α) * μ α from by
    rw [Finset.sum_mul]; exact sum_congr rfl fun i _ ↦ by ring, hv a α, zero_mul]

/-- Dot-product identity
$\sum_i \epsilon_i \lambda_{\mathrm{mes.}}^i(\mu) = \sum_\alpha \nu_\alpha \mu^\alpha$
(`main.tex` line 853). -/
theorem sum_eps_mul_mesonicLambda {n d : ℕ} (v : Matrix (Fin n) (Fin d) ℝ) (ε : Fin n → ℝ)
    (μ : Fin d → ℝ) :
    ∑ i : Fin n, ε i * mesonicLambda v μ i = ∑ α : Fin d, effectiveEquivParam v ε α * μ α := by
  simp only [mesonicLambda_apply, effectiveEquivParam_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Under `IsCalabiYauCharge Q`, `universalLambda μ₁` satisfies `IsMesonicTwist`
(`main.tex` line 926). -/
theorem isMesonicTwist_universalLambda {r n : ℕ} {Q : Matrix (Fin r) (Fin n) ℝ}
    (hCY : IsCalabiYauCharge Q) (μ₁ : ℝ) : IsMesonicTwist Q (universalLambda μ₁) := fun a ↦ by
  simp only [universalLambda_apply, ← Finset.sum_mul, hCY a, zero_mul]

/-- Under `IsMesonicTwist Q lam`, `∑ i, equivChernRoot Q ε φ i * lam i = ∑ i, ε i * lam i`. -/
theorem sum_equivChernRoot_mul_of_isMesonicTwist {r n : ℕ} {Q : Matrix (Fin r) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hlam : IsMesonicTwist Q lam) (ε : Fin n → ℝ) (φ : Fin r → ℝ) :
    ∑ i : Fin n, equivChernRoot Q ε φ i * lam i = ∑ i : Fin n, ε i * lam i := by
  simp only [equivChernRoot_def, add_mul, sum_add_distrib, Finset.sum_mul]
  rw [add_eq_left, Finset.sum_comm]; refine sum_eq_zero fun a _ ↦ ?_
  rw [show (∑ i : Fin n, φ a * Q a i * lam i) = φ a * ∑ i : Fin n, Q a i * lam i from by
    rw [Finset.mul_sum]; exact sum_congr rfl fun i _ ↦ by ring, hlam a, mul_zero]

private lemma jkResidue_one {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (ε : Fin n → ℝ) : jkResidue Q η (fun _ ↦ (1 : ℝ)) ε = mesonicEquivVolume Q η ε := by
  rw [mesonicEquivVolume_def, equivariantVolume_def]; exact jkResidue_congr fun _ ↦ by simp

section Mesonic
variable {r n : ℕ} {Q : Matrix (Fin r) (Fin n) ℝ}

/-- Generating function under the mesonic twist (`main.tex` line 839). -/
theorem genFun_of_isMesonicTwist (η : Fin r → ℝ) {lam : Fin n → ℝ} (hlam : IsMesonicTwist Q lam)
    (ε : Fin n → ℝ) : equivariantIntersectionGenFun Q η lam ε =
      Real.exp (∑ i : Fin n, ε i * lam i) * mesonicEquivVolume Q η ε := by
  rw [← exp_dot_equivariantVolume_eq_genFun, mesonicEquivVolume_def,
    show (fun a : Fin r ↦ ∑ i : Fin n, Q a i * lam i) = 0 from funext hlam]

/-- Mesonic genus-zero constant-map formula. -/
theorem equivConstMapZero_of_isMesonicTwist (η : Fin r → ℝ) {lam : Fin n → ℝ}
    (hlam : IsMesonicTwist Q lam) (ε : Fin n → ℝ) : equivConstMapZero Q η lam ε =
      (1 / 6 : ℝ) * (∑ i : Fin n, ε i * lam i) ^ 3 * mesonicEquivVolume Q η ε := by
  rw [equivConstMapZero_eq_jkResidue, show jkResidue Q η
    (fun φ ↦ (∑ i : Fin n, equivChernRoot Q ε φ i * lam i) ^ 3) ε = jkResidue Q η
      (fun _ ↦ (∑ i : Fin n, ε i * lam i) ^ 3 * (1 : ℝ)) ε from
    jkResidue_congr fun φ ↦ by rw [sum_equivChernRoot_mul_of_isMesonicTwist hlam, mul_one],
    jkResidue_smul, jkResidue_one, mul_assoc]

/-- Mesonic genus-one constant-map formula. -/
theorem equivConstMapOne_of_isMesonicTwist (η : Fin r → ℝ) {lam : Fin n → ℝ}
    (hlam : IsMesonicTwist Q lam) (ε : Fin n → ℝ) :
    equivConstMapOne Q η lam ε = (1 / 24 : ℝ) * (∑ i : Fin n, ε i * lam i) *
      ∑ i : Fin n, ∑ j ∈ univ.filter (i < ·),
        iteratedPartialDeriv ![i, j] (fun l ↦ equivariantIntersectionGenFun Q η l ε) 0 := by
  rw [equivConstMapOne_eq_jkResidue_chernClass, show jkResidue Q η
    (fun φ ↦ chernClass (equivChernRoot Q ε φ) 2 *
      ∑ k : Fin n, equivChernRoot Q ε φ k * lam k) ε = jkResidue Q η
    (fun φ ↦ (∑ k : Fin n, ε k * lam k) * chernClass (equivChernRoot Q ε φ) 2) ε from
    jkResidue_congr fun φ ↦ by rw [sum_equivChernRoot_mul_of_isMesonicTwist hlam, mul_comm],
    jkResidue_smul, ← mul_assoc]; congr 1
  simp_rw [iteratedPartialDeriv_genFun_two, ← jkResidue_sum]
  exact jkResidue_congr fun φ ↦ chernClass_two_eq_sum_filter _

/-- Residue-ratio formula for `∂_i log V(lam, ε)` at a mesonic twist point (`main.tex` line 892). -/
theorem partialDeriv_log_genFun_of_isMesonicTwist (η : Fin r → ℝ) {lamMes : Fin n → ℝ}
    (hlam : IsMesonicTwist Q lamMes) {ε : Fin n → ℝ}
    (hne : equivariantIntersectionGenFun Q η lamMes ε ≠ 0) (i : Fin n) :
    partialDeriv i (fun lam ↦ Real.log (equivariantIntersectionGenFun Q η lam ε)) lamMes =
      jkResidue Q η (fun φ ↦ equivChernRoot Q ε φ i) ε / mesonicEquivVolume Q η ε := by
  have hdiff : DifferentiableAt ℝ (fun lam ↦ equivariantIntersectionGenFun Q η lam ε) lamMes := by
    rw [show (fun lam ↦ equivariantIntersectionGenFun Q η lam ε) = fun lam ↦ jkResidue Q η
      (fun φ ↦ (1 : ℝ) * Real.exp (∑ j : Fin n, equivChernRoot Q ε φ j * lam j)) ε from
      funext fun lam ↦ by simp [equivariantIntersectionGenFun_def]]
    exact (hasFDerivAt_jkResidue_comp Q η _ _ _ ε lamMes fun φ ↦
      hasFDerivAt_exp_lin (equivChernRoot Q ε φ) lamMes).differentiableAt
  have hlog := (Real.hasDerivAt_log hne).comp_hasFDerivAt lamMes hdiff.hasFDerivAt
  dsimp only [Function.comp_def] at hlog
  rw [partialDeriv_def, hlog.fderiv, smul_apply, smul_eq_mul, ← partialDeriv_def]
  have hnum : partialDeriv i (fun lam ↦ equivariantIntersectionGenFun Q η lam ε) lamMes =
      Real.exp (∑ j : Fin n, ε j * lamMes j) *
        jkResidue Q η (fun φ ↦ equivChernRoot Q ε φ i) ε := by
    have h1 := iteratedPartialDeriv_genFun Q η ![i] lamMes ε
    simp only [iteratedPartialDeriv_succ, iteratedPartialDeriv_zero, Fin.prod_univ_one,
      Matrix.cons_val_zero] at h1
    rw [h1, ← jkResidue_smul]
    exact jkResidue_congr fun φ ↦ by rw [sum_equivChernRoot_mul_of_isMesonicTwist hlam, mul_comm]
  rw [hnum, genFun_of_isMesonicTwist η hlam ε, ← div_eq_inv_mul,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Mesonic log-derivative identity. -/
theorem sum_mul_partialDeriv_log_genFun {d : ℕ} {v : Matrix (Fin n) (Fin d) ℝ}
    (hv : IsFanCokernel Q v) (η : Fin r → ℝ) {lamMes : Fin n → ℝ} (hlam : IsMesonicTwist Q lamMes)
    {ε : Fin n → ℝ} (hne : equivariantIntersectionGenFun Q η lamMes ε ≠ 0) (α : Fin d) :
    ∑ i : Fin n, v i α *
        partialDeriv i (fun lam ↦ Real.log (equivariantIntersectionGenFun Q η lam ε)) lamMes =
      effectiveEquivParam v ε α := by
  have hsum : (∑ i : Fin n, v i α *
      partialDeriv i (fun lam ↦ Real.log (equivariantIntersectionGenFun Q η lam ε)) lamMes) =
      (∑ i : Fin n, jkResidue Q η (fun φ ↦ v i α * equivChernRoot Q ε φ i) ε) /
        mesonicEquivVolume Q η ε := by
    rw [Finset.sum_div]; refine sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_log_genFun_of_isMesonicTwist η hlam hne i, ← mul_div_assoc, jkResidue_smul]
  have hmes : mesonicEquivVolume Q η ε ≠ 0 := fun hz ↦
    hne (by rw [genFun_of_isMesonicTwist η hlam ε, hz, mul_zero])
  have hres : jkResidue Q η (fun φ ↦ ∑ i : Fin n, v i α * equivChernRoot Q ε φ i) ε =
      effectiveEquivParam v ε α * mesonicEquivVolume Q η ε := by
    rw [jkResidue_congr (sum_mul_equivChernRoot_of_isFanCokernel hv α ε),
      show (fun _ : Fin r → ℝ ↦ effectiveEquivParam v ε α) =
        fun _ ↦ effectiveEquivParam v ε α * (1 : ℝ) from funext fun _ ↦ (mul_one _).symm,
      jkResidue_smul, jkResidue_one]
  rw [hsum, ← jkResidue_sum, hres, mul_div_cancel_right₀ _ hmes]

/-- Residue-ratio characterization of `IsMesonicEquivConstraint`. -/
theorem isMesonicEquivConstraint_iff_jkResidue (η : Fin r → ℝ) {lamMes : Fin n → ℝ}
    (hlam : IsMesonicTwist Q lamMes) {ε : Fin n → ℝ}
    (hne : equivariantIntersectionGenFun Q η lamMes ε ≠ 0) :
    IsMesonicEquivConstraint Q η lamMes ε ↔
      ∀ i : Fin n, ε i = jkResidue Q η (fun φ ↦ equivChernRoot Q ε φ i) ε /
        mesonicEquivVolume Q η ε := by
  simp_rw [isMesonicEquivConstraint_iff, partialDeriv_log_genFun_of_isMesonicTwist η hlam hne]

end Mesonic

/-- Reduced mesonic equivariant parameter section
$\epsilon_i^{\mathrm{mes.}}(\nu) := \left.\frac{\partial}{\partial \lambda^i}
\log \tilde{\mathbb{V}}(\lambda, \nu)\right|_{\lambda = \lambda_{\mathrm{mes.}}}$
from Footnote 6 (`main.tex` line 900). -/
def reducedMesonicEps {n d : ℕ} (Btilde : (Fin n → ℝ) → (Fin d → ℝ) → ℝ)
    (lamMes : Fin n → ℝ) (ν : Fin d → ℝ) (i : Fin n) : ℝ :=
  partialDeriv i (fun lam ↦ Real.log (Btilde lam ν)) lamMes

theorem reducedMesonicEps_def {n d : ℕ} (Btilde : (Fin n → ℝ) → (Fin d → ℝ) → ℝ)
    (lamMes : Fin n → ℝ) (ν : Fin d → ℝ) (i : Fin n) :
    reducedMesonicEps Btilde lamMes ν i =
      partialDeriv i (fun lam ↦ Real.log (Btilde lam ν)) lamMes := rfl

/-- Independence of `reducedMesonicEps` from the choice of mesonic twist point (Footnote 6,
`main.tex` line 903) and right-inverse property
$v_\alpha^i \epsilon_i^{\mathrm{mes.}}(\nu) = \nu_\alpha$ (`main.tex` line 904). -/
theorem effectiveEquivParam_reducedMesonicEps {r n d : ℕ} {Q : Matrix (Fin r) (Fin n) ℝ}
    {v : Matrix (Fin n) (Fin d) ℝ} (hv : IsFanCokernel Q v) (η : Fin r → ℝ)
    {Btilde : (Fin n → ℝ) → (Fin d → ℝ) → ℝ}
    (hB : ∀ lam ε, Btilde lam (effectiveEquivParam v ε) = equivariantIntersectionGenFun Q η lam ε)
    {lam₁ lam₂ : Fin n → ℝ} (hlam₁ : IsMesonicTwist Q lam₁) (hlam₂ : IsMesonicTwist Q lam₂)
    {ν : Fin d → ℝ} {ε : Fin n → ℝ} (hν : ν = effectiveEquivParam v ε)
    (hvol : mesonicEquivVolume Q η ε ≠ 0) :
    reducedMesonicEps Btilde lam₁ ν = reducedMesonicEps Btilde lam₂ ν ∧
      effectiveEquivParam v (reducedMesonicEps Btilde lam₁ ν) = ν := by
  subst hν
  have hfun : (fun lam ↦ Real.log (Btilde lam (effectiveEquivParam v ε))) =
      fun lam ↦ Real.log (equivariantIntersectionGenFun Q η lam ε) :=
    funext fun lam ↦ congrArg Real.log (hB lam ε)
  have hne₁ : equivariantIntersectionGenFun Q η lam₁ ε ≠ 0 := by
    rw [genFun_of_isMesonicTwist η hlam₁ ε]; exact mul_ne_zero (Real.exp_pos _).ne' hvol
  have hne₂ : equivariantIntersectionGenFun Q η lam₂ ε ≠ 0 := by
    rw [genFun_of_isMesonicTwist η hlam₂ ε]; exact mul_ne_zero (Real.exp_pos _).ne' hvol
  refine ⟨funext fun i ↦ ?_, funext fun α ↦ ?_⟩
  · rw [reducedMesonicEps_def, reducedMesonicEps_def, hfun,
      partialDeriv_log_genFun_of_isMesonicTwist η hlam₁ hne₁ i,
      partialDeriv_log_genFun_of_isMesonicTwist η hlam₂ hne₂ i]
  · rw [effectiveEquivParam_apply]
    simp_rw [reducedMesonicEps_def, hfun]
    exact sum_mul_partialDeriv_log_genFun hv η hlam₁ hne₁ α

/-- Upgraded Sasakian volume $\mathrm{vol}_L(\epsilon) = \mathrm{vol}_X(0, \epsilon)$
(`\label{eq:Sasakian-vol}`, Section 6.1). -/
def sasakianVolume {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (ε : Fin n → ℝ) : ℝ :=
  equivariantVolume Q η 0 ε

theorem sasakianVolume_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (ε : Fin n → ℝ) : sasakianVolume Q η ε = equivariantVolume Q η 0 ε := rfl

@[simp, grind =]
theorem sasakianVolume_eq_mesonicEquivVolume {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ)
    (η : Fin r → ℝ) (ε : Fin n → ℝ) :
    sasakianVolume Q η ε = mesonicEquivVolume Q η ε := rfl

/-- Equivariant volume of the $i$-th toric divisor
$\mathrm{vol}_{D_i}(t, \epsilon) = \mathcal{D}_i \mathrm{vol}_X(t, \epsilon)$. -/
def toricDivisorEquivVolume {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (i : Fin n) (t : Fin r → ℝ) (ε : Fin n → ℝ) : ℝ :=
  divisorOp Q ε i (fun t' ↦ equivariantVolume Q η t' ε) t

theorem toricDivisorEquivVolume_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (i : Fin n) (t : Fin r → ℝ) (ε : Fin n → ℝ) :
    toricDivisorEquivVolume Q η i t ε =
      divisorOp Q ε i (fun t' ↦ equivariantVolume Q η t' ε) t := rfl

/-- Upgraded Sasakian divisor volume
$\mathrm{vol}_{T_i}(\epsilon) = \mathrm{vol}_{D_i}(0, \epsilon)$
(`\label{eq:Sasakian-divisor-vol}`, Section 6.1). -/
def sasakianDivisorVolume {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (i : Fin n) (ε : Fin n → ℝ) : ℝ :=
  toricDivisorEquivVolume Q η i 0 ε

theorem sasakianDivisorVolume_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (i : Fin n) (ε : Fin n → ℝ) :
    sasakianDivisorVolume Q η i ε = toricDivisorEquivVolume Q η i 0 ε := rfl

/-- JK residue formula for the Sasakian divisor volume
$\mathrm{vol}_{T_i}(\epsilon) = \mathrm{vol}_{D_i}(0, \epsilon)
= \left.\partial_{\lambda^i}\mathbb{V}_X(\lambda,\epsilon)\right|_{\lambda=0}$. -/
theorem sasakianDivisorVolume_eq_jkResidue {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ)
    (η : Fin r → ℝ) (i : Fin n) (ε : Fin n → ℝ) :
    sasakianDivisorVolume Q η i ε = jkResidue Q η (fun φ ↦ equivChernRoot Q ε φ i) ε := by
  rw [sasakianDivisorVolume_def, toricDivisorEquivVolume_def, divisorOp_equivariantVolume_zero]
  have h1 := iteratedPartialDeriv_genFun Q η ![i] 0 ε
  simpa [iteratedPartialDeriv_succ, iteratedPartialDeriv_zero] using h1

/-- Under the Calabi–Yau charge condition, the sum of all Sasakian divisor volumes equals
$(\sum_i \epsilon_i) \mathrm{vol}_L(\epsilon)$. -/
theorem sasakianDivisorVolume_sum_eq_of_isCalabiYau {r n : ℕ} {Q : Matrix (Fin r) (Fin n) ℝ}
    (hCY : IsCalabiYauCharge Q) (η : Fin r → ℝ) (ε : Fin n → ℝ) :
    ∑ i : Fin n, sasakianDivisorVolume Q η i ε = (∑ i : Fin n, ε i) * sasakianVolume Q η ε := by
  simp_rw [sasakianDivisorVolume_eq_jkResidue]
  rw [← jkResidue_sum, sasakianVolume_eq_mesonicEquivVolume, ← jkResidue_one, ← jkResidue_smul]
  refine jkResidue_congr fun φ ↦ ?_
  simp only [equivChernRoot_def, sum_add_distrib]
  have h0 : (∑ i : Fin n, ∑ a : Fin r, φ a * Q a i) = 0 := by
    rw [Finset.sum_comm]; exact sum_eq_zero fun a _ ↦ by rw [← Finset.mul_sum, hCY a, mul_zero]
  simp [h0]

/-- Sasakian master volume $\mathcal{V}_L(\lambda, \epsilon) = \frac{1}{(2\pi)^2} N_{0,0}$
(`main.tex` line 2060). -/
def masterVolume {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (lam : Fin n → ℝ) (ε : Fin n → ℝ) : ℝ :=
  (1 / (2 * Real.pi) ^ 2) * equivConstMapZero Q η lam ε

theorem masterVolume_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (lam : Fin n → ℝ) (ε : Fin n → ℝ) :
    masterVolume Q η lam ε = (1 / (2 * Real.pi) ^ 2) * equivConstMapZero Q η lam ε := rfl

/-- Geometric R-charge $R[T_i] = \frac{1}{(2\pi)^2} \partial_{\lambda^i} N_{0,0}$. -/
def geometricRCharge {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (lamMes : Fin n → ℝ) (ε : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 / (2 * Real.pi) ^ 2) * partialDeriv i (fun lam ↦ equivConstMapZero Q η lam ε) lamMes

theorem geometricRCharge_def {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ) (η : Fin r → ℝ)
    (lamMes : Fin n → ℝ) (ε : Fin n → ℝ) (i : Fin n) :
    geometricRCharge Q η lamMes ε i = (1 / (2 * Real.pi) ^ 2) *
      partialDeriv i (fun lam ↦ equivConstMapZero Q η lam ε) lamMes := rfl

/-- Geometric R-charge equals `∂_i masterVolume`. -/
theorem geometricRCharge_eq_partialDeriv_masterVolume {r n : ℕ} (Q : Matrix (Fin r) (Fin n) ℝ)
    (η : Fin r → ℝ) (lamMes : Fin n → ℝ) (ε : Fin n → ℝ) (i : Fin n) :
    geometricRCharge Q η lamMes ε i = partialDeriv i (fun lam ↦ masterVolume Q η lam ε) lamMes := by
  have hdiff : DifferentiableAt ℝ (fun lam ↦ equivConstMapZero Q η lam ε) lamMes := by
    simp only [equivConstMapZero_def]
    exact (DifferentiableAt.fun_sum fun _ _ ↦ DifferentiableAt.fun_sum fun _ _ ↦
      DifferentiableAt.fun_sum fun _ _ ↦ (((differentiableAt_const _).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) _).differentiableAt).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) _).differentiableAt).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
          _).differentiableAt).const_mul _
  rw [geometricRCharge_def, show (fun lam ↦ masterVolume Q η lam ε) = fun lam ↦
    (1 / (2 * Real.pi) ^ 2) * equivConstMapZero Q η lam ε from rfl,
    partialDeriv_const_mul i _ hdiff]

section RCharge
variable {r n : ℕ} {Q : Matrix (Fin r) (Fin n) ℝ}

/-- Master volume at a mesonic twist point (`main.tex` line 2060). -/
theorem masterVolume_of_isMesonicTwist (η : Fin r → ℝ) {lamMes : Fin n → ℝ}
    (hlam : IsMesonicTwist Q lamMes) (ε : Fin n → ℝ) :
    masterVolume Q η lamMes ε = (1 / (2 * Real.pi) ^ 2) *
      ((1 / 6 : ℝ) * (∑ i : Fin n, ε i * lamMes i) ^ 3 * mesonicEquivVolume Q η ε) := by
  rw [masterVolume_def, equivConstMapZero_of_isMesonicTwist η hlam ε]

private lemma partialDeriv_equivConstMapZero_of_isMesonicTwist (η : Fin r → ℝ) {lamMes : Fin n → ℝ}
    (hlam : IsMesonicTwist Q lamMes) (ε : Fin n → ℝ) (i : Fin n) :
    partialDeriv i (fun lam ↦ equivConstMapZero Q η lam ε) lamMes =
      (1 / 2 : ℝ) * (∑ b : Fin n, ε b * lamMes b) ^ 2 *
        jkResidue Q η (fun φ ↦ equivChernRoot Q ε φ i) ε := by
  have hfun : (fun lam ↦ equivConstMapZero Q η lam ε) = fun lam ↦ (1 / 6 : ℝ) *
      jkResidue Q η (fun φ ↦ (1 : ℝ) * (∑ j : Fin n, equivChernRoot Q ε φ j * lam j) ^ 3) ε :=
    funext fun lam ↦ by rw [equivConstMapZero_eq_jkResidue]; simp_rw [one_mul]
  let F' (φ : Fin r → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ := ((3 : ℝ) * (∑ b : Fin n, ε b * lamMes b) ^ 2) •
    ∑ j : Fin n, equivChernRoot Q ε φ j • ContinuousLinearMap.proj (R := ℝ) j
  have hF (φ : Fin r → ℝ) : HasFDerivAt
      (fun lam ↦ (∑ j : Fin n, equivChernRoot Q ε φ j * lam j) ^ 3) (F' φ) lamMes := by
    let L : (Fin n → ℝ) →L[ℝ] ℝ :=
      ∑ j : Fin n, equivChernRoot Q ε φ j • ContinuousLinearMap.proj (R := ℝ) j
    have hL : HasFDerivAt (fun lam ↦ ∑ j : Fin n, equivChernRoot Q ε φ j * lam j) L lamMes :=
      (L.hasFDerivAt (x := lamMes)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp [L])
    refine (hL.pow 3).congr_fderiv ?_
    rw [show ∑ j, equivChernRoot Q ε φ j * lamMes j = ∑ b, ε b * lamMes b from
      sum_equivChernRoot_mul_of_isMesonicTwist hlam ε φ]
    simp [F', L]
  have hfd := hasFDerivAt_jkResidue_comp Q η (fun _ ↦ 1) _ F' ε lamMes hF
  rw [hfun, partialDeriv_const_mul i _ hfd.differentiableAt,
    partialDeriv_jkResidue_comp Q η (fun _ ↦ 1) _ F' ε i lamMes hF, ← jkResidue_smul,
    ← jkResidue_smul]
  refine jkResidue_congr fun φ ↦ ?_
  simp only [F', one_mul, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]; ring

/-- Geometric R-charge formula at a mesonic twist point. -/
theorem geometricRCharge_of_isMesonicTwist (η : Fin r → ℝ) {lamMes : Fin n → ℝ}
    (hlam : IsMesonicTwist Q lamMes) (ε : Fin n → ℝ) (i : Fin n) :
    geometricRCharge Q η lamMes ε i = (1 / (2 * Real.pi) ^ 2) *
      ((1 / 2 : ℝ) * (∑ b : Fin n, ε b * lamMes b) ^ 2 *
        jkResidue Q η (fun φ ↦ equivChernRoot Q ε φ i) ε) := by
  rw [geometricRCharge_def, partialDeriv_equivConstMapZero_of_isMesonicTwist η hlam ε i]

/-- Geometric R-charge at a mesonic twist point expressed in terms of the Sasakian divisor volume
`sasakianDivisorVolume`. -/
theorem geometricRCharge_of_isMesonicTwist_eq_sasakianDivisorVolume (η : Fin r → ℝ)
    {lamMes : Fin n → ℝ} (hlam : IsMesonicTwist Q lamMes) (ε : Fin n → ℝ) (i : Fin n) :
    geometricRCharge Q η lamMes ε i = (1 / (2 * Real.pi) ^ 2) *
      ((1 / 2 : ℝ) * (∑ b : Fin n, ε b * lamMes b) ^ 2 * sasakianDivisorVolume Q η i ε) := by
  rw [geometricRCharge_of_isMesonicTwist η hlam ε i, sasakianDivisorVolume_eq_jkResidue]

/-- Geometric R-charge proportionality $R[T_i] = \epsilon_i N$. -/
theorem geometricRCharge_eq_eps_mul (η : Fin r → ℝ) {lamMes : Fin n → ℝ}
    (hlam : IsMesonicTwist Q lamMes) {ε : Fin n → ℝ}
    (hcon : IsMesonicEquivConstraint Q η lamMes ε) (hvol : mesonicEquivVolume Q η ε ≠ 0)
    (heps : ∑ i : Fin n, ε i = 2) {N : ℝ}
    (hsum : ∑ i : Fin n, geometricRCharge Q η lamMes ε i = 2 * N) (i : Fin n) :
    geometricRCharge Q η lamMes ε i = ε i * N := by
  have hne : equivariantIntersectionGenFun Q η lamMes ε ≠ 0 := by
    rw [genFun_of_isMesonicTwist η hlam ε]; exact mul_ne_zero (Real.exp_pos _).ne' hvol
  have hres (j : Fin n) : jkResidue Q η (fun φ ↦ equivChernRoot Q ε φ j) ε =
      ε j * mesonicEquivVolume Q η ε :=
    (div_eq_iff hvol).mp ((isMesonicEquivConstraint_iff_jkResidue η hlam hne).mp hcon j).symm
  let C : ℝ := (1 / (2 * Real.pi) ^ 2) *
    ((1 / 2 : ℝ) * (∑ b : Fin n, ε b * lamMes b) ^ 2 * mesonicEquivVolume Q η ε)
  have hR (j : Fin n) : geometricRCharge Q η lamMes ε j = ε j * C := by
    rw [geometricRCharge_of_isMesonicTwist η hlam ε j, hres j]; simp only [C]; ring
  have hCN : C = N := by
    have h2C : 2 * C = 2 * N := calc 2 * C = (∑ j : Fin n, ε j) * C := by rw [heps]
      _ = ∑ j : Fin n, ε j * C := sum_mul _ _ _
      _ = ∑ j : Fin n, geometricRCharge Q η lamMes ε j := sum_congr rfl fun j _ ↦ (hR j).symm
      _ = 2 * N := hsum
    linarith
  rw [hR i, hCN]

/-- Calabi–Yau sum rule for geometric R-charges at a mesonic twist point. -/
theorem geometricRCharge_sum_eq_of_isCalabiYau (hCY : IsCalabiYauCharge Q) (η : Fin r → ℝ)
    {lamMes : Fin n → ℝ} (hlam : IsMesonicTwist Q lamMes) (ε : Fin n → ℝ) :
    ∑ i : Fin n, geometricRCharge Q η lamMes ε i = (1 / (2 * Real.pi) ^ 2) *
      ((1 / 2 : ℝ) * (∑ b : Fin n, ε b * lamMes b) ^ 2 *
        (∑ i : Fin n, ε i) * mesonicEquivVolume Q η ε) := by
  simp_rw [geometricRCharge_of_isMesonicTwist η hlam ε, ← Finset.mul_sum, ← jkResidue_sum]
  have hcongr : jkResidue Q η (fun φ ↦ ∑ i : Fin n, equivChernRoot Q ε φ i) ε =
      (∑ i : Fin n, ε i) * mesonicEquivVolume Q η ε := by
    rw [← jkResidue_one, ← jkResidue_smul]; refine jkResidue_congr fun φ ↦ ?_
    simp only [equivChernRoot_def, sum_add_distrib]
    have h0 : (∑ i : Fin n, ∑ a : Fin r, φ a * Q a i) = 0 := by
      rw [Finset.sum_comm]; exact sum_eq_zero fun a _ ↦ by rw [← Finset.mul_sum, hCY a, mul_zero]
    simp [h0]
  rw [hcongr]; ring

/-- Calabi–Yau universal-parametrization specialization of `geometricRCharge_eq_eps_mul`. -/
theorem geometricRCharge_universalLambda_eq_eps_mul (hCY : IsCalabiYauCharge Q) (η : Fin r → ℝ)
    (μ₁ : ℝ) {ε : Fin n → ℝ} (hcon : IsMesonicEquivConstraint Q η (universalLambda μ₁) ε)
    (hvol : mesonicEquivVolume Q η ε ≠ 0) (heps : ∑ i : Fin n, ε i = 2) {N : ℝ}
    (hsum : ∑ i : Fin n, geometricRCharge Q η (universalLambda μ₁) ε i = 2 * N) (i : Fin n) :
    geometricRCharge Q η (universalLambda μ₁) ε i = ε i * N :=
  geometricRCharge_eq_eps_mul η (isMesonicTwist_universalLambda hCY μ₁) hcon hvol heps hsum i

end RCharge

end Papers.arxiv_2502_20444
