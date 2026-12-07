module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.OnePointExpansions

/-!
# Two-Point Spin Feynman Functions and Stabilizer Decomposition

Section 5 of `arXiv:2504.05850v2` (`gft2.tex:558--590, 642--657`): two-point spin Feynman integrals
`twoPointIntegral`, homogeneous scaling (`\label{AGNG}`), external reflection parity, stabilizer
$O(D-1)$ tensor decomposition into `PairPartition1` (`\label{AGP}`), orthogonal covariance of
`pairTensor1`, rotation invariance of `twoPointCoeff`, and real `PairPartition1` dual extraction.

## Main declarations

* `twoPointIntegral`, `twoPointIntegral_smul`, `twoPointIntegral_swap_zero`.
* `IsStabInvariant`, `twoPointIntegral_isStabInvariant`, `stabInvariant_eq_sum_pairTensor1`.
* `twoPointDualReal`, `twoPointDualReal_symm`, `sum_evalPairBilin1Real_mul_twoPointDualReal`.
* `pairTensor1_linearIsometryEquiv`, `twoPointCoeff`, `twoPointCoeff_eq_of_sphere`,
  `twoPointIntegral_eq_sum_pairTensor1`, `twoPointCoeff_unique`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 5
(`\label{secttwopt}`, `\label{AGNG}`, `\label{AGP}`, `\label{PGpi1}`, lines 558--589, 642--657).

## Formalization notes

None in this module (the three Section 5 errata in lines 592, 600, and 610 are addressed in
`TwoPointSphereDuality` and `Errata`).
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05850

open MeasureTheory Metric Set ProbabilityTheory
open scoped RealInnerProductSpace Topology Matrix

/-! ### Two-point integrals, scaling, and reflection parity -/

/-- Two-point spin Feynman integral $A_G^\alpha(z_0, z_1)$ (`gft2.tex:559--566`). -/
def twoPointIntegral {Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 2) Vint E I C)
    (z₀ z₁ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) : ℝ :=
  feynmanIntegral D G ![z₀, z₁] α

theorem twoPointIntegral_def {Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    [Fintype C] [DecidableEq C] (G : SpinFeynmanGraph (Fin 2) Vint E I C)
    (z₀ z₁ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) :
    twoPointIntegral D G z₀ z₁ α = feynmanIntegral D G ![z₀, z₁] α := by
  unfold twoPointIntegral; rfl

/-- Homogeneous scaling (`\label{AGNG}`, `gft2.tex:561`): for $D \neq 2$ and $z_1 \neq 0$,
$A_G^\alpha(0, z_1) = \|z_1\|^{-2\lambda N_G} A_G^\alpha(0, \hat z_1)$ with
$\hat z_1 = \|z_1\|^{-1} z_1$. -/
theorem twoPointIntegral_smul {Vint E I C : Type*} {D : ℕ} (hD : D ≠ 2)
    [Fintype Vint] [Fintype E] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) {z₁ : EuclideanSpace ℝ (Fin D)} (hz : z₁ ≠ 0)
    (α : I → Fin D) :
    twoPointIntegral D G 0 z₁ α =
      ‖z₁‖ ^ (-(2 * lambdaDim D * scalingWeight D G)) *
        twoPointIntegral D G 0 (‖z₁‖⁻¹ • z₁) α := by
  have hnz : 0 < ‖z₁‖ := norm_pos_iff.mpr hz
  have hvec : (![0, z₁] : Fin 2 → EuclideanSpace ℝ (Fin D)) =
      fun j ↦ ‖z₁‖ • ![0, ‖z₁‖⁻¹ • z₁] j := by
    ext j μ; fin_cases j
    · simp
    · simp [smul_inv_smul₀ hnz.ne']
  rw [twoPointIntegral_def, twoPointIntegral_def, hvec, feynmanIntegral_smul hD G hnz]

/-- Reflection identity (`gft2.tex:565`): $A_G^\alpha(z_1, 0) = (-1)^{|I|} A_G^\alpha(0, z_1)$. -/
theorem twoPointIntegral_swap_zero {Vint E I C : Type*} (D : ℕ)
    [Fintype Vint] [Fintype E] [Fintype I] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) (z₁ : EuclideanSpace ℝ (Fin D)) (α : I → Fin D) :
    twoPointIntegral D G z₁ 0 α = (-1 : ℝ) ^ Fintype.card I * twoPointIntegral D G 0 z₁ α := by
  have hvec : (![z₁, 0] : Fin 2 → EuclideanSpace ℝ (Fin D)) =
      fun j ↦ z₁ - ![0, z₁] j := by
    ext j μ; fin_cases j <;> simp
  rw [twoPointIntegral_def, twoPointIntegral_def, hvec, feynmanIntegral_sub_left]

/-! ### Stabilizer $O(D-1)$ invariance and `PairPartition1` decomposition -/

/-- Invariance of a real spin tensor $T : (I \to \mathrm{Fin}\, D) \to \mathbb{R}$ under all
$U \in O(D)$ fixing a vector `u` (`gft2.tex:568--585`). -/
def IsStabInvariant {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (u : EuclideanSpace ℝ (Fin D)) (T : (I → Fin D) → ℝ) : Prop :=
  ∀ U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D), U u = u →
    ∀ α : I → Fin D,
      ∑ β : I → Fin D, (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * T β = T α

theorem isStabInvariant_def {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (u : EuclideanSpace ℝ (Fin D)) (T : (I → Fin D) → ℝ) :
    IsStabInvariant u T ↔
      ∀ U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D), U u = u →
        ∀ α : I → Fin D,
          ∑ β : I → Fin D,
            (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * T β = T α :=
  Iff.rfl

/-- Two-point Feynman integral $A_G^\alpha(0, u)$ is $O(D)_u$-invariant when integrable. -/
theorem twoPointIntegral_isStabInvariant {Vint E I C : Type*} {D : ℕ}
    [Fintype Vint] [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) (u : EuclideanSpace ℝ (Fin D))
    (hint : ∀ β : I → Fin D, Integrable (feynmanIntegrand D G ![0, u] β)) :
    IsStabInvariant u (twoPointIntegral D G 0 u) := by
  rw [isStabInvariant_def]
  intro U hUu α
  have hcov := feynmanIntegral_comp_linearIsometryEquiv U G ![0, u] hint α
  have hvec : (fun v : Fin 2 ↦ U (![0, u] v)) = ![0, u] := by
    ext j μ; fin_cases j
    · simp
    · change (U u) μ = u μ; rw [hUu]
  rw [hvec] at hcov
  simpa [twoPointIntegral_def] using hcov.symm

private lemma multilinEval_stab_orth {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    {u : EuclideanSpace ℝ (Fin D)} {T : (I → Fin D) → ℝ} (hT : IsStabInvariant u T)
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) (hUu : U u = u)
    (v : I → EuclideanSpace ℝ (Fin D)) :
    multilinEval T (fun i ↦ U (v i)) = multilinEval T v := by
  have hsym : ∀ μ ν : Fin D, U.symm (EuclideanSpace.single μ (1 : ℝ)) ν =
      U (EuclideanSpace.single ν (1 : ℝ)) μ := fun μ ν ↦ by
    have h1 : ⟪U.symm (EuclideanSpace.single μ (1 : ℝ)), EuclideanSpace.single ν (1 : ℝ)⟫ =
        U.symm (EuclideanSpace.single μ (1 : ℝ)) ν := by
      rw [EuclideanSpace.inner_single_right]; simp
    have h2 : ⟪EuclideanSpace.single μ (1 : ℝ), U (EuclideanSpace.single ν (1 : ℝ))⟫ =
        U (EuclideanSpace.single ν (1 : ℝ)) μ := by
      rw [EuclideanSpace.inner_single_left]; simp
    have hiso := U.inner_map_map (U.symm (EuclideanSpace.single μ (1 : ℝ)))
      (EuclideanSpace.single ν (1 : ℝ))
    rw [U.apply_symm_apply] at hiso
    exact h1.symm.trans (hiso.symm.trans h2)
  have he : ∀ (i : I) (μ : Fin D), (U (v i)) μ =
      ∑ ν : Fin D, v i ν * U.symm (EuclideanSpace.single μ (1 : ℝ)) ν := fun i μ ↦ by
    have hv : v i = ∑ ν : Fin D, v i ν • EuclideanSpace.single ν (1 : ℝ) := by
      ext ρ; change (v i) ρ = (EuclideanSpace.proj (𝕜 := ℝ) ρ) (∑ ν, _)
      rw [map_sum]; simp [EuclideanSpace.proj, PiLp.single_apply]
    conv_lhs => rw [hv]
    change (EuclideanSpace.proj (𝕜 := ℝ) μ) (U (∑ ν, _)) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    change (U (v i ν • EuclideanSpace.single ν (1 : ℝ))) μ = _
    rw [U.map_smul, PiLp.smul_apply, smul_eq_mul, ← hsym μ ν]
  simp_rw [multilinEval_def, he, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp_rw [Finset.prod_mul_distrib, mul_assoc]
  rw [← Finset.mul_sum]; congr 1
  have hUs : U.symm u = u := (U.symm_apply_eq).mpr hUu.symm
  exact (isStabInvariant_def u T).mp hT U.symm hUs β

private lemma multilinEval_decomp_full {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (T : (I → Fin D) → ℝ) (u₀ : EuclideanSpace ℝ (Fin D)) (v : I → EuclideanSpace ℝ (Fin D))
    (a : I → ℝ) (w : I → EuclideanSpace ℝ (Fin D)) (hv : ∀ i, v i = a i • u₀ + w i) :
    multilinEval T v = ∑ S : Finset I, (∏ j ∈ S, a j) *
      multilinEval T (fun i ↦ if i ∈ S then u₀ else w i) := by
  have hprod : ∀ α : I → Fin D, (∏ i : I, v i (α i)) =
      ∏ i : I, (a i * u₀ (α i) + w i (α i)) := fun α ↦
    Finset.prod_congr rfl fun i _ ↦ by rw [hv i]; rfl
  simp_rw [multilinEval_def, hprod, Finset.prod_add, Finset.powerset_univ, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  have hterm : (∏ i : I, (if i ∈ S then u₀ else w i) (α i)) =
      (∏ j ∈ S, u₀ (α j)) * ∏ j ∈ Finset.univ \ S, w j (α j) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ by rw [ite_eq_left hj]
    · refine Finset.prod_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.mem_sdiff.mp hj).2]
  rw [hterm, Finset.prod_mul_distrib]; ring

private lemma multilinEval_sub_perp {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (hD : 1 ≤ D) (T : (I → Fin D) → ℝ) (u₀ : EuclideanSpace ℝ (Fin D)) (S : Finset I)
    (subTS : ({j : I // j ∉ S} → Fin (D - 1)) → ℝ)
    (hsub : ∀ β, subTS β = multilinEval T fun i ↦ if hs : i ∈ S then u₀ else
      embPerp0 hD (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ)))
    (w : {j : I // j ∉ S} → EuclideanSpace ℝ (Fin (D - 1))) :
    multilinEval T (fun i ↦ if hs : i ∈ S then u₀ else embPerp0 hD (w ⟨i, hs⟩)) =
      multilinEval subTS w := by
  let K := {j : I // j ∉ S}
  let eK : K ≃ ↑(Finset.univ \ S) :=
    ⟨fun k ↦ ⟨k.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, k.2⟩⟩,
     fun k ↦ ⟨k.1, (Finset.mem_sdiff.mp k.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hexp : ∀ (k : K) (μ : Fin D), (embPerp0 hD (w k)) μ = ∑ ν : Fin (D - 1),
      w k ν * (embPerp0 hD (EuclideanSpace.single ν (1 : ℝ))) μ := fun k μ ↦ by
    have hw : w k = ∑ ν : Fin (D - 1), w k ν • EuclideanSpace.single ν (1 : ℝ) := by
      ext ρ; change (w k) ρ = (EuclideanSpace.proj (𝕜 := ℝ) ρ) (∑ ν, _)
      rw [map_sum]; simp [EuclideanSpace.proj, PiLp.single_apply]
    conv_lhs => rw [hw]
    change (EuclideanSpace.proj (𝕜 := ℝ) μ) ((embPerp0 hD) (∑ ν, _)) = _
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    change (embPerp0 hD (w k ν • EuclideanSpace.single ν (1 : ℝ))) μ = _
    rw [(embPerp0 hD).map_smul, PiLp.smul_apply, smul_eq_mul]
  have hprod_K : ∀ α : I → Fin D, (∏ i : I, (if hs : i ∈ S then u₀ else
      embPerp0 hD (w ⟨i, hs⟩)) (α i)) = ∑ β : K → Fin (D - 1),
      (∏ k : K, w k (β k)) * ∏ i : I, (if hs : i ∈ S then u₀ else
        embPerp0 hD (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ))) (α i) := fun α ↦ by
    have hL_eq' : (∏ i : I, (if hs : i ∈ S then u₀ else embPerp0 hD (w ⟨i, hs⟩)) (α i)) =
        ∏ i : I, if hi : i ∈ S then u₀ (α i) else embPerp0 hD (w ⟨i, hi⟩) (α i) :=
      Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl
    rw [hL_eq']
    have hsplit_d : ∀ (f : ∀ i : I, i ∉ S → ℝ),
        (∏ i : I, if hi : i ∈ S then u₀ (α i) else f i hi) =
        (∏ j ∈ S, u₀ (α j)) * ∏ k : K, f k.1 k.2 := fun f ↦ by
      rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ dite_eq_left hj
      · rw [← Finset.prod_coe_sort (Finset.univ \ S), ← eK.prod_comp]
        refine Finset.prod_congr rfl fun k _ ↦ dite_eq_right k.2
    rw [hsplit_d]
    have hK_w : (∏ k : K, (embPerp0 hD (w k)) (α k.1)) =
        ∑ β : K → Fin (D - 1), (∏ k : K, w k (β k)) *
          ∏ k : K, (embPerp0 hD (EuclideanSpace.single (β k) (1 : ℝ))) (α k.1) := by
      simp_rw [fun k ↦ hexp k (α k.1), Fintype.prod_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Finset.prod_mul_distrib]
    rw [hK_w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hR_eq : (∏ i : I, (if hs : i ∈ S then u₀ else
        embPerp0 hD (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ))) (α i)) =
        ∏ i : I, if hs : i ∈ S then u₀ (α i) else
          (embPerp0 hD (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ))) (α i) :=
      Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl
    rw [hR_eq, hsplit_d]; ring
  simp_rw [multilinEval_def, hprod_K, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [hsub β, multilinEval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ by ring

private noncomputable def mkStabPair {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I)
    (π' : PairPartition0 {j : I // j ∉ S}) (Q : Finset {j : I // j ∉ S}) :
    PairPartition1 I := by
  let P_half := Finset.univ.filter fun p ↦
    Fintype.equivFin _ p < Fintype.equivFin _ (π'.toPerfectMatching.val p)
  let M' := π'.toPerfectMatching.val
  let Q' : Finset {j : I // j ∉ S} := P_half ∩ Q
  let M_Q : Equiv.Perm {j : I // j ∉ S} :=
    { toFun := fun k ↦ if k ∈ Q' ∨ M' k ∈ Q' then M' k else k
      invFun := fun k ↦ if k ∈ Q' ∨ M' k ∈ Q' then M' k else k
      left_inv := fun k ↦ by
        dsimp only
        by_cases hk : k ∈ Q' ∨ M' k ∈ Q'
        · have hk' : M' k ∈ Q' ∨ M' (M' k) ∈ Q' := by
            rw [π'.apply_apply k]; exact hk.symm
          rw [ite_eq_left hk, ite_eq_left hk', π'.apply_apply k]
        · rw [ite_eq_right hk, ite_eq_right hk]
      right_inv := fun k ↦ by
        dsimp only
        by_cases hk : k ∈ Q' ∨ M' k ∈ Q'
        · have hk' : M' k ∈ Q' ∨ M' (M' k) ∈ Q' := by
            rw [π'.apply_apply k]; exact hk.symm
          rw [ite_eq_left hk, ite_eq_left hk', π'.apply_apply k]
        · rw [ite_eq_right hk, ite_eq_right hk] }
  let pair : Equiv.Perm I :=
    { toFun := fun i ↦ if hi : i ∈ S then i else (M_Q ⟨i, hi⟩).1
      invFun := fun i ↦ if hi : i ∈ S then i else (M_Q ⟨i, hi⟩).1
      left_inv := fun i ↦ by
        dsimp only
        by_cases hi : i ∈ S
        · simp [hi]
        · rw [dite_eq_right hi, dite_eq_right (M_Q ⟨i, hi⟩).2]
          exact congrArg Subtype.val (M_Q.left_inv ⟨i, hi⟩)
      right_inv := fun i ↦ by
        dsimp only
        by_cases hi : i ∈ S
        · simp [hi]
        · rw [dite_eq_right hi, dite_eq_right (M_Q ⟨i, hi⟩).2]
          exact congrArg Subtype.val (M_Q.right_inv ⟨i, hi⟩) }
  exact ⟨pair, fun i ↦ by
    by_cases hi : i ∈ S
    · simp [pair, hi]
    · simp only [pair, Equiv.coe_fn_mk, dite_eq_right hi,
        dite_eq_right (M_Q ⟨i, hi⟩).2]
      exact congrArg Subtype.val (M_Q.left_inv ⟨i, hi⟩)⟩

private lemma pairTensor1_mkStabPair {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (u : EuclideanSpace ℝ (Fin D)) (S : Finset I) (π' : PairPartition0 {j : I // j ∉ S})
    (Q : Finset {j : I // j ∉ S})
    (hQ : Q ⊆ Finset.univ.filter fun p ↦
      Fintype.equivFin _ p < Fintype.equivFin _ (π'.toPerfectMatching.val p))
    (α : I → Fin D) :
    pairTensor1 ℝ u (mkStabPair S π' Q) α =
      (∏ p ∈ Q, if α p.1 = α (π'.toPerfectMatching.val p).1 then (1 : ℝ) else 0) *
      ((∏ j ∈ S, u (α j)) * ∏ p ∈ (Finset.univ.filter fun p ↦
        Fintype.equivFin _ p < Fintype.equivFin _ (π'.toPerfectMatching.val p)) \ Q,
        u (α p.1) * u (α (π'.toPerfectMatching.val p).1)) := by
  let eK := Fintype.equivFin {j : I // j ∉ S}
  let M' := π'.toPerfectMatching.val
  let P_half := Finset.univ.filter fun p ↦ eK p < eK (M' p)
  have hQ_sub : Q ⊆ P_half := hQ
  have hM_inv : ∀ x, M' (M' x) = x := π'.apply_apply
  have hM_ne : ∀ x, M' x ≠ x := π'.apply_ne
  have hmem_iff : ∀ x : {j : I // j ∉ S}, M' x ∈ P_half ↔ x ∉ P_half := fun x ↦ by
    simp only [P_half, Finset.mem_filter, Finset.mem_univ, true_and, hM_inv x, not_lt]
    exact ⟨fun h ↦ le_of_lt h, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hM_ne x (eK.injective heq)⟩
  have hpair_apply : ∀ (k : {j : I // j ∉ S}),
      (mkStabPair S π' Q).pair k.1 = if k ∈ Q ∨ M' k ∈ Q then (M' k).1 else k.1 := fun k ↦ by
    dsimp only [mkStabPair]
    change (if hi : k.1 ∈ S then k.1 else _) = _
    rw [dite_eq_right k.2]
    dsimp only [Equiv.coe_fn_mk]
    simp only [Subtype.coe_eta, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hkQ : k ∈ Q <;> by_cases hMkQ : M' k ∈ Q
    · have hkP : Fintype.equivFin _ k < Fintype.equivFin _ (M' k) :=
        (Finset.mem_filter.mp (hQ hkQ)).2
      simp [M', hkQ, hMkQ, hkP]
    · have hkP : Fintype.equivFin _ k < Fintype.equivFin _ (M' k) :=
        (Finset.mem_filter.mp (hQ hkQ)).2
      simp [M', hkQ, hMkQ, hkP]
    · have hMkP : Fintype.equivFin _ (M' k) < Fintype.equivFin _ (M' (M' k)) :=
        (Finset.mem_filter.mp (hQ hMkQ)).2
      rw [hM_inv k] at hMkP
      simp [M', hkQ, hMkQ, hMkP]
    · simp [M', hkQ, hMkQ]
  have htensor : pairTensor ℝ (mkStabPair S π' Q).pair (mkStabPair S π' Q).involutive D α =
      ∏ p ∈ Q, if α p.1 = α (M' p).1 then (1 : ℝ) else 0 := by
    rw [pairTensor_eq_ite]
    split_ifs with hα
    · symm; refine Finset.prod_eq_one fun p hp ↦ ?_
      have hp_eq := hα p.1
      rw [hpair_apply p, ite_eq_left (Or.inl hp)] at hp_eq
      exact ite_eq_left hp_eq.symm
    · symm
      by_cases hall : ∀ p ∈ Q, α p.1 = α (M' p).1
      · exfalso; apply hα; intro x
        by_cases hx : x ∈ S
        · have hs : (mkStabPair S π' Q).pair x = x := by
            dsimp only [mkStabPair]; change (if hi : x ∈ S then x else _) = x; rw [dite_eq_left hx]
          rw [hs]
        · let k : {j : I // j ∉ S} := ⟨x, hx⟩
          rw [show x = k.1 from rfl, hpair_apply k]
          split_ifs with hk
          · rcases hk with hk | hk
            · exact (hall k hk).symm
            · have h1 := hall (M' k) hk; rw [hM_inv k] at h1; exact h1
          · rfl
      · obtain ⟨p, hp⟩ := not_forall.mp hall
        obtain ⟨hpQ, hpne⟩ := not_imp.mp hp
        exact Finset.prod_eq_zero hpQ (ite_eq_right hpne)
  have hfix : Finset.univ.filter (fun i : I ↦ (mkStabPair S π' Q).pair i = i) =
      S ∪ (P_half \ Q).image (fun p ↦ p.1) ∪ (P_half \ Q).image (fun p ↦ (M' p).1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_sdiff]
    constructor
    · intro hi
      by_cases hS : i ∈ S
      · exact Or.inl (Or.inl hS)
      · let k : {j : I // j ∉ S} := ⟨i, hS⟩
        rw [show i = k.1 from rfl, hpair_apply k] at hi
        have hnotQ : ¬(k ∈ Q ∨ M' k ∈ Q) := by
          intro h; rw [ite_eq_left h] at hi; exact hM_ne k (Subtype.ext hi)
        by_cases hkP : k ∈ P_half
        · exact Or.inl (Or.inr ⟨k, ⟨hkP, fun hq ↦ hnotQ (Or.inl hq)⟩, rfl⟩)
        · exact Or.inr ⟨M' k, ⟨(hmem_iff k).mpr hkP, fun hq ↦ hnotQ (Or.inr hq)⟩,
            by rw [hM_inv k]⟩
    · rintro ((hS | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
      · dsimp only [mkStabPair]; change (if hi : i ∈ S then i else _) = i; rw [dite_eq_left hS]
      · rw [hpair_apply p]; refine ite_eq_right ?_
        rintro (h | h)
        · exact hp.2 h
        · exact (hmem_iff p).mp (hQ_sub h) hp.1
      · rw [hpair_apply (M' p)]; refine ite_eq_right ?_
        rintro (h | h)
        · exact (hmem_iff p).mp (hQ_sub h) hp.1
        · rw [hM_inv p] at h; exact hp.2 h
  have hdisj1 : Disjoint S ((P_half \ Q).image (fun p : {j : I // j ∉ S} ↦ p.1)) := by
    rw [Finset.disjoint_left]; intro x hxS hxIm
    rcases Finset.mem_image.mp hxIm with ⟨p, _, rfl⟩; exact p.2 hxS
  have hdisj2 : Disjoint (S ∪ (P_half \ Q).image (fun p : {j : I // j ∉ S} ↦ p.1))
      ((P_half \ Q).image (fun p : {j : I // j ∉ S} ↦ (M' p).1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨q, hq, rfl⟩
    rcases Finset.mem_union.mp hx1 with hxS | hx1'
    · exact (M' q).2 hxS
    · rcases Finset.mem_image.mp hx1' with ⟨p, hp, hpq⟩
      exact (hmem_iff q).mp (by rw [← Subtype.ext hpq]; exact (Finset.mem_sdiff.mp hp).1)
        (Finset.mem_sdiff.mp hq).1
  rw [pairTensor1_def, htensor, hfix, Finset.prod_union hdisj2, Finset.prod_union hdisj1,
    Finset.prod_image (fun p _ q _ h ↦ Subtype.ext h),
    Finset.prod_image (fun p _ q _ h ↦ M'.injective (Subtype.ext h)),
    mul_assoc (∏ j ∈ S, u (α j)), ← Finset.prod_mul_distrib]

/-- Stabilizer Weyl theorem (`\label{AGP}`, `gft2.tex:568--585`): for $1 \le D$ and unit vector
`u`, every $O(D)_u$-invariant real index tensor expands in `pairTensor1 ℝ u`. -/
theorem stabInvariant_eq_sum_pairTensor1 {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (hD : 1 ≤ D) {u : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ = 1)
    {T : (I → Fin D) → ℝ} (hT : IsStabInvariant u T) :
    ∃ c : PairPartition1 I → ℝ, ∀ α : I → Fin D,
      T α = ∑ π : PairPartition1 I, c π * pairTensor1 ℝ u π α := by
  classical
  let u₀ : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ)
  have hu₀ : ‖u₀‖ = 1 := by
    have h1 : ‖u₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp [u₀]
    nlinarith [norm_nonneg u₀]
  let U₀ := householderEquiv u₀ u
  have hU₀ : U₀ u₀ = u := householderEquiv_apply u₀ u hu₀ hu
  let T₀ : (I → Fin D) → ℝ := fun γ ↦
    multilinEval T (fun i ↦ U₀ (EuclideanSpace.single (γ i) (1 : ℝ)))
  have hT₀_eval : ∀ v : I → EuclideanSpace ℝ (Fin D),
      multilinEval T₀ v = multilinEval T (fun i ↦ U₀ (v i)) := fun v ↦ by
    have hv_exp : ∀ i : I, U₀ (v i) =
        ∑ γ : Fin D, v i γ • U₀ (EuclideanSpace.single γ (1 : ℝ)) := fun i ↦ by
      have hv1 : v i = ∑ γ : Fin D, v i γ • EuclideanSpace.single γ (1 : ℝ) := by
        ext μ; change (v i) μ = (EuclideanSpace.proj (𝕜 := ℝ) μ) (∑ γ, _)
        rw [map_sum]; simp [EuclideanSpace.proj, PiLp.single_apply]
      conv_lhs => rw [hv1]
      rw [map_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [U₀.map_smul]
    simp_rw [multilinEval_def, T₀, multilinEval_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hprod_U : (∏ i : I, (U₀ (v i)) (β i)) =
        ∑ γ : I → Fin D, (∏ i : I, v i (γ i)) *
          ∏ i : I, (U₀ (EuclideanSpace.single (γ i) (1 : ℝ))) (β i) := by
      have hi_eq : ∀ i : I, (U₀ (v i)) (β i) =
          ∑ γ : Fin D, v i γ * (U₀ (EuclideanSpace.single γ (1 : ℝ))) (β i) := fun i ↦ by
        rw [hv_exp i]; change (EuclideanSpace.proj (𝕜 := ℝ) (β i)) (∑ γ, _) = _
        rw [map_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
        simp [EuclideanSpace.proj]
      simp_rw [hi_eq, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ by rw [Finset.prod_mul_distrib]
    rw [hprod_U, Finset.sum_mul]; refine Finset.sum_congr rfl fun γ _ ↦ by ring
  have hT₀_stab : IsStabInvariant u₀ T₀ := by
    rw [isStabInvariant_def]
    intro V hVu₀ α
    let W := U₀.symm.trans (V.trans U₀)
    have hWu : W u = u := by
      dsimp only [W]
      change U₀ (V (U₀.symm u)) = u
      rw [show U₀.symm u = u₀ from (U₀.symm_apply_eq).mpr hU₀.symm, hVu₀, hU₀]
    have hW_conj : ∀ x, W (U₀ x) = U₀ (V x) := fun x ↦ by
      dsimp only [W]; change U₀ (V (U₀.symm (U₀ x))) = U₀ (V x); rw [U₀.symm_apply_apply]
    have hW_eval := multilinEval_stab_orth hT W hWu
      (fun i ↦ U₀ (V.symm (EuclideanSpace.single (α i) (1 : ℝ))))
    have hL : (∑ β : I → Fin D, (∏ i : I, V (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
          T₀ β) =
        multilinEval T₀ (fun i ↦ V.symm (EuclideanSpace.single (α i) (1 : ℝ))) := by
      rw [multilinEval_def]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hswap : ∀ i : I, V (EuclideanSpace.single (β i) (1 : ℝ)) (α i) =
          V.symm (EuclideanSpace.single (α i) (1 : ℝ)) (β i) := fun i ↦ by
        have h1 : ⟪V (EuclideanSpace.single (β i) (1 : ℝ)), EuclideanSpace.single (α i) (1 : ℝ)⟫ =
            V (EuclideanSpace.single (β i) (1 : ℝ)) (α i) := by
          rw [EuclideanSpace.inner_single_right]; simp
        have h2 : ⟪EuclideanSpace.single (β i) (1 : ℝ),
            V.symm (EuclideanSpace.single (α i) (1 : ℝ))⟫ =
            V.symm (EuclideanSpace.single (α i) (1 : ℝ)) (β i) := by
          rw [EuclideanSpace.inner_single_left]; simp
        have hiso := V.symm.inner_map_map (V (EuclideanSpace.single (β i) (1 : ℝ)))
          (EuclideanSpace.single (α i) (1 : ℝ))
        rw [V.symm_apply_apply] at hiso; exact h1.symm.trans (hiso.symm.trans h2)
      simp_rw [hswap]
    have hV_eq : multilinEval T₀ (fun i ↦ V.symm (EuclideanSpace.single (α i) (1 : ℝ))) =
        T₀ α := by
      rw [hT₀_eval]
      have hcomm : (fun i ↦ U₀ (EuclideanSpace.single (α i) (1 : ℝ))) =
          fun i ↦ W (U₀ (V.symm (EuclideanSpace.single (α i) (1 : ℝ)))) := by
        funext i; rw [hW_conj, V.apply_symm_apply]
      calc
        multilinEval T (fun i ↦ U₀ (V.symm (EuclideanSpace.single (α i) (1 : ℝ))))
            = multilinEval T (fun i ↦ W (U₀ (V.symm (EuclideanSpace.single (α i) (1 : ℝ))))) :=
          hW_eval.symm
        _ = multilinEval T (fun i ↦ U₀ (EuclideanSpace.single (α i) (1 : ℝ))) := by rw [← hcomm]
        _ = T₀ α := by simp [T₀]
    exact hL.trans hV_eq
  let subTS : (S : Finset I) → ({j : I // j ∉ S} → Fin (D - 1)) → ℝ := fun S β ↦
    multilinEval T₀ fun i ↦ if hs : i ∈ S then u₀ else
      embPerp0 hD (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ))
  have hsub_inv : ∀ S : Finset I, IsODInvariant (subTS S) := fun S ↦ by
    rw [isODInvariant_def]
    intro W β
    let V := liftOrthPerp0 hD W
    have hVu₀ : V u₀ = u₀ := liftOrthPerp0_single0 hD W
    have hL : (∑ γ : {j : I // j ∉ S} → Fin (D - 1),
          (∏ k : {j : I // j ∉ S}, W (EuclideanSpace.single (γ k) (1 : ℝ)) (β k)) *
            subTS S γ) =
        multilinEval T₀ (fun i ↦ if hs : i ∈ S then u₀ else
          embPerp0 hD (W.symm (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ)))) := by
      let w : {j : I // j ∉ S} → EuclideanSpace ℝ (Fin (D - 1)) :=
        fun k ↦ W.symm (EuclideanSpace.single (β k) (1 : ℝ))
      rw [multilinEval_sub_perp hD T₀ u₀ S (subTS S) (fun _ ↦ rfl) w, multilinEval_def]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
      have h1 : ⟪W (EuclideanSpace.single (γ k) (1 : ℝ)), EuclideanSpace.single (β k) (1 : ℝ)⟫ =
          W (EuclideanSpace.single (γ k) (1 : ℝ)) (β k) := by
        rw [EuclideanSpace.inner_single_right]; simp
      have h2 : ⟪EuclideanSpace.single (γ k) (1 : ℝ),
          W.symm (EuclideanSpace.single (β k) (1 : ℝ))⟫ = w k (γ k) := by
        rw [EuclideanSpace.inner_single_left]; simp [w]
      have hiso := W.symm.inner_map_map (W (EuclideanSpace.single (γ k) (1 : ℝ)))
        (EuclideanSpace.single (β k) (1 : ℝ))
      rw [W.symm_apply_apply] at hiso; exact h1.symm.trans (hiso.symm.trans h2)
    have hfn : (fun i ↦ if hs : i ∈ S then u₀ else
          embPerp0 hD (W.symm (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ)))) =
        fun i ↦ V.symm (if hs : i ∈ S then u₀ else
          embPerp0 hD (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ))) := by
      funext i; by_cases hs : i ∈ S
      · rw [dite_eq_left hs, dite_eq_left hs]
        exact ((V.symm_apply_eq).mpr hVu₀.symm).symm
      · rw [dite_eq_right hs, dite_eq_right hs]
        exact ((V.symm_apply_eq).mpr (by
          have hlift := liftOrthPerp0_embPerp0 hD W
            (W.symm (EuclideanSpace.single (β ⟨i, hs⟩) (1 : ℝ)))
          rw [W.apply_symm_apply] at hlift
          exact hlift.symm)).symm
    have hVsu₀ : V.symm u₀ = u₀ := (V.symm_apply_eq).mpr hVu₀.symm
    rw [hL, hfn, multilinEval_stab_orth hT₀_stab V.symm hVsu₀]
  have hsub_ih : ∀ S : Finset I, ∃ cS : PairPartition0 {j : I // j ∉ S} → ℝ,
      ∀ β, subTS S β = ∑ π' : PairPartition0 {j : I // j ∉ S},
        cS π' * pairTensor0 ℝ π' (D - 1) β :=
    fun S ↦ oDInvariant_eq_sum_pairTensor0 (hsub_inv S)
  let cS := fun S ↦ (hsub_ih S).choose
  let hcS := fun S ↦ (hsub_ih S).choose_spec
  let P_half := fun (S : Finset I) (π' : PairPartition0 {j : I // j ∉ S}) ↦
    Finset.univ.filter fun p ↦
      Fintype.equivFin _ p < Fintype.equivFin _ (π'.toPerfectMatching.val p)
  have hT_exp : ∀ α : I → Fin D, T α =
      ∑ S : Finset I, ∑ π' : PairPartition0 {j : I // j ∉ S},
        ∑ Q ∈ (P_half S π').powerset,
          (cS S π' * (-1 : ℝ) ^ ((P_half S π').card - Q.card)) *
            pairTensor1 ℝ u (mkStabPair S π' Q) α := fun α ↦ by
    let y : I → EuclideanSpace ℝ (Fin D) := fun i ↦ EuclideanSpace.single (α i) (1 : ℝ)
    have hT_eval : T α = multilinEval T₀ (fun i ↦ U₀.symm (y i)) := by
      have h1 : T α = multilinEval T y := by
        rw [multilinEval_def, Finset.sum_eq_single α]
        · have hp : (∏ i : I, y i (α i)) = 1 := Finset.prod_eq_one fun i _ ↦ by simp [y]
          rw [hp, one_mul]
        · intro β _ hne
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
          rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [y, Ne.symm hi₀]), zero_mul]
        · exact fun h ↦ False.elim (h (Finset.mem_univ _))
      calc
        T α = multilinEval T y := h1
        _ = multilinEval T (fun i ↦ U₀ (U₀.symm (y i))) := by simp [U₀.apply_symm_apply]
        _ = multilinEval T₀ (fun i ↦ U₀.symm (y i)) := (hT₀_eval _).symm
    have hdecomp := multilinEval_decomp_full T₀ u₀ (fun i ↦ U₀.symm (y i))
      (fun j ↦ (U₀.symm (y j)) ⟨0, hD⟩) (fun j ↦ embPerp0 hD (projPerp0 hD (U₀.symm (y j))))
      (fun j ↦ eq_single0_add_embPerp0 hD (U₀.symm (y j)))
    rw [hT_eval, hdecomp]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hfn_eq : (fun i : I ↦ if i ∈ S then u₀ else embPerp0 hD (projPerp0 hD (U₀.symm (y i)))) =
        fun i : I ↦ if hs : i ∈ S then u₀ else
          embPerp0 hD (projPerp0 hD (U₀.symm (y (⟨i, hs⟩ : {j : I // j ∉ S}).1))) := by
      funext i; by_cases hs : i ∈ S
      · rw [ite_eq_left hs, dite_eq_left hs]
      · rw [ite_eq_right hs, dite_eq_right hs]
    rw [hfn_eq, multilinEval_sub_perp hD T₀ u₀ S (subTS S) (fun _ ↦ rfl)
      (fun k ↦ projPerp0 hD (U₀.symm (y k.1)))]
    have hsub_eval : multilinEval (subTS S) (fun k ↦ projPerp0 hD (U₀.symm (y k.1))) =
        ∑ π' : PairPartition0 {j : I // j ∉ S}, cS S π' *
          multilinEval (pairTensor0 ℝ π' (D - 1)) (fun k ↦ projPerp0 hD (U₀.symm (y k.1))) := by
      rw [multilinEval_def]
      simp_rw [hcS S, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π' _ ↦ ?_
      rw [multilinEval_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ by ring
    rw [hsub_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π' _ ↦ ?_
    have hP_eq : multilinEval (pairTensor0 ℝ π' (D - 1))
        (fun k ↦ projPerp0 hD (U₀.symm (y k.1))) =
        ∏ p ∈ P_half S π', ⟪projPerp0 hD (U₀.symm (y p.1)),
          projPerp0 hD (U₀.symm (y (π'.toPerfectMatching.val p).1))⟫ := by
      rw [multilinEval_pairTensor0_eq]
    have ha_val : ∀ j : I, (U₀.symm (y j)) ⟨0, hD⟩ = u (α j) := fun j ↦ by
      have h1 : (U₀.symm (y j)) ⟨0, hD⟩ = ⟪U₀.symm (y j), u₀⟫ := by
        rw [EuclideanSpace.inner_single_right]; simp
      have hiso := U₀.inner_map_map (U₀.symm (y j)) u₀
      rw [U₀.apply_symm_apply, hU₀] at hiso
      rw [h1, ← hiso, EuclideanSpace.inner_single_left]; simp
    have hpair_val : ∀ p : {j : I // j ∉ S},
        ⟪projPerp0 hD (U₀.symm (y p.1)),
          projPerp0 hD (U₀.symm (y (π'.toPerfectMatching.val p).1))⟫ =
        (if α p.1 = α (π'.toPerfectMatching.val p).1 then 1 else 0) +
          (-(u (α p.1) * u (α (π'.toPerfectMatching.val p).1))) := fun p ↦ by
      rw [inner_projPerp0, U₀.symm.inner_map_map, ha_val, ha_val]
      have hy_in : ⟪y p.1, y (π'.toPerfectMatching.val p).1⟫ =
          if α p.1 = α (π'.toPerfectMatching.val p).1 then 1 else 0 := by
        simp [y, EuclideanSpace.inner_single_left, PiLp.single_apply]
      rw [hy_in]; ring
    rw [hP_eq]
    simp_rw [ha_val, hpair_val]
    rw [Finset.prod_add, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    have hneg : (∏ p ∈ P_half S π' \ Q,
        -(u (α p.1) * u (α (π'.toPerfectMatching.val p).1))) =
        (-1 : ℝ) ^ ((P_half S π').card - Q.card) *
          ∏ p ∈ P_half S π' \ Q, u (α p.1) * u (α (π'.toPerfectMatching.val p).1) := by
      have h1 : ∀ p, -(u (α p.1) * u (α (π'.toPerfectMatching.val p).1)) =
          (-1 : ℝ) * (u (α p.1) * u (α (π'.toPerfectMatching.val p).1)) := fun _ ↦ by ring
      simp_rw [h1]
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_sdiff_of_subset (show Q ⊆ P_half S π' from Finset.mem_powerset.mp hQ)]
    rw [hneg, pairTensor1_mkStabPair u S π' Q (Finset.mem_powerset.mp hQ) α]; ring
  let W := (S : Finset I) × (π' : PairPartition0 {j : I // j ∉ S}) ×
    {Q : Finset {j : I // j ∉ S} // Q ⊆ P_half S π'}
  let coeffW : W → ℝ := fun w ↦
    cS w.1 w.2.1 * (-1 : ℝ) ^ ((P_half w.1 w.2.1).card - w.2.2.1.card)
  let partW : W → PairPartition1 I := fun w ↦ mkStabPair w.1 w.2.1 w.2.2.1
  refine ⟨fun π ↦ ∑ w ∈ Finset.univ.filter (fun w : W ↦ partW w = π), coeffW w, fun α ↦ ?_⟩
  rw [hT_exp α]
  have hsumW : (∑ S : Finset I, ∑ π' : PairPartition0 {j : I // j ∉ S},
      ∑ Q ∈ (P_half S π').powerset,
        (cS S π' * (-1 : ℝ) ^ ((P_half S π').card - Q.card)) *
          pairTensor1 ℝ u (mkStabPair S π' Q) α) =
      ∑ w : W, coeffW w * pairTensor1 ℝ u (partW w) α := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun π' _ ↦ ?_
    rw [← Finset.sum_coe_sort (P_half S π').powerset]
    refine Finset.sum_bij (fun Q _ ↦ ⟨Q.1, Finset.mem_powerset.mp Q.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext
        (congrArg (fun x : {Q : Finset {j : I // j ∉ S} // Q ⊆ P_half S π'} ↦ x.1) h))
      (fun Q _ ↦ ⟨⟨Q.1, Finset.mem_powerset.mpr Q.2⟩, Finset.mem_univ _, rfl⟩)
      fun _ _ ↦ rfl
  rw [hsumW, ← Finset.sum_fiberwise Finset.univ partW
    (fun w ↦ coeffW w * pairTensor1 ℝ u (partW w) α)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [(Finset.mem_filter.mp hw).2]

/-! ### Real dual matrix, two-point expansion coefficients, and lifts -/

/-- Real-evaluated dual basis matrix $\langle \pi, \hat\sigma \rangle_1$ on `PairPartition1 I`
for $D \in \mathbb{N}$ (`\label{PGpi1}`, `gft2.tex:642--653`). -/
def twoPointDualReal (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ) :
    Matrix (PairPartition1 I) (PairPartition1 I) ℝ :=
  (evalPairBilinMatrix1Real I D)⁻¹

theorem twoPointDualReal_def (I : Type*) [Fintype I] [DecidableEq I] (D : ℕ) :
    twoPointDualReal I D = (evalPairBilinMatrix1Real I D)⁻¹ := by
  unfold twoPointDualReal; rfl

/-- Symmetry of the real two-point dual Gram matrix `twoPointDualReal`. -/
theorem twoPointDualReal_symm (I : Type*) [Fintype I] [DecidableEq I]
    (π σ : PairPartition1 I) (D : ℕ) :
    twoPointDualReal I D π σ = twoPointDualReal I D σ π := by
  have hsym : (evalPairBilinMatrix1Real I D)ᵀ = evalPairBilinMatrix1Real I D := by
    ext a b
    rw [Matrix.transpose_apply, evalPairBilinMatrix1Real_apply, evalPairBilinMatrix1Real_apply,
      evalPairBilin1Real_symm]
  have hinv_symm :
      (evalPairBilinMatrix1Real I D)⁻¹ᵀ = (evalPairBilinMatrix1Real I D)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsym]
  rw [twoPointDualReal_def]
  exact congrFun (congrFun hinv_symm σ) π

/-- Biorthogonality $\sum_{\sigma \in \Pi_1^I} \langle \tau, \sigma \rangle_1
\hat D_1(\pi, \sigma) = \delta_{\tau, \pi}$ for $2 + |I|/2 \le D$. -/
theorem sum_evalPairBilin1Real_mul_twoPointDualReal (I : Type*) [Fintype I] [DecidableEq I]
    {D : ℕ} (hD : 2 + Fintype.card I / 2 ≤ D) (τ π : PairPartition1 I) :
    (∑ σ : PairPartition1 I, evalPairBilin1Real (D : ℝ) τ σ * twoPointDualReal I D π σ) =
      if τ = π then 1 else 0 := by
  have hunit : IsUnit (evalPairBilinMatrix1Real I D).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (evalPairBilinMatrix1Real_posDef I hD).isUnit
  have hmul := Matrix.mul_nonsing_inv (evalPairBilinMatrix1Real I D) hunit
  have hent := congrFun (congrFun hmul τ) π
  rw [Matrix.mul_apply, Matrix.one_apply] at hent
  refine (Finset.sum_congr rfl fun σ _ ↦ ?_).trans hent
  rw [twoPointDualReal_symm I π σ D, twoPointDualReal_def, evalPairBilinMatrix1Real_apply]

/-- Two-point expansion coefficient $P_{G,\pi} = A_G^\alpha(0, \hat z_1) \, g^{\hat\pi^0}
\hat z_1^{\hat\pi^1}$ at a unit direction `u` (`\label{PGpi1}`, `gft2.tex:652`). -/
def twoPointCoeff {Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) (u : EuclideanSpace ℝ (Fin D))
    (π : PairPartition1 I) : ℝ :=
  ∑ σ : PairPartition1 I, twoPointDualReal I D π σ *
    ∑ α : I → Fin D, twoPointIntegral D G 0 u α * pairTensor1 ℝ u σ α

theorem twoPointCoeff_def {Vint E I C : Type*} (D : ℕ) [Fintype Vint] [Fintype E]
    [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) (u : EuclideanSpace ℝ (Fin D))
    (π : PairPartition1 I) :
    twoPointCoeff D G u π =
      ∑ σ : PairPartition1 I, twoPointDualReal I D π σ *
        ∑ α : I → Fin D, twoPointIntegral D G 0 u α * pairTensor1 ℝ u σ α := by
  unfold twoPointCoeff; rfl

private lemma orth_col_dot {D : ℕ}
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) (b₁ b₂ : Fin D) :
    (∑ a : Fin D, U (EuclideanSpace.single b₁ (1 : ℝ)) a *
        U (EuclideanSpace.single b₂ (1 : ℝ)) a) = if b₁ = b₂ then 1 else 0 := by
  have h1 : ⟪U (EuclideanSpace.single b₁ (1 : ℝ)), U (EuclideanSpace.single b₂ (1 : ℝ))⟫ =
      ∑ a : Fin D, U (EuclideanSpace.single b₁ (1 : ℝ)) a *
        U (EuclideanSpace.single b₂ (1 : ℝ)) a := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [← h1, U.inner_map_map, EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]

/-- Orthogonal covariance of `pairTensor1 ℝ u σ`: rotating `u` by $U \in O(D)$ acts on the
tensor indices by $U$. -/
theorem pairTensor1_linearIsometryEquiv {I : Type*} [Fintype I] [DecidableEq I] {D : ℕ}
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D))
    (u : EuclideanSpace ℝ (Fin D)) (σ : PairPartition1 I) (α : I → Fin D) :
    pairTensor1 ℝ (U u) σ α = ∑ β : I → Fin D,
      (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * pairTensor1 ℝ u σ β := by
  classical
  let eI := Fintype.equivFin I
  let S := Finset.univ.filter fun x : I ↦ eI x < eI (σ.pair x)
  let F := Finset.univ.filter fun x : I ↦ σ.pair x = x
  have hinv : ∀ x, σ.pair (σ.pair x) = x := σ.apply_apply
  have hmem_S : ∀ x : I, x ∉ F → (σ.pair x ∈ S ↔ x ∉ S) := fun x hxF ↦ by
    have hne : σ.pair x ≠ x := by simpa [F] using hxF
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hinv x, not_lt]
    exact ⟨fun h ↦ le_of_lt h, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hne (eI.injective heq)⟩
  have hdisj_SF : Disjoint S F := by
    rw [Finset.disjoint_left]; intro x hxS hxF
    simp only [S, F, Finset.mem_filter, Finset.mem_univ, true_and] at hxS hxF
    rw [hxF] at hxS; exact lt_irrefl _ hxS
  have hdisj_ImF : Disjoint (S.image σ.pair) F := by
    rw [Finset.disjoint_left]; intro y hyIm hyF
    rcases Finset.mem_image.mp hyIm with ⟨x, hxS, rfl⟩
    simp only [S, F, Finset.mem_filter, Finset.mem_univ, true_and] at hxS hyF
    rw [hinv x] at hyF; rw [← hyF] at hxS; exact lt_irrefl _ hxS
  have hdisj_SIm : Disjoint S (S.image σ.pair) := by
    rw [Finset.disjoint_left]; intro y hyS hyIm
    rcases Finset.mem_image.mp hyIm with ⟨x, hxS, rfl⟩
    have hxF : x ∉ F := fun hx ↦ Finset.disjoint_left.mp hdisj_SF hxS hx
    exact (hmem_S x hxF).mp hyS hxS
  have hunion : S ∪ S.image σ.pair ∪ F = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hxF : x ∈ F
    · exact Or.inr hxF
    · by_cases hxS : x ∈ S
      · exact Or.inl (Or.inl hxS)
      · exact Or.inl (Or.inr ⟨σ.pair x, (hmem_S x hxF).mpr hxS, hinv x⟩)
  let e_pair : {β : I → Fin D // ∀ x, β (σ.pair x) = β x} ≃ (S → Fin D) × (F → Fin D) :=
    { toFun := fun β ↦ (fun x ↦ β.1 x.1, fun x ↦ β.1 x.1)
      invFun := fun ⟨gS, gF⟩ ↦ ⟨fun i ↦
        if hS : i ∈ S then gS ⟨i, hS⟩
        else if hF : i ∈ F then gF ⟨i, hF⟩
        else gS ⟨σ.pair i, (hmem_S i hF).mpr hS⟩, fun i ↦ by
          dsimp only
          by_cases hS : i ∈ S
          · have hxF : i ∉ F := fun h ↦ Finset.disjoint_left.mp hdisj_SF hS h
            have hMS : σ.pair i ∉ S := fun h ↦ (hmem_S i hxF).mp h hS
            have hMF : σ.pair i ∉ F := fun h ↦ Finset.disjoint_left.mp hdisj_ImF
              (Finset.mem_image_of_mem _ hS) h
            rw [dite_eq_right hMS, dite_eq_right hMF, dite_eq_left hS]
            exact congrArg gS (Subtype.ext (hinv i))
          · by_cases hF : i ∈ F
            · have hi_eq : σ.pair i = i := (Finset.mem_filter.mp hF).2
              have hMS : σ.pair i ∉ S := fun h ↦ hS (hi_eq ▸ h)
              have hMF : σ.pair i ∈ F := by rw [hi_eq]; exact hF
              rw [dite_eq_right hMS, dite_eq_left hMF, dite_eq_right hS, dite_eq_left hF]
              exact congrArg gF (Subtype.ext hi_eq)
            · have hMS : σ.pair i ∈ S := (hmem_S i hF).mpr hS
              rw [dite_eq_left hMS, dite_eq_right hS, dite_eq_right hF]⟩
      left_inv := fun ⟨β, hβ⟩ ↦ Subtype.ext (funext fun i ↦ by
        dsimp only
        by_cases hS : i ∈ S
        · rw [dite_eq_left hS]
        · by_cases hF : i ∈ F
          · rw [dite_eq_right hS, dite_eq_left hF]
          · rw [dite_eq_right hS, dite_eq_right hF]; exact hβ i)
      right_inv := fun ⟨gS, gF⟩ ↦ Prod.ext
        (funext fun ⟨x, hx⟩ ↦ dite_eq_left hx)
        (funext fun ⟨x, hx⟩ ↦ by
          dsimp only
          have hxS : x ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj_SF h hx
          rw [dite_eq_right hxS, dite_eq_left hx]) }
  have hsplit_prod : ∀ w : I → ℝ, (∏ i : I, w i) =
      (∏ x ∈ S, w x * w (σ.pair x)) * ∏ x ∈ F, w x := fun w ↦ by
    conv_lhs => rw [← hunion]
    rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hdisj_SF, hdisj_ImF⟩),
      Finset.prod_union hdisj_SIm, Finset.prod_image (fun x _ y _ h ↦ σ.pair.injective h),
      ← Finset.prod_mul_distrib]
  symm
  have hite : ∀ β : I → Fin D, (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
      pairTensor1 ℝ u σ β = if ∀ x, β (σ.pair x) = β x then
        (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * ∏ x ∈ F, u (β x) else 0 :=
    fun β ↦ by
      rw [pairTensor1_def, pairTensor_eq_ite]
      split_ifs with h
      · simp only [F, one_mul]
      · simp
  simp_rw [hite, ← Finset.sum_filter]
  have hbij : (∑ β ∈ Finset.univ.filter (fun β : I → Fin D ↦ ∀ x, β (σ.pair x) = β x),
        (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) * ∏ x ∈ F, u (β x)) =
      ∑ p : (S → Fin D) × (F → Fin D),
        (∏ x : S, U (EuclideanSpace.single (p.1 x) (1 : ℝ)) (α x.1) *
          U (EuclideanSpace.single (p.1 x) (1 : ℝ)) (α (σ.pair x.1))) *
        ∏ x : F, U (EuclideanSpace.single (p.2 x) (1 : ℝ)) (α x.1) * u (p.2 x) := by
    conv_rhs => rw [← e_pair.sum_comp]
    symm
    refine Finset.sum_bij (fun β _ ↦ β.1)
      (fun β _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, β.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun β hβ ↦ ⟨⟨β, (Finset.mem_filter.mp hβ).2⟩, Finset.mem_univ _, rfl⟩)
      fun β _ ↦ ?_
    change (∏ x : S, U (EuclideanSpace.single (β.1 x.1) (1 : ℝ)) (α x.1) *
        U (EuclideanSpace.single (β.1 x.1) (1 : ℝ)) (α (σ.pair x.1))) *
      (∏ x : F, U (EuclideanSpace.single (β.1 x.1) (1 : ℝ)) (α x.1) * u (β.1 x.1)) = _
    rw [hsplit_prod (fun i ↦ U (EuclideanSpace.single (β.1 i) (1 : ℝ)) (α i))]
    have hS_prod : (∏ x ∈ S, U (EuclideanSpace.single (β.1 x) (1 : ℝ)) (α x) *
        U (EuclideanSpace.single (β.1 (σ.pair x)) (1 : ℝ)) (α (σ.pair x))) =
        ∏ x : S, U (EuclideanSpace.single (β.1 x.1) (1 : ℝ)) (α x.1) *
          U (EuclideanSpace.single (β.1 x.1) (1 : ℝ)) (α (σ.pair x.1)) := by
      rw [← Finset.prod_coe_sort S]; refine Finset.prod_congr rfl fun x _ ↦ ?_; rw [β.2 x.1]
    have hF_prod : (∏ x ∈ F, U (EuclideanSpace.single (β.1 x) (1 : ℝ)) (α x)) *
        (∏ x ∈ F, u (β.1 x)) =
        ∏ x : F, U (EuclideanSpace.single (β.1 x.1) (1 : ℝ)) (α x.1) * u (β.1 x.1) := by
      rw [← Finset.prod_coe_sort F, ← Finset.prod_coe_sort F, ← Finset.prod_mul_distrib]
    rw [mul_assoc (∏ x ∈ S, _), hS_prod, hF_prod]
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hS_sum : (∑ gS : S → Fin D, ∏ x : S,
        U (EuclideanSpace.single (gS x) (1 : ℝ)) (α x.1) *
          U (EuclideanSpace.single (gS x) (1 : ℝ)) (α (σ.pair x.1))) =
      pairTensor ℝ σ.pair σ.involutive D α := by
    have horth_row : ∀ a₁ a₂ : Fin D,
        (∑ b : Fin D, U (EuclideanSpace.single b (1 : ℝ)) a₁ *
          U (EuclideanSpace.single b (1 : ℝ)) a₂) = if a₁ = a₂ then 1 else 0 := fun a₁ a₂ ↦ by
      have hswap : ∀ a b : Fin D, U (EuclideanSpace.single b (1 : ℝ)) a =
          U.symm (EuclideanSpace.single a (1 : ℝ)) b := fun a b ↦ by
        have h1 : ⟪EuclideanSpace.single a (1 : ℝ), U (EuclideanSpace.single b (1 : ℝ))⟫ =
            U (EuclideanSpace.single b (1 : ℝ)) a := by
          rw [EuclideanSpace.inner_single_left]; simp
        have h2 : ⟪U.symm (EuclideanSpace.single a (1 : ℝ)), EuclideanSpace.single b (1 : ℝ)⟫ =
            U.symm (EuclideanSpace.single a (1 : ℝ)) b := by
          rw [EuclideanSpace.inner_single_right]; simp
        have hiso := U.inner_map_map (U.symm (EuclideanSpace.single a (1 : ℝ)))
          (EuclideanSpace.single b (1 : ℝ))
        rw [U.apply_symm_apply] at hiso
        exact h1.symm.trans (hiso.trans h2)
      simp_rw [hswap]
      exact orth_col_dot U.symm a₁ a₂
    rw [← Fintype.prod_sum (fun (x : S) (b : Fin D) ↦
        U (EuclideanSpace.single b (1 : ℝ)) (α x.1) *
          U (EuclideanSpace.single b (1 : ℝ)) (α (σ.pair x.1)))]
    simp_rw [horth_row]
    rw [pairTensor_eq_ite]
    split_ifs with hα
    · refine Finset.prod_eq_one fun x _ ↦ ?_; rw [ite_eq_left (hα x.1).symm]
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp hα
      have hi₀F : i₀ ∉ F := fun h ↦ hi₀ (congrArg α (Finset.mem_filter.mp h).2)
      by_cases hi₀S : i₀ ∈ S
      · exact Finset.prod_eq_zero (Finset.mem_univ (⟨i₀, hi₀S⟩ : S))
          (ite_eq_right (fun h : α i₀ = α (σ.pair i₀) ↦ hi₀ h.symm))
      · have hMi₀ : σ.pair i₀ ∈ S := (hmem_S i₀ hi₀F).mpr hi₀S
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨σ.pair i₀, hMi₀⟩ : S)) ?_
        dsimp only; rw [hinv i₀]; exact ite_eq_right hi₀
  have hF_sum : (∑ gF : F → Fin D, ∏ x : F,
        U (EuclideanSpace.single (gF x) (1 : ℝ)) (α x.1) * u (gF x)) =
      ∏ x ∈ F, (U u) (α x) := by
    rw [← Fintype.prod_sum (fun (x : F) (b : Fin D) ↦
        U (EuclideanSpace.single b (1 : ℝ)) (α x.1) * u b)]
    conv_rhs => rw [← Finset.prod_coe_sort F (fun x ↦ (U u) (α x))]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hu_exp : u = ∑ b : Fin D, u b • EuclideanSpace.single b (1 : ℝ) := by
      ext μ; change u μ = (EuclideanSpace.proj (𝕜 := ℝ) μ) (∑ b, _)
      rw [map_sum]; simp [EuclideanSpace.proj, PiLp.single_apply]
    conv_rhs => rw [hu_exp]
    change _ = (EuclideanSpace.proj (𝕜 := ℝ) (α x.1)) (U (∑ b, _))
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [U.map_smul, EuclideanSpace.proj, mul_comm]
  rw [hS_sum, hF_sum, ← pairTensor1_def]

/-- Rotation invariance of `twoPointCoeff` across any two unit vectors on $S^{D-1}$
(`gft2.tex:587--588`). -/
theorem twoPointCoeff_eq_of_sphere {Vint E I C : Type*} {D : ℕ} [Fintype Vint] [Fintype E]
    [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) {u₁ u₂ : EuclideanSpace ℝ (Fin D)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hint : ∀ β : I → Fin D, Integrable (feynmanIntegrand D G ![0, u₁] β))
    (π : PairPartition1 I) :
    twoPointCoeff D G u₁ π = twoPointCoeff D G u₂ π := by
  let U := householderEquiv u₁ u₂
  have hUu : U u₁ = u₂ := householderEquiv_apply u₁ u₂ hu₁ hu₂
  rw [twoPointCoeff_def, twoPointCoeff_def]
  refine Finset.sum_congr rfl fun σ _ ↦ congrArg (twoPointDualReal I D π σ * ·) ?_
  have hcov : ∀ α : I → Fin D, twoPointIntegral D G 0 u₂ α =
      ∑ β : I → Fin D, (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
        twoPointIntegral D G 0 u₁ β := fun α ↦ by
    have hvec : (![0, u₂] : Fin 2 → EuclideanSpace ℝ (Fin D)) =
        fun j ↦ U (![0, u₁] j) := by
      ext j μ; fin_cases j
      · simp
      · change u₂ μ = (U u₁) μ; rw [hUu]
    rw [twoPointIntegral_def, hvec, feynmanIntegral_comp_linearIsometryEquiv U G ![0, u₁] hint α]
    rfl
  have hten : ∀ α : I → Fin D, pairTensor1 ℝ u₂ σ α =
      ∑ β : I → Fin D, (∏ i : I, U (EuclideanSpace.single (β i) (1 : ℝ)) (α i)) *
        pairTensor1 ℝ u₁ σ β := fun α ↦ by
    rw [← hUu]; exact pairTensor1_linearIsometryEquiv U u₁ σ α
  simp_rw [hcov, hten]
  have hsum_eq : (∑ α : I → Fin D,
      (∑ β₁ : I → Fin D, (∏ i : I, U (EuclideanSpace.single (β₁ i) (1 : ℝ)) (α i)) *
        twoPointIntegral D G 0 u₁ β₁) *
      (∑ β₂ : I → Fin D, (∏ i : I, U (EuclideanSpace.single (β₂ i) (1 : ℝ)) (α i)) *
        pairTensor1 ℝ u₁ σ β₂)) =
      ∑ β₁ : I → Fin D, twoPointIntegral D G 0 u₁ β₁ * pairTensor1 ℝ u₁ σ β₁ := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
    rw [Finset.sum_comm]
    have hβ : ∀ β₂ : I → Fin D, (∑ α : I → Fin D,
        (∏ i : I, U (EuclideanSpace.single (β₁ i) (1 : ℝ)) (α i)) *
          twoPointIntegral D G 0 u₁ β₁ *
          ((∏ i : I, U (EuclideanSpace.single (β₂ i) (1 : ℝ)) (α i)) *
            pairTensor1 ℝ u₁ σ β₂)) =
        (if β₁ = β₂ then 1 else 0) *
          (twoPointIntegral D G 0 u₁ β₁ * pairTensor1 ℝ u₁ σ β₂) := fun β₂ ↦ by
      have hfac : (∑ α : I → Fin D,
          (∏ i : I, U (EuclideanSpace.single (β₁ i) (1 : ℝ)) (α i)) *
            twoPointIntegral D G 0 u₁ β₁ *
            ((∏ i : I, U (EuclideanSpace.single (β₂ i) (1 : ℝ)) (α i)) *
              pairTensor1 ℝ u₁ σ β₂)) =
          (∑ α : I → Fin D, ∏ i : I,
            U (EuclideanSpace.single (β₁ i) (1 : ℝ)) (α i) *
              U (EuclideanSpace.single (β₂ i) (1 : ℝ)) (α i)) *
            (twoPointIntegral D G 0 u₁ β₁ * pairTensor1 ℝ u₁ σ β₂) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.prod_mul_distrib]; ring
      rw [hfac]; congr 1
      rw [← Fintype.prod_sum (fun (i : I) (a : Fin D) ↦
        U (EuclideanSpace.single (β₁ i) (1 : ℝ)) a * U (EuclideanSpace.single (β₂ i) (1 : ℝ)) a)]
      simp_rw [orth_col_dot U]
      by_cases h12 : β₁ = β₂
      · subst h12; simp
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp h12
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀), ite_eq_right h12]
    simp_rw [hβ]; simp
  exact hsum_eq.symm

/-- Metric-vector tensor decomposition (`\label{AGP}`, `gft2.tex:583--585`): for
$2 + |I|/2 \le D$, $D \neq 2$, $z_1 \neq 0$, and integrable $A_G^\alpha(0, \hat z_1)$,
$A_G^\alpha(0, z_1) = \|z_1\|^{-2\lambda N_G} \sum_{\pi \in \Pi_1^I} P_{G,\pi}(\hat z_1)
g^{\pi^0} \hat z_1^{\pi^1}$. -/
theorem twoPointIntegral_eq_sum_pairTensor1 {Vint E I C : Type*} {D : ℕ}
    [Fintype Vint] [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (hD : 2 + Fintype.card I / 2 ≤ D) (hD2 : D ≠ 2)
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) {z₁ : EuclideanSpace ℝ (Fin D)} (hz : z₁ ≠ 0)
    (hint : ∀ β : I → Fin D, Integrable (feynmanIntegrand D G ![0, ‖z₁‖⁻¹ • z₁] β))
    (α : I → Fin D) :
    twoPointIntegral D G 0 z₁ α =
      ‖z₁‖ ^ (-(2 * lambdaDim D * scalingWeight D G)) *
        ∑ π : PairPartition1 I,
          twoPointCoeff D G (‖z₁‖⁻¹ • z₁) π * pairTensor1 ℝ (‖z₁‖⁻¹ • z₁) π α := by
  let u := ‖z₁‖⁻¹ • z₁
  have hnz : 0 < ‖z₁‖ := norm_pos_iff.mpr hz
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnz), inv_mul_cancel₀ hnz.ne']
  have h1D : 1 ≤ D := by omega
  obtain ⟨c, hc⟩ := stabInvariant_eq_sum_pairTensor1 h1D hu
    (twoPointIntegral_isStabInvariant G u hint)
  have hc_eq : ∀ π : PairPartition1 I, twoPointCoeff D G u π = c π := fun π ↦ by
    rw [twoPointCoeff_def]
    have hinner : ∀ σ : PairPartition1 I,
        (∑ β : I → Fin D, twoPointIntegral D G 0 u β * pairTensor1 ℝ u σ β) =
          ∑ τ : PairPartition1 I, c τ * evalPairBilin1Real (D : ℝ) τ σ := fun σ ↦ by
      simp_rw [hc, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]; rw [sum_pairTensor1_mul_eq_real u hu τ σ]
    simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
    have hτ : ∀ τ : PairPartition1 I,
        (∑ σ : PairPartition1 I, twoPointDualReal I D π σ *
          (c τ * evalPairBilin1Real (D : ℝ) τ σ)) =
          c τ * if τ = π then 1 else 0 := fun τ ↦ by
      rw [← sum_evalPairBilin1Real_mul_twoPointDualReal I hD τ π, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ by ring
    simp_rw [hτ]; simp
  rw [twoPointIntegral_smul hD2 G hz]
  congr 1
  change twoPointIntegral D G 0 u α = ∑ π : PairPartition1 I, twoPointCoeff D G u π *
    pairTensor1 ℝ u π α
  simp_rw [hc_eq]
  exact hc α

/-- Uniqueness of the two-point expansion coefficients $P_{G,\pi}$ for $2 + |I|/2 \le D$. -/
theorem twoPointCoeff_unique {Vint E I C : Type*} {D : ℕ}
    [Fintype Vint] [Fintype E] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (hD : 2 + Fintype.card I / 2 ≤ D)
    (G : SpinFeynmanGraph (Fin 2) Vint E I C) {u : EuclideanSpace ℝ (Fin D)} (hu : ‖u‖ = 1)
    (c : PairPartition1 I → ℝ)
    (hc : ∀ α : I → Fin D, twoPointIntegral D G 0 u α = ∑ π : PairPartition1 I,
      c π * pairTensor1 ℝ u π α)
    (π : PairPartition1 I) :
    twoPointCoeff D G u π = c π := by
  rw [twoPointCoeff_def]
  have hinner : ∀ σ : PairPartition1 I,
      (∑ β : I → Fin D, twoPointIntegral D G 0 u β * pairTensor1 ℝ u σ β) =
        ∑ τ : PairPartition1 I, c τ * evalPairBilin1Real (D : ℝ) τ σ := fun σ ↦ by
    simp_rw [hc, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; rw [sum_pairTensor1_mul_eq_real u hu τ σ]
  simp_rw [hinner, Finset.mul_sum]; rw [Finset.sum_comm]
  have hτ : ∀ τ : PairPartition1 I,
      (∑ σ : PairPartition1 I, twoPointDualReal I D π σ *
        (c τ * evalPairBilin1Real (D : ℝ) τ σ)) = c τ * if τ = π then 1 else 0 := fun τ ↦ by
    rw [← sum_evalPairBilin1Real_mul_twoPointDualReal I hD τ π, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ by ring
  simp_rw [hτ]; simp

end Papers.arxiv_2504_05850
end

