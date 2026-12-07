module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Guimarães,
   "Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra:
   a survey", arXiv:2508.15628, https://arxiv.org/abs/2508.15628. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15628.MethodB

import Mathlib.Data.PNat.Basic

/-!
# Example 10: Type-3 Grassmann Automorphism

This module formalizes Example 10 in Section 3.3 of Alan Guimarães, *Interplay
between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra: a survey*
(`arXiv:2508.15628`), all proved under standard Lean axioms:

Specializing Method B to $k = 0$, $t = 1$, and $\lambda_n = 2$ yields the order-two automorphism
$\varphi(e_1) = -e_1$, $\varphi(e_n) = -e_n + 2 e_1 e_n$ ($n > 1$), which is of type 3 and not
of canonical type, whose even component equals the center $Z(E)$, and whose induced superalgebra
$E_\varphi$ is graded-isomorphic to $E_{\mathrm{can}}$ via the unipotent shear automorphism
$\Phi(e_1) = e_1$, $\Phi(e_n) = e_n + e_1 e_n$ ($n > 1$).

## Main declarations

- `Papers.arxiv_2508_15628.examplePropMinusAut`,
  `Papers.arxiv_2508_15628.examplePropMinusAut_involutive`,
  `Papers.arxiv_2508_15628.examplePropMinusAut_isType3`,
  `Papers.arxiv_2508_15628.not_isCanonicalType_examplePropMinusAut`,
  `Papers.arxiv_2508_15628.examplePropMinusAut_one_sup`,
  `Papers.arxiv_2508_15628.propMinusShearAut`,
  `Papers.arxiv_2508_15628.examplePropMinusAut_zero_eq_center`,
  `Papers.arxiv_2508_15628.examplePropMinusAut_gradedAlgEquiv_canonical`: Example
  10 ($k = 0$, $t = 1$, $\lambda_n = 2$), identification $E_{0,\varphi} = Z(E)$,
  and graded isomorphism $E_\varphi \simeq E_{\mathrm{can}}$.

## Source correspondence

Cites `Automorphism_and_gradings_-_a_survey.tex`
(`arXiv:2508.15628`):

- Section 3.3, Example 10 (lines 622–642): concrete type-3 automorphism
  $\varphi(e_1) = -e_1$, $\varphi(e_n) = -e_n + 2 e_1 e_n$ ($n > 1$), $E_{0,\varphi} = Z(E)$,
  and $E_\varphi \simeq E_{\mathrm{can}}$ — `examplePropMinusAut`,
  `examplePropMinusAut_isType3`, `not_isCanonicalType_examplePropMinusAut`,
  `examplePropMinusAut_one_sup`, `examplePropMinusAut_zero_eq_center`,
  `examplePropMinusAut_gradedAlgEquiv_canonical`.
-/

public section

open scoped GradedAlgebra

namespace Papers.arxiv_2508_15628

/-! ### Section 3.3, Example 10 -/

section ExamplePropMinus

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- The automorphism $\varphi$ of Example 10 (`arXiv:2508.15628`, Section 3.3,
lines 622–630), obtained from Method B with $k = 0$, $t = 1$, and $\lambda_n = 2$:
$\varphi(e_1) = -e_1$ and $\varphi(e_n) = -e_n + 2 e_1 e_n$ for $n > 1$. -/
@[expose] noncomputable def examplePropMinusAut (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) :
    ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
  methodBAut (k := 0) hchar b odd_one (fun _ ↦ 2) (Or.inr fun _ _ _ _ ↦ rfl)

/-- Definitional unfolding of `examplePropMinusAut`. -/
theorem examplePropMinusAut_def (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    examplePropMinusAut hchar b =
      methodBAut (k := 0) hchar b odd_one (fun _ ↦ 2) (Or.inr fun _ _ _ _ ↦ rfl) := rfl

/-- Action of `examplePropMinusAut` on the first generator $e_1$: $\varphi(e_1) = -e_1$. -/
@[simp, grind =]
theorem examplePropMinusAut_grassmannGen_one (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) :
    examplePropMinusAut hchar b (grassmannGen b 1) = -grassmannGen b 1 := by
  rw [examplePropMinusAut_def, methodBAut_grassmannGen,
    methodBGenMap_of_lt_le b 0 1 (fun _ ↦ 2) (by decide) (by decide)]

/-- Action of `examplePropMinusAut` on $e_n$ for $n > 1$:
$\varphi(e_n) = -e_n + 2 e_1 e_n$. -/
theorem examplePropMinusAut_grassmannGen_gt (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {n : ℕ+} (hn : 1 < (n : ℕ)) :
    examplePropMinusAut hchar b (grassmannGen b n) =
      -grassmannGen b n + (2 : F) • (grassmannGen b 1 * grassmannGen b n) := by
  have hpref : methodBPrefix b 0 1 = grassmannGen b 1 := by
    rw [methodBPrefix_def, zero_add, orderedGenProd_succ, orderedGenProd_zero, one_mul]
    rfl
  rw [examplePropMinusAut_def, methodBAut_grassmannGen,
    methodBGenMap_of_gt b 0 1 (fun _ ↦ 2) (by omega), hpref]

/-- `examplePropMinusAut` has order at most `2`. -/
@[simp, grind =]
theorem examplePropMinusAut_involutive (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) (x : ExteriorAlgebra F L) :
    examplePropMinusAut hchar b (examplePropMinusAut hchar b x) = x := by
  rw [examplePropMinusAut_def]
  exact methodBAut_involutive hchar b odd_one _ _ x

/-- The eigenvector index set of `examplePropMinusAut` with respect to `b` is `{1}`. -/
theorem examplePropMinusAut_eigenvectorIndexSet (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) :
    eigenvectorIndexSet (examplePropMinusAut hchar b) b = {1} := by
  have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
  rw [examplePropMinusAut_def, methodBAut_eigenvectorIndexSet hchar b odd_one _ _ fun _ _ ↦ htwo]
  ext n
  simp only [zero_add, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  have hpos := n.pos
  refine ⟨fun h ↦ PNat.eq ?_, fun h ↦ by subst h; rfl⟩
  change (n : ℕ) = 1
  omega

/-- `examplePropMinusAut` is an automorphism of type 3. -/
theorem examplePropMinusAut_isType3 (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    IsType3 (examplePropMinusAut hchar b) := by
  rw [examplePropMinusAut_def]
  exact methodBAut_isType3 hchar b odd_one _ _ fun _ _ ↦
    ringChar_ne_two_iff_two_ne_zero.mp hchar

/-- `examplePropMinusAut` is not of canonical type. -/
theorem not_isCanonicalType_examplePropMinusAut (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) :
    ¬ IsCanonicalType (examplePropMinusAut hchar b).toAlgHom := by
  rw [examplePropMinusAut_def]
  exact not_isCanonicalType_methodBAut_of_even hchar b Even.zero odd_one _ _ fun _ _ ↦
    ringChar_ne_two_iff_two_ne_zero.mp hchar

/-- Odd-component inclusion $E_{1,\varphi} \supseteq \mathrm{span}_F \{e_1, e_n - e_1 e_n
\mid n > 1\}$ for `examplePropMinusAut`. -/
theorem examplePropMinusAut_one_sup (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    Submodule.span F
        ({grassmannGen b 1} ∪
          {x | ∃ n : ℕ+, 1 < (n : ℕ) ∧
            grassmannGen b n - grassmannGen b 1 * grassmannGen b n = x}) ≤
      inducedZ2Grading (examplePropMinusAut hchar b) 1 := by
  have hcomp := methodBAut_components_two (k := 0) hchar odd_one b
  have hpref : methodBPrefix b 0 1 = grassmannGen b 1 := by
    rw [methodBPrefix_def, zero_add, orderedGenProd_succ, orderedGenProd_zero, one_mul]
    rfl
  have hset1 :
      {x | ∃ n : ℕ+, 0 < (n : ℕ) ∧ (n : ℕ) ≤ 0 + 1 ∧ grassmannGen b n = x} =
        {grassmannGen b 1} := by
    ext x
    simp only [zero_add, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨n, _, h1, rfl⟩
      have hn1 : n = 1 := PNat.eq (by have := n.pos; change (n : ℕ) = 1; omega)
      subst hn1
      rfl
    · rintro rfl
      exact ⟨1, by decide, by decide, rfl⟩
  have hset2 :
      {x | ∃ n : ℕ+, 0 + 1 < (n : ℕ) ∧
          grassmannGen b n - methodBPrefix b 0 1 * grassmannGen b n = x} =
        {x | ∃ n : ℕ+, 1 < (n : ℕ) ∧
          grassmannGen b n - grassmannGen b 1 * grassmannGen b n = x} := by
    simp [hpref]
  rwa [hset1, hset2] at hcomp

private noncomputable def shearGenMap (b : Module.Basis ℕ+ F L) (c : F) (n : ℕ+) :
    ExteriorAlgebra F L :=
  if n = 1 then grassmannGen b 1 else grassmannGen b n + c • (grassmannGen b 1 * grassmannGen b n)

private lemma shearGenMap_antiComm (b : Module.Basis ℕ+ F L) (c : F) (i j : ℕ+) :
    shearGenMap b c i * shearGenMap b c j + shearGenMap b c j * shearGenMap b c i = 0 := by
  have h1_tail : ∀ m : ℕ+,
      grassmannGen b 1 * (grassmannGen b m + c • (grassmannGen b 1 * grassmannGen b m)) +
        (grassmannGen b m + c • (grassmannGen b 1 * grassmannGen b m)) * grassmannGen b 1 = 0 := by
    intro m
    have ha : grassmannGen b 1 * (grassmannGen b 1 * grassmannGen b m) = 0 := by
      rw [← mul_assoc, grassmannGen_mul_self, zero_mul]
    have hb : (grassmannGen b 1 * grassmannGen b m) * grassmannGen b 1 = 0 := by
      rw [mul_assoc, grassmannGen_mul_eq_neg_mul b m 1, mul_neg, ← mul_assoc,
        grassmannGen_mul_self, zero_mul, neg_zero]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ha, hb, smul_zero, add_zero, add_zero,
      grassmannGen_mul_add]
  dsimp only [shearGenMap]
  by_cases hi : i = 1 <;> by_cases hj : j = 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
      grassmannGen_mul_self, add_zero]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    exact h1_tail j
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
      add_comm]
    exact h1_tail i
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    have hww : ∀ a d : ℕ+,
        (grassmannGen b 1 * grassmannGen b a) * (grassmannGen b 1 * grassmannGen b d) = 0 := by
      intro a d
      calc
        (grassmannGen b 1 * grassmannGen b a) * (grassmannGen b 1 * grassmannGen b d)
          = grassmannGen b 1 * (grassmannGen b a * grassmannGen b 1) * grassmannGen b d := by
              simp only [mul_assoc]
        _ = grassmannGen b 1 * (-(grassmannGen b 1 * grassmannGen b a)) * grassmannGen b d := by
              rw [grassmannGen_mul_eq_neg_mul b a 1]
        _ = -((grassmannGen b 1 * grassmannGen b 1) * (grassmannGen b a * grassmannGen b d)) := by
              simp only [mul_neg, neg_mul, mul_assoc]
        _ = 0 := by rw [grassmannGen_mul_self, zero_mul, neg_zero]
    have hew : ∀ a d : ℕ+,
        grassmannGen b a * (c • (grassmannGen b 1 * grassmannGen b d)) +
          (c • (grassmannGen b 1 * grassmannGen b d)) * grassmannGen b a =
        (-2 : F) • c • (grassmannGen b 1 * grassmannGen b a * grassmannGen b d) := by
      intro a d
      have h1 : grassmannGen b a * (c • (grassmannGen b 1 * grassmannGen b d)) =
          -(c • (grassmannGen b 1 * grassmannGen b a * grassmannGen b d)) := by
        rw [mul_smul_comm, ← mul_assoc, grassmannGen_mul_eq_neg_mul b a 1, neg_mul, smul_neg]
      have h2 : (c • (grassmannGen b 1 * grassmannGen b d)) * grassmannGen b a =
          -(c • (grassmannGen b 1 * grassmannGen b a * grassmannGen b d)) := by
        rw [smul_mul_assoc, mul_assoc, grassmannGen_mul_eq_neg_mul b d a, mul_neg, smul_neg,
          mul_assoc]
      rw [h1, h2, ← neg_add, ← two_smul F, neg_smul]
    have hexpand :
        (grassmannGen b i + c • (grassmannGen b 1 * grassmannGen b i)) *
          (grassmannGen b j + c • (grassmannGen b 1 * grassmannGen b j)) +
        (grassmannGen b j + c • (grassmannGen b 1 * grassmannGen b j)) *
          (grassmannGen b i + c • (grassmannGen b 1 * grassmannGen b i)) =
        (grassmannGen b i * grassmannGen b j + grassmannGen b j * grassmannGen b i) +
        (grassmannGen b i * (c • (grassmannGen b 1 * grassmannGen b j)) +
          (c • (grassmannGen b 1 * grassmannGen b j)) * grassmannGen b i) +
        (grassmannGen b j * (c • (grassmannGen b 1 * grassmannGen b i)) +
          (c • (grassmannGen b 1 * grassmannGen b i)) * grassmannGen b j) +
        (c * c) • ((grassmannGen b 1 * grassmannGen b i) *
          (grassmannGen b 1 * grassmannGen b j)) +
        (c * c) • ((grassmannGen b 1 * grassmannGen b j) *
          (grassmannGen b 1 * grassmannGen b i)) := by
      simp only [add_mul, mul_add, smul_mul_smul_comm]
      abel
    rw [hexpand, grassmannGen_mul_add, zero_add, hww i j, hww j i, smul_zero,
      add_zero, add_zero, hew i j, hew j i]
    have hswap_ij : grassmannGen b 1 * grassmannGen b j * grassmannGen b i =
        -(grassmannGen b 1 * grassmannGen b i * grassmannGen b j) := by
      rw [mul_assoc, grassmannGen_mul_eq_neg_mul b j i, mul_neg, mul_assoc]
    rw [hswap_ij, smul_neg, smul_neg, add_neg_cancel]

private noncomputable def shearEnd (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) (c : F) :
    ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L :=
  endomorphismOfAntiComm hchar b (shearGenMap b c) (shearGenMap_antiComm b c)

private lemma shearEnd_comp_neg (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) (c : F) :
    (shearEnd hchar b c).comp (shearEnd hchar b (-c)) = AlgHom.id F (ExteriorAlgebra F L) := by
  refine ExteriorAlgebra.hom_ext_basis b fun n ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.id_apply, ← grassmannGen_def]
  change shearEnd hchar b c (shearEnd hchar b (-c) (grassmannGen b n)) = grassmannGen b n
  dsimp only [shearEnd]
  rw [endomorphismOfAntiComm_grassmannGen]
  dsimp only [shearGenMap]
  by_cases hn : n = 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), endomorphismOfAntiComm_grassmannGen]
    simp [shearGenMap, hn]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), map_add, map_smul, map_mul,
      endomorphismOfAntiComm_grassmannGen, endomorphismOfAntiComm_grassmannGen]
    dsimp only [shearGenMap]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ite_eq_right_iff.mpr (fun h ↦ absurd h hn),
      mul_add, mul_smul_comm, ← mul_assoc, grassmannGen_mul_self, zero_mul, smul_zero, add_zero,
      neg_smul, add_assoc, add_neg_cancel, add_zero]

/-- The unipotent shear automorphism $\Phi$ of `ExteriorAlgebra F L` given by $\Phi(e_1) = e_1$
and $\Phi(e_n) = e_n + e_1 e_n$ for $n > 1$. -/
noncomputable def propMinusShearAut (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
  AlgEquiv.ofAlgHom (shearEnd hchar b 1) (shearEnd hchar b (-1))
    (shearEnd_comp_neg hchar b 1) (by simpa using shearEnd_comp_neg hchar b (-1))

/-- `propMinusShearAut` conjugates `examplePropMinusAut` to the canonical parity involution on
`ExteriorAlgebra F L`. -/
theorem propMinusShearAut_conj_parity (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (x : ExteriorAlgebra F L) :
    Superalgebra.parityInvolutionAlgEquiv (canonicalGrassmannGrading F L)
        (propMinusShearAut hchar b x) =
      propMinusShearAut hchar b (examplePropMinusAut hchar b x) := by
  let ψ := Superalgebra.parityInvolutionAlgEquiv (canonicalGrassmannGrading F L)
  let Φ := propMinusShearAut hchar b
  let φ := examplePropMinusAut hchar b
  have hψ_gen : ∀ n : ℕ+, ψ (grassmannGen b n) = -grassmannGen b n := fun n ↦ by
    dsimp only [ψ]
    rw [Superalgebra.parityInvolutionAlgEquiv_apply]
    exact Superalgebra.parityInvolution_of_mem_one (canonicalGrassmannGrading F L)
      (grassmannGen_mem_canonical_one b n)
  have hΦ_one : Φ (grassmannGen b 1) = grassmannGen b 1 := by
    change shearEnd hchar b 1 (grassmannGen b 1) = grassmannGen b 1
    dsimp only [shearEnd]
    rw [endomorphismOfAntiComm_grassmannGen]
    simp [shearGenMap]
  have hΦ_gt : ∀ n : ℕ+, n ≠ 1 →
      Φ (grassmannGen b n) = grassmannGen b n + grassmannGen b 1 * grassmannGen b n := by
    intro n hn
    change shearEnd hchar b 1 (grassmannGen b n) = _
    dsimp only [shearEnd]
    rw [endomorphismOfAntiComm_grassmannGen]
    simp [shearGenMap, hn]
  have hcomp : ψ.toAlgHom.comp Φ.toAlgHom = Φ.toAlgHom.comp φ.toAlgHom := by
    refine ExteriorAlgebra.hom_ext_basis b fun n ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
      AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply, ← grassmannGen_def]
    by_cases hn : n = 1
    · subst hn
      rw [hΦ_one, hψ_gen 1, examplePropMinusAut_grassmannGen_one, map_neg, hΦ_one]
    · have hn_gt : 1 < (n : ℕ) := by
        have hpos := n.pos
        have hne : (n : ℕ) ≠ 1 := fun h ↦ hn (PNat.eq h)
        omega
      rw [hΦ_gt n hn, map_add, map_mul, hψ_gen 1, hψ_gen n, neg_mul, mul_neg, neg_neg,
        examplePropMinusAut_grassmannGen_gt hchar b hn_gt, map_add, map_neg, map_smul, map_mul,
        hΦ_one, hΦ_gt n hn, mul_add, ← mul_assoc, grassmannGen_mul_self, zero_mul, add_zero,
        two_smul]
      abel
  exact AlgHom.congr_fun hcomp x

/-- `propMinusShearAut` fixes the canonical even subalgebra `canonicalGrassmannGrading F L 0`
pointwise. -/
theorem propMinusShearAut_eq_on_canonical_zero (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {x : ExteriorAlgebra F L}
    (hx : x ∈ canonicalGrassmannGrading F L 0) :
    propMinusShearAut hchar b x = x := by
  let Φ := propMinusShearAut hchar b
  have hΦ_one : Φ (grassmannGen b 1) = grassmannGen b 1 := by
    change shearEnd hchar b 1 (grassmannGen b 1) = grassmannGen b 1
    dsimp only [shearEnd]
    rw [endomorphismOfAntiComm_grassmannGen]
    simp [shearGenMap]
  have hΦ_gt : ∀ n : ℕ+, n ≠ 1 →
      Φ (grassmannGen b n) = grassmannGen b n + grassmannGen b 1 * grassmannGen b n := by
    intro n hn
    change shearEnd hchar b 1 (grassmannGen b n) = _
    dsimp only [shearEnd]
    rw [endomorphismOfAntiComm_grassmannGen]
    simp [shearGenMap, hn]
  have hpair : ∀ i j : ℕ+, Φ (grassmannGen b i * grassmannGen b j) =
      grassmannGen b i * grassmannGen b j := by
    intro i j
    rw [map_mul]
    by_cases hi : i = 1 <;> by_cases hj : j = 1
    · rw [hi, hj, hΦ_one]
    · rw [hi, hΦ_one, hΦ_gt j hj, mul_add, ← mul_assoc, grassmannGen_mul_self, zero_mul, add_zero]
    · rw [hj, hΦ_gt i hi, hΦ_one, add_mul, mul_assoc, grassmannGen_mul_eq_neg_mul b i 1, mul_neg,
        ← mul_assoc, grassmannGen_mul_self, zero_mul, neg_zero, add_zero]
    · rw [hΦ_gt i hi, hΦ_gt j hj, add_mul, mul_add, mul_add]
      have h1 : grassmannGen b i * (grassmannGen b 1 * grassmannGen b j) =
          -(grassmannGen b 1 * grassmannGen b i * grassmannGen b j) := by
        rw [← mul_assoc, grassmannGen_mul_eq_neg_mul b i 1, neg_mul]
      have h2 : (grassmannGen b 1 * grassmannGen b i) * (grassmannGen b 1 * grassmannGen b j) =
          0 := by
        calc
          (grassmannGen b 1 * grassmannGen b i) * (grassmannGen b 1 * grassmannGen b j)
            = grassmannGen b 1 * (grassmannGen b i * grassmannGen b 1) * grassmannGen b j := by
                simp only [mul_assoc]
          _ = grassmannGen b 1 * (-(grassmannGen b 1 * grassmannGen b i)) * grassmannGen b j := by
                rw [grassmannGen_mul_eq_neg_mul b i 1]
          _ = -((grassmannGen b 1 * grassmannGen b 1) * (grassmannGen b i * grassmannGen b j)) := by
                simp only [mul_neg, neg_mul, mul_assoc]
          _ = 0 := by rw [grassmannGen_mul_self, zero_mul, neg_zero]
      rw [h1, h2, add_zero, add_assoc, neg_add_cancel, add_zero]
  have hlist : ∀ (n : ℕ) (l : List ℕ+), l.length = n → Even n →
      Φ ((l.map (grassmannGen b)).prod) = (l.map (grassmannGen b)).prod := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l hl hlen
      cases l with
      | nil => simp
      | cons a l =>
        cases l with
        | nil => simp [← hl] at hlen
        | cons c l =>
          simp only [List.length_cons] at hl
          have hlen' : Even (n - 2) := by
            obtain ⟨r, hr⟩ := hlen
            exact ⟨r - 1, by omega⟩
          simp only [List.map_cons, List.prod_cons, ← mul_assoc]
          rw [map_mul, hpair a c, ih (n - 2) (by omega) l (by omega) hlen']
  rw [canonicalGrassmannGrading_zero_eq_span b] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, rfl⟩ := hy
    rw [← monomialBasis_def, monomialBasis_eq_prod_sort]
    apply hlist _ _ rfl
    rwa [Finset.length_sort]
  | zero => exact map_zero Φ
  | add y z _ _ ihy ihz => rw [map_add, ihy, ihz]
  | smul r y _ ihy => rw [map_smul, ihy]

/-- In Example 10, the even homogeneous component $E_{0,\varphi}$ coincides
with the center $Z(E)$ (`arXiv:2508.15628`, Section 3.3, line 638). -/
theorem examplePropMinusAut_zero_eq_center (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) :
    inducedZ2Grading (examplePropMinusAut hchar b) 0 =
      Subalgebra.toSubmodule (Subalgebra.center F (ExteriorAlgebra F L)) := by
  let _ : Invertible (2 : F) := invertibleTwoOfCharNeTwo hchar
  let Φ := propMinusShearAut hchar b
  let ψ := Superalgebra.parityInvolutionAlgEquiv (canonicalGrassmannGrading F L)
  ext x
  rw [Subalgebra.mem_toSubmodule, ExteriorAlgebra.mem_center_iff_mem_evenOdd_zero_of_infinite b,
    ← canonicalGrassmannGrading_def, mem_inducedZ2Grading_zero_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hψΦ : ψ (Φ x) = Φ x := by
      rw [propMinusShearAut_conj_parity hchar b x, hx]
    have hΦx_even : Φ x ∈ canonicalGrassmannGrading F L 0 := by
      rw [← duality_grading_to_involution hchar (canonicalGrassmannGrading F L),
        mem_inducedZ2Grading_zero_iff]
      exact hψΦ
    have hΦΦx : Φ (Φ x) = Φ x := propMinusShearAut_eq_on_canonical_zero hchar b hΦx_even
    have hΦx_eq : Φ x = x := Φ.injective hΦΦx
    rwa [← hΦx_eq]
  · have hΦx : Φ x = x := propMinusShearAut_eq_on_canonical_zero hchar b hx
    have hψx : ψ x = x :=
      Superalgebra.parityInvolution_of_mem_zero (canonicalGrassmannGrading F L) hx
    apply Φ.injective
    rw [← propMinusShearAut_conj_parity hchar b x, hΦx, hψx]

/-- In Example 10, the induced superalgebra $E_\varphi$ is graded-isomorphic
to the canonical Grassmann superalgebra $E_{\mathrm{can}}$ (`arXiv:2508.15628`, Section 3.3,
line 641). -/
theorem examplePropMinusAut_gradedAlgEquiv_canonical (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) :
    let _ := gradedAlgebraInducedZ2Grading hchar (examplePropMinusAut_involutive hchar b)
    Nonempty (inducedZ2Grading (examplePropMinusAut hchar b) ≃ₐᵍ[F]
      canonicalGrassmannGrading F L) := by
  intro instφ
  let e := gradedAlgEquivOfConj hchar
    (examplePropMinusAut_involutive hchar b)
    (parityInvolutionAlgEquiv_involutive (canonicalGrassmannGrading F L))
    (propMinusShearAut hchar b)
    (propMinusShearAut_conj_parity hchar b)
  let _ := gradedAlgebraInducedZ2Grading hchar
    (parityInvolutionAlgEquiv_involutive (canonicalGrassmannGrading F L))
  exact ⟨{ toAlgEquiv := propMinusShearAut hchar b
           map_one' := map_one _
           map_zero' := map_zero _
           map_mem := fun {i x} hx ↦ by
             have hd :
                 inducedZ2Grading
                     (Superalgebra.parityInvolutionAlgEquiv (canonicalGrassmannGrading F L)) i =
                   canonicalGrassmannGrading F L i :=
               congrFun (duality_grading_to_involution hchar (canonicalGrassmannGrading F L)) i
             rw [← hd]
             exact e.map_mem hx }⟩

end ExamplePropMinus

end Papers.arxiv_2508_15628
