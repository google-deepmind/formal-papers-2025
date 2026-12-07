module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loic Foissy, Xiao-Song Peng, Yunzhou Xie,
   Yi Zhang, "Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach",
   arXiv:2508.18658 (v1), https://arxiv.org/abs/2508.18658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2508_18658.CombinatorialCoproduct
public import Papers.arxiv_2508_18658.SubforestTransitivity

import Mathlib.Tactic.Abel

/-!
# Moerdijk Hopf Algebras, Combinatorial Antipode, and Goncharov Rota-Baxter Property

This module formalizes Section 3 of Foissy, Peng, Xie, and Zhang in Lean with
standard axioms:

1. **Connected graded cocommutative Hopf algebra at $\mu = 0$**: `weightSubmodule R 0 X Ω` equips
   `MoerdijkBialg R 0 X Ω` with `Bialgebra.IsConnectedGraded`, Takeuchi conilpotence, a canonical
   `HopfAlgebra R` structure (`instHopfAlgebraMoerdijkZero`), cocommutativity, and antipode equal
   to Takeuchi's series (`antipode_moerdijkZero_eq_takeuchiAntipode`).
2. **Combinatorial antipode formula**: explicit Takeuchi power formula
   `augEndConvPow_basisForest_zero` and alternating sum over ordered set partitions
   `orderedSetPartitions` (`antipode_basisForest_zero_eq_sum`), together with the concrete
   three-vertex expansions on $\bullet_x B_\alpha^+(\bullet_y)$ and
   $B_\alpha^+(\bullet_x \bullet_\beta)$.
3. **Sharp Hopf-existence characterization and counterexample over commutative rings**:
   characterization of invertibility of the grouplike element $1 + \mu \bullet_x$ via
   `IsNilpotent μ`, Takeuchi conilpotency and Hopf algebra structure whenever `IsNilpotent μ` or
   `IsEmpty X` (`exists_hopfAlgebra_moerdijkBialg_iff`), and an explicit counterexample over
   `ZMod 4` at `μ = 2` refuting the unrestricted non-invertibility claim when $\mu \neq 0$ is
   nilpotent.
4. **Antipode as a Goncharov Rota-Baxter operator**: the antipode on `MoerdijkBialg R 0 X Ω` is
   a Rota-Baxter operator on a cocommutative Hopf algebra
   (`isHopfRotaBaxterOp_moerdijkZero_antipode`).

## Main declarations

- `Papers.«arxiv-2508.18658».instIsConnectedGradedWeightSubmodule`,
  `isTakeuchiConilpotent_moerdijkZero`, `instHopfAlgebraMoerdijkZero`, `isCocomm_moerdijkZero`,
  `antipode_moerdijkZero_eq_takeuchiAntipode`: connected graded cocommutative Hopf algebra
  structure at $\mu = 0$.
- `Papers.«arxiv-2508.18658».orderedSetPartitions`, `augEndConvPow_basisForest_zero`,
  `antipode_basisForest_zero_eq_sum`, `antipode_basisForest_zero_one`: Takeuchi's combinatorial
  antipode formula in terms of ordered set partitions.
- `Papers.«arxiv-2508.18658».example_antipode_leafXForest_mul_graftForest_leafXForest`,
  `example_antipode_graftForest_leafXForest_mul_leafΩForest`: explicit 3-term and 9-term antipode
  identities and their 13-term ordered-partition expansions.
- `Papers.«arxiv-2508.18658».comul_one_add_smul_jX`, `isUnit_one_add_smul_jX_iff`,
  `isTakeuchiConilpotent_of_isNilpotent`, `hopfAlgebraOfIsNilpotent`,
  `exists_hopfAlgebra_moerdijkBialg_iff`, `counterexample_remark_nonzero_nilpotent_hopf`: sharp
  classification of when `MoerdijkBialg R μ X Ω` admits a Hopf algebra structure and explicit
  `ZMod 4` counterexample.
- `Papers.«arxiv-2508.18658».isHopfRotaBaxterOp_moerdijkZero_antipode`: Goncharov Rota-Baxter
  property of the antipode at $\mu = 0$.

## Source correspondence

- `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):
  - Section 3.1, Theorem 3.1 (lines 1780–1788):
    `instIsConnectedGradedWeightSubmodule`, `isTakeuchiConilpotent_moerdijkZero`,
    `instHopfAlgebraMoerdijkZero`, `isCocomm_moerdijkZero`,
    `antipode_moerdijkZero_eq_takeuchiAntipode`.
  - Section 3.1, Theorem 3.2 (lines 1792–1819): `orderedSetPartitions`,
    `augEndConvPow_basisForest_zero`, `antipode_basisForest_zero_eq_sum`,
    `antipode_basisForest_zero_one`.
  - Section 3.1, Example 3.3 (lines 1863–1881):
    `example_antipode_leafXForest_mul_graftForest_leafXForest`,
    `example_antipode_graftForest_leafXForest_mul_leafΩForest`, and 13-term partition expansions.
  - Section 3.1, Remark 3.4 (lines 1884–1888): `comul_one_add_smul_jX`,
    `isUnit_one_add_smul_jX_iff`, `isTakeuchiConilpotent_of_isNilpotent`,
    `hopfAlgebraOfIsNilpotent`, `exists_hopfAlgebra_moerdijkBialg_iff`,
    `counterexample_remark_nonzero_nilpotent_hopf`.
  - Section 3.2, Definition 3.5, Lemma 3.6, Proposition 3.7 (lines 1890–1910):
    `isHopfRotaBaxterOp_moerdijkZero_antipode`.

## Formalization notes

- Remark 3.4 (`arXiv:2508.18658v1`, lines 1884–1888) asserts that when $\lambda \neq 0$ and $X$
  is nonempty, the grouplike element $1 + \lambda \bullet_x$ is non-invertible and hence
  $\mathcal{H}_{\mathrm{RT}}(X, \Omega)$ is not a Hopf algebra. Over a general commutative ring
  (the standing assumption at line 655), this fails whenever $\lambda \neq 0$ is nilpotent:
  `isUnit_one_add_smul_jX_iff` shows $1 + \mu \bullet_x$ is a unit iff `IsNilpotent μ`,
  `exists_hopfAlgebra_moerdijkBialg_iff` proves `MoerdijkBialg R μ X Ω` admits a Hopf algebra
  structure iff `IsEmpty X ∨ IsNilpotent μ`, and `counterexample_remark_nonzero_nilpotent_hopf`
  gives an explicit counterexample at $R = \mathbb{Z}/4\mathbb{Z}$, $\mu = 2$.
-/

public section
open scoped TensorProduct

namespace Papers.arxiv_2508_18658

/-! ### 1. Connected Graded Cocommutative Hopf Algebra Structure at $\mu = 0$ -/

section ConnectedGradedHopf

private theorem isConnectedGraded_of_comul_eq_compl_sum (R : Type*) (μ : R) [CommRing R]
    (X Ω : Type*)
    (hcomul : ∀ F : DecoratedForest X Ω,
      Coalgebra.comul (R := R) (basisForest R μ F) =
        ∑ I : Finset (Fin F.weight),
          basisForest R μ (inducedSubforest F I) ⊗ₜ[R]
            basisForest R μ (inducedSubforest F Iᶜ)) :
    Bialgebra.IsConnectedGraded R (weightSubmodule R μ X Ω) where
  grade_zero_le_range := (weightSubmodule_zero_eq_range R μ X Ω).le
  counit_eq_zero_of_mem_pos := by
    intro n hn x hx
    rw [weightSubmodule_eq_span] at hx
    refine Submodule.span_induction ?_ (map_zero _)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) hx
    rintro _ ⟨F, hFn, rfl⟩
    have hFne : F ≠ 1 := by
      intro hF1
      rw [hF1, DecoratedForest.weight_one] at hFn
      omega
    exact counit_basisForest_of_ne_one hFne
  comul_mem_antidiagonal := by
    intro n x hx
    rw [weightSubmodule_eq_span] at hx
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
    rintro _ ⟨F, hFn, rfl⟩
    rw [hcomul F]
    refine sum_mem fun I _ ↦ ?_
    let i : ℕ := (inducedSubforest F I).weight
    let j : ℕ := (inducedSubforest F Iᶜ).weight
    have hij : (i, j) ∈ Finset.antidiagonal n := by
      rw [Finset.mem_antidiagonal]
      dsimp only [i, j]
      rw [weight_inducedSubforest, weight_inducedSubforest, Finset.card_add_card_compl,
        Fintype.card_fin, hFn]
    refine (Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦
        LinearMap.range (TensorProduct.map (weightSubmodule R μ X Ω kl.1).subtype
          (weightSubmodule R μ X Ω kl.2).subtype))
      (fun _ _ ↦ zero_le) hij) ?_
    exact ⟨⟨basisForest R μ (inducedSubforest F I),
        basisForest_mem_weightSubmodule R μ (inducedSubforest F I)⟩ ⊗ₜ[R]
      ⟨basisForest R μ (inducedSubforest F Iᶜ),
        basisForest_mem_weightSubmodule R μ (inducedSubforest F Iᶜ)⟩, rfl⟩

/-- At $\mu = 0$, the homogeneous weight submodules `weightSubmodule R 0 X Ω` make
`MoerdijkBialg R 0 X Ω` a connected $\mathbb{N}$-graded `R`-bialgebra. -/
noncomputable instance instIsConnectedGradedWeightSubmodule (R : Type*) (X Ω : Type*)
    [CommRing R] : Bialgebra.IsConnectedGraded R (weightSubmodule R (0 : R) X Ω) :=
  isConnectedGraded_of_comul_eq_compl_sum R 0 X Ω (comul_zero_basisForest_eq_sum R)

/-- At $\mu = 0$, `MoerdijkBialg R 0 X Ω` is Takeuchi conilpotent. -/
instance instIsTakeuchiConilpotentMoerdijkZero (R : Type*) (X Ω : Type*) [CommRing R] :
    Bialgebra.IsTakeuchiConilpotent R (MoerdijkBialg R (0 : R) X Ω) :=
  Bialgebra.IsConnectedGraded.isTakeuchiConilpotent (weightSubmodule R (0 : R) X Ω)

/-- Explicit theorem wrapper witnessing Takeuchi conilpotence of `MoerdijkBialg R 0 X Ω`. -/
theorem isTakeuchiConilpotent_moerdijkZero (R : Type*) (X Ω : Type*) [CommRing R] :
    Bialgebra.IsTakeuchiConilpotent R (MoerdijkBialg R (0 : R) X Ω) :=
  inferInstance

/-- Canonical `R`-Hopf algebra structure on `MoerdijkBialg R 0 X Ω` induced by its connected
weight grading. -/
noncomputable instance instHopfAlgebraMoerdijkZero (R : Type*) (X Ω : Type*)
    [CommRing R] : HopfAlgebra R (MoerdijkBialg R (0 : R) X Ω) :=
  Bialgebra.hopfAlgebraOfConnectedGraded (weightSubmodule R (0 : R) X Ω)

/-- Explicit cocommutativity witness for the Hopf algebra `MoerdijkBialg R 0 X Ω`. -/
theorem isCocomm_moerdijkZero (R : Type*) (X Ω : Type*) [CommRing R] :
    Coalgebra.IsCocomm R (MoerdijkBialg R (0 : R) X Ω) :=
  inferInstance

/-- The antipode on `MoerdijkBialg R 0 X Ω` coincides with Takeuchi's alternating series. -/
theorem antipode_moerdijkZero_eq_takeuchiAntipode (R : Type*) (X Ω : Type*) [CommRing R] :
    (HopfAlgebra.antipode R : MoerdijkBialg R (0 : R) X Ω →ₗ[R] _) =
      Bialgebra.takeuchiAntipode R _ :=
  Bialgebra.hopfAlgebraOfConnectedGraded_antipode (weightSubmodule R (0 : R) X Ω)

end ConnectedGradedHopf

/-! ### 2. Combinatorial Antipode Formula via Ordered Set Partitions -/

section CombinatorialAntipode

/-- Finite set of ordered partitions `(I₁, …, Iₖ)` of `Fin n` into `k` nonempty pairwise
disjoint subsets covering `Finset.univ`. -/
def orderedSetPartitions (n k : ℕ) : Finset (Fin k → Finset (Fin n)) :=
  Finset.univ.filter fun P : Fin k → Finset (Fin n) ↦
    (∀ i, (P i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
      Finset.univ.biUnion P = Finset.univ

/-- Definitional unfolding of `orderedSetPartitions`. -/
theorem orderedSetPartitions_def (n k : ℕ) :
    orderedSetPartitions n k =
      Finset.univ.filter fun P : Fin k → Finset (Fin n) ↦
        (∀ i, (P i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
          Finset.univ.biUnion P = Finset.univ := by
  ext P; simp [orderedSetPartitions]

/-- Membership characterization for `orderedSetPartitions n k`. -/
@[simp, grind =]
theorem mem_orderedSetPartitions_iff (n k : ℕ) (P : Fin k → Finset (Fin n)) :
    P ∈ orderedSetPartitions n k ↔
      (∀ i, (P i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧
        Finset.univ.biUnion P = Finset.univ := by
  simp [orderedSetPartitions]

/-- There are no `0`-block ordered partitions of a nonempty finite set (`0 < n`). -/
@[simp]
theorem orderedSetPartitions_zero_right {n : ℕ} (hn : 0 < n) :
    orderedSetPartitions n 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  obtain ⟨_, _, hcov⟩ := (mem_orderedSetPartitions_iff n 0 P).mp hP
  have hmem : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← hcov, Finset.mem_biUnion] at hmem
  rcases hmem with ⟨i, _, _⟩
  exact Fin.elim0 i

/-- When `n < k`, no `k`-block ordered partition of `Fin n` exists because every block is
nonempty. -/
theorem orderedSetPartitions_eq_empty_of_lt {n k : ℕ} (hnk : n < k) :
    orderedSetPartitions n k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  obtain ⟨hne, hdisj, hcov⟩ := (mem_orderedSetPartitions_iff n k P).mp hP
  have hcard : (Finset.univ : Finset (Fin n)).card = ∑ i : Fin k, (P i).card := by
    rw [← hcov]
    exact Finset.card_biUnion fun i _ j _ hij ↦ hdisj i j hij
  have hle : k ≤ ∑ i : Fin k, (P i).card := by
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, (P i).card :=
        Finset.sum_le_sum fun i _ ↦ Finset.Nonempty.card_pos (hne i)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- For `0 < n`, the unique `1`-block ordered partition of `Fin n` is the constant function
`fun _ ↦ Finset.univ`. -/
theorem orderedSetPartitions_one_right {n : ℕ} (hn : 0 < n) :
    orderedSetPartitions n 1 = {fun _ ↦ Finset.univ} := by
  ext P
  rw [mem_orderedSetPartitions_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, hcov⟩
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simpa using hcov
  · rintro rfl
    refine ⟨fun _ ↦ ⟨⟨0, hn⟩, Finset.mem_univ _⟩, fun i j hij ↦ ?_, by simp⟩
    exact absurd (Subsingleton.elim i j) hij

/-- Combinatorial formula for the `k`-th convolution power of the augmentation endomorphism
`Φ = id - η ∘ ε` at $\mu = 0$ on any nonempty decorated forest `F ≠ 1`. -/
theorem augEndConvPow_basisForest_zero (R : Type*) [CommRing R] {X Ω : Type*}
    {F : DecoratedForest X Ω} (hF : F ≠ 1) (k : ℕ) :
    Bialgebra.augEndConvPow R (MoerdijkBialg R (0 : R) X Ω) k (basisForest R (0 : R) F) =
      ∑ P ∈ orderedSetPartitions F.weight k,
        (List.ofFn fun i : Fin k ↦
          basisForest R (0 : R) (inducedSubforest F (P i))).prod := by
  induction k generalizing F with
  | zero =>
    have hwpos : 0 < F.weight :=
      Nat.pos_of_ne_zero (mt DecoratedForest.weight_eq_zero_iff.mp hF)
    rw [Bialgebra.augEndConvPow_zero_apply, counit_basisForest_of_ne_one hF, map_zero,
      orderedSetPartitions_zero_right hwpos, Finset.sum_empty]
  | succ k ih =>
    cases k with
    | zero =>
      have hwpos : 0 < F.weight :=
        Nat.pos_of_ne_zero (mt DecoratedForest.weight_eq_zero_iff.mp hF)
      rw [Bialgebra.augEndConvPow_one, Bialgebra.augEnd_apply, counit_basisForest_of_ne_one hF,
        map_zero, sub_zero, orderedSetPartitions_one_right hwpos, Finset.sum_singleton,
        List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
        inducedSubforest_univ]
    | succ m =>
      let k := m + 1
      change Bialgebra.augEndConvPow R (MoerdijkBialg R (0 : R) X Ω) (k + 1)
          (basisForest R (0 : R) F) =
        ∑ P ∈ orderedSetPartitions F.weight (k + 1),
          (List.ofFn fun i : Fin (k + 1) ↦
            basisForest R (0 : R) (inducedSubforest F (P i))).prod
      rw [Bialgebra.augEndConvPow_succ, LinearMap.convMul_apply, comul_zero_basisForest_eq_sum,
        map_sum, map_sum]
      have hterm :
          (∑ I : Finset (Fin F.weight),
            LinearMap.mul' R (MoerdijkBialg R (0 : R) X Ω)
              (TensorProduct.map (Bialgebra.augEnd R (MoerdijkBialg R (0 : R) X Ω))
                (Bialgebra.augEndConvPow R (MoerdijkBialg R (0 : R) X Ω) k)
                (basisForest R (0 : R) (inducedSubforest F I) ⊗ₜ[R]
                  basisForest R (0 : R) (inducedSubforest F Iᶜ)))) =
          ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin F.weight) ↦
              I.Nonempty ∧ Iᶜ.Nonempty),
            ∑ Q ∈ orderedSetPartitions (inducedSubforest F Iᶜ).weight k,
              basisForest R (0 : R) (inducedSubforest F I) *
                (List.ofFn fun j : Fin k ↦
                  basisForest R (0 : R)
                    (inducedSubforest F
                      ((Q j).map (subforestVertexEmb F Iᶜ).toEmbedding))).prod := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun I : Finset (Fin F.weight) ↦ I.Nonempty ∧ Iᶜ.Nonempty)]
        have hzero :
            (∑ I ∈ Finset.univ.filter
                (fun I : Finset (Fin F.weight) ↦ ¬(I.Nonempty ∧ Iᶜ.Nonempty)),
              LinearMap.mul' R (MoerdijkBialg R (0 : R) X Ω)
                (TensorProduct.map (Bialgebra.augEnd R (MoerdijkBialg R (0 : R) X Ω))
                  (Bialgebra.augEndConvPow R (MoerdijkBialg R (0 : R) X Ω) k)
                  (basisForest R (0 : R) (inducedSubforest F I) ⊗ₜ[R]
                    basisForest R (0 : R) (inducedSubforest F Iᶜ)))) = 0 := by
          refine Finset.sum_eq_zero fun I hI ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
            Finset.not_nonempty_iff_eq_empty] at hI
          simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
          rcases hI with rfl | hIc
          · rw [inducedSubforest_empty, basisForest_one, Bialgebra.augEnd_apply,
              Bialgebra.counit_one, map_one, sub_self, zero_mul]
          · rw [hIc, inducedSubforest_empty, basisForest_one]
            simp only [k]
            rw [Bialgebra.augEndConvPow_succ_one, mul_zero]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        obtain ⟨hIne, hIcne⟩ := (Finset.mem_filter.mp hI).2
        have hFI : inducedSubforest F I ≠ 1 := by
          rw [ne_eq, inducedSubforest_eq_one_iff]
          exact hIne.ne_empty
        have hFIc : inducedSubforest F Iᶜ ≠ 1 := by
          rw [ne_eq, inducedSubforest_eq_one_iff]
          exact hIcne.ne_empty
        simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, Bialgebra.augEnd_apply,
          counit_basisForest_of_ne_one hFI, map_zero, sub_zero]
        rw [ih hFIc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        congr 3
        funext j
        rw [inducedSubforest_inducedSubforest]
      rw [hterm, Finset.sum_sigma']
      refine Finset.sum_bij
        (fun p _ ↦ Fin.cons p.1 (fun j ↦ (p.2 j).map (subforestVertexEmb F p.1ᶜ).toEmbedding))
        ?_ ?_ ?_ ?_
      · rintro ⟨I, Q⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_orderedSetPartitions_iff] at hp ⊢
        rcases hp with ⟨⟨hIne, _⟩, hQne, hQdisj, hQcov⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i
          refine Fin.cases hIne (fun j ↦ (hQne j).map) i
        · intro i₁ i₂ hne
          refine Fin.cases (fun i₂ hne' ↦ ?_) (fun j₁ i₂ hne' ↦ ?_) i₁ i₂ hne
          · refine Fin.cases (fun h0 ↦ absurd rfl h0) (fun j₂ _ ↦ ?_) i₂ hne'
            rw [Finset.disjoint_left]
            intro v hvI hvmap
            rcases Finset.mem_map.mp hvmap with ⟨u, _, rfl⟩
            exact (Finset.mem_compl.mp (subforestVertexEmb_mem F Iᶜ u)) hvI
          · refine Fin.cases (fun _ ↦ ?_) (fun j₂ hjj ↦ ?_) i₂ hne'
            · rw [Finset.disjoint_right]
              intro v hvI hvmap
              rcases Finset.mem_map.mp hvmap with ⟨u, _, rfl⟩
              exact (Finset.mem_compl.mp (subforestVertexEmb_mem F Iᶜ u)) hvI
            · have hjne : j₁ ≠ j₂ := fun h ↦ hjj (congrArg Fin.succ h)
              exact (Finset.disjoint_map _).mpr (hQdisj j₁ j₂ hjne)
        · ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          by_cases hvI : v ∈ I
          · exact ⟨0, by simpa using hvI⟩
          · have hvIc : v ∈ Finset.univ.map (subforestVertexEmb F Iᶜ).toEmbedding := by
              rw [map_subforestVertexEmb_univ]
              exact Finset.mem_compl.mpr hvI
            rcases Finset.mem_map.mp hvIc with ⟨u, _, rfl⟩
            have hu : u ∈ Finset.univ.biUnion Q := hQcov ▸ Finset.mem_univ u
            rcases Finset.mem_biUnion.mp hu with ⟨j, _, huj⟩
            refine ⟨j.succ, ?_⟩
            simpa using Finset.mem_map_of_mem (subforestVertexEmb F Iᶜ).toEmbedding huj
      · rintro ⟨I₁, Q₁⟩ hp₁ ⟨I₂, Q₂⟩ hp₂ hEq
        have hI : I₁ = I₂ := by
          simpa using congrFun hEq 0
        subst hI
        congr 1
        funext j
        have hj : (Q₁ j).map (subforestVertexEmb F I₁ᶜ).toEmbedding =
            (Q₂ j).map (subforestVertexEmb F I₁ᶜ).toEmbedding := by
          simpa using congrFun hEq j.succ
        exact Finset.map_injective (subforestVertexEmb F I₁ᶜ).toEmbedding hj
      · intro P hP
        simp only [mem_orderedSetPartitions_iff] at hP
        rcases hP with ⟨hPne, hPdisj, hPcov⟩
        let I : Finset (Fin F.weight) := P 0
        have hIne : I.Nonempty := hPne 0
        have hIcne : Iᶜ.Nonempty := by
          obtain ⟨v, hv⟩ := hPne ⟨1, by omega⟩
          refine ⟨v, Finset.mem_compl.mpr ?_⟩
          have hdisj : Disjoint (P 0) (P ⟨1, by omega⟩) :=
            hPdisj 0 ⟨1, by omega⟩ (by simp)
          exact Finset.disjoint_right.mp hdisj hv
        let Q : Fin k → Finset (Fin (inducedSubforest F Iᶜ).weight) := fun j ↦
          Finset.univ.filter fun u ↦ subforestVertexEmb F Iᶜ u ∈ P j.succ
        have hQmap (j : Fin k) :
            (Q j).map (subforestVertexEmb F Iᶜ).toEmbedding = P j.succ := by
          ext v
          simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Q, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, rfl⟩
            exact hu
          · intro hv
            have hvIc : v ∈ Finset.univ.map (subforestVertexEmb F Iᶜ).toEmbedding := by
              rw [map_subforestVertexEmb_univ, Finset.mem_compl]
              have hdisj : Disjoint (P 0) (P j.succ) := hPdisj 0 j.succ (Fin.succ_ne_zero j).symm
              exact Finset.disjoint_right.mp hdisj hv
            rcases Finset.mem_map.mp hvIc with ⟨u, _, rfl⟩
            exact ⟨u, hv, rfl⟩
        refine ⟨⟨I, Q⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
            mem_orderedSetPartitions_iff]
          refine ⟨⟨hIne, hIcne⟩, fun j ↦ ?_, fun j₁ j₂ hjne ↦ ?_, ?_⟩
          · obtain ⟨v, hv⟩ := hPne j.succ
            rw [← hQmap j, Finset.mem_map] at hv
            rcases hv with ⟨u, hu, _⟩
            exact ⟨u, hu⟩
          · rw [Finset.disjoint_left]
            intro u hu₁ hu₂
            simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
            have hdisj : Disjoint (P j₁.succ) (P j₂.succ) :=
              hPdisj j₁.succ j₂.succ (Fin.succ_injective k |>.ne hjne)
            exact Finset.disjoint_left.mp hdisj hu₁ hu₂
          · ext u
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
            have huI : subforestVertexEmb F Iᶜ u ∉ P 0 :=
              Finset.mem_compl.mp (subforestVertexEmb_mem F Iᶜ u)
            have hcov_u : subforestVertexEmb F Iᶜ u ∈ Finset.univ.biUnion P :=
              hPcov ▸ Finset.mem_univ _
            rcases Finset.mem_biUnion.mp hcov_u with ⟨i, _, hi⟩
            cases i using Fin.cases with
            | zero => exact absurd hi huI
            | succ j => exact ⟨j, by simpa [Q] using hi⟩
        · funext i
          refine Fin.cases rfl (fun j ↦ ?_) i
          simp [hQmap j]
      · rintro ⟨I, Q⟩ _
        have hfn :
            (fun i : Fin (k + 1) ↦
              basisForest R (0 : R)
                (inducedSubforest F
                  ((Fin.cons I (fun j ↦ (Q j).map (subforestVertexEmb F Iᶜ).toEmbedding) :
                    Fin (k + 1) → Finset (Fin F.weight)) i))) =
            Fin.cons (basisForest R (0 : R) (inducedSubforest F I))
              (fun j : Fin k ↦
                basisForest R (0 : R)
                  (inducedSubforest F ((Q j).map (subforestVertexEmb F Iᶜ).toEmbedding))) := by
          funext i
          cases i using Fin.cases <;> rfl
        rw [hfn, List.ofFn_cons, List.prod_cons]

/-- Combinatorial antipode formula on nonempty decorated forests `F ≠ 1` at $\mu = 0$:
$$S(F) = \sum_{k=1}^{|V(F)|} (-1)^k \sum_{I_1 \sqcup \cdots \sqcup I_k = V(F)}
F_{I_1} \cdots F_{I_k}.$$ -/
theorem antipode_basisForest_zero_eq_sum (R : Type*) [CommRing R] {X Ω : Type*}
    {F : DecoratedForest X Ω} (hF : F ≠ 1) :
    HopfAlgebra.antipode R (basisForest R (0 : R) F) =
      ∑ k ∈ Finset.Icc 1 F.weight,
        (-1 : R) ^ k •
          ∑ P ∈ orderedSetPartitions F.weight k,
            (List.ofFn fun i : Fin k ↦
              basisForest R (0 : R) (inducedSubforest F (P i))).prod := by
  have hS :
      HopfAlgebra.antipode R (basisForest R (0 : R) F) =
        Bialgebra.takeuchiAntipode R (MoerdijkBialg R (0 : R) X Ω) (basisForest R (0 : R) F) :=
    LinearMap.congr_fun (antipode_moerdijkZero_eq_takeuchiAntipode R X Ω) (basisForest R 0 F)
  rw [hS, Bialgebra.takeuchiAntipode_apply_of_forall_ge _ (F.weight + 1) (fun m hm ↦
    Bialgebra.augEndConvPow_eq_zero_of_mem_grade (ℬ := weightSubmodule R (0 : R) X Ω)
      (Nat.lt_of_succ_le hm) (basisForest_mem_weightSubmodule R 0 F))]
  rw [Finset.range_eq_Ico, ← Finset.insert_Ico_succ_left_eq_Ico (Nat.succ_pos F.weight),
    Finset.sum_insert (by simp), Order.succ_eq_add_one, zero_add, pow_zero, one_smul,
    Bialgebra.augEndConvPow_zero_apply, counit_basisForest_of_ne_one hF, map_zero, zero_add,
    Nat.succ_eq_add_one, ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [augEndConvPow_basisForest_zero R hF k, ← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

/-- Antipode of the empty forest `1` at $\mu = 0$ is `1`. -/
theorem antipode_basisForest_zero_one (R : Type*) [CommRing R] {X Ω : Type*} :
    HopfAlgebra.antipode R (basisForest R (0 : R) (1 : DecoratedForest X Ω)) = 1 := by
  rw [basisForest_one, HopfAlgebra.antipode_one]

end CombinatorialAntipode

/-! ### 3. Concrete Three-Vertex Antipode Examples -/

section ConcreteExamples

private theorem antipode_moerdijkZero_jX (R : Type*) [CommRing R] {X Ω : Type*} (x : X) :
    HopfAlgebra.antipode R (jX R (0 : R) (Ω := Ω) x) = -jX R (0 : R) x := by
  have hm := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) (jX R (0 : R) (Ω := Ω) x)
  rw [comul_jX, counit_jX, map_zero, zero_smul, add_zero, map_add, map_add,
    LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, HopfAlgebra.antipode_one,
    LinearMap.mul'_apply, LinearMap.mul'_apply, mul_one, one_mul] at hm
  exact eq_neg_of_add_eq_zero_left hm

private theorem antipode_moerdijkZero_leafΩForest (R : Type*) [CommRing R] {X Ω : Type*}
    (ω : Ω) :
    HopfAlgebra.antipode R (basisForest R (0 : R) (leafΩForest (X := X) ω)) =
      -basisForest R (0 : R) (leafΩForest ω) := by
  have hm := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R)
    (basisForest R (0 : R) (leafΩForest (X := X) ω))
  rw [comul_leafΩForest, counit_basisForest_of_ne_one (leafΩForest_ne_one ω), map_zero,
    map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, map_add, HopfAlgebra.antipode_one,
    LinearMap.mul'_apply, LinearMap.mul'_apply, mul_one, one_mul] at hm
  exact eq_neg_of_add_eq_zero_left hm

private theorem antipode_moerdijkZero_graftForest_leafXForest (R : Type*) [CommRing R]
    {X Ω : Type*} (α : Ω) (y : X) :
    HopfAlgebra.antipode R (basisForest R (0 : R) (graftForest α (leafXForest y))) =
      -basisForest R 0 (graftForest α (leafXForest y)) +
        basisForest R 0 (leafΩForest α) * jX R 0 y +
        jX R 0 y * basisForest R 0 (leafΩForest α) := by
  have hm := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R)
    (basisForest R (0 : R) (graftForest α (leafXForest y)))
  rw [comul_graftForest_leafXForest, counit_basisForest_of_ne_one (graftForest_ne_one α _),
    map_zero, zero_smul, add_zero, zero_smul, add_zero] at hm
  simp only [map_add, LinearMap.rTensor_tmul, HopfAlgebra.antipode_one, LinearMap.mul'_apply,
    mul_one, one_mul, antipode_moerdijkZero_leafΩForest, antipode_moerdijkZero_jX, neg_mul] at hm
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; abel_nf at hm ⊢; exact hm)

private theorem antipode_moerdijkZero_graftForest_leafΩForest (R : Type*) [CommRing R]
    {X Ω : Type*} (α β : Ω) :
    HopfAlgebra.antipode R
        (basisForest R (0 : R) (graftForest α (leafΩForest (X := X) β))) =
      -basisForest R 0 (graftForest α (leafΩForest β)) +
        basisForest R 0 (leafΩForest α) * basisForest R 0 (leafΩForest β) +
        basisForest R 0 (leafΩForest β) * basisForest R 0 (leafΩForest α) := by
  have hcomul :
      Coalgebra.comul (R := R)
          (basisForest R (0 : R) (graftForest α (leafΩForest (X := X) β))) =
        basisForest R 0 (graftForest α (leafΩForest β)) ⊗ₜ[R] 1 +
          basisForest R 0 (leafΩForest α) ⊗ₜ[R] basisForest R 0 (leafΩForest β) +
          basisForest R 0 (leafΩForest β) ⊗ₜ[R] basisForest R 0 (leafΩForest α) +
          1 ⊗ₜ[R] basisForest R 0 (graftForest α (leafΩForest β)) := by
    rw [← graftOp_basisForest, comul_graftOp, comul_leafΩForest, map_add, symmetricTensorOp_tmul,
      symmetricTensorOp_tmul, graftOp_one, graftOp_basisForest]
    abel
  have hm := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R)
    (basisForest R (0 : R) (graftForest α (leafΩForest (X := X) β)))
  rw [hcomul, counit_basisForest_of_ne_one (graftForest_ne_one α _), map_zero] at hm
  simp only [map_add, LinearMap.rTensor_tmul, HopfAlgebra.antipode_one, LinearMap.mul'_apply,
    mul_one, one_mul, antipode_moerdijkZero_leafΩForest, neg_mul] at hm
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; abel_nf at hm ⊢; exact hm)

/-- Simplified three-term antipode identity on $\bullet_x B_\alpha^+(\bullet_y)$ at $\mu = 0$:
$S(\bullet_x B_\alpha^+(\bullet_y)) = B_\alpha^+(\bullet_y)\bullet_x - \bullet_\alpha\bullet_y
\bullet_x - \bullet_y\bullet_\alpha\bullet_x$. -/
theorem example_antipode_leafXForest_mul_graftForest_leafXForest (R : Type*) [CommRing R]
    {X Ω : Type*} (x y : X) (α : Ω) :
    HopfAlgebra.antipode R
        (basisForest R (0 : R) (leafXForest x * graftForest α (leafXForest y))) =
      basisForest R 0 (graftForest α (leafXForest y)) * jX R 0 x -
        basisForest R 0 (leafΩForest α) * jX R 0 y * jX R 0 x -
        jX R 0 y * basisForest R 0 (leafΩForest α) * jX R 0 x := by
  rw [basisForest_mul, HopfAlgebra.antipode_mul_antidistrib, ← jX_def,
    antipode_moerdijkZero_graftForest_leafXForest, antipode_moerdijkZero_jX]
  simp only [add_mul, neg_mul, mul_neg]
  abel

/-- Simplified nine-term antipode identity on $B_\alpha^+(\bullet_x \bullet_\beta)$ at $\mu = 0$.
-/
theorem example_antipode_graftForest_leafXForest_mul_leafΩForest (R : Type*) [CommRing R]
    {X Ω : Type*} (α β : Ω) (x : X) :
    HopfAlgebra.antipode R
        (basisForest R (0 : R) (graftForest α (leafXForest x * leafΩForest β))) =
      -basisForest R 0 (graftForest α (leafXForest x * leafΩForest β)) +
        basisForest R 0 (graftForest α (leafXForest x)) * basisForest R 0 (leafΩForest β) +
        basisForest R 0 (graftForest α (leafΩForest β)) * jX R 0 x +
        basisForest R 0 (leafΩForest β) * basisForest R 0 (graftForest α (leafXForest x)) +
        jX R 0 x * basisForest R 0 (graftForest α (leafΩForest β)) -
        jX R 0 x * basisForest R 0 (leafΩForest α) * basisForest R 0 (leafΩForest β) -
        basisForest R 0 (leafΩForest α) * basisForest R 0 (leafΩForest β) * jX R 0 x -
        basisForest R 0 (leafΩForest β) * jX R 0 x * basisForest R 0 (leafΩForest α) -
        basisForest R 0 (leafΩForest β) * basisForest R 0 (leafΩForest α) * jX R 0 x := by
  have hm := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R)
    (basisForest R (0 : R) (graftForest α (leafXForest x * leafΩForest β)))
  rw [comul_graftForest_leafXForest_mul_leafΩForest,
    counit_basisForest_of_ne_one (graftForest_ne_one α _), map_zero, zero_smul, add_zero,
    zero_smul, add_zero, zero_smul, add_zero, zero_smul, add_zero] at hm
  simp only [map_add, LinearMap.rTensor_tmul, HopfAlgebra.antipode_one, LinearMap.mul'_apply,
    mul_one, one_mul, basisForest_mul, HopfAlgebra.antipode_mul_antidistrib, ← jX_def,
    antipode_moerdijkZero_leafΩForest, antipode_moerdijkZero_jX,
    antipode_moerdijkZero_graftForest_leafXForest,
    antipode_moerdijkZero_graftForest_leafΩForest] at hm
  simp only [neg_mul, mul_neg, neg_neg, add_mul, mul_assoc] at hm
  exact eq_of_sub_eq_zero
    (by simp only [sub_eq_add_neg, mul_assoc]; abel_nf at hm ⊢; exact hm)

private lemma orderedSetPartitions_three_two :
    orderedSetPartitions 3 2 =
      { ![({0, 1} : Finset (Fin 3)), {2}],
        ![({0, 2} : Finset (Fin 3)), {1}],
        ![({1, 2} : Finset (Fin 3)), {0}],
        ![({1} : Finset (Fin 3)), {0, 2}],
        ![({2} : Finset (Fin 3)), {0, 1}],
        ![({0} : Finset (Fin 3)), {1, 2}] } := by
  ext P
  rw [mem_orderedSetPartitions_iff]
  constructor
  · rintro ⟨hne, hdisj, hcov⟩
    have hcard : (P 0).card + (P 1).card = 3 := by
      have hu : (Finset.univ.biUnion P).card = ∑ i : Fin 2, (P i).card :=
        Finset.card_biUnion fun i _ j _ hij ↦ hdisj i j hij
      rw [hcov, Finset.card_univ, Fintype.card_fin] at hu
      simpa using hu.symm
    have h0pos : 1 ≤ (P 0).card := Finset.Nonempty.card_pos (hne 0)
    have h1pos : 1 ≤ (P 1).card := Finset.Nonempty.card_pos (hne 1)
    have hcompl : P 1 = (P 0)ᶜ := by
      ext v
      have hv : v ∈ P 0 ∨ v ∈ P 1 := by
        have := hcov ▸ Finset.mem_univ v
        simpa [Fin.exists_fin_two] using this
      have hnd : ¬(v ∈ P 0 ∧ v ∈ P 1) := fun ⟨h0, h1⟩ ↦
        Finset.disjoint_left.mp (hdisj 0 1 (by decide)) h0 h1
      simp only [Finset.mem_compl]
      tauto
    have hP_eq : P = ![P 0, (P 0)ᶜ] := by
      funext i
      fin_cases i
      · rfl
      · exact hcompl
    have h0_cases : P 0 = {0, 1} ∨ P 0 = {0, 2} ∨ P 0 = {1, 2} ∨
        P 0 = {1} ∨ P 0 = {2} ∨ P 0 = {0} := by
      have hsub : ∀ S : Finset (Fin 3), 1 ≤ S.card → 1 ≤ Sᶜ.card →
          S = {0, 1} ∨ S = {0, 2} ∨ S = {1, 2} ∨ S = {1} ∨ S = {2} ∨ S = {0} := by decide
      exact hsub (P 0) h0pos (hcompl ▸ h1pos)
    rw [hP_eq]
    rcases h0_cases with h | h | h | h | h | h <;> rw [h] <;> decide
  · intro hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · decide
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · decide
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · decide
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · decide
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · decide
    rcases Finset.mem_singleton.mp hmem with rfl
    decide

private lemma orderedSetPartitions_three_three :
    orderedSetPartitions 3 3 =
      { ![({0} : Finset (Fin 3)), {1}, {2}],
        ![({0} : Finset (Fin 3)), {2}, {1}],
        ![({1} : Finset (Fin 3)), {0}, {2}],
        ![({1} : Finset (Fin 3)), {2}, {0}],
        ![({2} : Finset (Fin 3)), {0}, {1}],
        ![({2} : Finset (Fin 3)), {1}, {0}] } := by
  ext P
  rw [mem_orderedSetPartitions_iff]
  constructor
  · rintro ⟨hne, hdisj, hcov⟩
    have hcard : (P 0).card + (P 1).card + (P 2).card = 3 := by
      have hu : (Finset.univ.biUnion P).card = ∑ i : Fin 3, (P i).card :=
        Finset.card_biUnion fun i _ j _ hij ↦ hdisj i j hij
      rw [hcov, Finset.card_univ, Fintype.card_fin] at hu
      simpa [Fin.sum_univ_three, add_assoc] using hu.symm
    have h0 := Finset.Nonempty.card_pos (hne 0)
    have h1 := Finset.Nonempty.card_pos (hne 1)
    have h2 := Finset.Nonempty.card_pos (hne 2)
    have hc0 : (P 0).card = 1 := by omega
    have hc1 : (P 1).card = 1 := by omega
    have hc2 : (P 2).card = 1 := by omega
    obtain ⟨a0, ha0⟩ := Finset.card_eq_one.mp hc0
    obtain ⟨a1, ha1⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨a2, ha2⟩ := Finset.card_eq_one.mp hc2
    have h01 : a0 ≠ a1 := fun h ↦ by
      have : Disjoint ({a0} : Finset (Fin 3)) {a1} := ha0 ▸ ha1 ▸ hdisj 0 1 (by decide)
      simp [h] at this
    have h02 : a0 ≠ a2 := fun h ↦ by
      have : Disjoint ({a0} : Finset (Fin 3)) {a2} := ha0 ▸ ha2 ▸ hdisj 0 2 (by decide)
      simp [h] at this
    have h12 : a1 ≠ a2 := fun h ↦ by
      have : Disjoint ({a1} : Finset (Fin 3)) {a2} := ha1 ▸ ha2 ▸ hdisj 1 2 (by decide)
      simp [h] at this
    have hP_eq : P = ![{a0}, {a1}, {a2}] := by
      funext i
      fin_cases i <;> assumption
    rw [hP_eq]
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> simp at h01 h02 h12 ⊢
  · intro hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · decide
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · decide
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · decide
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · decide
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · decide
    rcases Finset.mem_singleton.mp hmem with rfl
    decide

private lemma sum_Icc_orderedSetPartitions_three_eq {M : Type*} [AddCommMonoid M]
    {n : ℕ} (hn : n = 3) (φ : ∀ k : ℕ, (Fin k → Finset (Fin n)) → M) (c : ℕ → M → M) :
    (∑ k ∈ Finset.Icc 1 n, c k (∑ P ∈ orderedSetPartitions n k, φ k P)) =
      ∑ k ∈ Finset.Icc 1 3, c k (∑ P ∈ orderedSetPartitions 3 k,
        φ k (fun i ↦ (P i).map ⟨Fin.cast hn.symm, Fin.cast_injective hn.symm⟩)) := by
  subst hn
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (c k) (Finset.sum_congr rfl fun P _ ↦ ?_)
  congr 1
  funext i
  ext v
  simp

/-- Intermediate 13-term ordered-partition expansion of the antipode formula on
$\bullet_x B_\alpha^+(\bullet_y)$ and its reduction to the simplified three-term expression. -/
theorem example_antipode_sum_leafXForest_mul_graftForest_leafXForest (R : Type*) [CommRing R]
    {X Ω : Type*} (x y : X) (α : Ω) :
    let F : DecoratedForest X Ω := leafXForest x * graftForest α (leafXForest y)
    have _hF : F ≠ 1 := by simp [F]
    (∑ k ∈ Finset.Icc 1 F.weight,
        (-1 : R) ^ k •
          ∑ P ∈ orderedSetPartitions F.weight k,
            (List.ofFn fun i : Fin k ↦
              basisForest R (0 : R) (inducedSubforest F (P i))).prod) =
      (-1 : R) ^ 1 • basisForest R 0 F +
        (-1 : R) ^ 2 •
          (basisForest R 0 (leafXForest x * leafΩForest α) * jX R 0 y +
            basisForest R 0 (leafXForest x * leafXForest y) * basisForest R 0 (leafΩForest α) +
            basisForest R 0 (graftForest α (leafXForest y)) * jX R 0 x +
            basisForest R 0 (leafΩForest α) * basisForest R 0 (leafXForest x * leafXForest y) +
            jX R 0 y * basisForest R 0 (leafXForest x * leafΩForest α) +
            jX R 0 x * basisForest R 0 (graftForest α (leafXForest y))) +
        (-1 : R) ^ 3 •
          (jX R 0 x * basisForest R 0 (leafΩForest α) * jX R 0 y +
            jX R 0 x * jX R 0 y * basisForest R 0 (leafΩForest α) +
            basisForest R 0 (leafΩForest α) * jX R 0 x * jX R 0 y +
            basisForest R 0 (leafΩForest α) * jX R 0 y * jX R 0 x +
            jX R 0 y * jX R 0 x * basisForest R 0 (leafΩForest α) +
            jX R 0 y * basisForest R 0 (leafΩForest α) * jX R 0 x) := by
  intro F hF
  have hw : F.weight = 3 := by simp [F]
  let e : Fin 3 ↪ Fin F.weight := ⟨Fin.cast hw.symm, Fin.cast_injective hw.symm⟩
  have hcalc (I : Finset (Fin 3)) :
      inducedSubforest F (I.map e) =
        (if (0 : Fin 3) ∈ I then leafXForest x else 1) *
          (if (1 : Fin 3) ∈ I then
            graftForest α (if (2 : Fin 3) ∈ I then leafXForest y else 1)
          else
            if (2 : Fin 3) ∈ I then leafXForest y else 1) := by
    let J := I.map e
    have hmem_e (a : Fin 3) (ha : a.1 < F.weight) :
        (⟨a.1, ha⟩ : Fin F.weight) ∈ J ↔ a ∈ I := by
      simp only [J, Finset.mem_map, e, Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_cast]
      exact ⟨fun ⟨b, hb, hba⟩ ↦ Fin.ext hba ▸ hb, fun h ↦ ⟨a, h, rfl⟩⟩
    have hv0 : (⟨0, by simp⟩ : Fin (leafXForest (Ω := Ω) x).weight) ∈
        Finset.univ.filter (fun v : Fin (leafXForest (Ω := Ω) x).weight ↦
          (⟨v.1, by have hv := v.2; simp at hv ⊢; omega⟩ : Fin F.weight) ∈ J) ↔
        (0 : Fin 3) ∈ I := by
      simpa using hmem_e 0 (by omega)
    have hc1 : (⟨0, by simp⟩ : Fin (graftForest α (leafXForest y)).weight) ∈
        Finset.univ.filter (fun v : Fin (graftForest α (leafXForest y)).weight ↦
          (⟨(leafXForest (Ω := Ω) x).weight + v.1,
            by have hv := v.2; simp at hv ⊢; omega⟩ : Fin F.weight) ∈ J) ↔
        (1 : Fin 3) ∈ I := by
      simpa [DecoratedForest.weight_leafXForest] using hmem_e 1 (by omega)
    have hc2 : (⟨0, by simp⟩ : Fin (leafXForest (Ω := Ω) y).weight) ∈
        Finset.univ.filter (fun w : Fin (leafXForest (Ω := Ω) y).weight ↦
          (⟨w.1 + 1, by have hw' := w.2; simp at hw' ⊢; omega⟩ :
            Fin (graftForest α (leafXForest y)).weight) ∈
            Finset.univ.filter fun v : Fin (graftForest α (leafXForest y)).weight ↦
              (⟨(leafXForest (Ω := Ω) x).weight + v.1,
                by have hv := v.2; simp at hv ⊢; omega⟩ : Fin F.weight) ∈ J) ↔
        (2 : Fin 3) ∈ I := by
      simpa [DecoratedForest.weight_leafXForest] using hmem_e 2 (by omega)
    dsimp only [F]
    rw [inducedSubforest_mul, inducedSubforest_graftForest, inducedSubforest_leafXForest,
      inducedSubforest_leafXForest]
    congr 1
    · exact if_congr hv0 rfl rfl
    · exact if_congr hc1
        (congrArg (graftForest α) (if_congr hc2 rfl rfl))
        (if_congr hc2 rfl rfl)
  rw [sum_Icc_orderedSetPartitions_three_eq hw
    (fun k P ↦ (List.ofFn fun i : Fin k ↦ basisForest R (0 : R) (inducedSubforest F (P i))).prod)
    (fun k s ↦ (-1 : R) ^ k • s)]
  have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    orderedSetPartitions_one_right (by decide), Finset.sum_singleton,
    orderedSetPartitions_three_two, orderedSetPartitions_three_three]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  dsimp only [e] at hcalc
  simp only [hcalc]
  simp [jX_def, graftForest_one, mul_assoc, F]
  abel

/-- Intermediate 13-term ordered-partition expansion of the antipode formula on
$B_\alpha^+(\bullet_x \bullet_\beta)$. -/
theorem example_antipode_sum_graftForest_leafXForest_mul_leafΩForest (R : Type*) [CommRing R]
    {X Ω : Type*} (α β : Ω) (x : X) :
    let F : DecoratedForest X Ω := graftForest α (leafXForest x * leafΩForest β)
    have _hF : F ≠ 1 := by simp [F]
    (∑ k ∈ Finset.Icc 1 F.weight,
        (-1 : R) ^ k •
          ∑ P ∈ orderedSetPartitions F.weight k,
            (List.ofFn fun i : Fin k ↦
              basisForest R (0 : R) (inducedSubforest F (P i))).prod) =
      (-1 : R) ^ 1 • basisForest R 0 F +
        (-1 : R) ^ 2 •
          (basisForest R 0 (graftForest α (leafXForest x)) * basisForest R 0 (leafΩForest β) +
            basisForest R 0 (graftForest α (leafΩForest β)) * jX R 0 x +
            basisForest R 0 (leafXForest x * leafΩForest β) * basisForest R 0 (leafΩForest α) +
            jX R 0 x * basisForest R 0 (graftForest α (leafΩForest β)) +
            basisForest R 0 (leafΩForest β) * basisForest R 0 (graftForest α (leafXForest x)) +
            basisForest R 0 (leafΩForest α) * basisForest R 0 (leafXForest x * leafΩForest β)) +
        (-1 : R) ^ 3 •
          (basisForest R 0 (leafΩForest α) * jX R 0 x * basisForest R 0 (leafΩForest β) +
            basisForest R 0 (leafΩForest α) * basisForest R 0 (leafΩForest β) * jX R 0 x +
            jX R 0 x * basisForest R 0 (leafΩForest α) * basisForest R 0 (leafΩForest β) +
            jX R 0 x * basisForest R 0 (leafΩForest β) * basisForest R 0 (leafΩForest α) +
            basisForest R 0 (leafΩForest β) * basisForest R 0 (leafΩForest α) * jX R 0 x +
            basisForest R 0 (leafΩForest β) * jX R 0 x * basisForest R 0 (leafΩForest α)) := by
  intro F hF
  have hw : F.weight = 3 := by simp [F]
  let e : Fin 3 ↪ Fin F.weight := ⟨Fin.cast hw.symm, Fin.cast_injective hw.symm⟩
  have hcalc (I : Finset (Fin 3)) :
      inducedSubforest F (I.map e) =
        if (0 : Fin 3) ∈ I then
          graftForest α
            ((if (1 : Fin 3) ∈ I then leafXForest x else 1) *
              (if (2 : Fin 3) ∈ I then leafΩForest β else 1))
        else
          (if (1 : Fin 3) ∈ I then leafXForest x else 1) *
            (if (2 : Fin 3) ∈ I then leafΩForest β else 1) := by
    let J := I.map e
    have hmem_e (a : Fin 3) (ha : a.1 < F.weight) :
        (⟨a.1, ha⟩ : Fin F.weight) ∈ J ↔ a ∈ I := by
      simp only [J, Finset.mem_map, e, Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_cast]
      exact ⟨fun ⟨b, hb, hba⟩ ↦ Fin.ext hba ▸ hb, fun h ↦ ⟨a, h, rfl⟩⟩
    have hv0 : (⟨0, by omega⟩ : Fin F.weight) ∈ J ↔ (0 : Fin 3) ∈ I :=
      hmem_e 0 (by omega)
    have hc1 : (⟨0, by simp⟩ : Fin (leafXForest (Ω := Ω) x).weight) ∈
        Finset.univ.filter (fun u : Fin (leafXForest (Ω := Ω) x).weight ↦
          (⟨u.1, by have hu := u.2; simp at hu ⊢; omega⟩ :
            Fin (leafXForest (Ω := Ω) x * leafΩForest β).weight) ∈
            Finset.univ.filter fun v : Fin (leafXForest (Ω := Ω) x * leafΩForest β).weight ↦
              (⟨v.1 + 1, by have hv := v.2; simp at hv ⊢; omega⟩ : Fin F.weight) ∈ J) ↔
        (1 : Fin 3) ∈ I := by
      simpa using hmem_e 1 (by omega)
    have hc2 : (⟨0, by simp⟩ : Fin (leafΩForest (X := X) β).weight) ∈
        Finset.univ.filter (fun u : Fin (leafΩForest (X := X) β).weight ↦
          (⟨(leafXForest (Ω := Ω) x).weight + u.1,
            by have hu := u.2; simp at hu ⊢; omega⟩ :
            Fin (leafXForest (Ω := Ω) x * leafΩForest β).weight) ∈
            Finset.univ.filter fun v : Fin (leafXForest (Ω := Ω) x * leafΩForest β).weight ↦
              (⟨v.1 + 1, by have hv := v.2; simp at hv ⊢; omega⟩ : Fin F.weight) ∈ J) ↔
        (2 : Fin 3) ∈ I := by
      simpa [DecoratedForest.weight_leafXForest] using hmem_e 2 (by omega)
    have hright : inducedSubforest (leafΩForest (X := X) β)
        (Finset.univ.filter fun u ↦
          (⟨(leafXForest (Ω := Ω) x).weight + u.1,
            by have hu := u.2; simp at hu ⊢; omega⟩ :
            Fin (leafXForest (Ω := Ω) x * leafΩForest β).weight) ∈
            Finset.univ.filter fun v ↦
              (⟨v.1 + 1, by have hv := v.2; simp at hv ⊢; omega⟩ : Fin F.weight) ∈ J) =
        if (2 : Fin 3) ∈ I then leafΩForest β else 1 := by
      have hstep : ∀ {G : DecoratedForest X Ω} (hG : G = graftForest β 1)
          (I' : Finset (Fin G.weight)) (h0 : 0 < G.weight),
          inducedSubforest G I' = if ⟨0, h0⟩ ∈ I' then graftForest β 1 else 1 := by
        rintro G rfl I' _
        rw [inducedSubforest_graftForest, inducedSubforest_one]
      rw [hstep (graftForest_one β).symm _ (by simp)]
      exact if_congr hc2 (graftForest_one β) rfl
    dsimp only [F]
    rw [inducedSubforest_graftForest, inducedSubforest_mul, inducedSubforest_leafXForest, hright]
    exact if_congr hv0
      (congrArg (graftForest α) (congrArg₂ (· * ·) (if_congr hc1 rfl rfl) rfl))
      (congrArg₂ (· * ·) (if_congr hc1 rfl rfl) rfl)
  rw [sum_Icc_orderedSetPartitions_three_eq hw
    (fun k P ↦ (List.ofFn fun i : Fin k ↦ basisForest R (0 : R) (inducedSubforest F (P i))).prod)
    (fun k s ↦ (-1 : R) ^ k • s)]
  have hIcc : (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    orderedSetPartitions_one_right (by decide), Finset.sum_singleton,
    orderedSetPartitions_three_two, orderedSetPartitions_three_three]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  dsimp only [e] at hcalc
  simp only [hcalc]
  simp [jX_def, graftForest_one, mul_assoc, F]
  abel

end ConcreteExamples

/-! ### 4. Grouplike Invertibility, Nilpotent Parameter Hopf Algebras, and Counterexample -/

section GrouplikeAndNilpotent

/-- For any parameter `μ : R` and leaf `x : X`, the element `1 + μ • jX R μ x` is grouplike in
`MoerdijkBialg R μ X Ω`. -/
theorem comul_one_add_smul_jX (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*} (x : X) :
    Coalgebra.comul (R := R) (1 + μ • jX R μ (Ω := Ω) x) =
      (1 + μ • jX R μ x) ⊗ₜ[R] (1 + μ • jX R μ x) := by
  rw [map_add, map_smul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, comul_jX]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_add, smul_smul]
  abel

/-- The counit of the grouplike element `1 + μ • jX R μ x` equals `1`. -/
@[simp]
theorem counit_one_add_smul_jX (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*} (x : X) :
    Coalgebra.counit (R := R) (1 + μ • jX R μ (Ω := Ω) x) = 1 := by
  rw [map_add, map_smul, Bialgebra.counit_one, counit_jX, smul_zero, add_zero]

private theorem coeffForest_one_jX_mul {R : Type*} {μ : R} [CommSemiring R] {X Ω : Type*}
    (x : X) (v : MoerdijkBialg R μ X Ω) :
    coeffForest R μ 1 (jX R μ (Ω := Ω) x * v) = 0 := by
  change (coeffForest R μ 1 ∘ₗ LinearMap.mulLeft R (jX R μ (Ω := Ω) x)) v = 0
  have hlin :
      coeffForest R μ 1 ∘ₗ LinearMap.mulLeft R (jX R μ (Ω := Ω) x) = 0 := by
    refine MoerdijkBialg.linearMap_ext fun F ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.zero_apply, jX_def,
      ← basisForest_mul]
    exact coeffForest_basisForest_of_ne R μ (Ne.symm (by simp))
  rw [hlin, LinearMap.zero_apply]

private theorem coeffForest_leafX_pow_succ_jX_mul {R : Type*} {μ : R} [CommSemiring R]
    {X Ω : Type*} (x : X) (k : ℕ) (v : MoerdijkBialg R μ X Ω) :
    coeffForest R μ ((leafXForest (Ω := Ω) x) ^ (k + 1)) (jX R μ x * v) =
      coeffForest R μ ((leafXForest x) ^ k) v := by
  change (coeffForest R μ ((leafXForest x) ^ (k + 1)) ∘ₗ LinearMap.mulLeft R (jX R μ x)) v =
    coeffForest R μ ((leafXForest x) ^ k) v
  have hlin :
      coeffForest R μ ((leafXForest x) ^ (k + 1)) ∘ₗ LinearMap.mulLeft R (jX R μ x) =
        coeffForest R μ ((leafXForest (Ω := Ω) x) ^ k) := by
    refine MoerdijkBialg.linearMap_ext fun F ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, jX_def, ← basisForest_mul]
    by_cases hFk : F = (leafXForest x) ^ k
    · subst hFk
      rw [← pow_succ']
      simp
    · have hne : leafXForest (Ω := Ω) x * F ≠ (leafXForest x) ^ (k + 1) := by
        rw [pow_succ']
        intro heq
        exact hFk (mul_left_cancel heq)
      rw [coeffForest_basisForest_of_ne R μ hne.symm,
        coeffForest_basisForest_of_ne R μ (Ne.symm hFk)]
  rw [hlin]

private theorem weight_leafXForest_pow {X Ω : Type*} (x : X) (k : ℕ) :
    ((leafXForest (Ω := Ω) x) ^ k).weight = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', DecoratedForest.weight_mul, DecoratedForest.weight_leafXForest,
      ih, Nat.one_add]

/-- The grouplike element `1 + μ • jX R μ x` is invertible in `MoerdijkBialg R μ X Ω` if and only
if `μ` is nilpotent in `R`. -/
theorem isUnit_one_add_smul_jX_iff (R : Type*) [CommRing R] (μ : R) {X Ω : Type*} (x : X) :
    IsUnit (1 + μ • jX R μ (Ω := Ω) x) ↔ IsNilpotent μ := by
  constructor
  · intro hu
    obtain ⟨u, hinv⟩ := hu.exists_right_inv
    have hcoeff : ∀ k : ℕ, coeffForest R μ ((leafXForest (Ω := Ω) x) ^ k) u = (-μ) ^ k := by
      intro k
      induction k with
      | zero =>
        have hc := congrArg (coeffForest R μ 1) hinv
        rw [add_mul, one_mul, smul_mul_assoc, map_add, map_smul, coeffForest_one_jX_mul,
          smul_zero, add_zero, ← basisForest_one, coeffForest_basisForest_self] at hc
        simpa using hc
      | succ k ih =>
        have hne : (leafXForest (Ω := Ω) x) ^ (k + 1) ≠ 1 := by
          intro heq
          have hw := congrArg DecoratedForest.weight heq
          rw [weight_leafXForest_pow, DecoratedForest.weight_one] at hw
          omega
        have hc := congrArg (coeffForest R μ ((leafXForest (Ω := Ω) x) ^ (k + 1))) hinv
        rw [add_mul, one_mul, smul_mul_assoc, map_add, map_smul,
          coeffForest_leafX_pow_succ_jX_mul, ih, ← basisForest_one,
          coeffForest_basisForest_of_ne R μ hne, smul_eq_mul] at hc
        calc coeffForest R μ ((leafXForest x) ^ (k + 1)) u
            = -(μ * (-μ) ^ k) := eq_neg_of_add_eq_zero_left hc
          _ = (-μ) * (-μ) ^ k := by rw [neg_mul]
          _ = (-μ) ^ (k + 1) := (pow_succ' (-μ) k).symm
    let N : ℕ := u.toMonoidAlgebra.coeff.support.sup DecoratedForest.weight + 1
    have hnot : (leafXForest (Ω := Ω) x) ^ N ∉ u.toMonoidAlgebra.coeff.support := by
      intro hmem
      have hle := Finset.le_sup (f := DecoratedForest.weight) hmem
      rw [weight_leafXForest_pow] at hle
      omega
    have hzero : (-μ) ^ N = 0 := by
      rw [← hcoeff N, coeffForest_apply]
      exact Finsupp.notMem_support_iff.mp hnot
    refine ⟨N, ?_⟩
    calc μ ^ N = (-1 : R) ^ N * (-μ) ^ N := by rw [← mul_pow, neg_one_mul, neg_neg]
      _ = 0 := by rw [hzero, mul_zero]
  · rintro ⟨N, hN⟩
    have hnil : IsNilpotent (μ • jX R μ (Ω := Ω) x) := by
      refine ⟨N, ?_⟩
      rw [smul_pow, hN, zero_smul]
    exact hnil.isUnit_one_add

/-- Whenever `μ : R` is nilpotent, `MoerdijkBialg R μ X Ω` is Takeuchi conilpotent. -/
theorem isTakeuchiConilpotent_of_isNilpotent {R : Type*} [CommRing R] (μ : R) {X Ω : Type*}
    (hμ : IsNilpotent μ) :
    Bialgebra.IsTakeuchiConilpotent R (MoerdijkBialg R μ X Ω) := by
  obtain ⟨k₀, hk₀⟩ := hμ
  let k : ℕ := k₀ + 1
  have hk : μ ^ k = 0 := by
    rw [show k = k₀ + 1 from rfl, pow_succ, hk₀, zero_mul]
  have hvanish : ∀ (m s : ℕ) (F : DecoratedForest X Ω),
      s < k → F.weight + k - s ≤ m →
        Bialgebra.augEndConvPow R (MoerdijkBialg R μ X Ω) m (μ ^ s • basisForest R μ F) = 0 := by
    intro m
    induction m with
    | zero =>
      intro s F hs hle
      omega
    | succ m ih =>
      intro s F hs hle
      by_cases hF : F = 1
      · subst hF
        rw [basisForest_one, map_smul, Bialgebra.augEndConvPow_succ_one, smul_zero]
      · rw [map_smul, Bialgebra.augEndConvPow_succ, LinearMap.convMul_apply,
          comul_basisForest_eq_sum, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_eq_zero fun IJ hIJ ↦ ?_
        rw [map_smul, LinearMap.map_smul, smul_smul, ← pow_add]
        set t : ℕ := (IJ.1 ∩ IJ.2).card
        by_cases hst : k ≤ s + t
        · rw [pow_eq_zero_of_le hst hk, zero_smul]
        · have hs' : s + t < k := Nat.lt_of_not_le hst
          simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
          by_cases hI1 : IJ.1 = ∅
          · rw [hI1, inducedSubforest_empty, basisForest_one, Bialgebra.augEnd_apply,
              Bialgebra.counit_one, map_one, sub_self, zero_mul, smul_zero]
          · have hI1pos : 1 ≤ IJ.1.card :=
              Finset.Nonempty.card_pos (Finset.nonempty_iff_ne_empty.mpr hI1)
            have hmem := (Finset.mem_filter.mp hIJ).2
            have hcard : IJ.1.card + IJ.2.card = F.weight + t := by
              rw [← Finset.card_union_add_card_inter, hmem.1, Finset.card_univ, Fintype.card_fin]
            have hw2 : (inducedSubforest F IJ.2).weight + k - (s + t) ≤ m := by
              rw [weight_inducedSubforest]
              omega
            rw [← mul_smul_comm, ← map_smul, ih (s + t) (inducedSubforest F IJ.2) hs' hw2,
              mul_zero]
  refine ⟨fun b ↦ ?_⟩
  induction b using MoerdijkBialg.induction_on with
  | basis F =>
    refine ⟨F.weight + k, fun m hm ↦ ?_⟩
    have h0 := hvanish m 0 F (Nat.succ_pos k₀) (by simpa using hm)
    simpa only [pow_zero, one_smul] using h0
  | add a b iha ihb =>
    obtain ⟨Na, hNa⟩ := iha
    obtain ⟨Nb, hNb⟩ := ihb
    refine ⟨max Na Nb, fun m hm ↦ ?_⟩
    rw [map_add, hNa m ((le_max_left Na Nb).trans hm), hNb m ((le_max_right Na Nb).trans hm),
      add_zero]
  | smul r a iha =>
    obtain ⟨Na, hNa⟩ := iha
    refine ⟨Na, fun m hm ↦ ?_⟩
    rw [map_smul, hNa m hm, smul_zero]

/-- Explicit `HopfAlgebra` structure on `MoerdijkBialg R μ X Ω` whenever `μ : R` is nilpotent.
Kept as a `def` rather than a global `instance` to avoid typeclass diamonds with
`instHopfAlgebraMoerdijkZero`. -/
@[expose, instance_reducible]
noncomputable def hopfAlgebraOfIsNilpotent {R : Type*} [CommRing R] (μ : R) {X Ω : Type*}
    (hμ : IsNilpotent μ) : HopfAlgebra R (MoerdijkBialg R μ X Ω) :=
  @Bialgebra.hopfAlgebraOfTakeuchiConilpotent R (MoerdijkBialg R μ X Ω) _ _ _
    (isTakeuchiConilpotent_of_isNilpotent μ hμ)

/-- `hopfAlgebraOfIsNilpotent` extends the canonical deformed Moerdijk bialgebra structure. -/
theorem hopfAlgebraOfIsNilpotent_toBialgebra {R : Type*} [CommRing R] (μ : R) {X Ω : Type*}
    (hμ : IsNilpotent μ) :
    (hopfAlgebraOfIsNilpotent μ hμ).toBialgebra = instBialgebraMoerdijkBialg R μ X Ω := rfl

private theorem comul_basisForest_of_isEmpty (R : Type*) (μ : R) [CommSemiring R] {X Ω : Type*}
    [IsEmpty X] (F : DecoratedForest X Ω) :
    Coalgebra.comul (R := R) (basisForest R μ F) =
      ∑ I : Finset (Fin F.weight),
        basisForest R μ (inducedSubforest F I) ⊗ₜ[R]
          basisForest R μ (inducedSubforest F Iᶜ) := by
  have hxV : xVertices F = ∅ := by
    ext v
    simp only [mem_xVertices_iff, Finset.notMem_empty, iff_false]
    intro hleft
    cases hdec : forestVertexDecor F v with
    | inl x => exact IsEmpty.false x
    | inr ω => simp [hdec] at hleft
  rw [comul_basisForest_eq_sum]
  let complEmb : Finset (Fin F.weight) ↪ Finset (Fin F.weight) × Finset (Fin F.weight) :=
    ⟨fun I ↦ (I, Iᶜ), fun _ _ h ↦ congrArg Prod.fst h⟩
  have hcompl (I : Finset (Fin F.weight)) : complEmb I = (I, Iᶜ) := rfl
  have hfilter :
      (Finset.univ.filter fun IJ : Finset (Fin F.weight) × Finset (Fin F.weight) ↦
          IJ.1 ∪ IJ.2 = Finset.univ ∧ IJ.1 ∩ IJ.2 ⊆ xVertices F) =
        Finset.univ.map complEmb := by
    ext ⟨I, J⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, hxV,
      Finset.subset_empty]
    constructor
    · rintro ⟨hu, hi⟩
      refine ⟨I, ?_⟩
      rw [hcompl]
      refine Prod.ext rfl ?_
      ext v
      have hv : v ∈ I ∪ J := hu ▸ Finset.mem_univ v
      have hni : v ∉ I ∩ J := by rw [hi]; exact Finset.notMem_empty v
      simp only [Finset.mem_union, Finset.mem_inter] at hv hni
      rw [Finset.mem_compl]
      tauto
    · rintro ⟨K, hK⟩
      rw [hcompl] at hK
      injection hK with hKI hKJ
      subst hKI hKJ
      exact ⟨by simp, by simp⟩
  rw [hfilter, Finset.sum_map]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [hcompl]
  simp

/-- Sharp necessary and sufficient criterion for `MoerdijkBialg R μ X Ω` to admit a `HopfAlgebra`
structure extending `instBialgebraMoerdijkBialg`: either `X` is empty or `μ` is nilpotent in `R`.
-/
theorem exists_hopfAlgebra_moerdijkBialg_iff (R : Type*) [CommRing R] (μ : R) (X Ω : Type*) :
    (∃ H : HopfAlgebra R (MoerdijkBialg R μ X Ω),
        H.toBialgebra = instBialgebraMoerdijkBialg R μ X Ω) ↔
      IsEmpty X ∨ IsNilpotent μ := by
  constructor
  · rintro ⟨H, hH⟩
    by_cases hX : IsEmpty X
    · exact Or.inl hX
    · right
      rw [not_isEmpty_iff] at hX
      obtain ⟨x⟩ := hX
      let g : MoerdijkBialg R μ X Ω := 1 + μ • jX R μ x
      rcases H with @⟨@⟨toBialg, S⟩, hmr, hml⟩
      change toBialg = instBialgebraMoerdijkBialg R μ X Ω at hH
      cases hH
      have hleft : S g * g = 1 := by
        have h := LinearMap.congr_fun hmr g
        simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at h
        change LinearMap.mul' R (MoerdijkBialg R μ X Ω)
            (S.rTensor (MoerdijkBialg R μ X Ω) (Coalgebra.comul g)) =
          algebraMap R (MoerdijkBialg R μ X Ω) (Coalgebra.counit g) at h
        rw [comul_one_add_smul_jX, counit_one_add_smul_jX, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, map_one] at h
        exact h
      have hright : g * S g = 1 := by
        have h := LinearMap.congr_fun hml g
        simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at h
        change LinearMap.mul' R (MoerdijkBialg R μ X Ω)
            (S.lTensor (MoerdijkBialg R μ X Ω) (Coalgebra.comul g)) =
          algebraMap R (MoerdijkBialg R μ X Ω) (Coalgebra.counit g) at h
        rw [comul_one_add_smul_jX, counit_one_add_smul_jX, LinearMap.lTensor_tmul,
          LinearMap.mul'_apply, map_one] at h
        exact h
      have hu : IsUnit g := ⟨⟨g, S g, hright, hleft⟩, rfl⟩
      exact (isUnit_one_add_smul_jX_iff R μ x).mp hu
  · rintro (hX | hμ)
    · have _ : IsEmpty X := hX
      let _ : Bialgebra.IsConnectedGraded R (weightSubmodule R μ X Ω) :=
        isConnectedGraded_of_comul_eq_compl_sum R μ X Ω (comul_basisForest_of_isEmpty R μ)
      exact ⟨Bialgebra.hopfAlgebraOfConnectedGraded (weightSubmodule R μ X Ω), rfl⟩
    · exact ⟨hopfAlgebraOfIsNilpotent μ hμ, rfl⟩

/-- Explicit counterexample over `ZMod 4` at `μ = 2`: although `μ ≠ 0` and `X = PUnit` is
nonempty, `1 + 2 • jX (ZMod 4) 2 PUnit.unit` is a unit and `MoerdijkBialg (ZMod 4) 2 PUnit PUnit`
admits a Hopf algebra structure extending `instBialgebraMoerdijkBialg`. -/
theorem counterexample_remark_nonzero_nilpotent_hopf :
    (2 : ZMod 4) ≠ 0 ∧
      Nonempty PUnit ∧
      IsUnit (1 + (2 : ZMod 4) • jX (ZMod 4) 2 (Ω := PUnit) PUnit.unit) ∧
      (∃ H : HopfAlgebra (ZMod 4) (MoerdijkBialg (ZMod 4) (2 : ZMod 4) PUnit PUnit),
        H.toBialgebra = instBialgebraMoerdijkBialg (ZMod 4) 2 PUnit PUnit) := by
  have hnil : IsNilpotent (2 : ZMod 4) := ⟨2, by decide⟩
  exact ⟨by decide, ⟨PUnit.unit⟩, (isUnit_one_add_smul_jX_iff (ZMod 4) 2 PUnit.unit).mpr hnil,
    (exists_hopfAlgebra_moerdijkBialg_iff (ZMod 4) 2 PUnit PUnit).mpr (Or.inr hnil)⟩

end GrouplikeAndNilpotent

/-! ### 5. Antipode as a Goncharov Rota-Baxter Operator -/

section RotaBaxter

/-- At $\mu = 0$, the antipode on the cocommutative Hopf algebra `MoerdijkBialg R 0 X Ω`, bundled
as a coalgebra endomorphism, is a Goncharov Rota-Baxter operator. -/
theorem isHopfRotaBaxterOp_moerdijkZero_antipode (R : Type*) (X Ω : Type*) [CommRing R] :
    IsHopfRotaBaxterOp R
      (HopfAlgebra.antipodeCoalgEquivOfIsCocomm R (MoerdijkBialg R (0 : R) X Ω)).toCoalgHom :=
  isHopfRotaBaxterOp_antipode

/-- Explicit cocycle Hopf algebra witness for `MoerdijkBialg R 0 X Ω`. -/
theorem isCocycleHopfAlgebra_moerdijkZero (R : Type*) (X Ω : Type*) [CommRing R] :
    IsCocycleHopfAlgebra R Ω (MoerdijkBialg R (0 : R) X Ω) :=
  inferInstance

end RotaBaxter

end Papers.arxiv_2508_18658
