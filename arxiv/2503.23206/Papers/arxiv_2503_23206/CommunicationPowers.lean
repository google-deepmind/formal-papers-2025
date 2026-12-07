module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Lorenzo Ciardo, Marcin
   Kozik, Jan Tułowiecki, "Classical Simulation of Quantum CSP Strategies", arXiv:2503.23206
   (v1), https://arxiv.org/abs/2503.23206v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23206.Defs
public import Papers.arxiv_2503_23206.ComplexityBridge
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Basic

import PaperLib.Computability.Complexity.PolynomialTime.Basic

/-!
# Combinatorial Characterisations of Classical CSP Strategies with Communication

This module formalizes Section 3 (*Capturing classical strategies with extra communication*),
the communication separation examples of Sections 2.4, 3.2, and 5, and the appendix proofs
(Appendix B) of Banakh, Ciardo, Kozik, and Tułowiecki, *Classical Simulation of Quantum CSP
Strategies* (`arXiv:2503.23206v1`):

1. **Alice-to-Bob communication power $\mathbf{Y}^{\to k}$ (`alicePower`, `GameAB`)**:
   - Algebraic characterization
     $\mathrm{CSP}^{\to k}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y}^{\to k})$
     (`thm_algebraic_characterisation_alice_to_bob`).
   - Base isomorphism $\mathbf{Y}^{\to 1} \cong \mathbf{Y}$ (`alicePower_one_iso`) and monotonicity
     in the number of messages (`alicePower_mono`, `GameAB_mono`, `GameAB_one_eq_CSP`).
   - Exact evaluations on cliques $\mathbf{K}_n^{\to k} \cong \mathbf{K}_{n^k}$
     (`alicePower_completeGraph_iso`) and Not-All-Equal templates
     $\mathbf{NAE}_n^{\to k} \cong \mathbf{NAE}_{n^k}$ (`alicePower_naeStructure_iso`,
     `alicePower_naeStructure_two_iso`).
   - Functoriality and invariance under passing to the core (`alicePower_homomorphic`,
     `alicePower_homEquivalent_of_isCoreOf`).
   - Characterization of when one bit of Alice-to-Bob communication gives no advantage:
     $\mathrm{CSP}^{\to 2}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y})$ if and only if
     $|\mathrm{core}(\mathbf{Y})| \le 1$ (`thm_everybithelps`).

2. **Bob-to-Alice communication power $\mathbf{Y}^{\leftarrow k}$ (`bobPower`, `GameBA`)**:
   - Separation between $\mathbf{K}_2$ and $\mathbf{D}_2$:
     $\mathbf{K}_2 \not\to \mathbf{D}_2^{\leftarrow k}$ for all $k \in \mathbb{N}$, whereas
     $\mathbf{K}_2 \to \mathbf{D}_2^{\to 2}$
     (`not_homomorphic_completeGraph_two_bobPower_directedEdge`,
     `homomorphic_completeGraph_two_alicePower_two_directedEdge`).
   - Algebraic characterization
     $\mathrm{CSP}^{\leftarrow k}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y}^{\leftarrow k})$
     (`thm_algebraic_characterisation_bob_to_alice`).
   - Base isomorphism $\mathbf{Y}^{\leftarrow 1} \cong \mathbf{Y}$ (`bobPower_one_iso`) and
     monotonicity (`bobPower_mono`, `GameBA_mono`, `GameBA_one_eq_CSP`).
   - Exact evaluations $\mathbf{K}_n^{\leftarrow k} \cong \mathbf{K}_{n k}$
     (`bobPower_completeGraph_iso`), $\mathbf{NAE}_2^{\leftarrow k} \cong \mathbf{NAE}_{2 k}$
     (`bobPower_naeStructure_two_iso`), $\mathbf{RB}_3^{\leftarrow k} \cong \mathbf{RB}_{3 k}$
     (`bobPower_rainbowStructure_three_iso`), and homomorphic equivalence of
     $\mathbf{D}_2^{\leftarrow k}$ with $\mathbf{D}_2$ (`bobPower_directedEdge_homEquivalent`).
   - Functoriality and core equivalence (`bobPower_homomorphic`,
     `bobPower_homEquivalent_of_isCoreOf`).
   - Characterization of when one bit of Bob-to-Alice communication gives no advantage:
     $\mathrm{CSP}^{\leftarrow 2}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y})$ if and only if every
     relation of $\mathrm{core}(\mathbf{Y})$ is a Cartesian product of subsets of its domain
     (`IsCartesianProductRelation`, `HasCartesianProductRelations`, `thm_whenbithelpsbob`).
   - Strict inclusion $\mathrm{CSP}(\mathbf{Y}) \subsetneq \mathrm{CSP}^{\to 2}(\mathbf{Y})$ and
     $\mathrm{CSP}(\mathbf{Y}) \subsetneq \mathrm{CSP}^{\leftarrow 2}(\mathbf{Y})$ whenever
     $\mathrm{core}(\mathbf{Y})$ has a non-Cartesian-product relation
     (`cor_communication_helps_of_not_cartesian`).
    - 1-minimality $\mathrm{P}$-tractability bridge for Cartesian-product cores and
      **Corollary 15**: if $\mathrm{CSP}(\mathbf{Y}) \notin \mathrm{P}$, then
      $\mathrm{CSP}(\mathbf{Y}) \subsetneq \mathrm{CSP}^{\to 2}(\mathbf{Y})$ and
      $\mathrm{CSP}(\mathbf{Y}) \subsetneq \mathrm{CSP}^{\leftarrow 2}(\mathbf{Y})$
      (`inP_finCSPLanguage_of_hasCartesianProductRelations`, `cor_communication_helps`,
      `cor_communication_helps_forall_ge_two`,
      `cor_communication_helps_of_not_inP_core`), with concrete witness $\mathbf{K}_3$
      (`cor_communication_helps_completeGraph_three`).
   - Boolean $4$-ary separation where $1$ bit of Bob-to-Alice communication wins while no finite
     amount of Alice-to-Bob communication can win (`remark16X`, `remark16Y`,
     `remark16_homomorphic_bobPower_two`, `remark16_not_homomorphic_alicePower`).

3. **Further directions and Promise CSP examples (Section 5)**:
   - Boolean two-ternary-relation template $\mathbf{Y}$ whose Alice square $\mathbf{Y}^{\to 2}$
     contains a constant loop at $(0, 1)$ (so $\mathrm{CSP}(\mathbf{Y}^{\to 2}) \in \mathrm{P}$)
     while its extension $\mathbf{Y}'$ by $\mathbf{NAE}_2$ has no constant tuple in
     $(\mathbf{Y}')^{\to 2}$ (`ex31StructureY`, `ex31StructureYPrime`,
     `ex31_alicePower_two_trivial`, `ex31_alicePower_two_inP`,
     `ex31_alicePower_two_YPrime_no_constant`, `ex31_minionHom_Y_YPrime`, `ex31_no_minionHom`).
   - Clique PCSP identity $\mathrm{CSP}(\mathbf{K}_n^{\to k}) = \mathrm{CSP}(\mathbf{K}_{n^k})$
     (`ex32_pcsp_completeGraph_alicePower_eq`), promise CSP sandwich
     $\mathbf{1\text{-in-}3} \to \mathbf{NAE}_2 \to \mathbf{1\text{-in-}3}^{\to 2}$, realization
     of $\mathbf{NAE}_2$ as an induced substructure of $\mathbf{1\text{-in-}3}^{\to 2}$, and
     polynomial-time promise reduction to $\mathrm{PCSP}(\mathbf{1\text{-in-}3}, \mathbf{NAE}_2)$
     (`hom_oneInThree_to_naeTwo`, `hom_naeTwo_to_alicePower_two_oneInThree`,
     `naeTwo_iso_induce_alicePower_two_oneInThree`,
     `ex32_pcsp_oneInThree_alicePower_reducible_naeTwo`).

## Main declarations

- `Papers.arxiv_2503_23206.thm_algebraic_characterisation_alice_to_bob`
- `Papers.arxiv_2503_23206.alicePower_completeGraph_iso`,
  `Papers.arxiv_2503_23206.alicePower_naeStructure_two_iso`
- `Papers.arxiv_2503_23206.thm_everybithelps`
- `Papers.arxiv_2503_23206.thm_algebraic_characterisation_bob_to_alice`
- `Papers.arxiv_2503_23206.bobPower_completeGraph_iso`,
  `Papers.arxiv_2503_23206.bobPower_naeStructure_two_iso`,
  `Papers.arxiv_2503_23206.bobPower_rainbowStructure_three_iso`
- `Papers.arxiv_2503_23206.IsCartesianProductRelation`,
  `Papers.arxiv_2503_23206.HasCartesianProductRelations`,
  `Papers.arxiv_2503_23206.thm_whenbithelpsbob`,
  `Papers.arxiv_2503_23206.cor_communication_helps_of_not_cartesian`,
  `Papers.arxiv_2503_23206.inP_finCSPLanguage_of_hasCartesianProductRelations`,
  `Papers.arxiv_2503_23206.cor_communication_helps`,
  `Papers.arxiv_2503_23206.cor_communication_helps_forall_ge_two`,
  `Papers.arxiv_2503_23206.cor_communication_helps_of_not_inP_core`,
  `Papers.arxiv_2503_23206.cor_communication_helps_completeGraph_three`
- `Papers.arxiv_2503_23206.remark16_homomorphic_bobPower_two`,
  `Papers.arxiv_2503_23206.remark16_not_homomorphic_alicePower`
- `Papers.arxiv_2503_23206.ex31_alicePower_two_trivial`,
  `Papers.arxiv_2503_23206.ex31_alicePower_two_inP`,
  `Papers.arxiv_2503_23206.ex31_minionHom_Y_YPrime`,
  `Papers.arxiv_2503_23206.ex32_pcsp_completeGraph_alicePower_eq`,
  `Papers.arxiv_2503_23206.hom_oneInThree_to_naeTwo`,
  `Papers.arxiv_2503_23206.hom_naeTwo_to_alicePower_two_oneInThree`,
  `Papers.arxiv_2503_23206.ex32_pcsp_oneInThree_alicePower_reducible_naeTwo`

## Source correspondence

- Section 2.4, Example 4:
  `not_homomorphic_completeGraph_two_bobPower_directedEdge`,
  `completeGraph_two_not_mem_GameBA_directedEdge`,
  `homomorphic_completeGraph_two_alicePower_two_directedEdge`
- Section 3.1, Theorem 7:
  `thm_algebraic_characterisation_alice_to_bob`
- Section 3.1, Example 8:
  `alicePower_completeGraph_iso`, `alicePower_naeStructure_iso`,
  `alicePower_naeStructure_two_iso`
- Section 3.1, Theorem 9 & Lemma 10:
  `alicePower_homomorphic`, `alicePower_homEquivalent_of_isCoreOf`, `thm_everybithelps`
- Section 3.2 & Appendix B, Theorem 12:
  `thm_algebraic_characterisation_bob_to_alice`
- Section 3.2, Example 13:
  `bobPower_completeGraph_iso`, `bobPower_naeStructure_two_iso`,
  `bobPower_rainbowStructure_three_iso`, `bobPower_directedEdge_homEquivalent`
- Section 3.2 & Appendix B, Theorem 14, Corollary 15,
  Lemma 35:
  `bobPower_homomorphic`, `bobPower_homEquivalent_of_isCoreOf`, `IsCartesianProductRelation`,
  `HasCartesianProductRelations`, `thm_whenbithelpsbob`,
  `cor_communication_helps_of_not_cartesian`,
  `inP_finCSPLanguage_of_hasCartesianProductRelations`, `cor_communication_helps`,
  `cor_communication_helps_forall_ge_two`,
  `cor_communication_helps_of_not_inP_core`, `cor_communication_helps_completeGraph_three`
- Section 3.2, Remark 16:
  `remark16X`, `remark16Y`, `remark16_homomorphic_bobPower_two`,
  `remark16_not_homomorphic_alicePower`
- Section 5, Example 30 & Example 31:
  `ex31StructureY`, `ex31StructureYPrime`, `ex31_alicePower_two_trivial`,
  `ex31_alicePower_two_inP`, `ex31_alicePower_two_YPrime_no_constant`, `ex31_pol_eq`,
  `MinionHom.id`, `ex31_minionHom_Y_YPrime`, `ex31_no_minionHom`,
  `ex32_pcsp_completeGraph_alicePower_eq`, `hom_oneInThree_to_naeTwo`,
  `hom_naeTwo_to_alicePower_two_oneInThree`, `naeTwo_iso_induce_alicePower_two_oneInThree`,
  `ex32_pcsp_oneInThree_alicePower_reducible_naeTwo`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_23206

/-! ## General Helper for Structure Isomorphisms from Carrier Equivalences -/

/-- An equivalence $e : X \simeq Y$ between carriers that preserves and reflects every relation in
$\sigma$ induces an isomorphism $\mathbf{X} \cong \mathbf{Y}$ of $\sigma$-structures. -/
theorem isomorphic_of_equiv {σ : RelSignature} {X Y : RelStructure σ}
    (e : X.Carrier ≃ Y.Carrier)
    (hrel : ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → X.Carrier),
      (e ∘ x) ∈ Y.rel R ↔ x ∈ X.rel R) :
    Isomorphic X Y := by
  let f : Hom X Y := ⟨e, fun R x hx => (hrel R x).mpr hx⟩
  exact ⟨f, isIso_of_bijective_of_rel_iff f e.bijective hrel⟩

instance instNeZeroNArySigArity (r : ℕ) [NeZero r] (u : (nArySig r).Symbol) :
    NeZero ((nArySig r).arity u) := ‹NeZero r›

/-! ## Section 3.1: Alice-to-Bob Communication Power $\mathbf{Y}^{\to k}$ -/

/-- Algebraic characterization of Alice-to-Bob communication games: for every $\sigma$-structure
$\mathbf{Y}$ and every positive integer $k \ge 1$,
$\mathrm{CSP}^{\to k}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y}^{\to k})$. -/
theorem thm_algebraic_characterisation_alice_to_bob (k : ℕ) [NeZero k]
    {σ : RelSignature} (Y : RelStructure σ) :
    GameAB k Y = CSP (alicePower k Y) := by
  ext X
  exact aliceToBobStrategy_iff_homomorphic_alicePower k X Y

alias GameAB_eq_CSP_alicePower := thm_algebraic_characterisation_alice_to_bob

/-- The $1$-fold Alice power $\mathbf{Y}^{\to 1}$ is isomorphic to $\mathbf{Y}$. -/
theorem alicePower_one_iso {σ : RelSignature} (Y : RelStructure σ) :
    Isomorphic (alicePower 1 Y) Y := by
  refine isomorphic_of_equiv (Equiv.funUnique (Fin 1) Y.Carrier) fun R x => ?_
  simp only [mem_alicePower_rel_iff, Unique.exists_iff]
  rfl

/-- With $k = 1$ possible message ($0$ bits of communication), the Alice-to-Bob game coincides
with the standard constraint satisfaction problem:
$\mathrm{CSP}^{\to 1}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y})$. -/
theorem GameAB_one_eq_CSP {σ : RelSignature} (Y : RelStructure σ) :
    GameAB 1 Y = CSP Y := by
  rw [thm_algebraic_characterisation_alice_to_bob]
  exact CSP_eq_of_homEquivalent (alicePower_one_iso Y).homEquivalent

/-- Canonical embedding homomorphism $\mathbf{Y}^{\to k_1} \to \mathbf{Y}^{\to k_2}$ for
$1 \le k_1 \le k_2$, padding coordinates $j \ge k_1$ with coordinate $0$. -/
def alicePower_castLE_hom {k₁ k₂ : ℕ} [NeZero k₁] (h : k₁ ≤ k₂)
    {σ : RelSignature} (Y : RelStructure σ) :
    Hom (alicePower k₁ Y) (alicePower k₂ Y) where
  toFun f j := if hj : j.1 < k₁ then f ⟨j.1, hj⟩ else f ⟨0, NeZero.pos k₁⟩
  map_rel' R x hx := by
    rcases hx with ⟨j₁, hj₁⟩
    refine ⟨Fin.castLE h j₁, ?_⟩
    have heq : (fun i => if hj : (Fin.castLE h j₁).1 < k₁ then x i ⟨(Fin.castLE h j₁).1, hj⟩
        else x i ⟨0, NeZero.pos k₁⟩) = (fun i => x i j₁) := by
      funext i
      dsimp
      split_ifs with hj
      · rfl
      · exact (hj j₁.2).elim
    change (fun i => if hj : (Fin.castLE h j₁).1 < k₁ then x i ⟨(Fin.castLE h j₁).1, hj⟩
      else x i ⟨0, NeZero.pos k₁⟩) ∈ Y.rel R
    rwa [heq]

/-- Monotonicity of Alice powers: for $1 \le k_1 \le k_2$,
$\mathbf{Y}^{\to k_1} \to \mathbf{Y}^{\to k_2}$. -/
theorem alicePower_mono {k₁ k₂ : ℕ} [NeZero k₁] (h : k₁ ≤ k₂)
    {σ : RelSignature} (Y : RelStructure σ) :
    Homomorphic (alicePower k₁ Y) (alicePower k₂ Y) :=
  ⟨alicePower_castLE_hom h Y⟩

/-- Every $\sigma$-structure $\mathbf{Y}$ maps homomorphically to $\mathbf{Y}^{\to k}$ for
$k \ge 1$. -/
theorem homomorphic_to_alicePower (k : ℕ) [NeZero k] {σ : RelSignature} (Y : RelStructure σ) :
    Homomorphic Y (alicePower k Y) :=
  ⟨hom_to_alicePower k Y⟩

/-- Monotonicity of Alice-to-Bob games: for $1 \le k_1 \le k_2$,
$\mathrm{CSP}^{\to k_1}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\to k_2}(\mathbf{Y})$. -/
theorem GameAB_mono {k₁ k₂ : ℕ} [NeZero k₁] (h : k₁ ≤ k₂)
    {σ : RelSignature} (Y : RelStructure σ) :
    GameAB k₁ Y ⊆ GameAB k₂ Y := by
  have hk₂ : NeZero k₂ := ⟨Nat.ne_of_gt (lt_of_lt_of_le (NeZero.pos k₁) h)⟩
  rw [thm_algebraic_characterisation_alice_to_bob k₁ Y,
    thm_algebraic_characterisation_alice_to_bob k₂ Y]
  exact CSP_mono (alicePower_mono h Y)

/-- For every $k \ge 1$, $\mathrm{CSP}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\to k}(\mathbf{Y})$. -/
theorem CSP_subset_GameAB (k : ℕ) [NeZero k] {σ : RelSignature} (Y : RelStructure σ) :
    CSP Y ⊆ GameAB k Y := by
  rw [← GameAB_one_eq_CSP Y]
  exact GameAB_mono (NeZero.pos k) Y

/-! ### Example 8: Alice Powers of Cliques and Not-All-Equal Structures -/

/-- The $k$-fold Alice power of the $n$-clique $\mathbf{K}_n$ is isomorphic to
$\mathbf{K}_{n^k}$: $\mathbf{K}_n^{\to k} \cong \mathbf{K}_{n^k}$. -/
theorem alicePower_completeGraph_iso (k n : ℕ) :
    Isomorphic (alicePower k (completeGraph n)) (completeGraph (n ^ k)) := by
  have hcard : Fintype.card (Fin k → Fin n) = Fintype.card (Fin (n ^ k)) := by simp
  let e : (Fin k → Fin n) ≃ Fin (n ^ k) := Fintype.equivOfCardEq hcard
  refine isomorphic_of_equiv e fun _ (x : Fin 2 → (Fin k → Fin n)) => ?_
  change e (x 0) ≠ e (x 1) ↔ ∃ j : Fin k, x 0 j ≠ x 1 j
  simp [e.injective.ne_iff, funext_iff]

/-- The $k$-fold Alice power of the $r$-ary Not-All-Equal structure $\mathbf{NAE}_n$ is isomorphic
to $\mathbf{NAE}_{n^k}$: $\mathbf{NAE}_n^{\to k} \cong \mathbf{NAE}_{n^k}$. -/
theorem alicePower_naeStructure_iso (r k n : ℕ) :
    Isomorphic (alicePower k (naeStructure r n)) (naeStructure r (n ^ k)) := by
  have hcard : Fintype.card (Fin k → Fin n) = Fintype.card (Fin (n ^ k)) := by simp
  let e : (Fin k → Fin n) ≃ Fin (n ^ k) := Fintype.equivOfCardEq hcard
  refine isomorphic_of_equiv e fun _ (y : Fin r → (Fin k → Fin n)) => ?_
  change (¬∀ i₁ i₂ : Fin r, e (y i₁) = e (y i₂)) ↔
    ∃ j : Fin k, ¬∀ i₁ i₂ : Fin r, y i₁ j = y i₂ j
  simp only [e.injective.eq_iff, funext_iff, not_forall]
  exact ⟨fun ⟨i₁, i₂, j, h⟩ => ⟨j, i₁, i₂, h⟩, fun ⟨j, i₁, i₂, h⟩ => ⟨i₁, i₂, j, h⟩⟩

/-- The $k$-fold Alice power of the Boolean $r$-ary Not-All-Equal structure $\mathbf{NAE}_2$ is
isomorphic to $\mathbf{NAE}_{2^k}$: $\mathbf{NAE}_2^{\to k} \cong \mathbf{NAE}_{2^k}$. -/
theorem alicePower_naeStructure_two_iso (r k : ℕ) :
    Isomorphic (alicePower k (naeStructure r 2)) (naeStructure r (2 ^ k)) :=
  alicePower_naeStructure_iso r k 2

alias example_AliceToBob_cliques := alicePower_completeGraph_iso

/-! ### Lemma 10 and Theorem 9: Every Bit Helps Alice -/

/-- Functoriality of the Alice power: if $\mathbf{X} \to \mathbf{Y}$, then
$\mathbf{X}^{\to k} \to \mathbf{Y}^{\to k}$. -/
theorem alicePower_homomorphic (k : ℕ) {σ : RelSignature} {X Y : RelStructure σ}
    (h : Homomorphic X Y) :
    Homomorphic (alicePower k X) (alicePower k Y) := by
  rcases h with ⟨f⟩
  exact ⟨alicePower_map k f⟩

alias lem_basic_alice := alicePower_homomorphic

/-- The Alice power preserves homomorphic equivalence: if $\mathbf{X}$ and $\mathbf{Y}$ are
homomorphically equivalent, then $\mathbf{X}^{\to k}$ and $\mathbf{Y}^{\to k}$ are homomorphically
equivalent. -/
theorem alicePower_homEquivalent (k : ℕ) {σ : RelSignature} {X Y : RelStructure σ}
    (h : HomEquivalent X Y) :
    HomEquivalent (alicePower k X) (alicePower k Y) :=
  ⟨alicePower_homomorphic k h.1, alicePower_homomorphic k h.2⟩

/-- For any core $\mathbf{C}$ of $\mathbf{Y}$, $\mathbf{Y}^{\to k}$ and $\mathbf{C}^{\to k}$ are
homomorphically equivalent and define the same CSP. -/
theorem alicePower_homEquivalent_of_isCoreOf (k : ℕ) {σ : RelSignature}
    {C Y : RelStructure σ} (h : IsCoreOf C Y) :
    HomEquivalent (alicePower k Y) (alicePower k C) ∧
      CSP (alicePower k Y) = CSP (alicePower k C) := by
  have heq := alicePower_homEquivalent k h.2.symm
  exact ⟨heq, CSP_eq_of_homEquivalent heq⟩

/-- Equivalence between $\mathrm{CSP}^{\to 2}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y})$ and
$\mathbf{Y}^{\to 2} \to \mathbf{Y}$. -/
theorem GameAB_two_eq_CSP_iff_homomorphic.{u, v} {σ : RelSignature.{v}}
    (Y : RelStructure.{u, v} σ) :
    (GameAB 2 Y : Set (RelStructure.{u, v} σ)) = CSP Y ↔ Homomorphic (alicePower 2 Y) Y := by
  rw [thm_algebraic_characterisation_alice_to_bob 2 Y]
  refine ⟨fun h => (Set.ext_iff.mp h (alicePower 2 Y)).mp (Homomorphic.refl _), fun h => ?_⟩
  exact Set.Subset.antisymm (CSP_mono h) (CSP_mono (homomorphic_to_alicePower 2 Y))

/-- For any homomorphically equivalent structures $\mathbf{C}$ and $\mathbf{Y}$,
$\mathbf{Y}^{\to 2} \to \mathbf{Y}$ holds if and only if
$\mathbf{C}^{\to 2} \to \mathbf{C}$. -/
theorem homomorphic_alicePower_two_iff_of_homEquivalent {σ : RelSignature}
    {C Y : RelStructure σ} (h : HomEquivalent C Y) :
    Homomorphic (alicePower 2 Y) Y ↔ Homomorphic (alicePower 2 C) C := by
  refine ⟨fun hY => ?_, fun hC => ?_⟩
  · exact ((alicePower_homomorphic 2 h.1).trans hY).trans h.2
  · exact ((alicePower_homomorphic 2 h.2).trans hC).trans h.1

/-- On a structure $\mathbf{C}$ with a subsingleton carrier ($|C| \le 1$), the first-coordinate
projection $\mathbf{C}^{\to 2} \to \mathbf{C}$ is a homomorphism. -/
theorem homomorphic_alicePower_two_of_subsingleton {σ : RelSignature} (C : RelStructure σ)
    [Subsingleton C.Carrier] :
    Homomorphic (alicePower 2 C) C := by
  refine ⟨⟨fun x => x 0, fun R x hx => ?_⟩⟩
  rcases hx with ⟨j, hj⟩
  have heq : (fun i => x i 0) = (fun i => x i j) :=
    funext fun i => Subsingleton.elim (x i 0) (x i j)
  change (fun i => x i 0) ∈ C.rel R
  rwa [heq]

/-- Step 1 in the proof of Theorem 9: if $\mathbf{C}$ is a core and $h : \mathbf{C}^{\to 2} \to
\mathbf{C}$ is a homomorphism, then every permutation $\pi \in \mathrm{Sym}(C)$ preserves all
relations of $\mathbf{C}$. -/
private lemma perm_map_rel_of_isCore_of_hom_alicePower_two {σ : RelSignature}
    {C : RelStructure σ} (hC : IsCore C) (h : Hom (alicePower 2 C) C)
    (π : Equiv.Perm C.Carrier) (R : σ.Symbol) (y : Fin (σ.arity R) → C.Carrier)
    (hy : y ∈ C.rel R) :
    (π ∘ y) ∈ C.rel R := by
  let ι : Hom C (alicePower 2 C) :=
    { toFun := fun c j => if j = 0 then c else π.symm c
      map_rel' := fun _ _ hx => ⟨0, hx⟩ }
  have hIso : IsIso (h.comp ι) := hC (h.comp ι)
  have hmem : (ι ∘ (π ∘ y)) ∈ (alicePower 2 C).rel R := by
    refine ⟨1, ?_⟩
    have heq : (fun i => (ι.toFun ∘ (π ∘ y)) i 1) = y := funext fun i => by
      change (if (1 : Fin 2) = 0 then π (y i) else π.symm (π (y i))) = y i
      simp
    change (fun i => (ι.toFun ∘ (π ∘ y)) i 1) ∈ C.rel R
    rwa [heq]
  have hcomp : ((h.comp ι) ∘ (π ∘ y)) ∈ C.rel R := h.map_rel R hmem
  exact (hIso.rel_iff R (π ∘ y)).mp hcomp

/-- Helper: given $z_1 \neq z_2$ and $b \neq d$ in a type $\alpha$, there exists a permutation
$\pi \in \mathrm{Sym}(\alpha)$ mapping $z_1 \mapsto b$ and $z_2 \mapsto d$. -/
private lemma exists_perm_map_pair {α : Type*}
    {z₁ z₂ b d : α} (hz : z₁ ≠ z₂) (hbd : b ≠ d) :
    ∃ π : Equiv.Perm α, π z₁ = b ∧ π z₂ = d := by
  classical
  let π₁ := Equiv.swap z₁ b
  let z₂' := π₁ z₂
  let π₂ := Equiv.swap z₂' d
  refine ⟨π₁.trans π₂, ?_, ?_⟩
  · have hz₂'_ne_b : z₂' ≠ b := by
      have hb : π₁ z₁ = b := Equiv.swap_apply_left z₁ b
      rw [← hb]
      exact π₁.injective.ne hz.symm
    simp only [Equiv.trans_apply, π₁, π₂, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hz₂'_ne_b.symm hbd
  · simp [π₁, π₂, z₂']

/-- Core direction of Theorem 9: if a finite core $\mathbf{C}$ admits a homomorphism
$h : \mathbf{C}^{\to 2} \to \mathbf{C}$, then $|C| \le 1$ (`Subsingleton C.Carrier`). -/
theorem subsingleton_of_isCore_of_hom_alicePower_two {σ : RelSignature}
    {C : RelStructure σ} [Finite C.Carrier] (hC : IsCore C)
    (h : Hom (alicePower 2 C) C) :
    Subsingleton C.Carrier := by
  classical
  cases nonempty_fintype C.Carrier
  by_contra hnot_sub
  rw [← not_nontrivial_iff_subsingleton, not_not] at hnot_sub
  obtain ⟨c₀⟩ : Nonempty C.Carrier := inferInstance
  -- Step 2: There is a relation R that is nonempty and contains no constant tuple.
  have hex_R : ∃ R : σ.Symbol, (C.rel R).Nonempty ∧
      ∀ c : C.Carrier, (fun _ => c) ∉ C.rel R := by
    by_contra hall
    push Not at hall
    have hconst_in : ∀ (R : σ.Symbol) (x : Fin (σ.arity R) → C.Carrier),
        x ∈ C.rel R → (fun _ => c₀) ∈ C.rel R := by
      intro R x hx
      obtain ⟨c, hc⟩ := hall R ⟨x, hx⟩
      have hswap := perm_map_rel_of_isCore_of_hom_alicePower_two hC h
        (Equiv.swap c c₀) R (fun _ => c) hc
      simpa [Function.comp_def] using hswap
    let constHom : Hom C C := ⟨fun _ => c₀, hconst_in⟩
    have hinj : Function.Injective constHom := (hC constHom).injective
    obtain ⟨a, b, hab⟩ := exists_pair_ne C.Carrier
    exact hab (hinj rfl)
  rcases hex_R with ⟨R, ⟨y₀, hy₀⟩, hno_const⟩
  -- Step 3: Pick y ∈ C.rel R minimizing the cardinality of its image.
  let P : ℕ → Prop := fun n => ∃ y ∈ C.rel R, (Finset.univ.image y).card = n
  have hEx : ∃ n, P n := ⟨(Finset.univ.image y₀).card, y₀, hy₀, rfl⟩
  let n₀ := Nat.find hEx
  obtain ⟨y, hy_rel, hy_card⟩ := Nat.find_spec hEx
  have htwo_le : 1 < (Finset.univ.image y).card := by
    by_contra hle
    push Not at hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hzero | hone
    · have hemp : IsEmpty (Fin (σ.arity R)) :=
        Finset.univ_eq_empty_iff.mp (Finset.image_eq_empty.mp (Finset.card_eq_zero.mp hzero))
      have heq : y = fun _ => c₀ := funext fun i => isEmptyElim i
      exact hno_const c₀ (heq ▸ hy_rel)
    · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hone
      have heq : y = fun _ => c := funext fun i => by
        have hi : y i ∈ ({c} : Finset C.Carrier) :=
          hc ▸ Finset.mem_image_of_mem y (Finset.mem_univ i)
        exact Finset.mem_singleton.mp hi
      exact hno_const c (heq ▸ hy_rel)
  obtain ⟨z₁, z₂, hz₁, hz₂, hz₁₂⟩ := Finset.one_lt_card_iff.mp htwo_le
  -- Step 4: Pigeonhole on h : (Fin 2 → C.Carrier) → C.Carrier.
  let hfun : (Fin 2 → C.Carrier) → C.Carrier := h.toFun
  have hcard_lt : Fintype.card C.Carrier < Fintype.card (Fin 2 → C.Carrier) := by
    have h1 : 1 < Fintype.card C.Carrier := Fintype.one_lt_card
    rw [Fintype.card_fun, Fintype.card_fin, sq]
    exact lt_mul_of_one_lt_left (Nat.zero_lt_of_lt h1) h1
  obtain ⟨u, v, huv_ne, huv_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt hfun hcard_lt
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp huv_ne
  let b := u j₀
  let d := v j₀
  -- Step 5: Permute y so that b and d appear in y_tilde.
  obtain ⟨π, hπ₁, hπ₂⟩ := exists_perm_map_pair hz₁₂ hj₀
  let y_tilde : Fin (σ.arity R) → C.Carrier := π ∘ y
  have hy_tilde_rel : y_tilde ∈ C.rel R :=
    perm_map_rel_of_isCore_of_hom_alicePower_two hC h π R y hy_rel
  have hy_tilde_img : Finset.univ.image y_tilde = (Finset.univ.image y).image π := by
    rw [Finset.image_image]
  have hy_tilde_card : (Finset.univ.image y_tilde).card = n₀ := by
    rw [hy_tilde_img, Finset.card_image_of_injective _ π.injective, hy_card]
  have hb_mem : b ∈ Finset.univ.image y_tilde := by
    rw [hy_tilde_img]
    exact Finset.mem_image.mpr ⟨z₁, hz₁, hπ₁⟩
  have hd_mem : d ∈ Finset.univ.image y_tilde := by
    rw [hy_tilde_img]
    exact Finset.mem_image.mpr ⟨z₂, hz₂, hπ₂⟩
  -- Step 6: Build y' ∈ (alicePower 2 C).rel R collapsing b and d under h.
  let y' : Fin (σ.arity R) → (Fin 2 → C.Carrier) := fun i =>
    if y_tilde i = b then u else if y_tilde i = d then v else fun _ => y_tilde i
  have hy'_rel : y' ∈ (alicePower 2 C).rel R := by
    refine ⟨j₀, ?_⟩
    have heq : (fun i => y' i j₀) = y_tilde := funext fun i => by
      dsimp [y']
      split_ifs with h₁ h₂
      · exact h₁.symm
      · exact h₂.symm
      · rfl
    rwa [heq]
  have hhy'_rel : (h ∘ y') ∈ C.rel R := h.map_rel R hy'_rel
  let g : C.Carrier → C.Carrier := fun c =>
    if c = b then hfun u else if c = d then hfun v else hfun (fun _ => c)
  have hhy'_eq : (h ∘ y') = g ∘ y_tilde := funext fun i => by
    change hfun (if y_tilde i = b then u else if y_tilde i = d then v else fun _ => y_tilde i) =
      if y_tilde i = b then hfun u else if y_tilde i = d then hfun v else hfun (fun _ => y_tilde i)
    split_ifs <;> rfl
  let S := Finset.univ.image y_tilde
  have himg_sub : Finset.univ.image (h ∘ y') ⊆ (S.erase d).image g := by
    rw [hhy'_eq, ← Finset.image_image]
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, hxS, rfl⟩
    by_cases hxd : x = d
    · subst hxd
      have hgd_eq : g d = g b := by simp [g, b, d, hj₀.symm, huv_eq]
      rw [hgd_eq]
      exact Finset.mem_image_of_mem g (Finset.mem_erase.mpr ⟨hj₀, hb_mem⟩)
    · exact Finset.mem_image_of_mem g (Finset.mem_erase.mpr ⟨hxd, hxS⟩)
  have hlt : (Finset.univ.image (h ∘ y')).card < n₀ := by
    calc
      (Finset.univ.image (h ∘ y')).card ≤ ((S.erase d).image g).card :=
        Finset.card_le_card himg_sub
      _ ≤ (S.erase d).card := Finset.card_image_le
      _ < S.card := Finset.card_erase_lt_of_mem hd_mem
      _ = n₀ := hy_tilde_card
  exact Nat.find_min hEx hlt ⟨h ∘ y', hhy'_rel, rfl⟩

/-- One bit of Alice-to-Bob communication gives no advantage
($\mathrm{CSP}^{\to 2}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y})$) if and only if the core
$\mathbf{C}$ of $\mathbf{Y}$ has domain size at most $1$. -/
theorem thm_everybithelps.{u, v} {σ : RelSignature.{v}} (Y C : RelStructure.{u, v} σ)
    [Fintype C.Carrier] (hC : IsCoreOf C Y) :
    (GameAB 2 Y : Set (RelStructure.{u, v} σ)) = CSP Y ↔ Fintype.card C.Carrier ≤ 1 := by
  rw [GameAB_two_eq_CSP_iff_homomorphic Y,
    homomorphic_alicePower_two_iff_of_homEquivalent hC.2,
    Fintype.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨h⟩ => subsingleton_of_isCore_of_hom_alicePower_two hC.1 h,
    fun _ => homomorphic_alicePower_two_of_subsingleton C⟩

/-! ## Section 2.4 & 3.2: Bob-to-Alice Communication Power $\mathbf{Y}^{\leftarrow k}$ -/

/-! ### Example 4: $\mathbf{K}_2$ versus $\mathbf{D}_2$ under Communication -/

/-- No finite amount of Bob-to-Alice communication allows winning the $\mathbf{K}_2, \mathbf{D}_2$
game: for every $k \in \mathbb{N}$, $\mathbf{K}_2 \not\to \mathbf{D}_2^{\leftarrow k}$. -/
theorem not_homomorphic_completeGraph_two_bobPower_directedEdge (k : ℕ) :
    ¬ Homomorphic (completeGraph 2) (bobPower k directedEdge) := by
  rintro ⟨f⟩
  let f' : Fin 2 → Fin k × Fin 2 := f
  have h01 : (![0, 1] : Fin 2 → Fin 2) ∈ (completeGraph 2).rel () := by
    change (0 : Fin 2) ≠ 1; decide
  have h10 : (![1, 0] : Fin 2 → Fin 2) ∈ (completeGraph 2).rel () := by
    change (1 : Fin 2) ≠ 0; decide
  obtain ⟨z, hz, hcons₁⟩ := f.map_rel () h01 (f' 0).1
  obtain ⟨w, hw, hcons₂⟩ := f.map_rel () h10 (f' 0).1
  have hf0_zero : (f' 0).2 = 0 := (hcons₁ (0 : Fin 2) rfl).trans hz.1
  have hf0_one : (f' 0).2 = 1 := (hcons₂ (1 : Fin 2) rfl).trans hw.2
  exact absurd (hf0_zero.symm.trans hf0_one) (by decide)

/-- For every $k \in \mathbb{N}$,
$\mathbf{K}_2 \notin \mathrm{CSP}^{\leftarrow k}(\mathbf{D}_2)$. -/
theorem completeGraph_two_not_mem_GameBA_directedEdge (k : ℕ) :
    completeGraph 2 ∉ GameBA k directedEdge := by
  rw [mem_GameBA_iff, bobToAliceStrategy_iff_homomorphic_bobPower]
  exact not_homomorphic_completeGraph_two_bobPower_directedEdge k

/-- By contrast, $1$ bit ($k = 2$) of Alice-to-Bob communication suffices for the
$\mathbf{K}_2, \mathbf{D}_2$ game: $\mathbf{K}_2 \to \mathbf{D}_2^{\to 2}$. -/
theorem homomorphic_completeGraph_two_alicePower_two_directedEdge :
    Homomorphic (completeGraph 2) (alicePower 2 directedEdge) := by
  refine ⟨⟨fun (v : Fin 2) (j : Fin 2) => (v + j : Fin 2),
    fun _ (x : Fin 2 → Fin 2) (hx : x 0 ≠ x 1) => ?_⟩⟩
  change ∃ j : Fin 2, x 0 + j = 0 ∧ x 1 + j = 1
  revert x hx
  decide

/-- With $1$ bit ($k = 2$) of Alice-to-Bob communication,
$\mathbf{K}_2 \in \mathrm{CSP}^{\to 2}(\mathbf{D}_2)$. -/
theorem completeGraph_two_mem_GameAB_two_directedEdge :
    completeGraph 2 ∈ GameAB 2 directedEdge := by
  rw [thm_algebraic_characterisation_alice_to_bob, mem_CSP_iff]
  exact homomorphic_completeGraph_two_alicePower_two_directedEdge

alias example_K2_vs_D2 := not_homomorphic_completeGraph_two_bobPower_directedEdge

/-! ### Theorem 12 & Monotonicity of Bob-to-Alice Games -/

/-- Algebraic characterization of Bob-to-Alice communication games: for every $\sigma$-structure
$\mathbf{Y}$ and every $k \in \mathbb{N}$,
$\mathrm{CSP}^{\leftarrow k}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y}^{\leftarrow k})$. -/
theorem thm_algebraic_characterisation_bob_to_alice (k : ℕ)
    {σ : RelSignature} (Y : RelStructure σ) :
    GameBA k Y = CSP (bobPower k Y) := by
  ext X
  exact bobToAliceStrategy_iff_homomorphic_bobPower k X Y

alias GameBA_eq_CSP_bobPower := thm_algebraic_characterisation_bob_to_alice

/-- The $1$-fold Bob power $\mathbf{Y}^{\leftarrow 1}$ is isomorphic to $\mathbf{Y}$. -/
theorem bobPower_one_iso {σ : RelSignature} (Y : RelStructure σ) :
    Isomorphic (bobPower 1 Y) Y := by
  let e : (bobPower 1 Y).Carrier ≃ Y.Carrier :=
    { toFun := Prod.snd
      invFun := fun y => (0, y)
      left_inv := fun ⟨s, _⟩ => Prod.ext (Subsingleton.elim 0 s) rfl
      right_inv := fun _ => rfl }
  refine isomorphic_of_equiv e fun R x => ?_
  change (e ∘ x) ∈ Y.rel R ↔
    ∀ s : Fin 1, ∃ y ∈ Y.rel R, ∀ j : Fin (σ.arity R), (x j).1 = s → (x j).2 = y j
  simp only [Unique.forall_iff]
  refine ⟨fun hx => ⟨e ∘ x, hx, fun _ _ => rfl⟩, fun ⟨y, hy, hcons⟩ => ?_⟩
  have heq : (e ∘ x) = y := funext fun j => hcons j (Subsingleton.elim _ _)
  rwa [heq]

/-- With $k = 1$ possible message ($0$ bits of communication), the Bob-to-Alice game coincides
with the standard constraint satisfaction problem:
$\mathrm{CSP}^{\leftarrow 1}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y})$. -/
theorem GameBA_one_eq_CSP {σ : RelSignature} (Y : RelStructure σ) :
    GameBA 1 Y = CSP Y := by
  rw [thm_algebraic_characterisation_bob_to_alice]
  exact CSP_eq_of_homEquivalent (bobPower_one_iso Y).homEquivalent

/-- Canonical embedding homomorphism $\mathbf{Y}^{\leftarrow k_1} \to \mathbf{Y}^{\leftarrow k_2}$
for $1 \le k_1 \le k_2$ sending $(s, y) \mapsto (s, y)$. -/
def bobPower_castLE_hom {k₁ k₂ : ℕ} [NeZero k₁] (h : k₁ ≤ k₂)
    {σ : RelSignature} (Y : RelStructure σ) :
    Hom (bobPower k₁ Y) (bobPower k₂ Y) where
  toFun p := (Fin.castLE h p.1, p.2)
  map_rel' R x hx s₂ := by
    by_cases hs₂ : s₂.1 < k₁
    · obtain ⟨y, hy, hcons⟩ := hx ⟨s₂.1, hs₂⟩
      refine ⟨y, hy, fun j hj => hcons j ?_⟩
      have hval : (x j).1.1 = s₂.1 := congr_arg Fin.val hj
      exact Fin.ext hval
    · obtain ⟨y, hy, _⟩ := hx ⟨0, NeZero.pos k₁⟩
      refine ⟨y, hy, fun j hj => ?_⟩
      have hlt : s₂.1 < k₁ := by
        have hval : (x j).1.1 = s₂.1 := congr_arg Fin.val hj
        rw [← hval]
        exact (x j).1.2
      exact (hs₂ hlt).elim

/-- Monotonicity of Bob powers: for $1 \le k_1 \le k_2$,
$\mathbf{Y}^{\leftarrow k_1} \to \mathbf{Y}^{\leftarrow k_2}$. -/
theorem bobPower_mono {k₁ k₂ : ℕ} [NeZero k₁] (h : k₁ ≤ k₂)
    {σ : RelSignature} (Y : RelStructure σ) :
    Homomorphic (bobPower k₁ Y) (bobPower k₂ Y) :=
  ⟨bobPower_castLE_hom h Y⟩

/-- Every $\sigma$-structure $\mathbf{Y}$ maps homomorphically to $\mathbf{Y}^{\leftarrow k}$ for
$k \ge 1$. -/
theorem homomorphic_to_bobPower (k : ℕ) [NeZero k] {σ : RelSignature} (Y : RelStructure σ) :
    Homomorphic Y (bobPower k Y) :=
  ⟨hom_to_bobPower k Y⟩

/-- Monotonicity of Bob-to-Alice games: for $1 \le k_1 \le k_2$,
$\mathrm{CSP}^{\leftarrow k_1}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\leftarrow k_2}(\mathbf{Y})$. -/
theorem GameBA_mono {k₁ k₂ : ℕ} [NeZero k₁] (h : k₁ ≤ k₂)
    {σ : RelSignature} (Y : RelStructure σ) :
    GameBA k₁ Y ⊆ GameBA k₂ Y := by
  rw [thm_algebraic_characterisation_bob_to_alice k₁ Y,
    thm_algebraic_characterisation_bob_to_alice k₂ Y]
  exact CSP_mono (bobPower_mono h Y)

/-- For every $k \ge 1$,
$\mathrm{CSP}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\leftarrow k}(\mathbf{Y})$. -/
theorem CSP_subset_GameBA (k : ℕ) [NeZero k] {σ : RelSignature} (Y : RelStructure σ) :
    CSP Y ⊆ GameBA k Y := by
  rw [← GameBA_one_eq_CSP Y]
  exact GameBA_mono (NeZero.pos k) Y

/-! ### Example 13: Bob Powers of Cliques, NAE, Rainbow, and Directed Edge -/

/-- The $k$-fold Bob power of the $n$-clique $\mathbf{K}_n$ ($n \ge 2$) is isomorphic to
$\mathbf{K}_{n k}$: $\mathbf{K}_n^{\leftarrow k} \cong \mathbf{K}_{n k}$. -/
theorem bobPower_completeGraph_iso {k n : ℕ} (hn : 2 ≤ n) :
    Isomorphic (bobPower k (completeGraph n)) (completeGraph (n * k)) := by
  let e : Fin k × Fin n ≃ Fin (n * k) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm k n))
  refine isomorphic_of_equiv e fun _ (x : Fin 2 → Fin k × Fin n) => ?_
  change e (x 0) ≠ e (x 1) ↔
    ∀ s : Fin k, ∃ y : Fin 2 → Fin n, y 0 ≠ y 1 ∧ ∀ j : Fin 2, (x j).1 = s → (x j).2 = y j
  rw [e.injective.ne_iff]
  refine ⟨fun hne s => ?_, fun h hx => ?_⟩
  · let u₀ : Fin n := ⟨0, by omega⟩
    let u₁ : Fin n := ⟨1, by omega⟩
    have hu₀₁ : u₀ ≠ u₁ := by simp [u₀, u₁, Fin.ext_iff]
    by_cases h0 : (x 0).1 = s <;> by_cases h1 : (x 1).1 = s
    · refine ⟨![(x 0).2, (x 1).2], ?_, fun j _ => by fin_cases j <;> rfl⟩
      intro hval
      exact hne (Prod.ext (h0.trans h1.symm) hval)
    · by_cases h_eq : (x 0).2 = u₀
      · refine ⟨![(x 0).2, u₁], h_eq ▸ hu₀₁, fun j hj => ?_⟩
        fin_cases j
        · rfl
        · exact (h1 hj).elim
      · refine ⟨![(x 0).2, u₀], h_eq, fun j hj => ?_⟩
        fin_cases j
        · rfl
        · exact (h1 hj).elim
    · by_cases h_eq : (x 1).2 = u₀
      · refine ⟨![u₁, (x 1).2], (h_eq ▸ hu₀₁).symm, fun j hj => ?_⟩
        fin_cases j
        · exact (h0 hj).elim
        · rfl
      · refine ⟨![u₀, (x 1).2], Ne.symm h_eq, fun j hj => ?_⟩
        fin_cases j
        · exact (h0 hj).elim
        · rfl
    · refine ⟨![u₀, u₁], hu₀₁, fun j hj => ?_⟩
      fin_cases j
      · exact (h0 hj).elim
      · exact (h1 hj).elim
  · obtain ⟨y, hy, hcons⟩ := h (x 0).1
    have hy0 : (x 0).2 = y 0 := hcons 0 rfl
    have hy1 : (x 1).2 = y 1 := hcons 1 (congr_arg Prod.fst hx.symm)
    exact hy (hy0.symm.trans ((congr_arg Prod.snd hx).trans hy1))

/-- The $k$-fold Bob power of the Boolean $r$-ary Not-All-Equal structure $\mathbf{NAE}_2$
($r \ge 2$) is isomorphic to $\mathbf{NAE}_{2 k}$:
$\mathbf{NAE}_2^{\leftarrow k} \cong \mathbf{NAE}_{2 k}$. -/
theorem bobPower_naeStructure_two_iso {r k : ℕ} (hr : 2 ≤ r) :
    Isomorphic (bobPower k (naeStructure r 2)) (naeStructure r (2 * k)) := by
  let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))
  refine isomorphic_of_equiv e fun _ (x : Fin r → Fin k × Fin 2) => ?_
  change (¬∀ i₁ i₂ : Fin r, e (x i₁) = e (x i₂)) ↔
    ∀ s : Fin k, ∃ y : Fin r → Fin 2,
      (¬∀ i₁ i₂ : Fin r, y i₁ = y i₂) ∧ ∀ j : Fin r, (x j).1 = s → (x j).2 = y j
  simp only [e.injective.eq_iff]
  refine ⟨fun hnot s => ?_, fun h hall => ?_⟩
  · by_cases hall_s : ∀ j : Fin r, (x j).1 = s
    · refine ⟨fun j => (x j).2, ?_, fun _ _ => rfl⟩
      intro hconst
      apply hnot
      intro i₁ i₂
      exact Prod.ext ((hall_s i₁).trans (hall_s i₂).symm) (hconst i₁ i₂)
    · push Not at hall_s
      rcases hall_s with ⟨j₀, hj₀⟩
      let j₁ : Fin r := if j₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hj₁₀ : j₁ ≠ j₀ := by
        dsimp [j₁]
        split_ifs with h0
        · intro heq; have : (1 : ℕ) = 0 := (congr_arg Fin.val heq).trans h0; omega
        · intro heq; exact h0 (congr_arg Fin.val heq).symm
      let c : Fin 2 := if (x j₁).1 = s then (x j₁).2 else 0
      let y : Fin r → Fin 2 := fun j =>
        if (x j).1 = s then (x j).2 else if j = j₀ then c + 1 else c
      refine ⟨y, ?_, fun j hj => ?_⟩
      · intro hconst
        have hy₁ : y j₁ = c := by
          dsimp [y, c]
          by_cases hs₁ : (x j₁).1 = s <;> simp [hs₁, hj₁₀]
        have hy₀ : y j₀ = c + 1 := by
          dsimp [y]
          rw [ite_eq_right_iff.mpr fun hs₀ => (hj₀ hs₀).elim,
            ite_eq_left_iff.mpr fun hne => (hne rfl).elim]
        have hcc : c = c + 1 := hy₁.symm.trans ((hconst j₁ j₀).trans hy₀)
        have hne_add : ∀ a : Fin 2, a ≠ a + 1 := by decide
        exact hne_add c hcc
      · dsimp [y]
        exact (ite_eq_left_iff.mpr fun hnot_s => (hnot_s hj).elim).symm
  · let i₀ : Fin r := ⟨0, by omega⟩
    obtain ⟨y, hy, hcons⟩ := h (x i₀).1
    apply hy
    intro i₁ i₂
    have h₁ : (x i₁).2 = y i₁ := hcons i₁ (congr_arg Prod.fst (hall i₁ i₀))
    have h₂ : (x i₂).2 = y i₂ := hcons i₂ (congr_arg Prod.fst (hall i₂ i₀))
    exact h₁.symm.trans ((congr_arg Prod.snd (hall i₁ i₂)).trans h₂)

/-- Finite decidable extension lemma for ternary Rainbow $\mathbf{RB}_3$: any injective partial
assignment on a subset of $\mathrm{Fin}\, 3 \to \mathrm{Fin}\, 3$ extends to an injective map
$\mathrm{Fin}\, 3 \to \mathrm{Fin}\, 3$. -/
private lemma exists_injective_fin3_ext (b : Fin 3 → Bool) (v : Fin 3 → Fin 3)
    (h : ∀ i₁ i₂ : Fin 3, b i₁ = true → b i₂ = true → v i₁ = v i₂ → i₁ = i₂) :
    ∃ y : Fin 3 → Fin 3, Function.Injective y ∧ ∀ j : Fin 3, b j = true → v j = y j := by
   revert b v h
   decide

/-- The $k$-fold Bob power of the ternary Rainbow structure $\mathbf{RB}_3$ is isomorphic to
$\mathbf{RB}_{3 k}$: $\mathbf{RB}_3^{\leftarrow k} \cong \mathbf{RB}_{3 k}$. -/
theorem bobPower_rainbowStructure_three_iso (k : ℕ) :
    Isomorphic (bobPower k (rainbowStructure 3 3)) (rainbowStructure 3 (3 * k)) := by
  let e : Fin k × Fin 3 ≃ Fin (3 * k) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm k 3))
  refine isomorphic_of_equiv e fun _ (x : Fin 3 → Fin k × Fin 3) => ?_
  change Function.Injective (e ∘ x) ↔
    ∀ s : Fin k, ∃ y : Fin 3 → Fin 3,
      Function.Injective y ∧ ∀ j : Fin 3, (x j).1 = s → (x j).2 = y j
  rw [e.comp_injective]
  refine ⟨fun hinj s => ?_, fun h i₁ i₂ hEq => ?_⟩
  · obtain ⟨y, hy, hcons⟩ := exists_injective_fin3_ext (fun j => decide ((x j).1 = s))
      (fun j => (x j).2) (fun i₁ i₂ h₁ h₂ hv => hinj (Prod.ext
        ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂).symm) hv))
    exact ⟨y, hy, fun j hj => hcons j (decide_eq_true hj)⟩
  · obtain ⟨y, hy, hcons⟩ := h (x i₁).1
    have hy₁ : (x i₁).2 = y i₁ := hcons i₁ rfl
    have hy₂ : (x i₂).2 = y i₂ := hcons i₂ (congr_arg Prod.fst hEq.symm)
    exact hy (hy₁.symm.trans ((congr_arg Prod.snd hEq).trans hy₂))

alias example_BobToAlice_cliques_nae_rb := bobPower_completeGraph_iso

/-- For every $k \ge 1$, the $k$-fold Bob power of the single directed edge $\mathbf{D}_2$ is
homomorphically equivalent to $\mathbf{D}_2$:
$\mathbf{D}_2^{\leftarrow k} \leftrightarrow \mathbf{D}_2$. -/
theorem bobPower_directedEdge_homEquivalent (k : ℕ) [NeZero k] :
    HomEquivalent (bobPower k directedEdge) directedEdge := by
  refine ⟨⟨⟨Prod.snd, fun _ x hx => ?_⟩⟩, homomorphic_to_bobPower k directedEdge⟩
  obtain ⟨y₀, hy₀, hcons₀⟩ := hx (x 0).1
  obtain ⟨y₁, hy₁, hcons₁⟩ := hx (x 1).1
  exact ⟨(hcons₀ 0 rfl).trans hy₀.1, (hcons₁ 1 rfl).trans hy₁.2⟩

/-! ### Lemma 35, Theorem 14, and Corollary 15: When One Bit Helps Bob -/

/-- Functoriality of the Bob power: if $\mathbf{X} \to \mathbf{Y}$, then
$\mathbf{X}^{\leftarrow k} \to \mathbf{Y}^{\leftarrow k}$. -/
theorem bobPower_homomorphic (k : ℕ) {σ : RelSignature} {X Y : RelStructure σ}
    (h : Homomorphic X Y) :
    Homomorphic (bobPower k X) (bobPower k Y) := by
  rcases h with ⟨f⟩
  exact ⟨bobPower_map k f⟩

alias lem_basic_bob := bobPower_homomorphic

/-- The Bob power preserves homomorphic equivalence: if $\mathbf{X}$ and $\mathbf{Y}$ are
homomorphically equivalent, then $\mathbf{X}^{\leftarrow k}$ and $\mathbf{Y}^{\leftarrow k}$ are
homomorphically equivalent. -/
theorem bobPower_homEquivalent (k : ℕ) {σ : RelSignature} {X Y : RelStructure σ}
    (h : HomEquivalent X Y) :
    HomEquivalent (bobPower k X) (bobPower k Y) :=
  ⟨bobPower_homomorphic k h.1, bobPower_homomorphic k h.2⟩

/-- For any core $\mathbf{C}$ of $\mathbf{Y}$, $\mathbf{Y}^{\leftarrow k}$ and
$\mathbf{C}^{\leftarrow k}$ are homomorphically equivalent and define the same CSP. -/
theorem bobPower_homEquivalent_of_isCoreOf (k : ℕ) {σ : RelSignature}
    {C Y : RelStructure σ} (h : IsCoreOf C Y) :
    HomEquivalent (bobPower k Y) (bobPower k C) ∧
      CSP (bobPower k Y) = CSP (bobPower k C) := by
  have heq := bobPower_homEquivalent k h.2.symm
  exact ⟨heq, CSP_eq_of_homEquivalent heq⟩

/-- A relation $S \subseteq D^r$ is a Cartesian product relation if there exist unary subsets
$P_0, \dots, P_{r-1} \subseteq D$ such that $S = \prod_{i=0}^{r-1} P_i$. -/
@[expose] def IsCartesianProductRelation {D : Type*} {r : ℕ} (S : Set (Fin r → D)) : Prop :=
  ∃ P : Fin r → Set D, S = {y | ∀ i, y i ∈ P i}

lemma isCartesianProductRelation_def {D : Type*} {r : ℕ} (S : Set (Fin r → D)) :
    IsCartesianProductRelation S = ∃ P : Fin r → Set D, S = {y | ∀ i, y i ∈ P i} := rfl

/-- Characterization of Cartesian product relations in terms of coordinate projections:
$S = \prod_{i=0}^{r-1} \pi_i(S)$. -/
theorem isCartesianProductRelation_iff {D : Type*} {r : ℕ} (S : Set (Fin r → D)) :
    IsCartesianProductRelation S ↔ S = {y | ∀ i : Fin r, ∃ z ∈ S, z i = y i} := by
  refine ⟨?_, fun h => ⟨fun i => {d | ∃ z ∈ S, z i = d}, h⟩⟩
  rintro ⟨P, rfl⟩
  ext y
  refine ⟨fun hy i => ⟨y, hy, rfl⟩, fun h i => ?_⟩
  rcases h i with ⟨z, hz, hzi⟩
  rw [← hzi]
  exact hz i

/-- A $\sigma$-structure $\mathbf{C}$ has Cartesian product relations if every relation
$R^{\mathbf{C}}$ ($R \in \sigma$) is a Cartesian product of subsets of $C$. -/
@[expose] def HasCartesianProductRelations {σ : RelSignature} (C : RelStructure σ) : Prop :=
  ∀ R : σ.Symbol, IsCartesianProductRelation (C.rel R)

@[simp, grind =]
lemma hasCartesianProductRelations_iff {σ : RelSignature} (C : RelStructure σ) :
    HasCartesianProductRelations C ↔ ∀ R : σ.Symbol, IsCartesianProductRelation (C.rel R) :=
  Iff.rfl

/-- Equivalence between $\mathrm{CSP}^{\leftarrow 2}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y})$ and
$\mathbf{Y}^{\leftarrow 2} \to \mathbf{Y}$. -/
theorem GameBA_two_eq_CSP_iff_homomorphic.{u, v} {σ : RelSignature.{v}}
    (Y : RelStructure.{u, v} σ) :
    (GameBA 2 Y : Set (RelStructure.{u, v} σ)) = CSP Y ↔ Homomorphic (bobPower 2 Y) Y := by
  rw [thm_algebraic_characterisation_bob_to_alice 2 Y]
  refine ⟨fun h => (Set.ext_iff.mp h (bobPower 2 Y)).mp (Homomorphic.refl _), fun h => ?_⟩
  exact Set.Subset.antisymm (CSP_mono h) (CSP_mono (homomorphic_to_bobPower 2 Y))

/-- For any homomorphically equivalent structures $\mathbf{C}$ and $\mathbf{Y}$,
$\mathbf{Y}^{\leftarrow 2} \to \mathbf{Y}$ holds if and only if
$\mathbf{C}^{\leftarrow 2} \to \mathbf{C}$. -/
theorem homomorphic_bobPower_two_iff_of_homEquivalent {σ : RelSignature}
    {C Y : RelStructure σ} (h : HomEquivalent C Y) :
    Homomorphic (bobPower 2 Y) Y ↔ Homomorphic (bobPower 2 C) C := by
  refine ⟨fun hY => ?_, fun hC => ?_⟩
  · exact ((bobPower_homomorphic 2 h.1).trans hY).trans h.2
  · exact ((bobPower_homomorphic 2 h.2).trans hC).trans h.1

/-- If every relation of $\mathbf{C}$ is a Cartesian product, then the second projection
$(s, y) \mapsto y$ is a homomorphism $\mathbf{C}^{\leftarrow 2} \to \mathbf{C}$. -/
theorem homomorphic_bobPower_two_of_hasCartesianProductRelations {σ : RelSignature}
    {C : RelStructure σ} (hcart : HasCartesianProductRelations C) :
    Homomorphic (bobPower 2 C) C := by
  refine ⟨⟨Prod.snd, fun R x hx => ?_⟩⟩
  rw [(isCartesianProductRelation_iff (C.rel R)).mp (hcart R)]
  intro i
  obtain ⟨z, hz, hcons⟩ := hx (x i).1
  exact ⟨z, hz, (hcons i rfl).symm⟩

/-- Core direction of Theorem 14: if a core $\mathbf{C}$ (with positive relation arities) admits a
homomorphism $h : \mathbf{C}^{\leftarrow 2} \to \mathbf{C}$, then every relation in $\mathbf{C}$
is a Cartesian product of subsets of $C$. -/
theorem hasCartesianProductRelations_of_isCore_of_hom_bobPower_two {σ : RelSignature}
    {C : RelStructure σ} [∀ R : σ.Symbol, NeZero (σ.arity R)] (hC : IsCore C)
    (h : Hom (bobPower 2 C) C) :
    HasCartesianProductRelations C := by
  -- For each s ∈ Fin 2, h_s(y) = h(s, y) is an endomorphism of the core C, hence an automorphism.
  let h₀ : Hom C C :=
    { toFun := fun y => h (0, y)
      map_rel' := fun R x hx => h.map_rel R fun _ => ⟨x, hx, fun _ _ => rfl⟩ }
  let h₁ : Hom C C :=
    { toFun := fun y => h (1, y)
      map_rel' := fun R x hx => h.map_rel R fun _ => ⟨x, hx, fun _ _ => rfl⟩ }
  obtain ⟨g₀, _, hg₀⟩ := hC h₀
  obtain ⟨g₁, _, hg₁⟩ := hC h₁
  have hh₀g₀ : ∀ c : C.Carrier, h (0, g₀ c) = c :=
    fun c => congr_fun (congr_arg Hom.toFun hg₀) c
  have hh₁g₁ : ∀ c : C.Carrier, h (1, g₁ c) = c :=
    fun c => congr_fun (congr_arg Hom.toFun hg₁) c
  intro R
  rw [isCartesianProductRelation_iff]
  refine Set.Subset.antisymm (fun y hy i => ⟨y, hy, rfl⟩) fun y hy => ?_
  -- Induction on m : ℕ (1 ≤ m ≤ ar(R)): y agrees with some tuple in C.rel R on indices < m.
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ σ.arity R →
      ∃ z ∈ C.rel R, ∀ j : Fin (σ.arity R), j.1 < m → z j = y j := by
    intro m
    induction m with
    | zero => intro h1; omega
    | succ m ih =>
      intro _ hm_le
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · obtain ⟨z, hz, hz0⟩ := hy ⟨0, NeZero.pos (σ.arity R)⟩
        refine ⟨z, hz, fun j hj => ?_⟩
        have hj0 : j = ⟨0, NeZero.pos (σ.arity R)⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
        rwa [hj0]
      · obtain ⟨z₁, hz₁, hcons₁⟩ := ih hm_pos (Nat.le_of_succ_le hm_le)
        let i_m : Fin (σ.arity R) := ⟨m, hm_le⟩
        obtain ⟨z₂, hz₂, hz₂_m⟩ := hy i_m
        let a : Fin (σ.arity R) → Fin 2 × C.Carrier := fun j =>
          if j.1 < m then (0, g₀ (z₁ j)) else (1, g₁ (z₂ j))
        have ha : a ∈ (bobPower 2 C).rel R := by
          intro s
          fin_cases s
          · refine ⟨g₀ ∘ z₁, g₀.map_rel R hz₁, fun j hj => ?_⟩
            dsimp [a] at hj ⊢
            split_ifs at hj ⊢ with hlt
            · rfl
            · dsimp at hj
              exact absurd hj (by decide)
          · refine ⟨g₁ ∘ z₂, g₁.map_rel R hz₂, fun j hj => ?_⟩
            dsimp [a] at hj ⊢
            split_ifs at hj ⊢ with hlt
            · dsimp at hj
              exact absurd hj (by decide)
            · rfl
        refine ⟨h ∘ a, h.map_rel R ha, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · have haj : a j = (0, g₀ (z₁ j)) :=
            ite_eq_left_iff.mpr fun hnot => (hnot hlt).elim
          change h (a j) = y j
          rw [haj, hh₀g₀, hcons₁ j hlt]
        · have hjm : j = i_m := Fin.ext heq
          subst hjm
          have hai : a i_m = (1, g₁ (z₂ i_m)) :=
            ite_eq_right_iff.mpr fun hlt => (Nat.lt_irrefl m hlt).elim
          change h (a i_m) = y i_m
          rw [hai, hh₁g₁, hz₂_m]
  obtain ⟨z, hz, hall⟩ := hind (σ.arity R) (NeZero.pos (σ.arity R)) le_rfl
  have heq : z = y := funext fun j => hall j j.2
  rwa [← heq]

/-- One bit of Bob-to-Alice communication gives no advantage
($\mathrm{CSP}^{\leftarrow 2}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y})$) if and only if every relation
in the core $\mathbf{C}$ of $\mathbf{Y}$ is a Cartesian product of subsets of its domain. -/
theorem thm_whenbithelpsbob.{u, v} {σ : RelSignature.{v}} [∀ R : σ.Symbol, NeZero (σ.arity R)]
    (Y C : RelStructure.{u, v} σ) (hC : IsCoreOf C Y) :
    (GameBA 2 Y : Set (RelStructure.{u, v} σ)) = CSP Y ↔ HasCartesianProductRelations C := by
  rw [GameBA_two_eq_CSP_iff_homomorphic Y,
    homomorphic_bobPower_two_iff_of_homEquivalent hC.2]
  refine ⟨fun ⟨h⟩ => hasCartesianProductRelations_of_isCore_of_hom_bobPower_two hC.1 h,
    homomorphic_bobPower_two_of_hasCartesianProductRelations⟩

/-- Every structure on a subsingleton domain ($|C| \le 1$) has Cartesian product relations. -/
theorem hasCartesianProductRelations_of_subsingleton {σ : RelSignature}
    [∀ R : σ.Symbol, NeZero (σ.arity R)] (C : RelStructure σ) [Subsingleton C.Carrier] :
    HasCartesianProductRelations C := by
  intro R
  rw [isCartesianProductRelation_iff]
  refine Set.Subset.antisymm (fun y hy i => ⟨y, hy, rfl⟩) fun y hy => ?_
  obtain ⟨z, hz, _⟩ := hy ⟨0, NeZero.pos (σ.arity R)⟩
  have heq : y = z := funext fun i => Subsingleton.elim (y i) (z i)
  rwa [heq]

/-- Combinatorial step toward Corollary 15 (`cor_communication_helps`,
`cor_communication_helps_of_not_inP_core`): if the core $\mathbf{C}$ of a finite structure
$\mathbf{Y}$ does not have all Cartesian product relations, then $1$ bit of communication in
either direction gives a strict advantage:
$\mathrm{CSP}(\mathbf{Y}) \subsetneq \mathrm{CSP}^{\to 2}(\mathbf{Y})$ and
$\mathrm{CSP}(\mathbf{Y}) \subsetneq \mathrm{CSP}^{\leftarrow 2}(\mathbf{Y})$. Combined with
`inP_finCSPLanguage_of_hasCartesianProductRelations`, this yields Corollary 15 whenever
$\mathrm{CSP}(\mathbf{Y}) \notin \mathrm{P}$. -/
theorem cor_communication_helps_of_not_cartesian.{u, v} {σ : RelSignature.{v}}
    [∀ R : σ.Symbol, NeZero (σ.arity R)] (Y C : RelStructure.{u, v} σ)
    [Finite C.Carrier] (hC : IsCoreOf C Y)
    (hnot : ¬ HasCartesianProductRelations C) :
    (CSP Y : Set (RelStructure.{u, v} σ)) ⊂ GameAB 2 Y ∧
      (CSP Y : Set (RelStructure.{u, v} σ)) ⊂ GameBA 2 Y := by
  classical
  cases nonempty_fintype C.Carrier
  refine ⟨lt_of_le_of_ne (CSP_subset_GameAB 2 Y) fun heq => ?_,
    lt_of_le_of_ne (CSP_subset_GameBA 2 Y) fun heq => ?_⟩
  · have hcard : Fintype.card C.Carrier ≤ 1 := (thm_everybithelps Y C hC).mp heq.symm
    have hsub : Subsingleton C.Carrier := Fintype.card_le_one_iff_subsingleton.mp hcard
    exact hnot (hasCartesianProductRelations_of_subsingleton C)
  · exact hnot ((thm_whenbithelpsbob Y C hC).mp heq.symm)

/-- If $\mathbf{Y}$ has a finite core $\mathbf{C}$ whose relations are all Cartesian products of
unary subsets (`HasCartesianProductRelations C`), then $\mathrm{CSP}(\mathbf{Y})$ belongs to
$\mathrm{P}$ (`Computability.InP`). -/
theorem inP_finCSPLanguage_of_hasCartesianProductRelations.{u} {σ : RelSignature.{0}}
    {Y C : RelStructure.{u, 0} σ} (hC : IsCoreOf C Y)
    (hcart : HasCartesianProductRelations C) [Fintype σ.Symbol] [Finite C.Carrier] :
    Computability.InP (encodeFinCSPInstance σ) (finCSPLanguage σ Y) := by
  rw [finCSPLanguage_eq_of_homEquivalent hC.2.symm]
  choose P hP using hcart
  exact inP_finCSPLanguage_of_cartesian_decomp P hP

/-- **Corollary 15**: If $\mathbf{Y}$ is a finite relational structure (over a finite positive-arity
signature) such that $\mathrm{CSP}(\mathbf{Y}) \notin \mathrm{P}$, then $1$ bit of communication
in either direction strictly enlarges the class of winnable instances:
$\mathrm{CSP}(\mathbf{Y}) \subsetneq \mathrm{CSP}^{\to 2}(\mathbf{Y})$ and
$\mathrm{CSP}(\mathbf{Y}) \subsetneq \mathrm{CSP}^{\leftarrow 2}(\mathbf{Y})$. -/
theorem cor_communication_helps.{u} {σ : RelSignature.{0}} (Y : RelStructure.{u, 0} σ)
    [Fintype σ.Symbol] [∀ R : σ.Symbol, NeZero (σ.arity R)] [Finite Y.Carrier]
    (hnotP : ¬ Computability.InP (encodeFinCSPInstance σ) (finCSPLanguage σ Y)) :
    (CSP Y : Set (RelStructure.{u, 0} σ)) ⊂ GameAB 2 Y ∧
      (CSP Y : Set (RelStructure.{u, 0} σ)) ⊂ GameBA 2 Y := by
  obtain ⟨C, _, hC⟩ := exists_isCoreOf_of_finite Y
  exact cor_communication_helps_of_not_cartesian Y C hC fun hcart =>
    hnotP (inP_finCSPLanguage_of_hasCartesianProductRelations hC hcart)

/-- **Corollary 15 (all $k \ge 2$ messages)**: If $\mathbf{Y}$ is a finite relational structure
over a finite positive-arity signature such that $\mathrm{CSP}(\mathbf{Y}) \notin \mathrm{P}$, then
any additional communication ($k \ge 2$ prescribed messages) in either direction strictly enlarges
the class of winnable instances:
$\mathrm{CSP}(\mathbf{Y}) \subsetneq \mathrm{CSP}^{\to k}(\mathbf{Y})$ and
$\mathrm{CSP}(\mathbf{Y}) \subsetneq \mathrm{CSP}^{\leftarrow k}(\mathbf{Y})$. -/
theorem cor_communication_helps_forall_ge_two.{u} {σ : RelSignature.{0}}
    (Y : RelStructure.{u, 0} σ) [Fintype σ.Symbol] [∀ R : σ.Symbol, NeZero (σ.arity R)]
    [Finite Y.Carrier]
    (hnotP : ¬ Computability.InP (encodeFinCSPInstance σ) (finCSPLanguage σ Y))
    {k : ℕ} (hk : 2 ≤ k) :
    (CSP Y : Set (RelStructure.{u, 0} σ)) ⊂ GameAB k Y ∧
      (CSP Y : Set (RelStructure.{u, 0} σ)) ⊂ GameBA k Y := by
  obtain ⟨hAB2, hBA2⟩ := cor_communication_helps Y hnotP
  exact ⟨lt_of_lt_of_le hAB2 (GameAB_mono hk Y), lt_of_lt_of_le hBA2 (GameBA_mono hk Y)⟩

/-- Explicit-core form of Corollary 15: if $\mathbf{C}$ is a finite core of $\mathbf{Y}$ and
$\mathrm{CSP}(\mathbf{Y}) \notin \mathrm{P}$, then $1$ bit of communication in either direction
gives a strict advantage. -/
theorem cor_communication_helps_of_not_inP_core.{u} {σ : RelSignature.{0}}
    (Y C : RelStructure.{u, 0} σ) [Fintype σ.Symbol] [∀ R : σ.Symbol, NeZero (σ.arity R)]
    [Finite C.Carrier] (hC : IsCoreOf C Y)
    (hnotP : ¬ Computability.InP (encodeFinCSPInstance σ) (finCSPLanguage σ Y)) :
    (CSP Y : Set (RelStructure.{u, 0} σ)) ⊂ GameAB 2 Y ∧
      (CSP Y : Set (RelStructure.{u, 0} σ)) ⊂ GameBA 2 Y :=
  cor_communication_helps_of_not_cartesian Y C hC fun hcart =>
    hnotP (inP_finCSPLanguage_of_hasCartesianProductRelations hC hcart)

/-- Non-degenerate concrete witness for `cor_communication_helps_of_not_cartesian`: the $3$-clique
$\mathbf{K}_3$ is a core whose edge relation is not a Cartesian product, so $1$ bit of
communication in either direction strictly enlarges $\mathrm{CSP}(\mathbf{K}_3)$. -/
theorem cor_communication_helps_completeGraph_three :
    (CSP (completeGraph 3) : Set (RelStructure.{0, 0} binarySig)) ⊂
        GameAB 2 (completeGraph 3) ∧
      (CSP (completeGraph 3) : Set (RelStructure.{0, 0} binarySig)) ⊂
        GameBA 2 (completeGraph 3) := by
  let _ : Finite (completeGraph 3).Carrier := inferInstanceAs (Finite (Fin 3))
  have hcore : IsCore (completeGraph 3) := by
    intro f
    refine isIso_of_injective_endomorphism f fun x y hxy => by_contra fun hne => ?_
    have hx : (![x, y] : Fin 2 → Fin 3) ∈ (completeGraph 3).rel () := hne
    exact (f.map_rel () hx) hxy
  have hnotcart : ¬ HasCartesianProductRelations (completeGraph 3) := by
    intro hcart
    let u : binarySig.Symbol := ()
    obtain ⟨P, hP⟩ := hcart u
    have hmem : ∀ y : Fin 2 → Fin 3,
        (y : Fin (binarySig.arity u) → (completeGraph 3).Carrier) ∈ (completeGraph 3).rel u →
          ∀ i : Fin (binarySig.arity u),
            (y : Fin (binarySig.arity u) → (completeGraph 3).Carrier) i ∈ P i := by
      intro y hy
      rw [hP] at hy
      exact hy
    let x01 : Fin 2 → Fin 3 := ![0, 1]
    let x10 : Fin 2 → Fin 3 := ![1, 0]
    let x00 : Fin 2 → Fin 3 := ![0, 0]
    have h01 : ∀ i : Fin 2, x01 i ∈ P i :=
      hmem x01 (by decide : (0 : Fin 3) ≠ 1)
    have h10 : ∀ i : Fin 2, x10 i ∈ P i :=
      hmem x10 (by decide : (1 : Fin 3) ≠ 0)
    have h00 : (x00 : Fin (binarySig.arity u) → (completeGraph 3).Carrier) ∈
        (completeGraph 3).rel u := by
      rw [hP]
      rintro ⟨_ | _ | k, hk⟩
      · exact h01 0
      · exact h10 1
      · have hlt : k + 2 < 2 := hk
        omega
    exact h00 rfl
  exact cor_communication_helps_of_not_cartesian (completeGraph 3) (completeGraph 3)
    ⟨hcore, HomEquivalent.refl _⟩ hnotcart

/-! ### Remark 16: A Game Where Bob-to-Alice Outperforms Alice-to-Bob -/

/-- The Boolean $4$-ary instance $\mathbf{X}$ from Remark 16 with single relation
$R^{\mathbf{X}} = \{(0, 0, 1, 1)\}$. -/
@[expose] def remark16X : RelStructure (nArySig 4) where
  Carrier := Fin 2
  rel _ := {![0, 0, 1, 1]}

/-- The Boolean $4$-ary template $\mathbf{Y}$ from Remark 16 with relation
$R^{\mathbf{Y}} = \{(0, 1, 1, 1), (1, 1, 1, 0)\}$. -/
@[expose] def remark16Y : RelStructure (nArySig 4) where
  Carrier := Fin 2
  rel _ := {![0, 1, 1, 1], ![1, 1, 1, 0]}

/-- With $1$ bit ($k = 2$) of Bob-to-Alice communication, Alice and Bob win the Remark 16 game:
$\mathbf{X} \to \mathbf{Y}^{\leftarrow 2}$. -/
theorem remark16_homomorphic_bobPower_two :
    Homomorphic remark16X (bobPower 2 remark16Y) := by
  refine ⟨⟨fun (v : Fin 2) => (v, (1 : Fin 2)),
    fun _ (x : Fin 4 → Fin 2) (hx : x = ![0, 0, 1, 1]) (s : Fin 2) => ?_⟩⟩
  subst hx
  fin_cases s
  · refine ⟨(![1, 1, 1, 0] : Fin 4 → Fin 2), Or.inr rfl, ?_⟩
    change ∀ j : Fin 4, (![0, 0, 1, 1] : Fin 4 → Fin 2) j = 0 →
      (1 : Fin 2) = (![1, 1, 1, 0] : Fin 4 → Fin 2) j
    decide
  · refine ⟨(![0, 1, 1, 1] : Fin 4 → Fin 2), Or.inl rfl, ?_⟩
    change ∀ j : Fin 4, (![0, 0, 1, 1] : Fin 4 → Fin 2) j = 1 →
      (1 : Fin 2) = (![0, 1, 1, 1] : Fin 4 → Fin 2) j
    decide

/-- For the Remark 16 structures, $\mathbf{X} \in \mathrm{CSP}^{\leftarrow 2}(\mathbf{Y})$. -/
theorem remark16_mem_GameBA_two : remark16X ∈ GameBA 2 remark16Y := by
  rw [thm_algebraic_characterisation_bob_to_alice, mem_CSP_iff]
  exact remark16_homomorphic_bobPower_two

/-- By contrast, no finite amount of Alice-to-Bob communication allows winning the Remark 16 game:
for every $k \in \mathbb{N}$, $\mathbf{X} \not\to \mathbf{Y}^{\to k}$. -/
theorem remark16_not_homomorphic_alicePower (k : ℕ) :
    ¬ Homomorphic remark16X (alicePower k remark16Y) := by
  rintro ⟨f⟩
  let f' : Fin 2 → Fin k → Fin 2 := f
  have hx : (![0, 0, 1, 1] : Fin 4 → Fin 2) ∈ remark16X.rel () := rfl
  obtain ⟨j, hj⟩ := f.map_rel () hx
  rcases hj with h₁ | h₂
  · have h0 : f' 0 j = 0 := congr_fun h₁ (0 : Fin 4)
    have h1 : f' 0 j = 1 := congr_fun h₁ (1 : Fin 4)
    exact absurd (h0.symm.trans h1) (by decide)
  · have h2 : f' 1 j = 1 := congr_fun h₂ (2 : Fin 4)
    have h3 : f' 1 j = 0 := congr_fun h₂ (3 : Fin 4)
    exact absurd (h2.symm.trans h3) (by decide)

alias rem_bob_sometimes_stronger := remark16_homomorphic_bobPower_two

/-! ## Section 5: Further Directions — Alice Powers and Promise CSPs -/

/-! ### Example 30: An NP-Complete Boolean Template Whose Alice Square Is Trivial -/

/-- Signature with two ternary relation symbols `Fin 2`. -/
abbrev twoTernarySig : RelSignature where
  Symbol := Fin 2
  arity _ := 3

/-- Signature with three ternary relation symbols `Fin 3`. -/
abbrev threeTernarySig : RelSignature where
  Symbol := Fin 3
  arity _ := 3

/-- The Boolean structure $\mathbf{Y}$ of Example 30 with two ternary relations
$R_0 = \{0, 1\}^3 \setminus \{(0, 0, 0)\}$ and $R_1 = \{0, 1\}^3 \setminus \{(1, 1, 1)\}$. -/
@[expose] def ex31StructureY : RelStructure twoTernarySig where
  Carrier := Fin 2
  rel a := {y : Fin 3 → Fin 2 | y ≠ fun _ => a}

/-- The Boolean structure $\mathbf{Y}'$ of Example 30 extending $\mathbf{Y}$ with the ternary
$\mathbf{NAE}_2$ relation as its third relation. -/
@[expose] def ex31StructureYPrime : RelStructure threeTernarySig where
  Carrier := Fin 2
  rel (a : Fin 3) :=
    match a with
    | 0 => {y : Fin 3 → Fin 2 | y ≠ fun _ => 0}
    | 1 => {y : Fin 3 → Fin 2 | y ≠ fun _ => 1}
    | 2 => (naeStructure 3 2).rel ()

/-- No element $c \in \{0, 1\}$ forms a constant triple in both relations $R_0$ and $R_1$ of
$\mathbf{Y}$. -/
theorem ex31StructureY_no_constant_hom (c : Fin 2) :
    ¬ ((fun _ : Fin 3 => c) ∈ ex31StructureY.rel (0 : Fin 2) ∧
      (fun _ : Fin 3 => c) ∈ ex31StructureY.rel (1 : Fin 2)) := by
  change ¬ ((fun _ : Fin 3 => c) ≠ (fun _ : Fin 3 => (0 : Fin 2)) ∧
    (fun _ : Fin 3 => c) ≠ (fun _ : Fin 3 => (1 : Fin 2)))
  fin_cases c <;> simp

/-- In the Alice square $\mathbf{Y}^{\to 2}$ of Example 30, the element $(0, 1)$ forms a constant
triple in both $R_0^{\mathbf{Y}^{\to 2}}$ and $R_1^{\mathbf{Y}^{\to 2}}$. -/
theorem ex31_alicePower_two_constant_mem (a : Fin 2) :
    (fun _ : Fin 3 => (![0, 1] : Fin 2 → Fin 2)) ∈ (alicePower 2 ex31StructureY).rel a := by
  fin_cases a
  · refine ⟨1, ?_⟩
    change (fun _ : Fin 3 => (1 : Fin 2)) ≠ (fun _ : Fin 3 => (0 : Fin 2))
    decide
  · refine ⟨0, ?_⟩
    change (fun _ : Fin 3 => (0 : Fin 2)) ≠ (fun _ : Fin 3 => (1 : Fin 2))
    decide

/-- Because $(0, 1)$ is a loop in both relations of $\mathbf{Y}^{\to 2}$, every
$\mathrm{twoTernarySig}$-structure $\mathbf{X}$ maps homomorphically to $\mathbf{Y}^{\to 2}$ (so
$\mathrm{CSP}(\mathbf{Y}^{\to 2})$ is trivial). -/
theorem ex31_alicePower_two_trivial (X : RelStructure twoTernarySig) :
    Homomorphic X (alicePower 2 ex31StructureY) :=
  ⟨⟨fun _ => (![0, 1] : Fin 2 → Fin 2), fun a _ _ => ex31_alicePower_two_constant_mem a⟩⟩

/-- By contrast, the third ($\mathbf{NAE}_2$) relation of $(\mathbf{Y}')^{\to 2}$ contains no
constant triple. -/
theorem ex31_alicePower_two_YPrime_no_constant
    (p : (alicePower 2 ex31StructureYPrime).Carrier) :
    (fun _ : Fin 3 => p) ∉ (alicePower 2 ex31StructureYPrime).rel (2 : Fin 3) := by
  rintro ⟨j, hj⟩
  exact hj fun _ _ => rfl

/-- An $m$-ary operation $f : Y^m \to Y$ is a polymorphism of a $\sigma$-structure $\mathbf{Y}$
($f \in \mathrm{Pol}_m(\mathbf{Y})$) if applying $f$ coordinatewise to any $m$ tuples from
$R^{\mathbf{Y}}$ yields a tuple in $R^{\mathbf{Y}}$. -/
@[expose] def IsPolymorphism {σ : RelSignature} (Y : RelStructure σ) {m : ℕ}
    (f : (Fin m → Y.Carrier) → Y.Carrier) : Prop :=
  ∀ (R : σ.Symbol) (M : Fin (σ.arity R) → Fin m → Y.Carrier),
    (∀ j : Fin m, (fun i => M i j) ∈ Y.rel R) → (fun i => f (M i)) ∈ Y.rel R

lemma isPolymorphism_def {σ : RelSignature} (Y : RelStructure σ) {m : ℕ}
    (f : (Fin m → Y.Carrier) → Y.Carrier) :
    IsPolymorphism Y f =
      ∀ (R : σ.Symbol) (M : Fin (σ.arity R) → Fin m → Y.Carrier),
        (∀ j : Fin m, (fun i => M i j) ∈ Y.rel R) → (fun i => f (M i)) ∈ Y.rel R :=
  rfl

@[simp, grind =]
lemma isPolymorphism_iff {σ : RelSignature} (Y : RelStructure σ) {m : ℕ}
    (f : (Fin m → Y.Carrier) → Y.Carrier) :
    IsPolymorphism Y f ↔
      ∀ (R : σ.Symbol) (M : Fin (σ.arity R) → Fin m → Y.Carrier),
        (∀ j : Fin m, (fun i => M i j) ∈ Y.rel R) → (fun i => f (M i)) ∈ Y.rel R :=
  Iff.rfl

/-- The minor $f^\pi : A^n \to A$ of an $m$-ary operation $f : A^m \to A$ along
$\pi : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$, defined by $f^\pi(x) = f(x \circ \pi)$. -/
@[expose] def polMinor {A : Type*} {m n : ℕ} (f : (Fin m → A) → A) (π : Fin m → Fin n) :
    (Fin n → A) → A :=
  fun x => f (x ∘ π)

@[simp]
lemma polMinor_apply {A : Type*} {m n : ℕ} (f : (Fin m → A) → A) (π : Fin m → Fin n)
    (x : Fin n → A) : polMinor f π x = f (x ∘ π) := rfl

/-- Polymorphisms are closed under taking minors. -/
theorem IsPolymorphism.minor {σ : RelSignature} {Y : RelStructure σ} {m n : ℕ}
    {f : (Fin m → Y.Carrier) → Y.Carrier} (hf : IsPolymorphism Y f) (π : Fin m → Fin n) :
    IsPolymorphism Y (polMinor f π) :=
  fun R M hM => hf R (fun i j => M i (π j)) fun j => hM (π j)

/-- A minion homomorphism (height-$1$ clone homomorphism) $\xi : \mathrm{Pol}(\mathbf{Y}_1) \to
\mathrm{Pol}(\mathbf{Y}_2)$ maps positive-arity polymorphisms of $\mathbf{Y}_1$ to polymorphisms
of $\mathbf{Y}_2$ of the same arity while preserving all minors. -/
structure MinionHom {σ₁ σ₂ : RelSignature} (Y₁ : RelStructure σ₁) (Y₂ : RelStructure σ₂) where
  /-- Image of an $m$-ary polymorphism ($m \ge 1$). -/
  map : ∀ {m : ℕ}, 1 ≤ m → {f : (Fin m → Y₁.Carrier) → Y₁.Carrier // IsPolymorphism Y₁ f} →
    {g : (Fin m → Y₂.Carrier) → Y₂.Carrier // IsPolymorphism Y₂ g}
  /-- Preservation of all minors $\pi : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ ($m, n \ge 1$). -/
  map_minor : ∀ {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : {f : (Fin m → Y₁.Carrier) → Y₁.Carrier // IsPolymorphism Y₁ f})
    (π : Fin m → Fin n),
    (map hn ⟨polMinor f.1 π, f.2.minor π⟩).1 = polMinor (map hm f).1 π

/-- In Example 30, $\mathrm{Pol}(\mathbf{Y}) = \mathrm{Pol}(\mathbf{Y}')$, because the third
relation $\mathbf{NAE}_2$ of $\mathbf{Y}'$ equals $R_0 \cap R_1$. -/
theorem ex31_pol_eq {m : ℕ} (f : (Fin m → Fin 2) → Fin 2) :
    IsPolymorphism ex31StructureY f ↔ IsPolymorphism ex31StructureYPrime f := by
  refine ⟨fun hf R M hM => ?_, fun hf R M hM => ?_⟩
  · fin_cases R
    · exact hf (0 : Fin 2) M hM
    · exact hf (1 : Fin 2) M hM
    · have h0 : (fun i => f (M i)) ∈ ex31StructureY.rel (0 : Fin 2) :=
        hf (0 : Fin 2) M fun j hEq => hM j fun i₁ i₂ => by
          have h1 := congr_fun hEq i₁; have h2 := congr_fun hEq i₂; exact h1.trans h2.symm
      have h1 : (fun i => f (M i)) ∈ ex31StructureY.rel (1 : Fin 2) :=
        hf (1 : Fin 2) M fun j hEq => hM j fun i₁ i₂ => by
          have h1 := congr_fun hEq i₁; have h2 := congr_fun hEq i₂; exact h1.trans h2.symm
      intro hall
      have hval : f (M 0) = 0 ∨ f (M 0) = 1 := by
        have := (f (M 0)).isLt; omega
      rcases hval with hv | hv
      · exact h0 (funext fun i => (hall i 0).trans hv)
      · exact h1 (funext fun i => (hall i 0).trans hv)
  · fin_cases R
    · exact hf (0 : Fin 3) M hM
    · exact hf (1 : Fin 3) M hM

/-- The identity minion homomorphism $\mathrm{id} : \mathrm{Pol}(\mathbf{Y}) \to
\mathrm{Pol}(\mathbf{Y})$. -/
@[expose] def MinionHom.id {σ : RelSignature} (Y : RelStructure σ) : MinionHom Y Y where
  map _ f := f
  map_minor _ _ _ _ := rfl

/-- Because $\mathrm{Pol}(\mathbf{Y}) = \mathrm{Pol}(\mathbf{Y}')$ in Example 30 (`ex31_pol_eq`),
the identity map yields a minion homomorphism $\mathrm{Pol}(\mathbf{Y}) \to
\mathrm{Pol}(\mathbf{Y}')$. -/
@[expose] def ex31_minionHom_Y_YPrime : MinionHom ex31StructureY ex31StructureYPrime where
  map _ f := ⟨f.1, (ex31_pol_eq f.1).mp f.2⟩
  map_minor _ _ _ _ := rfl

/-- **Example 30 (`ex_Alice_power_of_hard_csp_is_p`)**: there is no minion homomorphism (and hence
no clone homomorphism) from $\mathrm{Pol}(\mathbf{Y}^{\to 2})$ to
$\mathrm{Pol}((\mathbf{Y}')^{\to 2})$, even though $\mathrm{Pol}(\mathbf{Y}) =
\mathrm{Pol}(\mathbf{Y}')$. -/
theorem ex31_no_minionHom :
    IsEmpty (MinionHom (alicePower 2 ex31StructureY) (alicePower 2 ex31StructureYPrime)) := by
  refine ⟨fun ξ => ?_⟩
  let c₁ : (Fin 1 → (alicePower 2 ex31StructureY).Carrier) →
      (alicePower 2 ex31StructureY).Carrier := fun _ => (![0, 1] : Fin 2 → Fin 2)
  have hc₁ : IsPolymorphism (alicePower 2 ex31StructureY) c₁ :=
    fun R _ _ => ex31_alicePower_two_constant_mem R
  let g := ξ.map (by omega : 1 ≤ 1) ⟨c₁, hc₁⟩
  let π₀ : Fin 1 → Fin 2 := fun _ => 0
  let π₁ : Fin 1 → Fin 2 := fun _ => 1
  have hminor_eq : (⟨polMinor c₁ π₀, hc₁.minor π₀⟩ :
      {f : (Fin 2 → _) → _ // IsPolymorphism (alicePower 2 ex31StructureY) f}) =
      ⟨polMinor c₁ π₁, hc₁.minor π₁⟩ := Subtype.ext (funext fun _ => rfl)
  have hg_minor : polMinor g.1 π₀ = polMinor g.1 π₁ := by
    have h0 := ξ.map_minor (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) ⟨c₁, hc₁⟩ π₀
    have h1 := ξ.map_minor (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) ⟨c₁, hc₁⟩ π₁
    rw [← h0, ← h1, hminor_eq]
  have hg_const : ∀ a b : (alicePower 2 ex31StructureYPrime).Carrier,
      g.1 (fun _ => a) = g.1 (fun _ => b) := fun a b => by
    have h := congr_fun hg_minor ![a, b]
    simpa [polMinor, π₀, π₁, Function.comp_def] using h
  let p₀ := g.1 (fun _ => (![0, 0] : Fin 2 → Fin 2))
  let t : Fin 3 → (alicePower 2 ex31StructureYPrime).Carrier :=
    ![(![0, 0] : Fin 2 → Fin 2), (![0, 0] : Fin 2 → Fin 2), (![1, 1] : Fin 2 → Fin 2)]
  have ht : t ∈ (alicePower 2 ex31StructureYPrime).rel (2 : Fin 3) := by
    refine ⟨0, fun hall => ?_⟩
    have h02 : (0 : Fin 2) = (1 : Fin 2) := hall (0 : Fin 3) (2 : Fin 3)
    exact (by decide : (0 : Fin 2) ≠ 1) h02
  have hconst_mem : (fun _ : Fin 3 => p₀) ∈ (alicePower 2 ex31StructureYPrime).rel (2 : Fin 3) := by
    have hpol := g.2 (2 : Fin 3) (fun i _ => t i) (fun _ => ht)
    convert hpol using 1
    funext i
    exact (hg_const (t i) (![0, 0] : Fin 2 → Fin 2)).symm
  exact ex31_alicePower_two_YPrime_no_constant p₀ hconst_mem

alias ex_Alice_power_of_hard_csp_is_p := ex31_alicePower_two_trivial

/-- Because every finite instance maps homomorphically to $\mathbf{Y}^{\to 2}$
(`ex31_alicePower_two_trivial`), `finCSPLanguage twoTernarySig (alicePower 2 ex31StructureY)`
equals `Set.univ` and therefore lies in $\mathrm{P}$ (`Computability.InP`). -/
theorem ex31_alicePower_two_inP :
    Computability.InP (encodeFinCSPInstance twoTernarySig)
      (finCSPLanguage twoTernarySig (alicePower 2 ex31StructureY)) := by
  rw [finCSPLanguage_eq_univ_of_forall_homomorphic fun I =>
    ex31_alicePower_two_trivial I.toRelStructure]
  exact Computability.InP.univ (encodeFinCSPInstance twoTernarySig)

/-! ### Example 31: Promise CSP Sandwich $\mathbf{1\text{-in-}3} \to \mathbf{NAE}_2 \to
    \mathbf{1\text{-in-}3}^{\to 2}$ -/

/-- The identity map on $\{0, 1\}$ is a homomorphism
$\mathbf{1\text{-in-}3} \to \mathbf{NAE}_2$. -/
@[expose] def hom_oneInThree_to_naeTwo : Hom oneInThreeStructure (naeStructure 3 2) where
  toFun := _root_.id
  map_rel' _ (y : Fin 3 → Fin 2) hy hall := by
    rcases hy with ⟨i, hi, huniq⟩
    have h0 : y 0 = 1 := (hall 0 i).trans hi
    have h1 : y 1 = 1 := (hall 1 i).trans hi
    have h01 : (0 : Fin 3) = 1 := (huniq 0 h0).trans (huniq 1 h1).symm
    revert h01; decide

/-- Embedding $0 \mapsto (0, 1), 1 \mapsto (1, 0)$ of $\{0, 1\}$ into the carrier of
$\mathbf{1\text{-in-}3}^{\to 2}$. -/
@[expose] def naeTwoToAlicePowerOneInThreeFun : Fin 2 → (Fin 2 → Fin 2)
  | 0 => ![0, 1]
  | 1 => ![1, 0]

/-- The map $0 \mapsto (0, 1), 1 \mapsto (1, 0)$ preserves and reflects the relation of
$\mathbf{NAE}_2$ into $\mathbf{1\text{-in-}3}^{\to 2}$. -/
theorem naeTwoToAlicePowerOneInThreeFun_rel_iff (y : Fin 3 → Fin 2) :
    (naeTwoToAlicePowerOneInThreeFun ∘ y) ∈ (alicePower 2 oneInThreeStructure).rel () ↔
      y ∈ (naeStructure 3 2).rel () := by
  change (∃ j : Fin 2, ∃ i : Fin 3,
      naeTwoToAlicePowerOneInThreeFun (y i) j = 1 ∧
        ∀ k : Fin 3, naeTwoToAlicePowerOneInThreeFun (y k) j = 1 → k = i) ↔
    ¬∀ i₁ i₂ : Fin 3, y i₁ = y i₂
  revert y
  decide

/-- Homomorphism $\mathbf{NAE}_2 \to \mathbf{1\text{-in-}3}^{\to 2}$ given by
$0 \mapsto (0, 1), 1 \mapsto (1, 0)$. -/
@[expose] def hom_naeTwo_to_alicePower_two_oneInThree :
    Hom (naeStructure 3 2) (alicePower 2 oneInThreeStructure) where
  toFun := naeTwoToAlicePowerOneInThreeFun
  map_rel' _ y hy := (naeTwoToAlicePowerOneInThreeFun_rel_iff y).mpr hy

/-- The promise CSP sandwich $\mathbf{1\text{-in-}3} \to \mathbf{NAE}_2$ and
$\mathbf{NAE}_2 \to \mathbf{1\text{-in-}3}^{\to 2}$. -/
theorem ex32_oneInThree_naeTwo_sandwich :
    Homomorphic oneInThreeStructure (naeStructure 3 2) ∧
      Homomorphic (naeStructure 3 2) (alicePower 2 oneInThreeStructure) :=
  ⟨⟨hom_oneInThree_to_naeTwo⟩, ⟨hom_naeTwo_to_alicePower_two_oneInThree⟩⟩

/-- Furthermore, $\mathbf{NAE}_2$ is isomorphic to the substructure of
$\mathbf{1\text{-in-}3}^{\to 2}$ induced on $\{(0, 1), (1, 0)\}$. -/
theorem naeTwo_iso_induce_alicePower_two_oneInThree :
    Isomorphic (naeStructure 3 2)
      ((alicePower 2 oneInThreeStructure).induce
        (Set.range naeTwoToAlicePowerOneInThreeFun)) := by
  have hinj : Function.Injective naeTwoToAlicePowerOneInThreeFun := by decide
  refine isomorphic_of_equiv (Equiv.ofInjective naeTwoToAlicePowerOneInThreeFun hinj) fun _ y => ?_
  exact naeTwoToAlicePowerOneInThreeFun_rel_iff y

section Example31Complexity

/-- Local `Fintype` instance for the unique symbol of `ternarySig`. -/
local instance instFintypeTernarySigSymbol : Fintype ternarySig.Symbol :=
  inferInstanceAs (Fintype Unit)

/-- In Example 31 (`arXiv:2503.23206v1`, Section 5),
$\mathrm{CSP}(\mathbf{K}_n^{\to k}) = \mathrm{CSP}(\mathbf{K}_{n^k})$ on finite instances,
so $\mathrm{PCSP}(\mathbf{K}_n, \mathbf{K}_n^{\to k}) = \mathrm{PCSP}(\mathbf{K}_n,
\mathbf{K}_{n^k})$. -/
theorem ex32_pcsp_completeGraph_alicePower_eq (k n : ℕ) :
    finCSPLanguage binarySig (alicePower k (completeGraph n)) =
      finCSPLanguage binarySig (completeGraph (n ^ k)) :=
  finCSPLanguage_eq_of_homEquivalent (alicePower_completeGraph_iso k n).homEquivalent

/-- Unconditional polynomial-time promise reduction from
$\mathrm{PCSP}(\mathbf{1\text{-in-}3}, \mathbf{1\text{-in-}3}^{\to 2})$ to
$\mathrm{PCSP}(\mathbf{1\text{-in-}3}, \mathbf{NAE}_2)$ (`arXiv:2503.23206v1`, Section 5,
Example 31), witnessed by the identity map via `ex32_oneInThree_naeTwo_sandwich`. -/
theorem ex32_pcsp_oneInThree_alicePower_reducible_naeTwo :
    ∃ f : FinCSPInstance ternarySig → FinCSPInstance ternarySig,
      Computability.ComputableInPolyTime (encodeFinCSPInstance ternarySig)
        (encodeFinCSPInstance ternarySig) f ∧
      (∀ I ∈ finCSPLanguage ternarySig oneInThreeStructure,
        f I ∈ finCSPLanguage ternarySig oneInThreeStructure) ∧
      (∀ I ∉ finCSPLanguage ternarySig (alicePower 2 oneInThreeStructure),
        f I ∉ finCSPLanguage ternarySig (naeStructure 3 2)) := by
  refine ⟨_root_.id, Computability.computableInPolyTime_id (encodeFinCSPInstance ternarySig),
    fun _ hI => hI, fun I hI hnae => hI ?_⟩
  exact (mem_finCSPLanguage_iff _ _ _).mpr
    (((mem_finCSPLanguage_iff _ _ _).mp hnae).trans ex32_oneInThree_naeTwo_sandwich.2)

end Example31Complexity

end Papers.arxiv_2503_23206
