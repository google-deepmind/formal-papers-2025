module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. R. van Nispen, "Coherent Conditions:
   Algebraic Geometry for Arbitrary Classes of Algebras", arXiv:2510.23647,
   https://arxiv.org/abs/2510.23647. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23647.ZariskiTopology

import Mathlib.Data.Nat.Prime.Infinite
import TauCeti.Topology.NoetherianSpace.Decomposition

/-!
# Irreducible Spectra, Distinguished Opens, and Prime Decompositions

This module formalizes Sections 5.1 and 5.2 of `arXiv:2510.23647v1` inside
`namespace Papers.arxiv_2510_23647`, proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- Characterization of irreducible subsets in the Zariski topology via principal closed sets,
  closure irreducibility, topological closure, and Zariski closure (Corollary 5.3),
  Zariski-closedness of maximal irreducibles, and the correspondence between irreducible Zariski
  closed sets and irreducible spectra of `φ`-reduced quotients (Proposition 5.4).
- Distinguished open sets `distinguishedOpenSpec` and `distinguishedOpen`, the characterization of
  reduced algebras with irreducible spectra via finite intersections of distinguished open sets
  (Lemma 5.7), the equivalence between discrimination and `ω`-separation (Lemma 5.9), and the
  four-way equivalence for irreducible spectra of reduced algebras (Theorem 5.10).
- Two concrete `Language.ring` counterexamples at `n = 1` and `n = 2` for the unbound `n` in
  Theorem 5.8 (`erratum_theorem58_counterexample_one`, `erratum_theorem58_counterexample_two`),
  together with the repaired equivalence quantifying over all `n : ℕ`.
- The two `φ`-prime coherent conditions (`primeDistinguished` and `primeRadical`), the concrete
  `Language.ring` counterexample on `ℤ` with `{ZMod p | Nat.Prime p}` showing that finite prime
  decompositions fail for `primeDistinguished` (`erratum_theorem511_counterexample_int`), and the
  repaired finite prime decomposition theorem for `primeRadical` on Noetherian spectra and
  congruence-Noetherian algebras (Theorem 5.11).

## Main declarations

- `Papers.arxiv_2510_23647.isIrreducible_zariskiTopology_tfae`,
  `Papers.arxiv_2510_23647.isClosed_zariskiClosure_of_mem_irreducibleComponents`,
  `Papers.arxiv_2510_23647.isIrreducible_iff_spec_quotient_of_isClosed`:
  irreducibility in the Zariski topology and reduction to irreducible spectra.
- `Papers.arxiv_2510_23647.distinguishedOpenSpec`,
  `Papers.arxiv_2510_23647.distinguishedOpen`,
  `Papers.arxiv_2510_23647.isIrreducible_and_isReduced_iff_distinguishedOpen`,
  `Papers.arxiv_2510_23647.erratum_theorem58_counterexample_one`,
  `Papers.arxiv_2510_23647.erratum_theorem58_counterexample_two`,
  `Papers.arxiv_2510_23647.isDiscriminatedBy_iff_forall_isNSeparatedBy`,
  `Papers.arxiv_2510_23647.classDis_eq_classSepOmega`,
  `Papers.arxiv_2510_23647.irreducible_reduced_phi_tfae`,
  `Papers.arxiv_2510_23647.irreducible_reduced_phi_class_tfae`:
  distinguished opens, `ω`-separation, and discrimination.
- `Papers.arxiv_2510_23647.primeDistinguished`,
  `Papers.arxiv_2510_23647.primeRadical`,
  `Papers.arxiv_2510_23647.primeRadical_phi_eq`,
  `Papers.arxiv_2510_23647.erratum_theorem511_counterexample_int`,
  `Papers.arxiv_2510_23647.exists_finset_primeRadical_sInf_eq_of_noetherianSpace`,
  `Papers.arxiv_2510_23647.noetherianSpace_spec_of_wellFoundedGT_congruence`,
  `Papers.arxiv_2510_23647.exists_finset_primeRadical_sInf_eq_of_congruenceNoetherian`:
  `φ`-prime coherent conditions and finite prime decompositions.

## Source correspondence

- `UAGfromCoherentConditions.tex` (`arXiv:2510.23647v1`, submitted 2025-10-25, updated 2025-10-29):
  Section 5.1 (Corollary 5.3, Proposition 5.4) and Section 5.2 (Lemma 5.7, Theorem 5.8, Lemma 5.9,
  Theorem 5.10, Theorem 5.11).

## Formalization notes

Two compiled statements in Section 5.2 require clarification or adjustment:
1. Theorem 5.8 leaves `n` unbound (*"`A` is `n`-separated by `K`"* instead of `∀ n, IsNSeparatedBy
   K A n`); `ZMod 2 × ZMod 2` over `{ZMod 2}` refutes `n = 1`, and `Fin 3 → ZMod 2` over
   `{ZMod 2 × ZMod 2}` refutes `n = 2`. Quantifying over all `n : ℕ` yields the intended
   equivalence.
2. Theorem 5.11 defines `φ`-prime congruences via `φ`-distinguished congruences (`φ.spec`), yet its
   proof sets `ψ_i := ψ(C_i) ∈ RSpec^φ A`. Over `Language.ring`, `ℤ` with
   `K = {ZMod p | Nat.Prime p}` is congruence-Noetherian and finitely generated with
   `⊥ ∈ RSpec^φ ℤ`, yet `⊥` is not any finite infimum of congruences in `φ.spec ℤ`. Using
   `primeRadical` (`RSpec^φ` congruences with irreducible quotient spectrum, matching
   `F(φ') = Sep_ω(K)`) restores the decomposition theorem.
-/

public section

universe u v w w'

open FirstOrder CategoryTheory TopologicalSpace
open Papers.arxiv_2510_23647.ClosureSys
open scoped Papers.arxiv_2510_23647.ClosureSys

namespace Papers.arxiv_2510_23647

/-! ### Irreducible Subsets in the Zariski Topology and Maximal Irreducibles -/

section IrreducibleZariski

variable {L : Language.{u, v}} {A : Type w} [L.Structure A]

/-- A subset `X ⊆ S` is irreducible in `zariskiTopologySpec S` iff `X` is nonempty and whenever
`X` is covered by finitely many principal closed sets `V_S(p.1, p.2)`, it is contained in one. -/
theorem isIrreducible_zariskiTopologySpec_iff_finset (S : Set (L.Congruence A)) (X : Set S) :
    @IsIrreducible S (zariskiTopologySpec S) X ↔
      X.Nonempty ∧
        ∀ s : Finset (A × A),
          X ⊆ ⋃ p ∈ s, principalClosedSpec S p.1 p.2 →
            ∃ p ∈ s, X ⊆ principalClosedSpec S p.1 p.2 := by
  classical
  let _ : TopologicalSpace S := zariskiTopologySpec S
  let ℬ : Set (Set S) := {U : Set S | ∃ a₀ a₁ : A, U = principalClosedSpec S a₀ a₁}
  rw [Prebasis.isIrreducible_iff_prebasis ℬ (zariskiTopologySpec_eq_generateFrom_principal S)]
  constructor
  · rintro ⟨hne, hpre⟩
    refine ⟨hne, fun s hs ↦ ?_⟩
    let t : Finset (Set S) := s.image fun p ↦ principalClosedSpec S p.1 p.2
    have htℬ : ∀ B ∈ t, B ∈ ℬ := by
      intro B hB
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hB
      exact ⟨p.1, p.2, rfl⟩
    have hXt : X ⊆ ⋃ B ∈ t, B := by
      intro θ hθ
      obtain ⟨p, hp, hθp⟩ := Set.mem_iUnion₂.mp (hs hθ)
      exact Set.mem_biUnion (Finset.mem_image_of_mem _ hp) hθp
    obtain ⟨B, hBt, hXB⟩ := hpre t htℬ hXt
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hBt
    exact ⟨p, hp, hXB⟩
  · rintro ⟨hne, hfin⟩
    refine ⟨hne, fun t htℬ hXt ↦ ?_⟩
    have hchoose : ∀ B ∈ t, ∃ p : A × A, B = principalClosedSpec S p.1 p.2 := fun B hB ↦ by
      obtain ⟨a₀, a₁, rfl⟩ := htℬ B hB
      exact ⟨(a₀, a₁), rfl⟩
    choose f hf using hchoose
    let s : Finset (A × A) := t.attach.image fun B ↦ f B.1 B.2
    have hXs : X ⊆ ⋃ p ∈ s, principalClosedSpec S p.1 p.2 := by
      intro θ hθ
      obtain ⟨B, hBt, hθB⟩ := Set.mem_iUnion₂.mp (hXt hθ)
      exact Set.mem_biUnion (Finset.mem_image.mpr ⟨⟨B, hBt⟩, Finset.mem_attach _ _, rfl⟩)
        (by rwa [← hf B hBt])
    obtain ⟨p, hps, hXp⟩ := hfin s hXs
    obtain ⟨⟨B, hBt⟩, _, rfl⟩ := Finset.mem_image.mp hps
    exact ⟨B, hBt, by rwa [hf B hBt]⟩

/-- A subset `X ⊆ S` is irreducible in `zariskiTopologySpec S` iff whenever `X` is covered by a
`Fin n`-indexed family of principal closed sets (`n : ℕ`, with `n = 0` encoding nonemptiness), `X`
is contained in one of them. -/
theorem isIrreducible_zariskiTopologySpec_iff_fin (S : Set (L.Congruence A)) (X : Set S) :
    @IsIrreducible S (zariskiTopologySpec S) X ↔
      ∀ (n : ℕ) (a b : Fin n → A),
        X ⊆ ⋃ i, principalClosedSpec S (a i) (b i) →
          ∃ i, X ⊆ principalClosedSpec S (a i) (b i) := by
  classical
  rw [isIrreducible_zariskiTopologySpec_iff_finset]
  constructor
  · rintro ⟨_, hfin⟩ n a b hsub
    let s : Finset (A × A) := Finset.univ.image fun i : Fin n ↦ (a i, b i)
    have hXs : X ⊆ ⋃ p ∈ s, principalClosedSpec S p.1 p.2 := by
      intro θ hθ
      obtain ⟨i, hθi⟩ := Set.mem_iUnion.mp (hsub hθ)
      exact Set.mem_biUnion (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hθi
    obtain ⟨p, hps, hXp⟩ := hfin s hXs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hps
    exact ⟨i, hXp⟩
  · intro hfin
    refine ⟨?_, fun s hsub ↦ ?_⟩
    · by_contra hempty
      have hXempty : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
      have hsub0 : X ⊆ ⋃ i : Fin 0, principalClosedSpec S (Fin.elim0 i) (Fin.elim0 i) := by
        rw [hXempty]
        exact Set.empty_subset _
      obtain ⟨i, _⟩ := hfin 0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) hsub0
      exact Fin.elim0 i
    · have hcard : Fintype.card s = s.card := Fintype.card_coe s
      let e' : Fin s.card ≃ s :=
        (Fin.castOrderIso hcard.symm).toEquiv.trans (Fintype.equivFin s).symm
      let a : Fin s.card → A := fun i ↦ (e' i).1.1
      let b : Fin s.card → A := fun i ↦ (e' i).1.2
      have hXfin : X ⊆ ⋃ i, principalClosedSpec S (a i) (b i) := by
        intro θ hθ
        obtain ⟨p, hps, hθp⟩ := Set.mem_iUnion₂.mp (hsub hθ)
        refine Set.mem_iUnion.mpr ⟨e'.symm ⟨p, hps⟩, ?_⟩
        simpa [a, b] using hθp
      obtain ⟨i, hi⟩ := hfin s.card a b hXfin
      exact ⟨(e' i).1, (e' i).2, hi⟩

/-- Equivalent characterizations of irreducibility in `zariskiTopologySpec S`: irreducibility in
the Zariski topology, finite principal-closed covering property, closure irreducibility for
`zariskiClosureSpec S`, and irreducibility of both topological closure and Zariski closure. -/
theorem isIrreducible_zariskiTopologySpec_tfae (S : Set (L.Congruence A)) (X : Set S) :
    List.TFAE
      [@IsIrreducible S (zariskiTopologySpec S) X,
       ∀ (n : ℕ) (a b : Fin n → A),
         X ⊆ ⋃ i, principalClosedSpec S (a i) (b i) →
           ∃ i, X ⊆ principalClosedSpec S (a i) (b i),
       IsClosureIrreducible (zariskiClosureSpec S) X,
       @IsIrreducible S (zariskiTopologySpec S) (@closure S (zariskiTopologySpec S) X) ∧
         @IsIrreducible S (zariskiTopologySpec S) (zariskiClosureSpec S X)] := by
  let _ : TopologicalSpace S := zariskiTopologySpec S
  tfae_have 1 ↔ 2 := isIrreducible_zariskiTopologySpec_iff_fin S X
  tfae_have 1 ↔ 3 := isIrreducible_topologization_iff (zariskiClosureSpec S) X
  tfae_have 1 → 4 := fun hX ↦ by
    refine ⟨isIrreducible_iff_closure.mpr hX, ?_⟩
    have hcl : IsClosureIrreducible (zariskiClosureSpec S) X :=
      (isIrreducible_topologization_iff (zariskiClosureSpec S) X).mp hX
    exact (isIrreducible_topologization_iff (zariskiClosureSpec S) _).mpr hcl.closure
  tfae_have 4 → 1 := fun ⟨hcl, _⟩ ↦ isIrreducible_iff_closure.mp hcl
  tfae_finish

/-- Every subset `X ⊆ S` is contained in its closure in `zariskiTopologySpec S`. -/
theorem subset_closure_zariskiTopologySpec (S : Set (L.Congruence A)) (X : Set S) :
    X ⊆ @closure S (zariskiTopologySpec S) X := by
  let _ : TopologicalSpace S := zariskiTopologySpec S
  exact subset_closure

/-- The topological closure of `X ⊆ S` in `zariskiTopologySpec S` is contained in its Zariski
closure `zariskiClosureSpec S X`. -/
theorem closure_zariskiTopologySpec_subset (S : Set (L.Congruence A)) (X : Set S) :
    @closure S (zariskiTopologySpec S) X ⊆ zariskiClosureSpec S X :=
  closure_topologization_subset (zariskiClosureSpec S) X

/-- Every maximal irreducible subset (irreducible component) of `zariskiTopologySpec S` is Zariski
closed. -/
theorem isClosed_zariskiClosureSpec_of_mem_irreducibleComponents (S : Set (L.Congruence A))
    {X : Set S} (hX : X ∈ @irreducibleComponents S (zariskiTopologySpec S)) :
    (zariskiClosureSpec S).IsClosed X := by
  let _ : TopologicalSpace S := zariskiTopologySpec S
  have hcl : IsClosureIrreducible (zariskiClosureSpec S) X :=
    (isIrreducible_topologization_iff (zariskiClosureSpec S) X).mp hX.prop
  have hirr_zc : IsIrreducible (zariskiClosureSpec S X) :=
    (isIrreducible_topologization_iff (zariskiClosureSpec S) _).mpr hcl.closure
  have hsub : zariskiClosureSpec S X ⊆ X :=
    hX.le_of_ge hirr_zc ((zariskiClosureSpec S).le_closure X)
  rw [(zariskiClosureSpec S).isClosed_iff]
  exact Set.Subset.antisymm hsub ((zariskiClosureSpec S).le_closure X)

/-- Every irreducible component of `zariskiTopologySpec S` equals its Zariski closure. -/
theorem zariskiClosureSpec_eq_of_mem_irreducibleComponents (S : Set (L.Congruence A))
    {X : Set S} (hX : X ∈ @irreducibleComponents S (zariskiTopologySpec S)) :
    zariskiClosureSpec S X = X :=
  (isClosed_zariskiClosureSpec_of_mem_irreducibleComponents S hX).closure_eq

section CoherentIrreducible

variable {V : L.Variety}

/-- `Finset`-indexed principal closed characterization of irreducibility in `zariskiTopology φ hA`.
-/
theorem isIrreducible_zariskiTopology_iff_finset (φ : CoherentCondition.{u, v, w} V)
    (hA : V.Models A) (X : Set (φ.spec A hA)) :
    @IsIrreducible (φ.spec A hA) (zariskiTopology φ hA) X ↔
      X.Nonempty ∧
        ∀ s : Finset (A × A),
          X ⊆ ⋃ p ∈ s, principalClosedSpec (φ.spec A hA) p.1 p.2 →
            ∃ p ∈ s, X ⊆ principalClosedSpec (φ.spec A hA) p.1 p.2 :=
  isIrreducible_zariskiTopologySpec_iff_finset (φ.spec A hA) X

/-- `Fin`-indexed principal closed characterization of irreducibility in `zariskiTopology φ hA`. -/
theorem isIrreducible_zariskiTopology_iff_fin (φ : CoherentCondition.{u, v, w} V)
    (hA : V.Models A) (X : Set (φ.spec A hA)) :
    @IsIrreducible (φ.spec A hA) (zariskiTopology φ hA) X ↔
      ∀ (n : ℕ) (a b : Fin n → A),
        X ⊆ ⋃ i, principalClosedSpec (φ.spec A hA) (a i) (b i) →
          ∃ i, X ⊆ principalClosedSpec (φ.spec A hA) (a i) (b i) :=
  isIrreducible_zariskiTopologySpec_iff_fin (φ.spec A hA) X

/-- Equivalent characterizations of irreducibility for a subset `X` of the `φ`-spectrum:
irreducibility in `zariskiTopology φ hA`, the finite principal-closed covering property, closure
irreducibility in `zariskiClosure φ hA`, and irreducibility of both topological closure and Zariski
closure. -/
theorem isIrreducible_zariskiTopology_tfae (φ : CoherentCondition.{u, v, w} V)
    (hA : V.Models A) (X : Set (φ.spec A hA)) :
    List.TFAE
      [@IsIrreducible (φ.spec A hA) (zariskiTopology φ hA) X,
       ∀ (n : ℕ) (a b : Fin n → A),
         X ⊆ ⋃ i, principalClosedSpec (φ.spec A hA) (a i) (b i) →
           ∃ i, X ⊆ principalClosedSpec (φ.spec A hA) (a i) (b i),
       IsClosureIrreducible (zariskiClosure φ hA) X,
       @IsIrreducible (φ.spec A hA) (zariskiTopology φ hA)
           (@closure (φ.spec A hA) (zariskiTopology φ hA) X) ∧
         @IsIrreducible (φ.spec A hA) (zariskiTopology φ hA) (zariskiClosure φ hA X)] :=
  isIrreducible_zariskiTopologySpec_tfae (φ.spec A hA) X

/-- Every subset `X` of the `φ`-spectrum is contained in its Zariski-topological closure. -/
theorem subset_closure_zariskiTopology (φ : CoherentCondition.{u, v, w} V)
    (hA : V.Models A) (X : Set (φ.spec A hA)) :
    X ⊆ @closure (φ.spec A hA) (zariskiTopology φ hA) X :=
  subset_closure_zariskiTopologySpec (φ.spec A hA) X

/-- The topological closure of `X` in `zariskiTopology φ hA` is contained in `zariskiClosure φ hA
X`. -/
theorem closure_zariskiTopology_subset (φ : CoherentCondition.{u, v, w} V)
    (hA : V.Models A) (X : Set (φ.spec A hA)) :
    @closure (φ.spec A hA) (zariskiTopology φ hA) X ⊆ zariskiClosure φ hA X :=
  closure_zariskiTopologySpec_subset (φ.spec A hA) X

/-- Every irreducible component of `zariskiTopology φ hA` is Zariski closed. -/
theorem isClosed_zariskiClosure_of_mem_irreducibleComponents (φ : CoherentCondition.{u, v, w} V)
    (hA : V.Models A) {X : Set (φ.spec A hA)}
    (hX : X ∈ @irreducibleComponents (φ.spec A hA) (zariskiTopology φ hA)) :
    (zariskiClosure φ hA).IsClosed X :=
  isClosed_zariskiClosureSpec_of_mem_irreducibleComponents (φ.spec A hA) hX

/-- Every irreducible component of `zariskiTopology φ hA` equals its Zariski closure. -/
theorem zariskiClosure_eq_of_mem_irreducibleComponents (φ : CoherentCondition.{u, v, w} V)
    (hA : V.Models A) {X : Set (φ.spec A hA)}
    (hX : X ∈ @irreducibleComponents (φ.spec A hA) (zariskiTopology φ hA)) :
    zariskiClosure φ hA X = X :=
  zariskiClosureSpec_eq_of_mem_irreducibleComponents (φ.spec A hA) hX

/-- For any subset `X` of the `φ`-spectrum, the congruence `psi φ hA X` is `φ`-radical. -/
theorem psi_mem_rspec (φ : CoherentCondition.{u, v, w} V) (hA : V.Models A)
    (X : Set (φ.spec A hA)) :
    psi φ hA X ∈ rspec φ hA :=
  ⟨Subtype.val '' X, Set.image_subset_iff.mpr fun θ _ ↦ θ.2, rfl⟩

/-- For any subset `X` of the `φ`-spectrum, the quotient `A / psi φ hA X` is `φ`-reduced. -/
theorem isReduced_quotient_psi (φ : CoherentCondition.{u, v, w} V) (hA : V.Models A)
    (X : Set (φ.spec A hA)) :
    IsReduced φ (hA.quotient (psi φ hA X)) :=
  (mem_rspec_iff_isReduced φ hA (psi φ hA X)).mp (psi_mem_rspec φ hA X)

/-- The Zariski closure `zariskiClosure φ hA X` is irreducible iff the spectrum of the `φ`-reduced
quotient `A / psi φ hA X` is irreducible. -/
theorem isIrreducible_zariskiClosure_iff_spec_quotient (φ : CoherentCondition.{u, v, w} V)
    (hA : V.Models A) (X : Set (φ.spec A hA)) :
    @IsIrreducible (φ.spec A hA) (zariskiTopology φ hA) (zariskiClosure φ hA X) ↔
      @IsIrreducible (φ.spec (psi φ hA X).Quotient (hA.quotient (psi φ hA X)))
        (zariskiTopology φ (hA.quotient (psi φ hA X))) Set.univ := by
  let Y := zariskiClosure φ hA X
  let e := closedSetHomeomorphSpec φ hA X
  let _ : TopologicalSpace Y := TopologicalSpace.induced Subtype.val (zariskiTopology φ hA)
  let _ : TopologicalSpace (φ.spec (psi φ hA X).Quotient (hA.quotient (psi φ hA X))) :=
    zariskiTopology φ (hA.quotient (psi φ hA X))
  have hsub_iff :
      @IsIrreducible (φ.spec A hA) (zariskiTopology φ hA) Y ↔
        IsIrreducible (Set.univ : Set Y) := by
    change @IsIrreducible (φ.spec A hA) (topologization (zariskiClosure φ hA)) Y ↔
      IsIrreducible (Set.univ : Set Y)
    rw [isIrreducible_topologization_iff, isClosureIrreducible_iff_subClosureOp,
      ← isIrreducible_topologization_iff, topologization_subClosureOp_eq_induced]
    rfl
  rw [hsub_iff]
  constructor
  · intro hY
    have himg : e '' (Set.univ : Set Y) = Set.univ := Set.image_univ.trans e.surjective.range_eq
    simpa [himg] using hY.image e e.continuous.continuousOn
  · intro hZ
    have himg : e.symm '' (Set.univ : Set _) = Set.univ :=
      Set.image_univ.trans e.symm.surjective.range_eq
    simpa [himg] using hZ.image e.symm e.symm.continuous.continuousOn

/-- A Zariski-closed subset `X` of the `φ`-spectrum is irreducible iff the spectrum of the
`φ`-reduced quotient `A / psi φ hA X` is irreducible. -/
theorem isIrreducible_iff_spec_quotient_of_isClosed (φ : CoherentCondition.{u, v, w} V)
    (hA : V.Models A) {X : Set (φ.spec A hA)} (hX : (zariskiClosure φ hA).IsClosed X) :
    @IsIrreducible (φ.spec A hA) (zariskiTopology φ hA) X ↔
      @IsIrreducible (φ.spec (psi φ hA X).Quotient (hA.quotient (psi φ hA X)))
        (zariskiTopology φ (hA.quotient (psi φ hA X))) Set.univ := by
  have h := isIrreducible_zariskiClosure_iff_spec_quotient φ hA X
  rwa [hX.closure_eq] at h

end CoherentIrreducible

end IrreducibleZariski

/-! ### Distinguished Opens, Irreducible Reduced Spectra, and Separation Equivalences -/

section DistinguishedOpen

variable {L : Language.{u, v}} {A : Type w} [L.Structure A]

/-- Distinguished open subset `D_S(a₀, a₁) := {θ ∈ S | ¬ θ a₀ a₁}` of a congruence set `S`. -/
def distinguishedOpenSpec (S : Set (L.Congruence A)) (a₀ a₁ : A) : Set S :=
  {θ | ¬ θ.1 a₀ a₁}

/-- Definitional equality for `distinguishedOpenSpec`. -/
theorem distinguishedOpenSpec_def (S : Set (L.Congruence A)) (a₀ a₁ : A) :
    distinguishedOpenSpec S a₀ a₁ = {θ : S | ¬ θ.1 a₀ a₁} := by rfl

/-- Membership characterization for `distinguishedOpenSpec`. -/
@[simp, grind =] theorem mem_distinguishedOpenSpec_iff {S : Set (L.Congruence A)}
    {a₀ a₁ : A} {θ : S} :
    θ ∈ distinguishedOpenSpec S a₀ a₁ ↔ ¬ θ.1 a₀ a₁ := Iff.rfl

/-- Distinguished open subset `D^φ(a₀, a₁)` of `φ.spec A hA`. -/
def distinguishedOpen {V : L.Variety} (φ : CoherentCondition.{u, v, w} V)
    (hA : V.Models A) (a₀ a₁ : A) : Set (φ.spec A hA) :=
  distinguishedOpenSpec (φ.spec A hA) a₀ a₁

/-- Definitional equality for `distinguishedOpen`. -/
theorem distinguishedOpen_def {V : L.Variety} (φ : CoherentCondition.{u, v, w} V)
    (hA : V.Models A) (a₀ a₁ : A) :
    distinguishedOpen φ hA a₀ a₁ = distinguishedOpenSpec (φ.spec A hA) a₀ a₁ := by rfl

/-- Membership characterization for `distinguishedOpen`. -/
@[simp, grind =] theorem mem_distinguishedOpen_iff {V : L.Variety}
    {φ : CoherentCondition.{u, v, w} V} {hA : V.Models A} {a₀ a₁ : A} {θ : φ.spec A hA} :
    θ ∈ distinguishedOpen φ hA a₀ a₁ ↔ ¬ θ.1 a₀ a₁ := Iff.rfl

/-- Each distinguished open set is the complement of the corresponding principal closed set. -/
theorem distinguishedOpenSpec_eq_compl_principalClosedSpec (S : Set (L.Congruence A))
    (a₀ a₁ : A) :
    distinguishedOpenSpec S a₀ a₁ = (principalClosedSpec S a₀ a₁)ᶜ := by
  ext θ
  simp

/-- Every distinguished open set is open in `zariskiTopologySpec S`. -/
theorem isOpen_distinguishedOpenSpec (S : Set (L.Congruence A)) (a₀ a₁ : A) :
    @IsOpen S (zariskiTopologySpec S) (distinguishedOpenSpec S a₀ a₁) := by
  let _ : TopologicalSpace S := zariskiTopologySpec S
  rw [distinguishedOpenSpec_eq_compl_principalClosedSpec, isOpen_compl_iff]
  exact isClosed_zariskiTopologySpec_zariskiZeroSpec S {(a₀, a₁)}

/-- Each `distinguishedOpen φ hA a₀ a₁` is the complement of the corresponding principal closed
set. -/
theorem distinguishedOpen_eq_compl_principalClosed {V : L.Variety}
    (φ : CoherentCondition.{u, v, w} V) (hA : V.Models A) (a₀ a₁ : A) :
    distinguishedOpen φ hA a₀ a₁ = (principalClosedSpec (φ.spec A hA) a₀ a₁)ᶜ :=
  distinguishedOpenSpec_eq_compl_principalClosedSpec (φ.spec A hA) a₀ a₁

/-- Every `distinguishedOpen φ hA a₀ a₁` is open in `zariskiTopology φ hA`. -/
theorem isOpen_distinguishedOpen {V : L.Variety} (φ : CoherentCondition.{u, v, w} V)
    (hA : V.Models A) (a₀ a₁ : A) :
    @IsOpen (φ.spec A hA) (zariskiTopology φ hA) (distinguishedOpen φ hA a₀ a₁) :=
  isOpen_distinguishedOpenSpec (φ.spec A hA) a₀ a₁

/-- For a class `K` over an algebraic language, the underlying congruences of
`distinguishedOpenSpec (specOfClass K A) a₀ a₁` are precisely the kernels of homomorphisms into
members of `K` separating `a₀` and `a₁`. -/
theorem val_image_distinguishedOpenSpec_specOfClass [L.IsAlgebraic]
    (K : Set (Bundled.{w'} L.Structure)) (a₀ a₁ : A) :
    Subtype.val '' distinguishedOpenSpec (specOfClass K A) a₀ a₁ =
      {θ | ∃ B ∈ K, ∃ h : A →[L] B, Language.Congruence.ker h = θ ∧ Separates h a₀ a₁} := by
  ext θ
  constructor
  · rintro ⟨⟨ψ, hψ⟩, hsep, rfl⟩
    obtain ⟨B, hBK, h, hker⟩ := mem_specOfClass_iff_exists_ker.mp hψ
    refine ⟨B, hBK, h, hker, ?_⟩
    rw [separates_iff_not_ker, hker]
    exact hsep
  · rintro ⟨B, hBK, h, rfl, hsep⟩
    refine ⟨⟨Language.Congruence.ker h, mem_specOfClass_iff_exists_ker.mpr ⟨B, hBK, h, rfl⟩⟩,
      ?_, rfl⟩
    exact (separates_iff_not_ker h a₀ a₁).mp hsep

/-- The Zariski space `S` is irreducible and `S`-reduced iff every finite intersection of
distinguished open sets for distinct pairs `a i ≠ b i` is nonempty. -/
theorem isIrreducible_and_isReducedCong_iff_distinguishedOpenSpec (S : Set (L.Congruence A)) :
    (@IsIrreducible S (zariskiTopologySpec S) Set.univ ∧ IsReducedCong S) ↔
      ∀ (n : ℕ) (a b : Fin n → A), (∀ i, a i ≠ b i) →
        (⋂ i, distinguishedOpenSpec S (a i) (b i)).Nonempty := by
  have hcompl : ∀ (n : ℕ) (a b : Fin n → A),
      (⋂ i, distinguishedOpenSpec S (a i) (b i)).Nonempty ↔
        ¬ (Set.univ ⊆ ⋃ i, principalClosedSpec S (a i) (b i)) := by
    intro n a b
    have heq : (⋂ i, distinguishedOpenSpec S (a i) (b i)) =
        (⋃ i, principalClosedSpec S (a i) (b i))ᶜ := by
      simp_rw [distinguishedOpenSpec_eq_compl_principalClosedSpec]
      exact (Set.compl_iUnion _).symm
    rw [heq, Set.nonempty_compl, Set.univ_subset_iff]
  constructor
  · rintro ⟨hirr, hred⟩ n a b hab
    rw [hcompl]
    intro hcov
    obtain ⟨i, hi⟩ := (isIrreducible_zariskiTopologySpec_iff_fin S Set.univ).mp hirr n a b hcov
    have hnil : nilCong S (a i) (b i) := by
      rw [nilCong_eq_sInf, Language.Congruence.sInf_rel]
      intro ψ hψ
      exact mem_principalClosedSpec_iff.mp (hi (Set.mem_univ (⟨ψ, hψ⟩ : S)))
    rw [isReducedCong_iff] at hred
    rw [hred, Language.Congruence.bot_rel] at hnil
    exact hab i hnil
  · intro h
    refine ⟨?_, ?_⟩
    · rw [isIrreducible_zariskiTopologySpec_iff_fin]
      intro n a b hcov
      by_contra hnot
      push Not at hnot
      have hab : ∀ i, a i ≠ b i := by
        intro i heq
        apply hnot i
        intro θ _
        rw [mem_principalClosedSpec_iff, heq]
        exact θ.1.refl _
      exact (hcompl n a b).mp (h n a b hab) hcov
    · rw [isReducedCong_iff, nilCong_eq_sInf]
      ext x y
      rw [Language.Congruence.sInf_rel, Language.Congruence.bot_rel]
      refine ⟨fun hxy ↦ ?_, fun heq θ _ ↦ heq ▸ θ.refl _⟩
      by_contra hne
      obtain ⟨θ, hθ⟩ := h 1 (fun _ ↦ x) (fun _ ↦ y) (fun _ ↦ hne)
      have hθ0 : ¬ θ.1 x y := Set.mem_iInter.mp hθ 0
      exact hθ0 (hxy θ.1 θ.2)

/-- The `φ`-spectrum of `A` is irreducible and `A` is `φ`-reduced iff every finite intersection of
distinguished open sets `D^φ(a i, b i)` with `a i ≠ b i` is nonempty. -/
theorem isIrreducible_and_isReduced_iff_distinguishedOpen {V : L.Variety}
    (φ : CoherentCondition.{u, v, w} V) (hA : V.Models A) :
    (@IsIrreducible (φ.spec A hA) (zariskiTopology φ hA) Set.univ ∧ IsReduced φ hA) ↔
      ∀ (n : ℕ) (a b : Fin n → A), (∀ i, a i ≠ b i) →
        (⋂ i, distinguishedOpen φ hA (a i) (b i)).Nonempty :=
  isIrreducible_and_isReducedCong_iff_distinguishedOpenSpec (φ.spec A hA)

/-- Nonemptiness of a finite intersection of distinguished opens in `specOfClass K A` is
equivalent to simultaneous separation of the pairs by a single homomorphism into `K`. -/
theorem nonempty_iInter_distinguishedOpenSpec_iff [L.IsAlgebraic]
    (K : Set (Bundled.{w'} L.Structure)) (n : ℕ) (a b : Fin n → A) :
    (⋂ i, distinguishedOpenSpec (specOfClass K A) (a i) (b i)).Nonempty ↔
      ∃ B ∈ K, ∃ h : A →[L] B, ∀ i, h (a i) ≠ h (b i) := by
  constructor
  · rintro ⟨θ, hθ⟩
    obtain ⟨B, hBK, h, hker⟩ := mem_specOfClass_iff_exists_ker.mp θ.2
    refine ⟨B, hBK, h, fun i ↦ ?_⟩
    have hi : ¬ θ.1 (a i) (b i) := Set.mem_iInter.mp hθ i
    rwa [← hker, Language.Congruence.ker_rel] at hi
  · rintro ⟨B, hBK, h, hh⟩
    refine ⟨⟨Language.Congruence.ker h, mem_specOfClass_iff_exists_ker.mpr ⟨B, hBK, h, rfl⟩⟩, ?_⟩
    exact Set.mem_iInter.mpr fun i ↦ hh i

/-- Quantifying nonemptiness of `n`-fold intersections of distinguished opens over distinct pairs
coincides with `IsNSeparatedBy K A n`. -/
theorem forall_nonempty_iInter_distinguishedOpenSpec_iff_isNSeparatedBy [L.IsAlgebraic]
    (K : Set (Bundled.{w'} L.Structure)) (n : ℕ) :
    (∀ (a b : Fin n → A), (∀ i, a i ≠ b i) →
        (⋂ i, distinguishedOpenSpec (specOfClass K A) (a i) (b i)).Nonempty) ↔
      IsNSeparatedBy K A n := by
  rw [isNSeparatedBy_iff]
  refine forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ ?_
  exact nonempty_iInter_distinguishedOpenSpec_iff K n a b

/-- `A` is `Φ_V(K)`-reduced iff `A` is separated by `K`. -/
theorem isReduced_phi_iff_isSeparatedBy [L.IsAlgebraic] (V : L.Variety)
    (K : Set (Bundled.{w'} L.Structure)) (hA : V.Models A) :
    IsReduced (phi V K) hA ↔ IsSeparatedBy K A := by
  rw [isReduced_def, isReducedCong_iff, nilCong_eq_sInf, phi_spec, isSeparatedBy_iff]
  constructor
  · intro hbot a₀ a₁ hne
    by_contra hnot
    push Not at hnot
    have hrel : sInf (specOfClass K A) a₀ a₁ := by
      rw [Language.Congruence.sInf_rel]
      intro θ hθ
      obtain ⟨B, hBK, h, rfl⟩ := mem_specOfClass_iff_exists_ker.mp hθ
      exact hnot B hBK h
    rw [hbot, Language.Congruence.bot_rel] at hrel
    exact hne hrel
  · intro hsep
    ext x y
    rw [Language.Congruence.sInf_rel, Language.Congruence.bot_rel]
    refine ⟨fun hxy ↦ ?_, fun heq θ _ ↦ heq ▸ θ.refl _⟩
    by_contra hne
    obtain ⟨B, hBK, h, hh⟩ := hsep x y hne
    have hmem : Language.Congruence.ker h ∈ specOfClass K A :=
      mem_specOfClass_iff_exists_ker.mpr ⟨B, hBK, h, rfl⟩
    exact hh (hxy _ hmem)

/-- Repaired characterization of `ω`-separation: `A` is `n`-separated by `K` for all `n : ℕ` iff
`A` is `Φ_V(K)`-reduced and `Spec^{Φ_V(K)} A` is irreducible. -/
theorem forall_isNSeparatedBy_iff_isReduced_and_isIrreducible [L.IsAlgebraic] (V : L.Variety)
    (K : Set (Bundled.{w'} L.Structure)) (hA : V.Models A) :
    (∀ n : ℕ, IsNSeparatedBy K A n) ↔
      IsReduced (phi V K) hA ∧
        @IsIrreducible ((phi V K).spec A hA) (zariskiTopology (phi V K) hA) Set.univ := by
  rw [and_comm, isIrreducible_and_isReduced_iff_distinguishedOpen (phi V K) hA]
  refine forall_congr' fun n ↦ ?_
  exact (forall_nonempty_iInter_distinguishedOpenSpec_iff_isNSeparatedBy K n).symm

/-- `A` is discriminated by `K` iff `A` is `n`-separated by `K` for every `n : ℕ`. -/
theorem isDiscriminatedBy_iff_forall_isNSeparatedBy (K : Set (Bundled.{w'} L.Structure)) :
    IsDiscriminatedBy K A ↔ ∀ n : ℕ, IsNSeparatedBy K A n := by
  classical
  constructor
  · intro hdis n a b hab
    let W : Finset A := Finset.univ.image a ∪ Finset.univ.image b
    obtain ⟨B, hBK, h, hinj⟩ := hdis W
    refine ⟨B, hBK, h, fun i heq ↦ hab i ?_⟩
    have hai : a i ∈ (W : Set A) :=
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    have hbi : b i ∈ (W : Set A) :=
      Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i)))
    exact hinj hai hbi heq
  · intro hsep W
    let P : Finset (A × A) := (W ×ˢ W).filter fun p ↦ p.1 ≠ p.2
    have hcard : Fintype.card P = P.card := Fintype.card_coe P
    let e : Fin P.card ≃ P :=
      (Fin.castOrderIso hcard.symm).toEquiv.trans (Fintype.equivFin P).symm
    let a : Fin P.card → A := fun i ↦ (e i).1.1
    let b : Fin P.card → A := fun i ↦ (e i).1.2
    have hab : ∀ i, a i ≠ b i := fun i ↦ (Finset.mem_filter.mp (e i).2).2
    obtain ⟨B, hBK, h, hh⟩ := hsep P.card a b hab
    refine ⟨B, hBK, h, fun x hx y hy hxy ↦ ?_⟩
    by_contra hne
    have hp : (x, y) ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_coe.mp hx, Finset.mem_coe.mp hy⟩,
        hne⟩
    have hi := hh (e.symm ⟨(x, y), hp⟩)
    simp only [a, b, Equiv.apply_symm_apply] at hi
    exact hi hxy

/-- The class `Dis(K)` of algebras discriminated by `K` coincides with `Sep_ω(K)`. -/
theorem classDis_eq_classSepOmega (K : Set (Bundled.{w'} L.Structure)) :
    classDis K = classSepOmega K := by
  ext B
  exact isDiscriminatedBy_iff_forall_isNSeparatedBy (A := B) K

/-- Four-way equivalence for an algebra `A ∈ V` with respect to a class `K` (cross-universe):
being `Φ_V(K)`-reduced with irreducible spectrum, nonemptiness of finite intersections of
distinguished opens, `n`-separation for all `n : ℕ`, and discrimination by `K`. -/
theorem irreducible_reduced_phi_tfae [L.IsAlgebraic] (V : L.Variety)
    (K : Set (Bundled.{w'} L.Structure)) (hA : V.Models A) :
    List.TFAE
      [IsReduced (phi V K) hA ∧
         @IsIrreducible ((phi V K).spec A hA) (zariskiTopology (phi V K) hA) Set.univ,
       ∀ (n : ℕ) (a b : Fin n → A), (∀ i, a i ≠ b i) →
         (⋂ i, distinguishedOpen (phi V K) hA (a i) (b i)).Nonempty,
       ∀ n : ℕ, IsNSeparatedBy K A n,
       IsDiscriminatedBy K A] := by
  tfae_have 1 ↔ 2 := by
    rw [and_comm]
    exact isIrreducible_and_isReduced_iff_distinguishedOpen (phi V K) hA
  tfae_have 1 ↔ 3 := (forall_isNSeparatedBy_iff_isReduced_and_isIrreducible V K hA).symm
  tfae_have 3 ↔ 4 := (isDiscriminatedBy_iff_forall_isNSeparatedBy (A := A) K).symm
  tfae_finish

/-- Same-universe four-way equivalence stating conditions (3) and (4) via membership in
`classSepOmega K` and `classDis K`. -/
theorem irreducible_reduced_phi_class_tfae [L.IsAlgebraic] (V : L.Variety)
    (K : Set (Bundled.{w} L.Structure)) (hA : V.Models A) :
    List.TFAE
      [IsReduced (phi V K) hA ∧
         @IsIrreducible ((phi V K).spec A hA) (zariskiTopology (phi V K) hA) Set.univ,
       ∀ (n : ℕ) (a b : Fin n → A), (∀ i, a i ≠ b i) →
         (⋂ i, distinguishedOpen (phi V K) hA (a i) (b i)).Nonempty,
       Bundled.of (c := L.Structure) A ∈ classSepOmega K,
       Bundled.of (c := L.Structure) A ∈ classDis K] :=
  irreducible_reduced_phi_tfae V K hA

end DistinguishedOpen

/-! ### Counterexamples for Fixed `n`-Separation over `Language.ring` -/

section RingCounterexampleHelpers

private theorem ringStructureOfRing_mem_modelsFinEquations (R : Type w) [Ring R] :
    Bundled.mk R (Language.ringStructureOfRing R) ∈
      Language.modelsFinEquations.{0, 0, w} Language.ringVariety.equations := by
  change Bundled.mk R (Language.ringStructureOfRing R) ∈ Language.ringClass.{w}
  exact Language.mem_ringClass_iff.mpr ⟨inferInstance, rfl⟩

private theorem ringStructureOfRing_models_ringVariety (R : Type w) [Ring R] :
    @Language.Variety.Models Language.ring Language.ringVariety R
      (Language.ringStructureOfRing R) := by
  let _ : Language.ring.Structure R := Language.ringStructureOfRing R
  exact (Language.ringVariety.models_iff_mem_modelsFinEquations R).mpr
    (ringStructureOfRing_mem_modelsFinEquations R)

private def ringHomToLangHom {R S : Type w} [Ring R] [Ring S] (f : R →+* S) :
    @Language.Hom Language.ring R S (Language.ringStructureOfRing R)
      (Language.ringStructureOfRing S) :=
  let _ : Language.ring.Structure R := Language.ringStructureOfRing R
  let _ : Language.ring.Structure S := Language.ringStructureOfRing S
  { toFun := f
    map_fun' := fun {n} fn xs ↦ by
      cases fn with
      | add => exact map_add f (xs 0) (xs 1)
      | mul => exact map_mul f (xs 0) (xs 1)
      | neg => exact map_neg f (xs 0)
      | zero => exact map_zero f
      | one => exact map_one f
    map_rel' := fun {_} r ↦ isEmptyElim r }

private theorem ringHomToLangHom_apply {R S : Type w} [Ring R] [Ring S]
    (f : R →+* S) (x : R) :
    let _ : Language.ring.Structure R := Language.ringStructureOfRing R
    let _ : Language.ring.Structure S := Language.ringStructureOfRing S
    ringHomToLangHom f x = f x := rfl

private theorem langHom_map_zero {R S : Type w} [Ring R] [Ring S]
    (h : @Language.Hom Language.ring R S (Language.ringStructureOfRing R)
      (Language.ringStructureOfRing S)) :
    h 0 = 0 := by
  let _ : Language.ring.Structure R := Language.ringStructureOfRing R
  let _ : Language.ring.Structure S := Language.ringStructureOfRing S
  simpa [Language.ringStructureOfRing_def, FirstOrder.Ring.compatibleRingOfRing] using
    h.map_fun FirstOrder.Ring.zeroFunc (fun i ↦ Fin.elim0 i)

private theorem langHom_map_mul {R S : Type w} [Ring R] [Ring S]
    (h : @Language.Hom Language.ring R S (Language.ringStructureOfRing R)
      (Language.ringStructureOfRing S)) (x y : R) :
    h (x * y) = h x * h y := by
  let _ : Language.ring.Structure R := Language.ringStructureOfRing R
  let _ : Language.ring.Structure S := Language.ringStructureOfRing S
  simpa [Language.ringStructureOfRing_def, FirstOrder.Ring.compatibleRingOfRing] using
    h.map_fun FirstOrder.Ring.mulFunc ![x, y]

/-- Counterexample showing `1`-separation does not imply an irreducible spectrum: over
`Language.ring`, `ZMod 2 × ZMod 2` is `1`-separated by `{ZMod 2}` and hence reduced, yet its
Zariski spectrum is reducible because `(1, 0)` and `(0, 1)` cannot both be separated from `(0, 0)`
by a single homomorphism into `ZMod 2`. -/
theorem erratum_theorem58_counterexample_one :
    let _ : Language.ring.Structure (ZMod 2 × ZMod 2) :=
      Language.ringStructureOfRing (ZMod 2 × ZMod 2)
    let K₁ : Set (Bundled.{0} Language.ring.Structure) :=
      {Bundled.mk (ZMod 2) (Language.ringStructureOfRing (ZMod 2))}
    ∃ hA₁ : Language.ringVariety.Models (ZMod 2 × ZMod 2),
      K₁ ⊆ Language.modelsFinEquations.{0, 0, 0} Language.ringVariety.equations ∧
        IsNSeparatedBy K₁ (ZMod 2 × ZMod 2) 1 ∧
        IsReduced (phi Language.ringVariety K₁) hA₁ ∧
        ¬ @IsIrreducible _ (zariskiTopology (phi Language.ringVariety K₁) hA₁) Set.univ := by
  let _ : Language.ring.Structure (ZMod 2 × ZMod 2) :=
    Language.ringStructureOfRing (ZMod 2 × ZMod 2)
  let K₁ : Set (Bundled.{0} Language.ring.Structure) :=
    {Bundled.mk (ZMod 2) (Language.ringStructureOfRing (ZMod 2))}
  let hA₁ : Language.ringVariety.Models (ZMod 2 × ZMod 2) :=
    ringStructureOfRing_models_ringVariety (ZMod 2 × ZMod 2)
  have hK₁V : K₁ ⊆ Language.modelsFinEquations.{0, 0, 0} Language.ringVariety.equations := by
    rintro B rfl
    exact ringStructureOfRing_mem_modelsFinEquations (ZMod 2)
  have hsep : IsSeparatedBy K₁ (ZMod 2 × ZMod 2) := by
    intro x y hne
    let _ : Language.ring.Structure (ZMod 2) := Language.ringStructureOfRing (ZMod 2)
    by_cases h1 : x.1 ≠ y.1
    · exact ⟨Bundled.mk (ZMod 2) (Language.ringStructureOfRing (ZMod 2)), rfl,
        ringHomToLangHom (RingHom.fst (ZMod 2) (ZMod 2)),
        by simpa [ringHomToLangHom_apply] using h1⟩
    · push Not at h1
      have h2 : x.2 ≠ y.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      exact ⟨Bundled.mk (ZMod 2) (Language.ringStructureOfRing (ZMod 2)), rfl,
        ringHomToLangHom (RingHom.snd (ZMod 2) (ZMod 2)),
        by simpa [ringHomToLangHom_apply] using h2⟩
  have h1sep : IsNSeparatedBy K₁ (ZMod 2 × ZMod 2) 1 :=
    (isSeparatedBy_iff_isNSeparatedBy_one K₁ (ZMod 2 × ZMod 2)).mp hsep
  have hred : IsReduced (phi Language.ringVariety K₁) hA₁ :=
    (isReduced_phi_iff_isSeparatedBy Language.ringVariety K₁ hA₁).mpr hsep
  refine ⟨hA₁, hK₁V, h1sep, hred, fun hirr ↦ ?_⟩
  have h2sep : IsNSeparatedBy K₁ (ZMod 2 × ZMod 2) 2 :=
    (forall_isNSeparatedBy_iff_isReduced_and_isIrreducible Language.ringVariety K₁ hA₁).mpr
      ⟨hred, hirr⟩ 2
  let a : Fin 2 → ZMod 2 × ZMod 2 := ![(1, 0), (0, 1)]
  let b : Fin 2 → ZMod 2 × ZMod 2 := ![(0, 0), (0, 0)]
  have hab : ∀ i : Fin 2, a i ≠ b i := by
    intro i
    fin_cases i <;> decide
  obtain ⟨B, hBK, h, hh⟩ := h2sep a b hab
  obtain rfl : B = Bundled.mk (ZMod 2) (Language.ringStructureOfRing (ZMod 2)) := hBK
  have h0 : h (0, 0) = 0 := langHom_map_zero h
  have hne0 : h (1, 0) ≠ 0 := by simpa [a, b, h0] using hh 0
  have hne1 : h (0, 1) ≠ 0 := by simpa [a, b, h0] using hh 1
  have hmul : h (1, 0) * h (0, 1) = 0 := by
    rw [← langHom_map_mul h (1, 0) (0, 1)]
    have hprod : ((1 : ZMod 2), (0 : ZMod 2)) * ((0 : ZMod 2), (1 : ZMod 2)) = (0, 0) := by decide
    rw [hprod, h0]
  have hcontra : ∀ u v : ZMod 2, u ≠ 0 → v ≠ 0 → u * v ≠ 0 := by decide
  exact hcontra (h (1, 0)) (h (0, 1)) hne0 hne1 hmul

/-- Counterexample showing `2`-separation does not imply `3`-separation or an irreducible
spectrum: over `Language.ring`, `Fin 3 → ZMod 2` is `2`-separated by `{ZMod 2 × ZMod 2}` and hence
reduced, yet not `3`-separated (the three orthogonal idempotents cannot map to three nonzero
pairwise-orthogonal elements of `ZMod 2 × ZMod 2`), so its Zariski spectrum is reducible. -/
theorem erratum_theorem58_counterexample_two :
    let _ : Language.ring.Structure (Fin 3 → ZMod 2) :=
      Language.ringStructureOfRing (Fin 3 → ZMod 2)
    let K₂ : Set (Bundled.{0} Language.ring.Structure) :=
      {Bundled.mk (ZMod 2 × ZMod 2) (Language.ringStructureOfRing (ZMod 2 × ZMod 2))}
    ∃ hA₂ : Language.ringVariety.Models (Fin 3 → ZMod 2),
      K₂ ⊆ Language.modelsFinEquations.{0, 0, 0} Language.ringVariety.equations ∧
        IsNSeparatedBy K₂ (Fin 3 → ZMod 2) 2 ∧
        ¬ IsNSeparatedBy K₂ (Fin 3 → ZMod 2) 3 ∧
        IsReduced (phi Language.ringVariety K₂) hA₂ ∧
        ¬ @IsIrreducible _ (zariskiTopology (phi Language.ringVariety K₂) hA₂) Set.univ := by
  let _ : Language.ring.Structure (Fin 3 → ZMod 2) :=
    Language.ringStructureOfRing (Fin 3 → ZMod 2)
  let _ : Language.ring.Structure (ZMod 2 × ZMod 2) :=
    Language.ringStructureOfRing (ZMod 2 × ZMod 2)
  let K₂ : Set (Bundled.{0} Language.ring.Structure) :=
    {Bundled.mk (ZMod 2 × ZMod 2) (Language.ringStructureOfRing (ZMod 2 × ZMod 2))}
  let hA₂ : Language.ringVariety.Models (Fin 3 → ZMod 2) :=
    ringStructureOfRing_models_ringVariety (Fin 3 → ZMod 2)
  have hK₂V : K₂ ⊆ Language.modelsFinEquations.{0, 0, 0} Language.ringVariety.equations := by
    rintro B rfl
    exact ringStructureOfRing_mem_modelsFinEquations (ZMod 2 × ZMod 2)
  have h2sep : IsNSeparatedBy K₂ (Fin 3 → ZMod 2) 2 := by
    intro a b hab
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (hab 0)
    obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp (hab 1)
    let f : (Fin 3 → ZMod 2) →+* ZMod 2 × ZMod 2 :=
      (Pi.evalRingHom (fun _ : Fin 3 ↦ ZMod 2) j₀).prod
        (Pi.evalRingHom (fun _ : Fin 3 ↦ ZMod 2) j₁)
    refine ⟨Bundled.mk (ZMod 2 × ZMod 2) (Language.ringStructureOfRing (ZMod 2 × ZMod 2)), rfl,
      ringHomToLangHom f, fun i ↦ ?_⟩
    fin_cases i
    · exact fun h ↦ hj₀ (by simpa [ringHomToLangHom_apply, f] using congrArg Prod.fst h)
    · exact fun h ↦ hj₁ (by simpa [ringHomToLangHom_apply, f] using congrArg Prod.snd h)
  have hnot3 : ¬ IsNSeparatedBy K₂ (Fin 3 → ZMod 2) 3 := by
    intro h3
    let e : Fin 3 → (Fin 3 → ZMod 2) := fun k i ↦ if i = k then 1 else 0
    let z : Fin 3 → (Fin 3 → ZMod 2) := fun _ _ ↦ 0
    have hez : ∀ k : Fin 3, e k ≠ z k := fun k h ↦ by
      have hk : e k k = z k k := congrFun h k
      simp [e, z] at hk
    obtain ⟨B, hBK, h, hh⟩ := h3 e z hez
    obtain rfl : B = Bundled.mk (ZMod 2 × ZMod 2)
        (Language.ringStructureOfRing (ZMod 2 × ZMod 2)) := hBK
    have h0 : h 0 = 0 := langHom_map_zero h
    have hne : ∀ k : Fin 3, h (e k) ≠ 0 := fun k ↦ by
      have hk := hh k
      have hzk : z k = 0 := rfl
      rwa [hzk, h0] at hk
    have horth : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → h (e k₁) * h (e k₂) = 0 := by
      intro k₁ k₂ hk
      rw [← langHom_map_mul h (e k₁) (e k₂)]
      have hprod : e k₁ * e k₂ = 0 := by
        ext i
        by_cases hi : i = k₁
        · subst hi
          simp [e, hk]
        · simp [e, hi]
      rw [hprod, h0]
    have hcontra : ∀ x₀ x₁ x₂ : ZMod 2 × ZMod 2,
        x₀ ≠ 0 → x₁ ≠ 0 → x₂ ≠ 0 →
          x₀ * x₁ = 0 → x₀ * x₂ = 0 → x₁ * x₂ = 0 → False := by
      decide
    exact hcontra (h (e 0)) (h (e 1)) (h (e 2)) (hne 0) (hne 1) (hne 2)
      (horth 0 1 (by decide)) (horth 0 2 (by decide)) (horth 1 2 (by decide))
  have h1sep : IsNSeparatedBy K₂ (Fin 3 → ZMod 2) 1 :=
    h2sep.of_le (by omega) (Or.inr (Or.inl (by omega)))
  have hred : IsReduced (phi Language.ringVariety K₂) hA₂ :=
    (isReduced_phi_iff_isSeparatedBy Language.ringVariety K₂ hA₂).mpr
      ((isSeparatedBy_iff_isNSeparatedBy_one K₂ (Fin 3 → ZMod 2)).mpr h1sep)
  refine ⟨hA₂, hK₂V, h2sep, hnot3, hred, fun hirr ↦ ?_⟩
  exact hnot3
    ((forall_isNSeparatedBy_iff_isReduced_and_isIrreducible Language.ringVariety K₂ hA₂).mpr
      ⟨hred, hirr⟩ 3)

end RingCounterexampleHelpers

/-! ### Prime Coherent Conditions, Counterexample on `ℤ`, and Prime Decomposition -/

section PrimeCongruences

variable {L : Language.{u, v}} {V : L.Variety}

/-- `n`-separation by `IS(K)` is equivalent to `n`-separation by `K`. -/
theorem isNSeparatedBy_classS_iff (K : Set (Bundled.{w'} L.Structure))
    (A : Type w) [L.Structure A] (n : ℕ) :
    IsNSeparatedBy (Language.classS K) A n ↔ IsNSeparatedBy K A n := by
  constructor
  · intro h a b hab
    obtain ⟨B, ⟨C, hCK, ⟨e⟩⟩, f, hf⟩ := h a b hab
    exact ⟨C, hCK, e.toHom.comp f, fun i heq ↦ hf i (e.injective heq)⟩
  · intro h a b hab
    obtain ⟨B, hBK, f, hf⟩ := h a b hab
    exact ⟨B, Language.subset_classS K hBK, f, hf⟩

/-- `Sep_ω(IS(K)) = Sep_ω(K)`. -/
@[simp] theorem classSepOmega_classS (K : Set (Bundled.{w} L.Structure)) :
    classSepOmega (Language.classS K) = classSepOmega K := by
  ext A
  exact forall_congr' fun n ↦ isNSeparatedBy_classS_iff K A n

private theorem mem_primeRadical_aux [L.IsAlgebraic] (φ : CoherentCondition.{u, v, w} V)
    {A : Type w} [L.Structure A] (hA : V.Models A) (θ : L.Congruence A) :
    (θ ∈ rspec φ hA ∧
      @IsIrreducible (φ.spec θ.Quotient (hA.quotient θ))
        (zariskiTopology φ (hA.quotient θ)) Set.univ) ↔
      θ ∈ specOfClass (classSepOmega (fundamentalClass φ)) A := by
  rw [mem_rspec_iff_isReduced φ hA θ]
  have hφ : phi V (fundamentalClass φ) = φ := phi_fundamentalClass φ
  have htfae :
      (IsReduced (phi V (fundamentalClass φ)) (hA.quotient θ) ∧
        @IsIrreducible ((phi V (fundamentalClass φ)).spec θ.Quotient (hA.quotient θ))
          (zariskiTopology (phi V (fundamentalClass φ)) (hA.quotient θ)) Set.univ) ↔
        Bundled.of (c := L.Structure) θ.Quotient ∈ classSepOmega (fundamentalClass φ) :=
    (irreducible_reduced_phi_class_tfae V (fundamentalClass φ) (hA.quotient θ)).out 1 3
  rw [hφ] at htfae
  rw [htfae, mem_specOfClass_iff_mem_classS, classS_classSepOmega]

private theorem classS_fundamentalClass_inter_sepOmega (φ : CoherentCondition.{u, v, w} V) :
    Language.classS (fundamentalClass φ ∩ classSepOmega (fundamentalClass φ)) =
      fundamentalClass φ ∩ classSepOmega (fundamentalClass φ) := by
  refine Set.Subset.antisymm ?_ (Language.subset_classS _)
  rintro B ⟨A, ⟨hAF, hAS⟩, ⟨e⟩⟩
  exact ⟨fundamentalClass_of_embedding hAF e, fun n ↦ (hAS n).of_embedding e⟩

private theorem mem_primeDistinguished_aux [L.IsAlgebraic] (φ : CoherentCondition.{u, v, w} V)
    {A : Type w} [L.Structure A] (hA : V.Models A) (θ : L.Congruence A) :
    (θ ∈ φ.spec A hA ∧
      @IsIrreducible (φ.spec θ.Quotient (hA.quotient θ))
        (zariskiTopology φ (hA.quotient θ)) Set.univ) ↔
      θ ∈ specOfClass (fundamentalClass φ ∩ classSepOmega (fundamentalClass φ)) A := by
  have hspec_iff : θ ∈ φ.spec A hA ↔
      Bundled.of (c := L.Structure) θ.Quotient ∈ fundamentalClass φ := by
    have hφ : phi V (fundamentalClass φ) = φ := phi_fundamentalClass φ
    conv_lhs => rw [← hφ]
    rw [phi_spec, mem_specOfClass_iff_mem_classS, classS_fundamentalClass]
  rw [mem_specOfClass_iff_mem_classS, classS_fundamentalClass_inter_sepOmega]
  constructor
  · rintro ⟨hθ, hirr⟩
    have hrad : θ ∈ rspec φ hA := subset_rspecCong (φ.spec A hA) hθ
    have hsep : θ ∈ specOfClass (classSepOmega (fundamentalClass φ)) A :=
      (mem_primeRadical_aux φ hA θ).mp ⟨hrad, hirr⟩
    rw [mem_specOfClass_iff_mem_classS, classS_classSepOmega] at hsep
    exact ⟨hspec_iff.mp hθ, hsep⟩
  · rintro ⟨hF, hS⟩
    have hθ : θ ∈ φ.spec A hA := hspec_iff.mpr hF
    have hsep : θ ∈ specOfClass (classSepOmega (fundamentalClass φ)) A := by
      rw [mem_specOfClass_iff_mem_classS, classS_classSepOmega]
      exact hS
    exact ⟨hθ, ((mem_primeRadical_aux φ hA θ).mpr hsep).2⟩

/-- Coherent condition of `φ`-distinguished congruences whose quotient has irreducible
`φ`-spectrum. -/
def primeDistinguished [L.IsAlgebraic] (φ : CoherentCondition.{u, v, w} V) :
    CoherentCondition.{u, v, w} V where
  spec A _ hA :=
    {θ ∈ φ.spec A hA |
      @IsIrreducible (φ.spec θ.Quotient (hA.quotient θ))
        (zariskiTopology φ (hA.quotient θ)) Set.univ}
  comap_mem := by
    intro A B _ _ hA hB h θ hθ
    exact (mem_primeDistinguished_aux φ hA (θ.comap h)).mpr
      (comap_mem_specOfClass h ((mem_primeDistinguished_aux φ hB θ).mp hθ))
  quotCongruence_mem := by
    intro A _ hA θ ψ hle hψ
    exact (mem_primeDistinguished_aux φ (hA.quotient θ) _).mpr
      (quotCongruence_mem_specOfClass hle ((mem_primeDistinguished_aux φ hA ψ).mp hψ))

/-- Spectrum formula for `primeDistinguished φ`. -/
theorem primeDistinguished_spec [L.IsAlgebraic] (φ : CoherentCondition.{u, v, w} V)
    (A : Type w) [L.Structure A] (hA : V.Models A) :
    (primeDistinguished φ).spec A hA =
      {θ ∈ φ.spec A hA |
        @IsIrreducible (φ.spec θ.Quotient (hA.quotient θ))
           (zariskiTopology φ (hA.quotient θ)) Set.univ} := by rfl

/-- Membership characterization for `(primeDistinguished φ).spec A hA`. -/
@[simp, grind =] theorem mem_primeDistinguished_spec_iff [L.IsAlgebraic]
    (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A] (hA : V.Models A)
    {θ : L.Congruence A} :
    θ ∈ (primeDistinguished φ).spec A hA ↔
      θ ∈ φ.spec A hA ∧
        @IsIrreducible (φ.spec θ.Quotient (hA.quotient θ))
          (zariskiTopology φ (hA.quotient θ)) Set.univ := Iff.rfl

/-- `primeDistinguished φ` equals `Φ_V(F(φ) ∩ Sep_ω(F(φ)))`. -/
theorem primeDistinguished_eq_phi [L.IsAlgebraic] (φ : CoherentCondition.{u, v, w} V) :
    primeDistinguished φ = phi V (fundamentalClass φ ∩ classSepOmega (fundamentalClass φ)) := by
  ext A _ hA θ
  rw [mem_primeDistinguished_spec_iff, phi_spec]
  exact mem_primeDistinguished_aux φ hA θ

/-- For `K ⊆ Mod(V.equations)`, the fundamental class of `primeDistinguished (phi V K)` is
`IS(K) ∩ Sep_ω(K)`. -/
theorem fundamentalClass_primeDistinguished_phi [L.IsAlgebraic] (V : L.Variety)
    {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) :
    fundamentalClass (primeDistinguished (phi V K : CoherentCondition.{u, v, w} V)) =
      Language.classS K ∩ classSepOmega K := by
  rw [primeDistinguished_eq_phi, fundamentalClass_phi V hKV, classSepOmega_classS]
  have hsub : Language.classS K ∩ classSepOmega K ⊆
      Language.modelsFinEquations.{u, v, w} V.equations :=
    Set.inter_subset_left.trans (Language.classS_subset_modelsFinEquations hKV)
  rw [fundamentalClass_phi V hsub]
  refine Set.Subset.antisymm ?_ (Language.subset_classS _)
  rintro B ⟨A, ⟨hAS, hAω⟩, ⟨e⟩⟩
  refine ⟨?_, fun n ↦ (hAω n).of_embedding e⟩
  rw [← Language.classS_idem K]
  exact ⟨A, hAS, ⟨e⟩⟩

/-- Coherent condition of `φ`-radical congruences whose quotient has irreducible `φ`-spectrum. -/
def primeRadical [L.IsAlgebraic] (φ : CoherentCondition.{u, v, w} V) :
    CoherentCondition.{u, v, w} V where
  spec A _ hA :=
    {θ ∈ rspec φ hA |
      @IsIrreducible (φ.spec θ.Quotient (hA.quotient θ))
        (zariskiTopology φ (hA.quotient θ)) Set.univ}
  comap_mem := by
    intro A B _ _ hA hB h θ hθ
    exact (mem_primeRadical_aux φ hA (θ.comap h)).mpr
      (comap_mem_specOfClass h ((mem_primeRadical_aux φ hB θ).mp hθ))
  quotCongruence_mem := by
    intro A _ hA θ ψ hle hψ
    exact (mem_primeRadical_aux φ (hA.quotient θ) _).mpr
      (quotCongruence_mem_specOfClass hle ((mem_primeRadical_aux φ hA ψ).mp hψ))

/-- Spectrum formula for `primeRadical φ`. -/
theorem primeRadical_spec [L.IsAlgebraic] (φ : CoherentCondition.{u, v, w} V)
    (A : Type w) [L.Structure A] (hA : V.Models A) :
    (primeRadical φ).spec A hA =
      {θ ∈ rspec φ hA |
        @IsIrreducible (φ.spec θ.Quotient (hA.quotient θ))
          (zariskiTopology φ (hA.quotient θ)) Set.univ} := by rfl

/-- Membership characterization for `(primeRadical φ).spec A hA`. -/
@[simp, grind =] theorem mem_primeRadical_spec_iff [L.IsAlgebraic]
    (φ : CoherentCondition.{u, v, w} V) {A : Type w} [L.Structure A] (hA : V.Models A)
    {θ : L.Congruence A} :
    θ ∈ (primeRadical φ).spec A hA ↔
      θ ∈ rspec φ hA ∧
        @IsIrreducible (φ.spec θ.Quotient (hA.quotient θ))
          (zariskiTopology φ (hA.quotient θ)) Set.univ := Iff.rfl

/-- `primeRadical φ` equals `Φ_V(Sep_ω(F(φ)))`. -/
theorem primeRadical_eq_phi [L.IsAlgebraic] (φ : CoherentCondition.{u, v, w} V) :
    primeRadical φ = phi V (classSepOmega (fundamentalClass φ)) := by
  ext A _ hA θ
  rw [mem_primeRadical_spec_iff, phi_spec]
  exact mem_primeRadical_aux φ hA θ

/-- For `K ⊆ Mod(V.equations)`, `primeRadical (phi V K)` equals `phi V (classSepOmega K)`. -/
theorem primeRadical_phi_eq [L.IsAlgebraic] (V : L.Variety)
    {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) :
    primeRadical (phi V K : CoherentCondition.{u, v, w} V) = phi V (classSepOmega K) := by
  rw [primeRadical_eq_phi, fundamentalClass_phi V hKV, classSepOmega_classS]

/-- For `K ⊆ Mod(V.equations)`, the fundamental class of `primeRadical (phi V K)` is
`Sep_ω(K)`. -/
theorem fundamentalClass_primeRadical_phi [L.IsAlgebraic] (V : L.Variety)
    {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) :
    fundamentalClass (primeRadical (phi V K : CoherentCondition.{u, v, w} V)) =
      classSepOmega K := by
  rw [primeRadical_phi_eq V hKV]
  have hsub : classSepOmega K ⊆ Language.modelsFinEquations.{u, v, w} V.equations :=
    (classSepOmega_subset_classISP K).trans (classISP_subset_modelsFinEquations hKV)
  rw [fundamentalClass_phi V hsub, classS_classSepOmega]

/-- For `K ⊆ Mod(V.equations)`, the fundamental class of `primeRadical (phi V K)` is `Dis(K)`. -/
theorem fundamentalClass_primeRadical_phi_eq_classDis [L.IsAlgebraic] (V : L.Variety)
    {K : Set (Bundled.{w} L.Structure)}
    (hKV : K ⊆ Language.modelsFinEquations.{u, v, w} V.equations) :
    fundamentalClass (primeRadical (phi V K : CoherentCondition.{u, v, w} V)) = classDis K := by
  rw [fundamentalClass_primeRadical_phi V hKV, classDis_eq_classSepOmega]

end PrimeCongruences

/-! ### Counterexample on `ℤ` for `primeDistinguished` Decompositions -/

section IntCounterexample

private theorem int_cong_add {c : @Language.Congruence Language.ring ℤ
    (Language.ringStructureOfRing ℤ)} {x₁ y₁ x₂ y₂ : ℤ} (h₁ : c x₁ y₁) (h₂ : c x₂ y₂) :
    c (x₁ + x₂) (y₁ + y₂) := by
  let _ : Language.ring.Structure ℤ := Language.ringStructureOfRing ℤ
  have hfun := c.fun_equiv FirstOrder.Ring.addFunc (x := ![x₁, x₂]) (y := ![y₁, y₂]) fun i ↦ by
    fin_cases i
    · exact h₁
    · exact h₂
  simpa [Language.ringStructureOfRing_def, FirstOrder.Ring.compatibleRingOfRing] using hfun

private theorem int_cong_neg {c : @Language.Congruence Language.ring ℤ
    (Language.ringStructureOfRing ℤ)} {x y : ℤ} (h : c x y) :
    c (-x) (-y) := by
  let _ : Language.ring.Structure ℤ := Language.ringStructureOfRing ℤ
  have hfun := c.fun_equiv FirstOrder.Ring.negFunc (x := ![x]) (y := ![y]) fun i ↦ by
    fin_cases i
    exact h
  simpa [Language.ringStructureOfRing_def, FirstOrder.Ring.compatibleRingOfRing] using hfun

private theorem int_cong_mul {c : @Language.Congruence Language.ring ℤ
    (Language.ringStructureOfRing ℤ)} {x₁ y₁ x₂ y₂ : ℤ} (h₁ : c x₁ y₁) (h₂ : c x₂ y₂) :
    c (x₁ * x₂) (y₁ * y₂) := by
  let _ : Language.ring.Structure ℤ := Language.ringStructureOfRing ℤ
  have hfun := c.fun_equiv FirstOrder.Ring.mulFunc (x := ![x₁, x₂]) (y := ![y₁, y₂]) fun i ↦ by
    fin_cases i
    · exact h₁
    · exact h₂
  simpa [Language.ringStructureOfRing_def, FirstOrder.Ring.compatibleRingOfRing] using hfun

private theorem int_cong_sub_zero_iff {c : @Language.Congruence Language.ring ℤ
    (Language.ringStructureOfRing ℤ)} (x y : ℤ) :
    c x y ↔ c (x - y) 0 := by
  let _ : Language.ring.Structure ℤ := Language.ringStructureOfRing ℤ
  constructor
  · intro h
    have h' := int_cong_add h (c.refl (-y))
    simpa [sub_eq_add_neg] using h'
  · intro h
    have h' := int_cong_add h (c.refl y)
    simpa using h'

private theorem int_cong_natAbs_iff {c : @Language.Congruence Language.ring ℤ
    (Language.ringStructureOfRing ℤ)} (z : ℤ) :
    c z 0 ↔ c (z.natAbs : ℤ) 0 := by
  let _ : Language.ring.Structure ℤ := Language.ringStructureOfRing ℤ
  rcases Int.natAbs_eq z with hz | hz
  · conv_lhs => rw [hz]
  · constructor
    · intro h
      have hneg := int_cong_neg h
      have hz' : -z = (z.natAbs : ℤ) := by omega
      rwa [hz', neg_zero] at hneg
    · intro h
      have hneg := int_cong_neg h
      have hz'' : -(z.natAbs : ℤ) = z := by omega
      rwa [hz'', neg_zero] at hneg

private theorem int_cong_wellFoundedGT :
    let _ : Language.ring.Structure ℤ := Language.ringStructureOfRing ℤ
    WellFoundedGT (Language.ring.Congruence ℤ) := by
  classical
  let _ : Language.ring.Structure ℤ := Language.ringStructureOfRing ℤ
  let posSet (c : Language.ring.Congruence ℤ) : Prop := ∃ n : ℕ, 0 < n ∧ c (n : ℤ) 0
  let m : Language.ring.Congruence ℤ → WithTop ℕ := fun c ↦
    if h : posSet c then (Nat.find h : WithTop ℕ) else ⊤
  have hdvd : ∀ (c : Language.ring.Congruence ℤ) (h : posSet c) (k : ℕ),
      c (k : ℤ) 0 ↔ Nat.find h ∣ k := by
    intro c h k
    set g := Nat.find h with hg_def
    have hg_pos : 0 < g := (Nat.find_spec h).1
    have hg_rel : c (g : ℤ) 0 := (Nat.find_spec h).2
    constructor
    · intro hk
      have hmod_rel : c ((k % g : ℕ) : ℤ) 0 := by
        have hdiv : ((k % g : ℕ) : ℤ) = (k : ℤ) + -(g : ℤ) * ((k / g : ℕ) : ℤ) := by
          have hdm : (g : ℤ) * ((k / g : ℕ) : ℤ) + ((k % g : ℕ) : ℤ) = (k : ℤ) := by
            exact_mod_cast Nat.div_add_mod k g
          rw [← hdm]
          ring
        rw [hdiv]
        have hmul : c (-(g : ℤ) * ((k / g : ℕ) : ℤ)) 0 := by
          simpa using int_cong_mul (int_cong_neg hg_rel) (c.refl ((k / g : ℕ) : ℤ))
        simpa using int_cong_add hk hmul
      have hmod_zero : k % g = 0 := by
        by_contra hne
        have hlt : k % g < g := Nat.mod_lt k hg_pos
        exact Nat.find_min h hlt ⟨Nat.pos_of_ne_zero hne, hmod_rel⟩
      exact Nat.dvd_of_mod_eq_zero hmod_zero
    · rintro ⟨q, rfl⟩
      simpa using int_cong_mul hg_rel (c.refl (q : ℤ))
  have hm_anti : ∀ {c₁ c₂ : Language.ring.Congruence ℤ}, c₁ < c₂ → m c₂ < m c₁ := by
    intro c₁ c₂ hlt
    have hle : c₁ ≤ c₂ := hlt.le
    by_cases h₁ : posSet c₁
    · have ⟨n₀, hn₀_pos, hn₀_rel⟩ := h₁
      have h₂ : posSet c₂ := ⟨n₀, hn₀_pos, hle hn₀_rel⟩
      simp only [m, h₁, h₂, ↓reduceDIte]
      norm_cast
      set g₁ := Nat.find h₁
      set g₂ := Nat.find h₂
      have hg₁_pos : 0 < g₁ := (Nat.find_spec h₁).1
      have hg₁_in₂ : c₂ (g₁ : ℤ) 0 := hle (Nat.find_spec h₁).2
      have h₂_dvd_₁ : g₂ ∣ g₁ := (hdvd c₂ h₂ g₁).mp hg₁_in₂
      have hne : g₂ ≠ g₁ := by
        intro heq
        apply hlt.not_ge
        intro x y hxy
        rw [int_cong_sub_zero_iff, int_cong_natAbs_iff] at hxy ⊢
        rw [hdvd c₂ h₂] at hxy
        rw [hdvd c₁ h₁]
        change g₁ ∣ (x - y).natAbs
        rwa [← heq]
      exact Nat.lt_of_le_of_ne (Nat.le_of_dvd hg₁_pos h₂_dvd_₁) hne
    · have h₂ : posSet c₂ := by
        by_contra h₂
        apply hlt.not_ge
        intro x y hxy
        by_cases heq : x = y
        · exact heq ▸ c₁.refl x
        · exfalso
          rw [int_cong_sub_zero_iff, int_cong_natAbs_iff] at hxy
          exact h₂ ⟨(x - y).natAbs, Int.natAbs_pos.mpr (sub_ne_zero.mpr heq), hxy⟩
      simp only [m, h₁, h₂, ↓reduceDIte]
      exact WithTop.coe_lt_top _
  exact Subrelation.wf (r := InvImage (· < ·) m) (fun {_ _} h ↦ hm_anti h)
    (InvImage.wf m wellFounded_lt)

private theorem int_structure_fg :
    let _ : Language.ring.Structure ℤ := Language.ringStructureOfRing ℤ
    Language.Structure.FG Language.ring ℤ := by
  let _ : Language.ring.Structure ℤ := Language.ringStructureOfRing ℤ
  rw [Language.Structure.fg_iff]
  let S : Language.ring.Substructure ℤ := Language.Substructure.closure Language.ring ∅
  have h0 : (0 : ℤ) ∈ S := by
    simpa [Language.ringStructureOfRing_def, FirstOrder.Ring.compatibleRingOfRing] using
      S.fun_mem FirstOrder.Ring.zeroFunc (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  have h1 : (1 : ℤ) ∈ S := by
    simpa [Language.ringStructureOfRing_def, FirstOrder.Ring.compatibleRingOfRing] using
      S.fun_mem FirstOrder.Ring.oneFunc (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  have hadd : ∀ {x y : ℤ}, x ∈ S → y ∈ S → x + y ∈ S := by
    intro x y hx hy
    have hmem := S.fun_mem FirstOrder.Ring.addFunc ![x, y] fun i ↦ by
      fin_cases i
      · exact hx
      · exact hy
    simpa [Language.ringStructureOfRing_def, FirstOrder.Ring.compatibleRingOfRing] using hmem
  have hneg : ∀ {x : ℤ}, x ∈ S → -x ∈ S := by
    intro x hx
    have hmem := S.fun_mem FirstOrder.Ring.negFunc ![x] fun i ↦ by
      fin_cases i
      exact hx
    simpa [Language.ringStructureOfRing_def, FirstOrder.Ring.compatibleRingOfRing] using hmem
  have hall : ∀ z : ℤ, z ∈ S := by
    intro z
    induction z using Int.induction_on with
    | zero => exact h0
    | succ n ih => exact hadd ih h1
    | pred n ih => simpa [sub_eq_add_neg] using hadd ih (hneg h1)
  exact ⟨∅, Set.finite_empty, top_unique fun z _ ↦ hall z⟩

/-- Counterexample showing that `φ`-radical congruences need not decompose as finite intersections
of `φ`-distinguished prime congruences: over `Language.ring`, `ℤ` is congruence-Noetherian and
finitely generated, and with `K = {ZMod p | Nat.Prime p}` we have `⊥ ∈ RSpec^{Φ(K)} ℤ`, yet `⊥` is
not any finite infimum of congruences in `(primeDistinguished (phi ringVariety K)).spec ℤ` (in fact
not even in `(phi ringVariety K).spec ℤ`). -/
theorem erratum_theorem511_counterexample_int :
    let _ : Language.ring.Structure ℤ := Language.ringStructureOfRing ℤ
    let K_primes : Set (Bundled.{0} Language.ring.Structure) :=
      {B | ∃ (p : ℕ), Nat.Prime p ∧
        B = Bundled.mk (ZMod p) (Language.ringStructureOfRing (ZMod p))}
    K_primes ⊆ Language.modelsFinEquations.{0, 0, 0} Language.ringVariety.equations ∧
      Language.ringVariety.Models ℤ ∧
      WellFoundedGT (Language.ring.Congruence ℤ) ∧
      Language.Structure.FG Language.ring ℤ ∧
      (⊥ : Language.ring.Congruence ℤ) ∈
        rspec (phi Language.ringVariety K_primes) Language.int_models_ringVariety ∧
      ¬ ∃ S : Finset (Language.ring.Congruence ℤ),
        (↑S : Set (Language.ring.Congruence ℤ)) ⊆
          (primeDistinguished (phi Language.ringVariety K_primes)).spec ℤ
            Language.int_models_ringVariety ∧
          sInf (↑S : Set (Language.ring.Congruence ℤ)) = ⊥ := by
  let _ : Language.ring.Structure ℤ := Language.ringStructureOfRing ℤ
  let K_primes : Set (Bundled.{0} Language.ring.Structure) :=
    {B | ∃ (p : ℕ), Nat.Prime p ∧
      B = Bundled.mk (ZMod p) (Language.ringStructureOfRing (ZMod p))}
  have hKV : K_primes ⊆ Language.modelsFinEquations.{0, 0, 0} Language.ringVariety.equations := by
    rintro B ⟨p, _, rfl⟩
    exact ringStructureOfRing_mem_modelsFinEquations (ZMod p)
  have hbot_rspec : (⊥ : Language.ring.Congruence ℤ) ∈
      rspec (phi Language.ringVariety K_primes) Language.int_models_ringVariety := by
    rw [rspec_def, mem_rspecCong_iff]
    refine ⟨(phi Language.ringVariety K_primes).spec ℤ Language.int_models_ringVariety,
      Set.Subset.rfl, ?_⟩
    symm
    have hsep : IsSeparatedBy K_primes ℤ := by
      intro x y hne
      obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes ((x - y).natAbs + 1)
      let _ : Language.ring.Structure (ZMod p) := Language.ringStructureOfRing (ZMod p)
      refine ⟨Bundled.mk (ZMod p) (Language.ringStructureOfRing (ZMod p)), ⟨p, hp, rfl⟩,
        ringHomToLangHom (Int.castRingHom (ZMod p)), fun heq ↦ ?_⟩
      have hcast_eq : (x : ZMod p) = (y : ZMod p) := by
        simpa [ringHomToLangHom_apply] using heq
      have hsub0 : ((x - y : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_sub, sub_eq_zero]
        exact hcast_eq
      have hdvd : (p : ℤ) ∣ (x - y) := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) p).mp hsub0
      have hndvd : p ∣ (x - y).natAbs := Int.natCast_dvd.mp hdvd
      have hpos : 0 < (x - y).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
      have hle : p ≤ (x - y).natAbs := Nat.le_of_dvd hpos hndvd
      omega
    have hred := (isReduced_phi_iff_isSeparatedBy Language.ringVariety K_primes
      Language.int_models_ringVariety).mpr hsep
    rwa [isReduced_def, isReducedCong_iff, nilCong_eq_sInf] at hred
  refine ⟨hKV, Language.int_models_ringVariety, int_cong_wellFoundedGT, int_structure_fg,
    hbot_rspec, ?_⟩
  rintro ⟨S, hSsub, hSinf⟩
  have hfin_quot : ∀ θ : S, Finite θ.1.Quotient := by
    intro θ
    have hθspec : θ.1 ∈ specOfClass K_primes ℤ := (hSsub θ.2).1
    obtain ⟨B, ⟨p, hp, hBeq⟩, ⟨e⟩⟩ := mem_specOfClass_iff.mp hθspec
    have hfinB : Finite B := by
      rw [hBeq]
      have : NeZero p := ⟨hp.ne_zero⟩
      exact inferInstanceAs (Finite (ZMod p))
    exact Finite.of_injective e e.injective
  have hfin_pi : Finite (∀ θ : S, θ.1.Quotient) := inferInstance
  let f : ℤ → ∀ θ : S, θ.1.Quotient := fun z θ ↦ θ.1.quotMk z
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hrel : sInf (↑S : Set (Language.ring.Congruence ℤ)) x y := by
      rw [Language.Congruence.sInf_rel]
      intro θ hθ
      exact Language.Congruence.quotMk_eq_iff.mp (congrFun hxy ⟨θ, hθ⟩)
    rw [hSinf, Language.Congruence.bot_rel] at hrel
    exact hrel
  have hfinZ : Finite ℤ := Finite.of_injective f hfinj
  exact not_finite ℤ

end IntCounterexample

/-! ### Repaired Prime Decomposition Theorem -/

section PrimeDecomposition

variable {L : Language.{u, v}} {V : L.Variety} {A : Type w} [L.Structure A]

/-- On a Noetherian `φ`-spectrum, every `φ`-radical congruence is the infimum of a finite set of
congruences in `(primeRadical φ).spec A hA`. -/
theorem exists_finset_primeRadical_sInf_eq_of_noetherianSpace [L.IsAlgebraic]
    (φ : CoherentCondition.{u, v, w} V) (hA : V.Models A)
    (hN : @NoetherianSpace (φ.spec A hA) (zariskiTopology φ hA))
    {θ : L.Congruence A} (hθ : θ ∈ rspec φ hA) :
    ∃ P : Finset (L.Congruence A),
      (↑P : Set (L.Congruence A)) ⊆ (primeRadical φ).spec A hA ∧
        sInf (↑P : Set (L.Congruence A)) = θ := by
  classical
  let _ : TopologicalSpace (φ.spec A hA) := zariskiTopology φ hA
  let Y : Set (φ.spec A hA) := zariskiZero φ hA {p | θ p.1 p.2}
  have hYc : IsClosed Y := isClosed_zariskiTopologySpec_zariskiZeroSpec (φ.spec A hA) _
  obtain ⟨S, hSf, _, hSi, hSu⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hYc
  let P : Finset (L.Congruence A) := hSf.toFinset.image fun C ↦ psi φ hA C
  refine ⟨P, ?_, ?_⟩
  · intro η hη
    obtain ⟨C, hCS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hη)
    have hCS' : C ∈ S := hSf.mem_toFinset.mp hCS
    rw [mem_primeRadical_spec_iff]
    refine ⟨psi_mem_rspec φ hA C, ?_⟩
    have hcl : IsClosureIrreducible (zariskiClosure φ hA) C :=
      (isIrreducible_topologization_iff (zariskiClosure φ hA) C).mp (hSi C hCS')
    have hCzc : IsIrreducible (zariskiClosure φ hA C) :=
      (isIrreducible_topologization_iff (zariskiClosure φ hA) _).mpr hcl.closure
    exact (isIrreducible_zariskiClosure_iff_spec_quotient φ hA C).mp hCzc
  · have hpsiY : psi φ hA Y = θ := by
      change psiSpec (φ.spec A hA) (zariskiZeroSpec (φ.spec A hA) {p | θ p.1 p.2}) = θ
      rw [psiSpec_zariskiZeroSpec_congr, radCong_eq_self_of_mem hθ]
    rw [← hpsiY]
    ext x y
    rw [Language.Congruence.sInf_rel]
    change (∀ c ∈ (↑P : Set (L.Congruence A)), c x y) ↔ psiSpec (φ.spec A hA) Y x y
    rw [psiSpec_rel, hSu]
    constructor
    · intro h γ hγ
      obtain ⟨C, hCS, hγC⟩ := Set.mem_sUnion.mp hγ
      have hmemP : psi φ hA C ∈ (↑P : Set (L.Congruence A)) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨C, hSf.mem_toFinset.mpr hCS, rfl⟩)
      exact (psiSpec_rel (φ.spec A hA) C x y).mp (h (psi φ hA C) hmemP) γ hγC
    · intro h c hcP
      obtain ⟨C, hCSf, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hcP)
      have hCS : C ∈ S := hSf.mem_toFinset.mp hCSf
      exact (psiSpec_rel (φ.spec A hA) C x y).mpr fun γ hγC ↦
        h γ (Set.mem_sUnion.mpr ⟨C, hCS, hγC⟩)

/-- If `A` is congruence-Noetherian (`WellFoundedGT (L.Congruence A)`), then `rspecCong S` also
satisfies the ascending chain condition. -/
theorem wellFoundedGT_rspecCong_of_wellFoundedGT (S : Set (L.Congruence A))
    (hWF : WellFoundedGT (L.Congruence A)) :
    WellFoundedGT (rspecCong S) :=
  Subrelation.wf (r := InvImage (· > ·) (Subtype.val : rspecCong S → L.Congruence A))
    (fun {_ _} h ↦ h) (InvImage.wf Subtype.val hWF)

/-- If `A` is congruence-Noetherian, then the Zariski-closed sets `(zariskiClosureSpec S).Closeds`
satisfy the descending chain condition. -/
theorem wellFoundedLT_zariskiClosureSpec_closeds_of_wellFoundedGT (S : Set (L.Congruence A))
    (hWF : WellFoundedGT (L.Congruence A)) :
    WellFoundedLT (zariskiClosureSpec S).Closeds := by
  let e : (zariskiClosureSpec S).Closeds ≃o (rspecCong S)ᵒᵈ := (rspecOrderIsoCloseds S).symm
  let f : (zariskiClosureSpec S).Closeds → L.Congruence A := fun B ↦ (e B).ofDual.1
  exact Subrelation.wf (r := InvImage (· > ·) f) (fun {B₁ B₂} hlt ↦ e.strictMono hlt)
    (InvImage.wf f hWF)

/-- If `A` is congruence-Noetherian, then `zariskiTopologySpec S` is a Noetherian topological
space. -/
theorem noetherianSpace_zariskiTopologySpec_of_wellFoundedGT (S : Set (L.Congruence A))
    (hWF : WellFoundedGT (L.Congruence A)) :
    @NoetherianSpace S (zariskiTopologySpec S) := by
  let _ : TopologicalSpace S := zariskiTopologySpec S
  let ℬ : Set (Set S) := {X : Set S | (zariskiClosureSpec S).IsClosed X}
  have hℬ_inter : ∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ∩ B₂ ∈ ℬ := by
    intro B₁ hB₁ B₂ hB₂
    have hinf : (zariskiClosureSpec S).IsClosed (sInf ({B₁, B₂} : Set (Set S))) :=
      (zariskiClosureSpec S).sInf_isClosed fun B hB ↦ by
        rcases hB with rfl | rfl
        · exact hB₁
        · exact hB₂
    change (zariskiClosureSpec S).IsClosed (B₁ ∩ B₂)
    rwa [Set.sInf_eq_sInter, Set.sInter_pair] at hinf
  rw [Prebasis.noetherianSpace_iff_wellFoundedLT_of_prebasis_inter ℬ rfl hℬ_inter]
  have hclWF := wellFoundedLT_zariskiClosureSpec_closeds_of_wellFoundedGT S hWF
  exact Subrelation.wf (r := InvImage (· < ·)
      (fun B : ℬ ↦ (⟨B.1, B.2⟩ : (zariskiClosureSpec S).Closeds)))
    (fun {_ _} h ↦ h) (InvImage.wf _ hclWF)

/-- If `A` is congruence-Noetherian, then its `φ`-spectrum `zariskiTopology φ hA` is a Noetherian
topological space. -/
theorem noetherianSpace_spec_of_wellFoundedGT_congruence (φ : CoherentCondition.{u, v, w} V)
    (hA : V.Models A) (hWF : WellFoundedGT (L.Congruence A)) :
    @NoetherianSpace (φ.spec A hA) (zariskiTopology φ hA) :=
  noetherianSpace_zariskiTopologySpec_of_wellFoundedGT (φ.spec A hA) hWF

/-- Repaired prime decomposition theorem for congruence-Noetherian algebras: if
`WellFoundedGT (L.Congruence A)`, then every `φ`-radical congruence is a finite infimum of
congruences in `(primeRadical φ).spec A hA`. -/
theorem exists_finset_primeRadical_sInf_eq_of_congruenceNoetherian [L.IsAlgebraic]
    (φ : CoherentCondition.{u, v, w} V) (hA : V.Models A)
    (hWF : WellFoundedGT (L.Congruence A)) {θ : L.Congruence A} (hθ : θ ∈ rspec φ hA) :
    ∃ P : Finset (L.Congruence A),
      (↑P : Set (L.Congruence A)) ⊆ (primeRadical φ).spec A hA ∧
        sInf (↑P : Set (L.Congruence A)) = θ :=
  exists_finset_primeRadical_sInf_eq_of_noetherianSpace φ hA
    (noetherianSpace_spec_of_wellFoundedGT_congruence φ hA hWF) hθ

end PrimeDecomposition

end Papers.arxiv_2510_23647
