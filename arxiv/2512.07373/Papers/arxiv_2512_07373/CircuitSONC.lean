module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L.
   Telek, "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.CopositivityCriterion
public import Papers.arxiv_2512_07373.NonseparableGeometry

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Normed.Affine.AddTorsor.Bases

/-!
# Circuit Signomials, SONC Cones, and Extended-Circuit Decompositions

Extended circuits, circuits, circuit signomials, SONC decompositions/cones, logarithmic-affine
singular zeros of copositive circuits (Lemma 3.7), Remark 3.8 invariance, Lemma 3.9, Lemma 3.10,
and Prop. 3.11 (`arXiv:2512.07373v3`, `main.tex:1420-1713`), formalized under standard Lean
axioms.

## Source correspondence

Source: E. Feliu, J. Ferrer, M. L. Telek, *Copositivity, discriminants and nonseparable signed
supports*, `arXiv:2512.07373v3` (`main.tex`).
- Sec. 3.2: `IsExtendedCircuit`, `IsCircuit`, `IsCircuitSignomial`, `IsSONC`, `soncCone`,
  `copositiveCone`, `soncSupportCone`, `copositiveSupportCone`, `IsSONCSignedSupport`,
  `IsSONCLaurent`, `IsSONCLaurentSignedSupport`.
- Remark 2.2, Lemma 3.7:
  `mem_posSingSet_iff_mem_posZeroSet_of_isCopositive`, `supportOrth`,
  `posSingSet_eq_empty_or_coordExp_coset_of_isCircuitSignomial`,
  `subsingleton_posSingSet_of_isSONC_intrinsicInterior`, `subsingleton_posSingSet_of_isSONC`,
  `ncard_posSingSet_le_one_of_isSONC`.
- Remark 3.8: scaling,
  affine-equivalence, embedding, and projection invariance.
- Lemma 3.9, Lemma 3.10,
  Proposition 3.11 (Eq. (3.7), `main.tex:1693-1713`):
  `isCopositive_of_isCircuitSignomial_posSingSet_nonempty`, `vertexBarycentricCoord`,
  `one_mem_posSingSet_iff_barycentric_sum`, `extendedCircuitComponent`,
  `exists_circuit_sum_of_isExtendedCircuit_posSingSet_nonempty`,
  `isSONC_of_isExtendedCircuit_posSingSet_nonempty`.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

private lemma sum_subtype_coe {α E : Type*} [AddCommMonoid E] (s : Finset α) (f : α → E) :
    ∑ a : ↥s, f a.1 = ∑ a ∈ s, f a := Finset.sum_attach s f

/-! ### 1. Extended circuits, circuits, circuit signomials, SONC decompositions, and cones -/

section CircuitsAndSONCCones

/-- Disjoint finite sets $(\mathcal{A}_+, \mathcal{A}_-)$ form an **extended circuit** if either
$\#\mathcal{A} = \#\mathcal{A}_+ = 1$ or $\mathrm{conv}(\mathcal{A})$ is a simplex with vertices
$\mathcal{A}_+$, formalized under standard Lean axioms. -/
def IsExtendedCircuit {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) : Prop :=
  Disjoint Apos Aneg ∧ (((Apos ∪ Aneg).card = 1 ∧ Apos.card = 1) ∨ (Apos.Nonempty ∧
    AffineIndependent ℝ (Subtype.val : ↥Apos → (Fin n → ℝ)) ∧
    polytopeVertices (supportHull (Apos ∪ Aneg)) = (Apos : Set (Fin n → ℝ))))
theorem isExtendedCircuit_def {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    IsExtendedCircuit Apos Aneg = (Disjoint Apos Aneg ∧ (((Apos ∪ Aneg).card = 1 ∧ Apos.card = 1) ∨
      (Apos.Nonempty ∧ AffineIndependent ℝ (Subtype.val : ↥Apos → (Fin n → ℝ)) ∧
      polytopeVertices (supportHull (Apos ∪ Aneg)) = (Apos : Set (Fin n → ℝ))))) := by rfl
@[grind =] theorem isExtendedCircuit_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} : IsExtendedCircuit Apos Aneg ↔ Disjoint Apos Aneg ∧
      Apos.Nonempty ∧ AffineIndependent ℝ (Subtype.val : ↥Apos → (Fin n → ℝ)) ∧
        (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos := by
  rw [isExtendedCircuit_def]; refine ⟨?_, fun ⟨hd, hne, ha, hs⟩ ↦ ⟨hd, Or.inr ⟨hne, ha, ?_⟩⟩⟩
  · rintro ⟨hd, ⟨hU, hP⟩ | ⟨hne, ha, hv⟩⟩
    · have _ : Subsingleton ↥Apos := Fintype.card_le_one_iff_subsingleton.mp (by simp [hP])
      have hn : Aneg = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦
        Finset.disjoint_left.mp hd ((Finset.eq_of_subset_of_card_le Finset.subset_union_left
          (by omega : (Apos ∪ Aneg).card ≤ Apos.card)) ▸ Finset.mem_union_right _ hb) hb
      exact ⟨hd, Finset.card_pos.mp (by omega), affineIndependent_of_subsingleton ℝ _, by simp [hn]⟩
    · have hc := (isPolytope_supportHull (Apos ∪ Aneg)).convexHull_extremePoints
      rw [← polytopeVertices_def, hv, ← supportHull_def] at hc
      exact ⟨hd, hne, ha, hc ▸ (Finset.coe_subset.mpr Finset.subset_union_right).trans
        (subset_supportHull (Apos ∪ Aneg))⟩
  · rw [supportHull_union_eq_left hs, polytopeVertices_supportHull_of_affineIndependent ha]
theorem IsExtendedCircuit.disjoint {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (h : IsExtendedCircuit Apos Aneg) : Disjoint Apos Aneg :=
  (isExtendedCircuit_iff.mp h).1
theorem IsExtendedCircuit.apos_nonempty {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (h : IsExtendedCircuit Apos Aneg) : Apos.Nonempty :=
  (isExtendedCircuit_iff.mp h).2.1
theorem IsExtendedCircuit.affineIndependent {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (h : IsExtendedCircuit Apos Aneg) :
    AffineIndependent ℝ (Subtype.val : ↥Apos → (Fin n → ℝ)) := (isExtendedCircuit_iff.mp h).2.2.1
theorem IsExtendedCircuit.neg_subset_supportHull {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (h : IsExtendedCircuit Apos Aneg) :
    (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos := (isExtendedCircuit_iff.mp h).2.2.2
theorem IsExtendedCircuit.supportHull_union_eq {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (h : IsExtendedCircuit Apos Aneg) :
    supportHull (Apos ∪ Aneg) = supportHull Apos :=
  supportHull_union_eq_left h.neg_subset_supportHull
theorem IsExtendedCircuit.polytopeVertices_eq {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (h : IsExtendedCircuit Apos Aneg) :
    polytopeVertices (supportHull (Apos ∪ Aneg)) = (Apos : Set (Fin n → ℝ)) := by
  rw [h.supportHull_union_eq, polytopeVertices_supportHull_of_affineIndependent h.affineIndependent]
/-- Disjoint finite sets $(\mathcal{A}_+, \mathcal{A}_-)$ form a **circuit** if either
$\#\mathcal{A} = \#\mathcal{A}_+ = 1$ or it is an extended circuit with $\#\mathcal{A}_- = 1$ and
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, formalized under
standard Lean axioms. -/
def IsCircuit {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) : Prop :=
  Disjoint Apos Aneg ∧ ((Apos.card = 1 ∧ Aneg = ∅) ∨ (IsExtendedCircuit Apos Aneg ∧
    Aneg.card = 1 ∧ (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos)))
theorem isCircuit_def {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    IsCircuit Apos Aneg = (Disjoint Apos Aneg ∧ ((Apos.card = 1 ∧ Aneg = ∅) ∨
      (IsExtendedCircuit Apos Aneg ∧ Aneg.card = 1 ∧
        (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos)))) := by rfl
theorem isCircuit_iff {n : ℕ} [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)} :
    IsCircuit Apos Aneg ↔ Disjoint Apos Aneg ∧ ((Apos.card = 1 ∧ Aneg = ∅) ∨
      (IsExtendedCircuit Apos Aneg ∧ Aneg.card = 1 ∧
        (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))) := by rw [isCircuit_def]
theorem IsCircuit.disjoint {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (h : IsCircuit Apos Aneg) : Disjoint Apos Aneg :=
  (isCircuit_iff.mp h).1
theorem IsCircuit.isExtendedCircuit {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (h : IsCircuit Apos Aneg) : IsExtendedCircuit Apos Aneg := by
  rcases (isCircuit_iff.mp h).2 with ⟨hc, rfl⟩ | ⟨hext, _, _⟩
  · have _ : Subsingleton ↥Apos := Fintype.card_le_one_iff_subsingleton.mp (by simp [hc])
    exact isExtendedCircuit_iff.mpr ⟨Finset.disjoint_empty_right Apos,
      Finset.card_pos.mp (by omega), affineIndependent_of_subsingleton ℝ _, by simp⟩
  · exact hext
theorem IsCircuit.apos_nonempty {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (h : IsCircuit Apos Aneg) : Apos.Nonempty :=
  h.isExtendedCircuit.apos_nonempty
theorem IsCircuit.affineIndependent {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (h : IsCircuit Apos Aneg) :
    AffineIndependent ℝ (Subtype.val : ↥Apos → (Fin n → ℝ)) := h.isExtendedCircuit.affineIndependent
theorem IsCircuit.neg_subset_intrinsicInterior {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (h : IsCircuit Apos Aneg) :
    (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos) := by
  rcases (isCircuit_iff.mp h).2 with ⟨_, rfl⟩ | ⟨_, _, hint⟩ <;> simp_all
theorem IsCircuit.neg_eq_empty_or_exists_singleton {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (h : IsCircuit Apos Aneg) : (Apos.card = 1 ∧ Aneg = ∅) ∨
      ∃ b : Fin n → ℝ, Aneg = {b} ∧ b ∈ intrinsicInterior ℝ (supportHull Apos) := by
  rcases (isCircuit_iff.mp h).2 with ⟨hc, rfl⟩ | ⟨_, hcard, hint⟩
  · exact Or.inl ⟨hc, rfl⟩
  · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hcard; exact Or.inr ⟨b, rfl, hint (by simp)⟩
theorem isCircuit_of_singleton {n : ℕ} [DecidableEq (Fin n → ℝ)] (a : Fin n → ℝ) :
    IsCircuit {a} ∅ :=
  isCircuit_iff.mpr ⟨Finset.disjoint_empty_right _, Or.inl ⟨Finset.card_singleton a, rfl⟩⟩
theorem isCircuit_of_affineIndependent_mem_intrinsicInterior {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos : Finset (Fin n → ℝ)} {b : Fin n → ℝ} (hnot : b ∉ Apos) (hne : Apos.Nonempty)
    (haff : AffineIndependent ℝ (Subtype.val : ↥Apos → (Fin n → ℝ)))
    (hb : b ∈ intrinsicInterior ℝ (supportHull Apos)) : IsCircuit Apos {b} :=
  isCircuit_iff.mpr ⟨Finset.disjoint_singleton_right.mpr hnot, Or.inr ⟨isExtendedCircuit_iff.mpr
    ⟨Finset.disjoint_singleton_right.mpr hnot, hne, haff,
      by simpa using intrinsicInterior_subset hb⟩, Finset.card_singleton b, by simpa using hb⟩⟩
/-- A signomial $f \in \mathcal{S}_n$ is a **circuit signomial** if $(\mathcal{A}_+(f),
\mathcal{A}_-(f))$ is a circuit, formalized under standard Lean axioms. -/
def IsCircuitSignomial {n : ℕ} [DecidableEq (Fin n → ℝ)] (f : RealSignomial n) : Prop :=
  IsCircuit (posSupport f) (negSupport f)
theorem isCircuitSignomial_def {n : ℕ} [DecidableEq (Fin n → ℝ)] (f : RealSignomial n) :
    IsCircuitSignomial f = IsCircuit (posSupport f) (negSupport f) := by rfl
theorem isCircuitSignomial_iff_of_hasSignedSupport {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {f : RealSignomial n} {Apos Aneg : Finset (Fin n → ℝ)} (hf : HasSignedSupport f Apos Aneg) :
    IsCircuitSignomial f ↔ IsCircuit Apos Aneg :=
  let ⟨hp, hn⟩ := hasSignedSupport_def f Apos Aneg ▸ hf; by rw [isCircuitSignomial_def, hp, hn]
theorem IsCircuitSignomial.of_hasSignedSupport {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {f : RealSignomial n} {Apos Aneg : Finset (Fin n → ℝ)} (hf : HasSignedSupport f Apos Aneg)
    (hcirc : IsCircuit Apos Aneg) : IsCircuitSignomial f :=
  (isCircuitSignomial_iff_of_hasSignedSupport hf).mpr hcirc
theorem IsCircuitSignomial.smul_pos {n : ℕ} [DecidableEq (Fin n → ℝ)] {r : ℝ} (hr : 0 < r)
    {f : RealSignomial n} (hf : IsCircuitSignomial f) : IsCircuitSignomial (r • f) := by
  rwa [isCircuitSignomial_def,
    show posSupport (r • f) = posSupport f from by ext; simp [mem_posSupport_iff, hr],
    show negSupport (r • f) = negSupport f from by
      ext; simp [mem_negSupport_iff, mul_neg_iff, hr, hr.not_gt]]
/-- A signomial $f \in \mathcal{S}_n$ **is SONC** if it is a nonempty finite sum of copositive
circuit signomials, formalized under standard Lean axioms. -/
def IsSONC {n : ℕ} [DecidableEq (Fin n → ℝ)] (f : RealSignomial n) : Prop :=
  ∃ (r : ℕ), 0 < r ∧ ∃ q : Fin r → RealSignomial n,
    (∀ i, IsCircuitSignomial (q i) ∧ IsCopositive (q i)) ∧ f = ∑ i, q i
theorem isSONC_def {n : ℕ} [DecidableEq (Fin n → ℝ)] (f : RealSignomial n) :
    IsSONC f = (∃ (r : ℕ), 0 < r ∧ ∃ q : Fin r → RealSignomial n,
      (∀ i, IsCircuitSignomial (q i) ∧ IsCopositive (q i)) ∧ f = ∑ i, q i) := by rfl
theorem isSONC_iff {n : ℕ} [DecidableEq (Fin n → ℝ)] {f : RealSignomial n} :
    IsSONC f ↔ ∃ (r : ℕ), 0 < r ∧ ∃ q : Fin r → RealSignomial n,
      (∀ i, IsCircuitSignomial (q i) ∧ IsCopositive (q i)) ∧ f = ∑ i, q i := by rw [isSONC_def]
theorem IsSONC.isCopositive {n : ℕ} [DecidableEq (Fin n → ℝ)] {f : RealSignomial n}
    (hf : IsSONC f) : IsCopositive f :=
  let ⟨_, _, _, hq, heq⟩ := isSONC_iff.mp hf
  heq ▸ isCopositive_finset_sum Finset.univ fun i _ ↦ (hq i).2
theorem IsCircuitSignomial.isSONC {n : ℕ} [DecidableEq (Fin n → ℝ)] {q : RealSignomial n}
    (hq_circ : IsCircuitSignomial q) (hq_cop : IsCopositive q) : IsSONC q :=
  isSONC_iff.mpr ⟨1, Nat.zero_lt_one, fun _ ↦ q, fun _ ↦ ⟨hq_circ, hq_cop⟩, by simp⟩
theorem IsSONC.add {n : ℕ} [DecidableEq (Fin n → ℝ)] {f g : RealSignomial n}
    (hf : IsSONC f) (hg : IsSONC g) : IsSONC (f + g) := by
  obtain ⟨r₁, hr₁, q₁, hq₁, rfl⟩ := isSONC_iff.mp hf
  obtain ⟨r₂, _, q₂, hq₂, rfl⟩ := isSONC_iff.mp hg
  exact isSONC_iff.mpr ⟨r₁ + r₂, Nat.add_pos_left hr₁ r₂, Fin.addCases q₁ q₂,
    Fin.addCases (fun j ↦ by simpa using hq₁ j) (fun k ↦ by simpa using hq₂ k),
    by rw [Fin.sum_univ_add]; simp⟩
theorem IsSONC.smul_pos {n : ℕ} [DecidableEq (Fin n → ℝ)] {c : ℝ} (hc : 0 < c)
    {f : RealSignomial n} (hf : IsSONC f) : IsSONC (c • f) :=
  let ⟨r, hr, q, hq, heq⟩ := isSONC_iff.mp hf
  isSONC_iff.mpr ⟨r, hr, fun i ↦ c • q i, fun i ↦ ⟨(hq i).1.smul_pos hc, (hq i).2.smul hc.le⟩,
    heq ▸ Finset.smul_sum⟩
theorem isSONC_finset_sum {n : ℕ} [DecidableEq (Fin n → ℝ)] {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {q : ι → RealSignomial n} (hq : ∀ i ∈ s, IsSONC (q i)) :
    IsSONC (∑ i ∈ s, q i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hq a (Finset.mem_singleton_self a)
  | @cons a s _ _ ih =>
    rw [Finset.sum_cons]
    exact (hq a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hq i (Finset.mem_cons_of_mem hi))
/-- The **SONC cone** $\mathcal{C}_{\mathrm{SONC}, n}$, formalized under standard Lean axioms. -/
def soncCone (n : ℕ) [DecidableEq (Fin n → ℝ)] : Set (RealSignomial n) := {f | IsSONC f}
theorem soncCone_def (n : ℕ) [DecidableEq (Fin n → ℝ)] : soncCone n = {f | IsSONC f} := by rfl
@[simp, grind =] theorem mem_soncCone_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {f : RealSignomial n} : f ∈ soncCone n ↔ IsSONC f := by rw [soncCone_def]; rfl
/-- The **copositive cone** $\mathcal{C}_n$, formalized under standard Lean axioms. -/
def copositiveCone (n : ℕ) : Set (RealSignomial n) := {f | IsCopositive f}
theorem copositiveCone_def (n : ℕ) : copositiveCone n = {f | IsCopositive f} := by rfl
@[simp, grind =] theorem mem_copositiveCone_iff {n : ℕ} {f : RealSignomial n} :
    f ∈ copositiveCone n ↔ IsCopositive f := by rw [copositiveCone_def]; rfl
theorem soncCone_subset_copositiveCone (n : ℕ) [DecidableEq (Fin n → ℝ)] :
    soncCone n ⊆ copositiveCone n := fun _ hf ↦ (mem_soncCone_iff.mp hf).isCopositive
/-- The **SONC support cone** $\mathcal{C}_{\mathrm{SONC}}(\mathcal{A}_+, \mathcal{A}_-)$,
formalized under standard Lean axioms. -/
def soncSupportCone {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    Set (RealSignomial n) := soncCone n ∩ signomialSet Apos Aneg
theorem soncSupportCone_def {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    soncSupportCone Apos Aneg = soncCone n ∩ signomialSet Apos Aneg := by rfl
@[grind =] theorem mem_soncSupportCone_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {f : RealSignomial n} :
    f ∈ soncSupportCone Apos Aneg ↔ IsSONC f ∧ HasSignedSupport f Apos Aneg := by
  rw [soncSupportCone_def, Set.mem_inter_iff, mem_soncCone_iff, mem_signomialSet_iff]
/-- The **copositive support cone** $\mathcal{C}(\mathcal{A}_+, \mathcal{A}_-)$, formalized under
standard Lean axioms. -/
def copositiveSupportCone {n : ℕ} (Apos Aneg : Finset (Fin n → ℝ)) : Set (RealSignomial n) :=
  copositiveCone n ∩ signomialSet Apos Aneg
theorem copositiveSupportCone_def {n : ℕ} (Apos Aneg : Finset (Fin n → ℝ)) :
    copositiveSupportCone Apos Aneg = copositiveCone n ∩ signomialSet Apos Aneg := by rfl
@[grind =] theorem mem_copositiveSupportCone_iff {n : ℕ} {Apos Aneg : Finset (Fin n → ℝ)}
    {f : RealSignomial n} :
    f ∈ copositiveSupportCone Apos Aneg ↔ IsCopositive f ∧ HasSignedSupport f Apos Aneg := by
  rw [copositiveSupportCone_def, Set.mem_inter_iff, mem_copositiveCone_iff, mem_signomialSet_iff]
theorem soncSupportCone_subset_copositiveSupportCone {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) :
    soncSupportCone Apos Aneg ⊆ copositiveSupportCone Apos Aneg := by
  rw [soncSupportCone_def, copositiveSupportCone_def]
  exact Set.inter_subset_inter_left _ (soncCone_subset_copositiveCone n)
/-- A signed support $(\mathcal{A}_+, \mathcal{A}_-)$ is a **SONC signed support** if
$\mathcal{C}(\mathcal{A}_+, \mathcal{A}_-) = \mathcal{C}_{\mathrm{SONC}}(\mathcal{A}_+,
\mathcal{A}_-)$, formalized under standard Lean axioms. -/
def IsSONCSignedSupport {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) : Prop :=
  copositiveSupportCone Apos Aneg = soncSupportCone Apos Aneg
theorem isSONCSignedSupport_def {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    IsSONCSignedSupport Apos Aneg =
      (copositiveSupportCone Apos Aneg = soncSupportCone Apos Aneg) := by rfl
theorem isSONCSignedSupport_iff {n : ℕ} [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)} :
    IsSONCSignedSupport Apos Aneg ↔ ∀ f ∈ signomialSet Apos Aneg, IsCopositive f → IsSONC f := by
  rw [isSONCSignedSupport_def]
  exact ⟨fun h _ hf hc ↦ (mem_soncSupportCone_iff.mp
      (h ▸ mem_copositiveSupportCone_iff.mpr ⟨hc, mem_signomialSet_iff.mp hf⟩)).1,
    fun h ↦ Set.Subset.antisymm (fun _ hf ↦ let ⟨hc, hs⟩ := mem_copositiveSupportCone_iff.mp hf
      mem_soncSupportCone_iff.mpr ⟨h _ (mem_signomialSet_iff.mpr hs) hc, hs⟩)
      (soncSupportCone_subset_copositiveSupportCone _ _)⟩
/-- A real Laurent polynomial **is SONC** if its embedded signomial is SONC, formalized under
standard Lean axioms. -/
def IsSONCLaurent {n : ℕ} [DecidableEq (Fin n → ℝ)] (p : LaurentPoly n ℝ) : Prop :=
  IsSONC (laurentToSignomial p)
theorem isSONCLaurent_def {n : ℕ} [DecidableEq (Fin n → ℝ)] (p : LaurentPoly n ℝ) :
    IsSONCLaurent p = IsSONC (laurentToSignomial p) := by rfl
@[simp, grind =] theorem isSONCLaurent_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {p : LaurentPoly n ℝ} :
    IsSONCLaurent p ↔ IsSONC (laurentToSignomial p) := by rw [isSONCLaurent_def]
/-- An integer-exponent signed support $(\mathcal{A}_+, \mathcal{A}_-) \subseteq \mathbb{Z}^n
\times \mathbb{Z}^n$ is a **SONC signed support** if its real embedding is SONC, formalized under
standard Lean axioms. -/
def IsSONCLaurentSignedSupport {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) : Prop :=
  IsSONCSignedSupport (castSupport Apos) (castSupport Aneg)
theorem isSONCLaurentSignedSupport_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) : IsSONCLaurentSignedSupport Apos Aneg =
      IsSONCSignedSupport (castSupport Apos) (castSupport Aneg) := by rfl
theorem isSONCLaurentSignedSupport_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)} : IsSONCLaurentSignedSupport Apos Aneg ↔
      IsSONCSignedSupport (castSupport Apos) (castSupport Aneg) := by
  rw [isSONCLaurentSignedSupport_def]

end CircuitsAndSONCCones

/-! ### 2. Remark 2.2, Lemma 3.9, and Lemma 3.7 -/

section SingularZerosOfCircuitsAndSONC

/-- **Remark 2.2**: for any copositive signomial $f$,
$\mathrm{Sing}_{>0}(f) = V_{>0}(f)$, formalized under standard Lean axioms. -/
theorem mem_posSingSet_iff_mem_posZeroSet_of_isCopositive {n : ℕ} {f : RealSignomial n}
    (hf : IsCopositive f) {x : Fin n → ℝ} : x ∈ posSingSet f ↔ x ∈ posZeroSet f := by
  refine ⟨fun hx ↦ posSingSet_subset_posZeroSet f hx, fun hx ↦ ?_⟩
  obtain ⟨hx₀, hz⟩ := mem_posZeroSet_iff.mp hx
  refine mem_posSingSet_iff_fderiv_eq_zero.mpr ⟨hx₀, hz, IsLocalMin.fderiv_eq_zero ?_⟩
  filter_upwards [(Signomial.isOpen_posOrthant n).mem_nhds hx₀] with y hy; rw [hz]
  exact isCopositive_iff.mp hf y hy
/-- Euclidean orthogonal complement $\mathrm{Aff}(\mathcal{A})^\perp$, formalized under standard
Lean axioms. -/
def supportOrth {n : ℕ} (A : Finset (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := {u | ∀ a ∈ A, ∀ b ∈ A, ∑ i : Fin n, (a i - b i) * u i = 0}
  zero_mem' := fun _ _ _ _ ↦ by simp
  add_mem' := fun hu hv a ha b hb ↦ by
    simp [mul_add, Finset.sum_add_distrib, hu a ha b hb, hv a ha b hb]
  smul_mem' := fun c v hu a ha b hb ↦ by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hu ⊢
    rw [show ∑ i, (a i - b i) * (c * v i) = c * ∑ i, (a i - b i) * v i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hu a ha b hb, mul_zero]
@[grind =] theorem mem_supportOrth_iff {n : ℕ} {A : Finset (Fin n → ℝ)} {u : Fin n → ℝ} :
    u ∈ supportOrth A ↔ ∀ a ∈ A, ∀ b ∈ A, ∑ i : Fin n, (a i - b i) * u i = 0 := Iff.rfl
theorem mem_supportOrth_iff_of_mem {n : ℕ} {A : Finset (Fin n → ℝ)} {b₀ : Fin n → ℝ}
    (hb₀ : b₀ ∈ A) {u : Fin n → ℝ} :
    u ∈ supportOrth A ↔ ∀ a ∈ A, ∑ i : Fin n, (a i - b₀ i) * u i = 0 := by
  refine ⟨fun hu a ha ↦ hu a ha b₀ hb₀, fun h a ha b hb ↦ ?_⟩
  rw [show (∑ i, (a i - b i) * u i) = (∑ i, (a i - b₀ i) * u i) - ∑ i, (b i - b₀ i) * u i by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    h a ha, h b hb, sub_self]
/-- Membership in `supportOrth A` coincides with membership in `((vectorSpan ℝ A)ᗮ)`, formalized
under standard Lean axioms. -/
theorem mem_supportOrth_iff_mem_orthogonal {n : ℕ} {A : Finset (Fin n → ℝ)} {u : Fin n → ℝ} :
    u ∈ supportOrth A ↔ (EuclideanSpace.equiv (Fin n) ℝ).symm u ∈
      (Submodule.map (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap
        (vectorSpan ℝ (A : Set (Fin n → ℝ))))ᗮ := by
  let E := EuclideanSpace.equiv (Fin n) ℝ
  have hi (v w : Fin n → ℝ) : inner ℝ (E.symm v) (E.symm w) = ∑ i : Fin n, v i * w i := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [E, mul_comm]
  rw [Submodule.mem_orthogonal']; refine ⟨fun hu _ hv ↦ ?_, fun horth a ha b hb ↦ ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ i, u i * x i
        map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
    have hle : vectorSpan ℝ (A : Set (Fin n → ℝ)) ≤ LinearMap.ker φ := Submodule.span_le.mpr
      fun _ ⟨a, ha, b, hb, h⟩ ↦ by simpa [φ, ← h, vsub_eq_sub, mul_comm] using hu a ha b hb
    change inner ℝ (E.symm u) (E.symm w) = 0; rw [hi]; exact hle hw
  · have h0 := horth _ (Submodule.mem_map_of_mem (vsub_mem_vectorSpan ℝ ha hb))
    change inner ℝ (E.symm u) (E.symm (a -ᵥ b)) = 0 at h0
    rw [hi] at h0; simpa [vsub_eq_sub, mul_comm] using h0
private lemma eq_of_affineIndependent_sum_eq {n : ℕ} {V : Finset (Fin n → ℝ)}
    (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ))) {u v : ↥V → ℝ}
    (h1 : ∑ a : ↥V, u a = ∑ a : ↥V, v a) (h2 : ∑ a : ↥V, u a • a.1 = ∑ a : ↥V, v a • a.1)
    (a : ↥V) : u a = v a :=
  sub_eq_zero.mp <| (affineIndependent_iff.mp hV) Finset.univ (fun x ↦ u x - v x)
    (by simp only [Finset.sum_sub_distrib, h1, sub_self])
    (by simp only [sub_smul, Finset.sum_sub_distrib, h2, sub_self]) a (Finset.mem_univ a)
private lemma circuit_posSingSet_exp_identity {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {f : RealSignomial n} {b : Fin n → ℝ} (hcirc : IsCircuit (posSupport f) {b})
    (hneg : negSupport f = {b}) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ posSingSet f) :
    ∃ (w : ↥(posSupport f) → ℝ) (cb : ℝ), 0 < cb ∧ (∀ a, 0 < w a) ∧ ∀ z : Fin n → ℝ,
      evalSignomial f (x₀ * coordExp z) = cb * Real.exp (∑ i : Fin n, b i * z i) *
        ∑ a : ↥(posSupport f), w a * (Real.exp (∑ i : Fin n, (a.1 i - b i) * z i) -
          (1 + ∑ i : Fin n, (a.1 i - b i) * z i)) := by
  have haff := hcirc.affineIndependent
  have hb_int :=
    hcirc.neg_subset_intrinsicInterior (Finset.mem_coe.mpr (Finset.mem_singleton_self b))
  rw [supportHull_def, ← Subtype.range_coe (s := (posSupport f : Set (Fin n → ℝ)))] at hb_int
  obtain ⟨w, hw_pos, hw_sum, hw_comb⟩ := haff.mem_intrinsicInterior_convexHull_iff.mp hb_int
  have hw_lin : ∑ a : ↥(posSupport f), w a • a.1 = b := by
    rw [← Finset.univ.affineCombination_eq_linear_combination _ _ hw_sum, hw_comb]
  have hx₀_orth := (mem_posSingSet_iff.mp hx₀).1; let g := scaleSignomial x₀ f; let cb := -g b
  have hg_supp : HasSignedSupport g (posSupport f) {b} :=
    (hasSignedSupport_scaleSignomial_iff hx₀_orth).mpr (hasSignedSupport_def f _ _ ▸ ⟨rfl, hneg⟩)
  have hcb : 0 < cb := by
    dsimp [cb]; rw [neg_pos, ← mem_negSupport_iff, negSupport_scaleSignomial hx₀_orth, hneg]; simp
  obtain ⟨hsum_g, hlin_g⟩ := (one_mem_posSingSet_iff_of_hasSignedSupport hg_supp).mp
    ((one_mem_posSingSet_scaleSignomial_iff hx₀_orth).mpr hx₀)
  simp only [Finset.sum_singleton] at hsum_g hlin_g
  have hg_eq : ∀ a : ↥(posSupport f), g a.1 = cb * w a := eq_of_affineIndependent_sum_eq haff
    (by rw [sum_subtype_coe (posSupport f) g, hsum_g, ← Finset.mul_sum, hw_sum, mul_one])
    (by rw [sum_subtype_coe (posSupport f) (fun u ↦ g u • u), hlin_g,
      show (-g b) • b = cb • b from rfl]; simp_rw [mul_smul, ← Finset.smul_sum, hw_lin])
  refine ⟨w, cb, hcb, hw_pos, fun z ↦ ?_⟩
  rw [← evalSignomial_scaleSignomial hx₀_orth (coordExp_mem_posOrthant z) f,
    evalSignomial_of_hasSignedSupport hg_supp, Finset.sum_singleton,
    ← sum_subtype_coe (posSupport f) fun a ↦ g a * Signomial.monomialRpow a (coordExp z)]
  simp_rw [hg_eq, monomialRpow_coordExp]
  have hlin0 : ∑ a : ↥(posSupport f), w a * ∑ i, (a.1 i - b i) * z i = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hc : ∑ a : ↥(posSupport f), w a * a.1 i = b i := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw_lin i
    simp_rw [← mul_assoc, ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hw_sum, one_mul, hc, sub_self, zero_mul]
  have hexp : ∑ a : ↥(posSupport f), cb * w a * Real.exp (∑ i, a.1 i * z i) =
      cb * Real.exp (∑ i, b i * z i) *
        ∑ a : ↥(posSupport f), w a * Real.exp (∑ i, (a.1 i - b i) * z i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show ∑ i, a.1 i * z i = (∑ i, b i * z i) + ∑ i, (a.1 i - b i) * z i by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, Real.exp_add]
    ring
  rw [show ∑ a : ↥(posSupport f), w a * (Real.exp (∑ i, (a.1 i - b i) * z i) -
        (1 + ∑ i, (a.1 i - b i) * z i)) =
      (∑ a : ↥(posSupport f), w a * Real.exp (∑ i, (a.1 i - b i) * z i)) - 1 by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_add, mul_one, Finset.sum_add_distrib, hw_sum,
      hlin0, add_zero]]
  change _ - cb * Real.exp (∑ i, b i * z i) = _; rw [hexp, mul_sub, mul_one]
/-- **Lemma 3.9**: any circuit signomial with a
positive singular zero is copositive, formalized under standard Lean axioms. -/
theorem isCopositive_of_isCircuitSignomial_posSingSet_nonempty {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {f : RealSignomial n} (hf : IsCircuitSignomial f) (hne : (posSingSet f).Nonempty) :
    IsCopositive f := by
  rcases hf.neg_eq_empty_or_exists_singleton with ⟨_, hneg_empty⟩ | ⟨b, hneg_eq, _⟩
  · exact isCopositive_of_negSupport_empty hneg_empty
  · obtain ⟨x₀, hx₀⟩ := hne; have hx₀_orth := (mem_posSingSet_iff.mp hx₀).1
    obtain ⟨w, cb, hcb, hw_pos, heq⟩ := circuit_posSingSet_exp_identity (hneg_eq ▸ hf) hneg_eq hx₀
    refine isCopositive_iff.mpr fun x hx ↦ ?_
    rw [show x = x₀ * coordExp (coordLog (x₀⁻¹ * x)) by
      rw [coordExp_coordLog (Signomial.mul_mem_posOrthant (Signomial.inv_mem_posOrthant hx₀_orth)
        hx), ← mul_assoc, mul_inv_cancel_of_mem_posOrthant hx₀_orth, one_mul], heq _]
    exact mul_nonneg (mul_nonneg hcb.le (Real.exp_pos _).le) (Finset.sum_nonneg fun a _ ↦
      mul_nonneg (hw_pos a).le
        (by linarith [Real.add_one_le_exp (∑ i, (a.1 i - b i) * coordLog (x₀⁻¹ * x) i)]))
/-- Logarithmic-affine singular zeros of copositive circuits (used in **Lemma 3.7**): for any
copositive circuit signomial $f$ with support
$\mathcal{A}$, $\mathrm{Sing}_{>0}(f)$ is empty or $\mathrm{Exp}(w +
\mathrm{Aff}(\mathcal{A})^\perp)$, formalized under standard Lean axioms. -/
theorem posSingSet_eq_empty_or_coordExp_coset_of_isCircuitSignomial {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {f : RealSignomial n} (hf : IsCircuitSignomial f)
    (hcop : IsCopositive f) : posSingSet f = ∅ ∨ ∃ w : Fin n → ℝ,
      posSingSet f = coordExp '' {z : Fin n → ℝ | z - w ∈ supportOrth f.support} := by
  classical
  rcases Set.eq_empty_or_nonempty (posSingSet f) with hemp | ⟨x₀, hx₀⟩
  · exact Or.inl hemp
  · rcases hf.neg_eq_empty_or_exists_singleton with ⟨_, hneg_empty⟩ | ⟨b, hneg_eq, _⟩
    · exfalso; obtain ⟨a₀, ha₀⟩ := hf.apos_nonempty
      obtain ⟨hx₀_orth, hev, _⟩ := mem_posSingSet_iff.mp hx₀
      rw [evalSignomial_of_hasSignedSupport ((hasSignedSupport_def f _ _).mpr ⟨rfl, hneg_empty⟩),
        Finset.sum_empty, sub_zero] at hev
      exact (Finset.sum_pos (fun a ha ↦ mul_pos (mem_posSupport_iff.mp ha)
        (Signomial.monomialRpow_pos a hx₀_orth)) ⟨a₀, ha₀⟩).ne' hev
    · obtain ⟨w, cb, hcb, hw_pos, heq⟩ :=
        circuit_posSingSet_exp_identity (hneg_eq ▸ hf) hneg_eq hx₀
      have hx₀_orth := (mem_posSingSet_iff.mp hx₀).1
      have hsupp_eq := (hasSignedSupport_def f _ _ ▸ ⟨rfl, hneg_eq⟩ :
        HasSignedSupport f (posSupport f) {b}).support_eq
      have hb_supp : b ∈ f.support := hsupp_eq ▸ Finset.mem_union_right _ (by simp)
      have hprod {z : Fin n → ℝ} : x₀ * coordExp (z - coordLog x₀) = coordExp z := by
        rw [sub_eq_add_neg, coordExp_add, coordExp_neg, coordExp_coordLog hx₀_orth, mul_comm _ x₀⁻¹,
          ← mul_assoc, mul_inv_cancel_of_mem_posOrthant hx₀_orth, one_mul]
      refine Or.inr ⟨coordLog x₀, ?_⟩; ext x; refine ⟨fun hx ↦ ?_, fun ⟨z, hz, hxz⟩ ↦ ?_⟩
      · obtain ⟨hx_orth, hev⟩ := mem_posZeroSet_iff.mp
          ((mem_posSingSet_iff_mem_posZeroSet_of_isCopositive hcop).mp hx)
        rw [← coordExp_coordLog hx_orth, ← hprod, heq (coordLog x - coordLog x₀)] at hev
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (hw_pos a).le <|
          sub_nonneg.mpr <| (add_comm (1 : ℝ) _).le.trans
            (Real.add_one_le_exp (∑ i, (a.1 i - b i) * (coordLog x - coordLog x₀) i))).mp
          ((mul_eq_zero.mp hev).resolve_left (mul_pos hcb (Real.exp_pos _)).ne')
        refine ⟨coordLog x, (mem_supportOrth_iff_of_mem hb_supp).mpr fun a ha ↦ ?_,
          coordExp_coordLog hx_orth⟩
        rw [hsupp_eq, Finset.mem_union, Finset.mem_singleton] at ha
        rcases ha with ha_pos | rfl
        · have ht := (mul_eq_zero.mp (hterm0 ⟨a, ha_pos⟩ (Finset.mem_univ _))).resolve_left
            (hw_pos ⟨a, ha_pos⟩).ne'
          by_contra hne; linarith [Real.add_one_lt_exp hne]
        · simp
      · subst hxz; rw [mem_posSingSet_iff_mem_posZeroSet_of_isCopositive hcop, mem_posZeroSet_iff]
        refine ⟨coordExp_mem_posOrthant z, ?_⟩; rw [← hprod, heq (z - coordLog x₀)]
        rw [Finset.sum_eq_zero fun a : ↥(posSupport f) ↦ by
          rw [hz a.1 (hsupp_eq ▸ Finset.mem_union_left _ a.2) b hb_supp]; simp, mul_zero]
private lemma posSingSet_finset_sum_of_isCopositive {n r : ℕ} (hr : 0 < r)
    {q : Fin r → RealSignomial n} (hq : ∀ i, IsCopositive (q i)) :
    posSingSet (∑ i : Fin r, q i) = ⋂ i : Fin r, posSingSet (q i) := by
  ext x; rw [Set.mem_iInter]; refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨hx₀, hev, _⟩ := mem_posSingSet_iff.mp hx; rw [evalSignomial_finset_sum] at hev
    exact (mem_posSingSet_iff_mem_posZeroSet_of_isCopositive (hq i)).mpr (mem_posZeroSet_iff.mpr
      ⟨hx₀, (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        isCopositive_iff.mp (hq j) x hx₀).mp hev i (Finset.mem_univ i)⟩)
  · exact mem_posSingSet_iff.mpr ⟨(mem_posSingSet_iff.mp (hx ⟨0, hr⟩)).1,
      by rw [evalSignomial_finset_sum]; exact Finset.sum_eq_zero fun i _ ↦
        (mem_posSingSet_iff.mp (hx i)).2.1,
      fun j ↦ by rw [toricGrad_finset_sum]; exact Finset.sum_eq_zero fun i _ ↦
        (mem_posSingSet_iff.mp (hx i)).2.2 j⟩
/-- **Lemma 3.7 (relative-interior form)**: if
$\mathcal{A}_+ \cup \mathcal{A}_-$ is full dimensional and
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, every SONC signomial
has at most one positive singular zero, formalized under standard Lean axioms. -/
theorem subsingleton_posSingSet_of_isSONC_intrinsicInterior {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hfull : IsFullDim (Apos ∪ Aneg))
    (hint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg) (hsonc : IsSONC f) :
    (posSingSet f).Subsingleton := by
  obtain ⟨r, hr, q, hq, rfl⟩ := isSONC_iff.mp hsonc
  have hsing := posSingSet_finset_sum_of_isCopositive hr fun i ↦ (hq i).2
  intro x₁ hx₁ x₂ hx₂; by_contra hne; let w₁ := coordLog x₁; let w₂ := coordLog x₂
  have hline (t : ℝ) (i : Fin r) : coordExp (w₁ + t • (w₂ - w₁)) ∈ posSingSet (q i) := by
    have hi₁ := Set.mem_iInter.mp (hsing ▸ hx₁) i; have hi₂ := Set.mem_iInter.mp (hsing ▸ hx₂) i
    rcases posSingSet_eq_empty_or_coordExp_coset_of_isCircuitSignomial (hq i).1 (hq i).2 with
      hemp | ⟨u, hu⟩
    · exact absurd hi₁ (by simp [hemp])
    · rw [hu] at hi₁ hi₂ ⊢; obtain ⟨z₁, hz₁, hzx₁⟩ := hi₁; obtain ⟨z₂, hz₂, hzx₂⟩ := hi₂
      refine ⟨w₁ + t • (w₂ - w₁), ?_, rfl⟩
      change (w₁ + t • (w₂ - w₁)) - u ∈ supportOrth (q i).support
      rw [show (w₁ + t • (w₂ - w₁)) - u = (w₁ - u) + t • (w₂ - w₁) by abel]
      have hz₁' : w₁ - u ∈ supportOrth (q i).support := by
        simpa [w₁, ← hzx₁, coordLog_coordExp] using hz₁
      have hz₂' : w₂ - u ∈ supportOrth (q i).support := by
        simpa [w₂, ← hzx₂, coordLog_coordExp] using hz₂
      exact (supportOrth (q i).support).add_mem hz₁' ((supportOrth (q i).support).smul_mem t
        (by simpa [sub_sub_sub_cancel_right] using (supportOrth (q i).support).sub_mem hz₂' hz₁'))
  obtain ⟨M, hM⟩ := ((IsCompact.image_of_continuousOn
    (isCompact_posZeroSet_of_negSupport_subset_intrinsicInterior hfull hint hf)
    ((continuousOn_coordLog n).mono fun _ hx ↦
      (mem_posZeroSet_iff.mp hx).1)).isBounded).exists_norm_le
  let t := (|M| + ‖w₁‖ + 1) / ‖w₂ - w₁‖
  have hbound := hM (w₁ + t • (w₂ - w₁)) ⟨coordExp (w₁ + t • (w₂ - w₁)),
    posSingSet_subset_posZeroSet _ (hsing.symm ▸ Set.mem_iInter.mpr (hline t)), coordLog_coordExp _⟩
  have hnorm_tv : ‖t • (w₂ - w₁)‖ = |M| + ‖w₁‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_pos_iff.mpr <|
      sub_ne_zero.mpr fun heq ↦ hne (by
        rw [← coordExp_coordLog (mem_posSingSet_iff.mp hx₁).1,
          ← coordExp_coordLog (mem_posSingSet_iff.mp hx₂).1]
        exact congrArg coordExp heq.symm)).ne']
  linarith [le_abs_self M, show ‖t • (w₂ - w₁)‖ ≤ ‖w₁ + t • (w₂ - w₁)‖ + ‖w₁‖ by
    simpa only [add_sub_cancel_left] using norm_sub_le (w₁ + t • (w₂ - w₁)) w₁]
/-- **Lemma 3.7**: if $\mathcal{A}_+ \cup \mathcal{A}_-$
is full dimensional and $\mathcal{A}_- \subseteq \mathrm{int}(\mathrm{conv}(\mathcal{A}_+))$,
every SONC signomial has at most one positive singular zero, formalized under standard Lean
axioms. -/
theorem subsingleton_posSingSet_of_isSONC {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hfull : IsFullDim (Apos ∪ Aneg))
    (hint : (Aneg : Set (Fin n → ℝ)) ⊆ interior (supportHull Apos))
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg) (hsonc : IsSONC f) :
    (posSingSet f).Subsingleton :=
  subsingleton_posSingSet_of_isSONC_intrinsicInterior hfull
    (hint.trans interior_subset_intrinsicInterior) hf hsonc
/-- **Lemma 3.7 (finiteness and cardinality form)**: if
$\mathcal{A}_+ \cup \mathcal{A}_-$ is full dimensional and $\mathcal{A}_- \subseteq
\mathrm{int}(\mathrm{conv}(\mathcal{A}_+))$, every SONC signomial has finite
$\mathrm{Sing}_{>0}(f)$ of cardinality at most $1$, formalized under standard Lean axioms. -/
theorem ncard_posSingSet_le_one_of_isSONC {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hfull : IsFullDim (Apos ∪ Aneg))
    (hint : (Aneg : Set (Fin n → ℝ)) ⊆ interior (supportHull Apos))
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg) (hsonc : IsSONC f) :
    (posSingSet f).Finite ∧ (posSingSet f).ncard ≤ 1 := by
  have hsub := subsingleton_posSingSet_of_isSONC hfull hint hf hsonc
  refine ⟨hsub.finite, ?_⟩
  rcases hsub.eq_empty_or_singleton with h | ⟨_, h⟩ <;> simp [h]

end SingularZerosOfCircuitsAndSONC

/-! ### 3. Remark 3.8: scaling, affine, and lower-dimensional invariance -/

section Remark38Invariance

/-- Scaling invariance of circuit signomials, formalized
under standard Lean axioms. -/
theorem isCircuitSignomial_scaleSignomial_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Signomial.posOrthant n) {f : RealSignomial n} :
    IsCircuitSignomial (scaleSignomial x₀ f) ↔ IsCircuitSignomial f := by
  rw [isCircuitSignomial_def, isCircuitSignomial_def,
    posSupport_scaleSignomial hx₀, negSupport_scaleSignomial hx₀]
/-- Scaling invariance of SONC decompositions, formalized
under standard Lean axioms. -/
theorem isSONC_scaleSignomial_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Signomial.posOrthant n) {f : RealSignomial n} :
    IsSONC (scaleSignomial x₀ f) ↔ IsSONC f := by
  rw [isSONC_iff, isSONC_iff]
  exact ⟨fun ⟨r, hr, q, hq, heq⟩ ↦ let hinv := Signomial.inv_mem_posOrthant hx₀
      ⟨r, hr, fun i ↦ scaleSignomial x₀⁻¹ (q i), fun i ↦
        ⟨(isCircuitSignomial_scaleSignomial_iff hinv).mpr (hq i).1,
         (isCopositive_scaleSignomial_iff hinv).mpr (hq i).2⟩,
        by rw [← scaleSignomial_finset_sum, ← heq, scaleSignomial_inv_cancel hx₀]⟩,
    fun ⟨r, hr, q, hq, heq⟩ ↦ ⟨r, hr, fun i ↦ scaleSignomial x₀ (q i), fun i ↦
        ⟨(isCircuitSignomial_scaleSignomial_iff hx₀).mpr (hq i).1,
         (isCopositive_scaleSignomial_iff hx₀).mpr (hq i).2⟩,
        by rw [heq, scaleSignomial_finset_sum]⟩⟩
private lemma isExtendedCircuit_image_affineMap_iff {d n : ℕ} [DecidableEq (Fin d → ℝ)]
    [DecidableEq (Fin n → ℝ)] (e : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) (hinj : Function.Injective e)
    {Apos Aneg : Finset (Fin d → ℝ)} :
    IsExtendedCircuit (Apos.image e) (Aneg.image e) ↔ IsExtendedCircuit Apos Aneg := by
  let eqv : ↥Apos ≃ ↥(Apos.image e) := Equiv.ofBijective
    (fun a ↦ ⟨e a.1, Finset.mem_image_of_mem e a.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (hinj (Subtype.ext_iff.mp h)),
     fun y ↦ let ⟨a, ha, h⟩ := Finset.mem_image.mp y.2; ⟨⟨a, ha⟩, Subtype.ext h⟩⟩
  have haff : AffineIndependent ℝ (Subtype.val : ↥(Apos.image e) → (Fin n → ℝ)) ↔
      AffineIndependent ℝ (Subtype.val : ↥Apos → (Fin d → ℝ)) := by
    rw [← affineIndependent_equiv eqv]; exact e.affineIndependent_iff hinj
  have hhull : supportHull (Apos.image e) = e '' supportHull Apos := by
    rw [supportHull_def, supportHull_def, Finset.coe_image, e.image_convexHull]
  rw [isExtendedCircuit_iff, isExtendedCircuit_iff, Finset.disjoint_image hinj,
    Finset.image_nonempty, Finset.coe_image, hhull, Set.image_subset_image_iff hinj]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ haff
private lemma isCircuit_image_affineMap_iff {d n : ℕ} [DecidableEq (Fin d → ℝ)]
    [DecidableEq (Fin n → ℝ)] (e : (Fin d → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) (hinj : Function.Injective e)
    {Apos Aneg : Finset (Fin d → ℝ)} (hint : intrinsicInterior ℝ (e '' supportHull Apos) =
      e '' intrinsicInterior ℝ (supportHull Apos)) :
    IsCircuit (Apos.image e) (Aneg.image e) ↔ IsCircuit Apos Aneg := by
  have hhull : supportHull (Apos.image e) = e '' supportHull Apos := by
    rw [supportHull_def, supportHull_def, Finset.coe_image, e.image_convexHull]
  rw [isCircuit_iff, isCircuit_iff, Finset.disjoint_image hinj,
    Finset.card_image_of_injective _ hinj, Finset.image_eq_empty,
    isExtendedCircuit_image_affineMap_iff e hinj, Finset.card_image_of_injective _ hinj,
    Finset.coe_image, hhull, hint, Set.image_subset_image_iff hinj]
theorem isExtendedCircuit_image_affineEquiv_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {Apos Aneg : Finset (Fin n → ℝ)} :
    IsExtendedCircuit (Apos.image ψ) (Aneg.image ψ) ↔ IsExtendedCircuit Apos Aneg :=
  isExtendedCircuit_image_affineMap_iff ψ.toAffineMap ψ.injective
theorem isCircuit_image_affineEquiv_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {Apos Aneg : Finset (Fin n → ℝ)} :
    IsCircuit (Apos.image ψ) (Aneg.image ψ) ↔ IsCircuit Apos Aneg :=
  isCircuit_image_affineMap_iff ψ.toAffineMap ψ.injective (ψ.intrinsicInterior_image _)
theorem isCircuitSignomial_transformSignomial_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {f : RealSignomial n} :
    IsCircuitSignomial (transformSignomial ψ f) ↔ IsCircuitSignomial f := by
  rw [isCircuitSignomial_def, isCircuitSignomial_def, posSupport_transformSignomial,
    negSupport_transformSignomial, isCircuit_image_affineEquiv_iff ψ]
/-- **Remark 3.8 (affine invariance of SONC)**, formalized under
standard Lean axioms. -/
theorem isSONC_transformSignomial_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {f : RealSignomial n} :
    IsSONC (transformSignomial ψ f) ↔ IsSONC f := by
  rw [isSONC_iff, isSONC_iff]
  exact ⟨fun ⟨r, hr, q, hq, heq⟩ ↦ ⟨r, hr, fun i ↦ transformSignomial ψ.symm (q i), fun i ↦
        ⟨(isCircuitSignomial_transformSignomial_iff ψ.symm).mpr (hq i).1,
         (isCopositive_transformSignomial_iff ψ.symm (q i)).mp (hq i).2⟩,
        by rw [← transformSignomial_finset_sum, ← heq, transformSignomial_symm_cancel]⟩,
    fun ⟨r, hr, q, hq, heq⟩ ↦ ⟨r, hr, fun i ↦ transformSignomial ψ (q i), fun i ↦
        ⟨(isCircuitSignomial_transformSignomial_iff ψ).mpr (hq i).1,
         (isCopositive_transformSignomial_iff ψ (q i)).mp (hq i).2⟩,
        by rw [heq, transformSignomial_finset_sum]⟩⟩
private lemma supportCone_image_affineEquiv {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (Apos Aneg : Finset (Fin n → ℝ))
    {P : RealSignomial n → Prop}
    (hP : ∀ ψ' : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ), ∀ f, P (transformSignomial ψ' f) ↔ P f) :
    {f | P f} ∩ signomialSet (Apos.image ψ) (Aneg.image ψ) =
      transformSignomial ψ '' ({f | P f} ∩ signomialSet Apos Aneg) := by
  ext g; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_signomialSet_iff, Set.mem_image]
  refine ⟨fun ⟨hgP, hgS⟩ ↦ ⟨transformSignomial ψ.symm g, ⟨(hP ψ.symm g).mpr hgP, ?_⟩,
      by ext a; simp⟩, fun ⟨f, ⟨hfP, hfS⟩, hfg⟩ ↦ ?_⟩
  · rw [← hasSignedSupport_transformSignomial_iff ψ]
    rwa [show transformSignomial ψ (transformSignomial ψ.symm g) = g by ext a; simp]
  · subst hfg; exact ⟨(hP ψ f).mpr hfP, (hasSignedSupport_transformSignomial_iff ψ).mpr hfS⟩
theorem soncSupportCone_image_affineEquiv {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (Apos Aneg : Finset (Fin n → ℝ)) :
    soncSupportCone (Apos.image ψ) (Aneg.image ψ) =
      transformSignomial ψ '' soncSupportCone Apos Aneg := by
  rw [soncSupportCone_def, soncSupportCone_def, soncCone_def]
  exact supportCone_image_affineEquiv ψ Apos Aneg fun ψ' _ ↦ isSONC_transformSignomial_iff ψ'
theorem copositiveSupportCone_image_affineEquiv {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) (Apos Aneg : Finset (Fin n → ℝ)) :
    copositiveSupportCone (Apos.image ψ) (Aneg.image ψ) =
      transformSignomial ψ '' copositiveSupportCone Apos Aneg := by
  rw [copositiveSupportCone_def, copositiveSupportCone_def, copositiveCone_def]
  exact supportCone_image_affineEquiv ψ Apos Aneg
    fun ψ' f ↦ (isCopositive_transformSignomial_iff ψ' f).symm
theorem isSONCSignedSupport_image_affineEquiv_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (ψ : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) {Apos Aneg : Finset (Fin n → ℝ)} :
    IsSONCSignedSupport (Apos.image ψ) (Aneg.image ψ) ↔ IsSONCSignedSupport Apos Aneg := by
  rw [isSONCSignedSupport_def, isSONCSignedSupport_def,
    copositiveSupportCone_image_affineEquiv, soncSupportCone_image_affineEquiv]
  exact (Set.image_injective.mpr fun f g h ↦ by
    simpa using congrArg (transformSignomial ψ.symm) h).eq_iff
theorem isExtendedCircuit_image_embedFinLE_iff {d n : ℕ} [DecidableEq (Fin d → ℝ)]
    [DecidableEq (Fin n → ℝ)] (hd : d ≤ n) {Apos Aneg : Finset (Fin d → ℝ)} :
    IsExtendedCircuit (Apos.image (embedFinLE hd)) (Aneg.image (embedFinLE hd)) ↔
      IsExtendedCircuit Apos Aneg :=
  isExtendedCircuit_image_affineMap_iff (embedFinLE hd).toAffineMap (embedFinLE_injective hd)
theorem isCircuit_image_embedFinLE_iff {d n : ℕ} [DecidableEq (Fin d → ℝ)]
    [DecidableEq (Fin n → ℝ)] (hd : d ≤ n) {Apos Aneg : Finset (Fin d → ℝ)} :
    IsCircuit (Apos.image (embedFinLE hd)) (Aneg.image (embedFinLE hd)) ↔ IsCircuit Apos Aneg := by
  let li : (Fin d → ℝ) →ₗᵢ[ℝ] (Fin n → ℝ) :=
    { toLinearMap := embedFinLE hd
      norm_map' := fun y ↦ le_antisymm
        (pi_norm_le_iff_of_nonneg (norm_nonneg y) |>.mpr fun i ↦ by
          by_cases hi : i.1 < d
          · rw [embedFinLE_apply_lt hd y hi]; exact norm_le_pi_norm y ⟨i.1, hi⟩
          · rw [embedFinLE_apply_ge hd y (not_lt.mp hi), norm_zero]; exact norm_nonneg y)
        (pi_norm_le_iff_of_nonneg (norm_nonneg (embedFinLE hd y)) |>.mpr fun j ↦ by
          have hj : (⟨j.1, Nat.lt_of_lt_of_le j.2 hd⟩ : Fin n).1 < d := j.2
          simpa [embedFinLE_apply_lt hd y hj] using
            norm_le_pi_norm (embedFinLE hd y) ⟨j.1, Nat.lt_of_lt_of_le j.2 hd⟩) }
  exact isCircuit_image_affineMap_iff (embedFinLE hd).toAffineMap (embedFinLE_injective hd)
    (li.toAffineIsometry.intrinsicInterior_image _)
private lemma embedSignomial_apply_eq {d n : ℕ} (hd : d ≤ n) (g : RealSignomial d) :
    (∀ b : Fin d → ℝ, embedSignomial hd g (embedFinLE hd b) = g b) ∧
      ∀ {a : Fin n → ℝ}, a ∉ Set.range (embedFinLE hd) → embedSignomial hd g a = 0 := by
  classical
  let f : RealSignomial n := ∑ b ∈ g.support, Finsupp.single (embedFinLE hd b) (g b)
  have hsum (b : Fin d → ℝ) : f (embedFinLE hd b) = g b := by
    rw [Finsupp.finsetSum_apply]; by_cases hb : b ∈ g.support
    · rw [Finset.sum_eq_single b (fun _ _ hcb ↦ Finsupp.single_eq_of_ne
          fun h ↦ hcb (embedFinLE_injective hd h).symm) (fun h ↦ absurd hb h),
        Finsupp.single_eq_same]
    · rw [Finset.sum_eq_zero fun c hc ↦ Finsupp.single_eq_of_ne fun h ↦
          hb (by rw [embedFinLE_injective hd h]; exact hc), Finsupp.notMem_support_iff.mp hb]
  have hf0 : ∀ a ∈ f.support, ∀ i : Fin n, d ≤ i.1 → a i = 0 := fun a ha i hi ↦ by
    by_contra hne; refine Finsupp.mem_support_iff.mp ha ?_; rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun b _ ↦ Finsupp.single_eq_of_ne fun heq ↦
      hne (heq ▸ embedFinLE_apply_ge hd b hi)
  have hemb : embedSignomial hd g = f := by
    rw [show g = projectSignomial hd f by
      ext b; rw [projectSignomial_apply_of_coord_zero hd hf0, hsum]]
    exact embedSignomial_projectSignomial hd hf0
  exact ⟨fun b ↦ by rw [hemb, hsum], fun {a} ha ↦ by
    rw [hemb, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun b _ ↦ Finsupp.single_eq_of_ne fun h ↦ ha ⟨b, h.symm⟩⟩
private lemma embedSignomial_coord_zero {d n : ℕ} (hd : d ≤ n) (g : RealSignomial d) :
    ∀ a ∈ (embedSignomial hd g).support, ∀ i : Fin n, d ≤ i.1 → a i = 0 := fun a ha i hi ↦ by
  rcases em (a ∈ Set.range (embedFinLE hd)) with ⟨b, rfl⟩ | hmem
  · exact embedFinLE_apply_ge hd b hi
  · exact absurd ((embedSignomial_apply_eq hd g).2 hmem) (Finsupp.mem_support_iff.mp ha)
private lemma embedSignomial_filter_image {d n : ℕ} [DecidableEq (Fin n → ℝ)] (hd : d ≤ n)
    (g : RealSignomial d) (P : ℝ → Prop) [DecidablePred P] (h0 : ¬P 0) :
    {a ∈ (embedSignomial hd g).support | P (embedSignomial hd g a)} =
      {b ∈ g.support | P (g b)}.image (embedFinLE hd) := by
  ext c; simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image]
  refine ⟨fun ⟨hc0, hcP⟩ ↦ ?_, fun ⟨b, ⟨_, hbP⟩, hbc⟩ ↦ ?_⟩
  · rcases em (c ∈ Set.range (embedFinLE hd)) with ⟨b, rfl⟩ | hmem
    · rw [(embedSignomial_apply_eq hd g).1] at hc0 hcP; exact ⟨b, ⟨hc0, hcP⟩, rfl⟩
    · exact absurd ((embedSignomial_apply_eq hd g).2 hmem ▸ hcP) h0
  · subst hbc; rw [(embedSignomial_apply_eq hd g).1]; exact ⟨fun h ↦ h0 (h ▸ hbP), hbP⟩
@[simp] theorem posSupport_embedSignomial {d n : ℕ} [DecidableEq (Fin n → ℝ)]
    (hd : d ≤ n) (g : RealSignomial d) :
    posSupport (embedSignomial hd g) = (posSupport g).image (embedFinLE hd) := by
  classical
  simpa [posSupport_def] using embedSignomial_filter_image hd g (0 < ·) (lt_irrefl 0)
@[simp] theorem negSupport_embedSignomial {d n : ℕ} [DecidableEq (Fin n → ℝ)]
    (hd : d ≤ n) (g : RealSignomial d) :
    negSupport (embedSignomial hd g) = (negSupport g).image (embedFinLE hd) := by
  classical
  simpa [negSupport_def] using embedSignomial_filter_image hd g (· < 0) (lt_irrefl 0)
theorem hasSignedSupport_embedSignomial_iff {d n : ℕ} [DecidableEq (Fin n → ℝ)]
    (hd : d ≤ n) {g : RealSignomial d} {Apos Aneg : Finset (Fin d → ℝ)} :
    HasSignedSupport (embedSignomial hd g)
        (Apos.image (embedFinLE hd)) (Aneg.image (embedFinLE hd)) ↔
      HasSignedSupport g Apos Aneg := by
  simp only [hasSignedSupport_def, posSupport_embedSignomial, negSupport_embedSignomial,
    Finset.image_inj (embedFinLE_injective hd)]
theorem isCircuitSignomial_embedSignomial_iff {d n : ℕ} [DecidableEq (Fin d → ℝ)]
    [DecidableEq (Fin n → ℝ)] (hd : d ≤ n) {g : RealSignomial d} :
    IsCircuitSignomial (embedSignomial hd g) ↔ IsCircuitSignomial g := by
  rw [isCircuitSignomial_def, isCircuitSignomial_def,
    posSupport_embedSignomial, negSupport_embedSignomial, isCircuit_image_embedFinLE_iff hd]
theorem isCopositive_embedSignomial_iff {d n : ℕ} (hd : d ≤ n) {g : RealSignomial d} :
    IsCopositive (embedSignomial hd g) ↔ IsCopositive g := by
  have hc := isCopositive_projectSignomial_iff hd (embedSignomial_coord_zero hd g)
  rw [show projectSignomial hd (embedSignomial hd g) = g by
    ext b; rw [projectSignomial_apply_of_coord_zero hd (embedSignomial_coord_zero hd g),
      (embedSignomial_apply_eq hd g).1]] at hc
  exact hc.symm
private lemma coord_eq_zero_of_finset_sum_isCopositive {n : ℕ} {ι : Type*}
    {s : Finset ι} {q : ι → RealSignomial n} (hq : ∀ i ∈ s, IsCopositive (q i))
    (j : Fin n) (hsum : ∀ a ∈ (∑ i ∈ s, q i).support, a j = 0) :
    ∀ i ∈ s, ∀ a ∈ (q i).support, a j = 0 := by
  classical
  intro i₀ hi₀ a₀ ha₀; by_contra hne
  let A : Finset (Fin n → ℝ) := s.biUnion fun i ↦ (q i).support
  let l : StrongDual ℝ (Fin n → ℝ) :=
    (if 0 < a₀ j then (1 : ℝ) else -1) • ContinuousLinearMap.proj j
  obtain ⟨a_max, ha_max, hmax⟩ := Finset.exists_max_image A l
    ⟨a₀, Finset.mem_biUnion.mpr ⟨i₀, hi₀, ha₀⟩⟩
  have hl_pos : 0 < l a_max := lt_of_lt_of_le (by
    dsimp [l]; split_ifs with hpos <;>
      [simpa using hpos; simpa using lt_of_le_of_ne (not_lt.mp hpos) hne])
    (hmax _ (Finset.mem_biUnion.mpr ⟨i₀, hi₀, ha₀⟩))
  let Γ : Set (Fin n → ℝ) := {x ∈ supportHull A | ∀ w ∈ supportHull A, l w ≤ l x}
  have ha_maxΓ : a_max ∈ Γ := ⟨subset_supportHull A ha_max, by
    rw [supportHull_def]; exact convexHull_min (fun b hb ↦ hmax b hb)
      ((convex_Iic (l a_max)).linear_preimage l.toLinearMap)⟩
  have htrunc_cop (i : ι) (hi : i ∈ s) : IsCopositive (truncation (q i) Γ) :=
    isCopositive_iff.mpr fun x hx ↦ by_contra fun hlt ↦ by
      push Not at hlt
      obtain ⟨y, hy, hsign⟩ := exists_posOrthant_sign_eq_truncation_of_subset
        (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem (fun k ↦ (q k).support) hi))
        (fun _ ↦ ⟨l, rfl⟩) ⟨a_max, ha_maxΓ⟩ hx hlt.ne
      rw [Real.sign_of_neg hlt] at hsign
      rcases lt_or_eq_of_le (isCopositive_iff.mp (hq i hi) y hy) with hgt | heq0 <;>
        [rw [Real.sign_of_pos hgt] at hsign; rw [← heq0, Real.sign_zero] at hsign] <;>
        norm_num at hsign
  have htrunc_sum0 : truncation (∑ i ∈ s, q i) Γ = 0 := by
    ext a; by_cases haΓ : a ∈ Γ
    · rw [truncation_apply_of_mem _ haΓ, Finsupp.zero_apply]
      have hla : 0 < l a := lt_of_lt_of_le hl_pos (haΓ.2 a_max (subset_supportHull A ha_max))
      by_contra hmem; have h0 := hsum a (Finsupp.mem_support_iff.mpr hmem)
      dsimp [l] at hla; split_ifs at hla <;> simp [h0] at hla
    · rw [truncation_apply_of_notMem _ haΓ, Finsupp.zero_apply]
  obtain ⟨i₁, hi₁, ha_max_q⟩ := Finset.mem_biUnion.mp ha_max
  have h0 : truncation (q i₁) Γ a_max = 0 := by
    rw [show truncation (q i₁) Γ = 0 from by
      rw [← evalSignomial_eq_on_posOrthant_iff]; intro x hx
      have hsum_ev : ∑ k ∈ s, evalSignomial (truncation (q k) Γ) x = 0 := by
        rw [← evalSignomial_finset_sum, show ∑ k ∈ s, truncation (q k) Γ =
          truncation (∑ k ∈ s, q k) Γ by ext a; by_cases ha : a ∈ Γ <;>
            simp [ha, Finsupp.finsetSum_apply], htrunc_sum0, evalSignomial_zero]
      rw [evalSignomial_zero]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
        isCopositive_iff.mp (htrunc_cop k hk) x hx).mp hsum_ev i₁ hi₁]; rfl
  rw [truncation_apply_of_mem _ ha_maxΓ] at h0; exact Finsupp.mem_support_iff.mp ha_max_q h0
/-- **Remark 3.8 (lower-dimensional embedding invariance of SONC)**, formalized under standard
Lean axioms. -/
theorem isSONC_embedSignomial_iff {d n : ℕ} [DecidableEq (Fin d → ℝ)] [DecidableEq (Fin n → ℝ)]
    (hd : d ≤ n) {g : RealSignomial d} : IsSONC (embedSignomial hd g) ↔ IsSONC g := by
  rw [isSONC_iff, isSONC_iff]
  refine ⟨fun ⟨r, hr, q, hq, heq⟩ ↦ ?_, fun ⟨r, hr, q, hq, heq⟩ ↦ ?_⟩
  · have hq0 : ∀ i : Fin r, ∀ a ∈ (q i).support, ∀ j : Fin n, d ≤ j.1 → a j = 0 :=
      fun i a ha j hj ↦ coord_eq_zero_of_finset_sum_isCopositive (fun k _ ↦ (hq k).2) j
        (by rw [← heq]; exact fun b hb ↦ embedSignomial_coord_zero hd g b hb j hj)
        i (Finset.mem_univ i) a ha
    have hsum0 : ∀ a ∈ (∑ i : Fin r, q i).support, ∀ k : Fin n, d ≤ k.1 → a k = 0 :=
      fun a ha k hk ↦ by
        rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at ha
        obtain ⟨i, _, hi0⟩ := by_contra fun hall : ¬∃ i ∈ Finset.univ, q i a ≠ 0 ↦ by
          push Not at hall; exact ha (Finset.sum_eq_zero hall)
        exact hq0 i a (Finsupp.mem_support_iff.mpr hi0) k hk
    refine ⟨r, hr, fun i ↦ projectSignomial hd (q i), fun i ↦
      let hemb := embedSignomial_projectSignomial hd (hq0 i)
      ⟨(isCircuitSignomial_embedSignomial_iff hd).mp (hemb ▸ (hq i).1),
       (isCopositive_embedSignomial_iff hd).mp (hemb ▸ (hq i).2)⟩, ?_⟩
    rw [show ∑ i : Fin r, projectSignomial hd (q i) = projectSignomial hd (∑ i : Fin r, q i) by
      ext b; rw [projectSignomial_apply_of_coord_zero hd hsum0, Finsupp.finsetSum_apply,
        Finsupp.finsetSum_apply]; exact Finset.sum_congr rfl fun i _ ↦
        projectSignomial_apply_of_coord_zero hd (hq0 i) b, ← heq]; ext b
    rw [projectSignomial_apply_of_coord_zero hd (embedSignomial_coord_zero hd g),
      (embedSignomial_apply_eq hd g).1]
  · refine ⟨r, hr, fun i ↦ embedSignomial hd (q i), fun i ↦
      ⟨(isCircuitSignomial_embedSignomial_iff hd).mpr (hq i).1,
       (isCopositive_embedSignomial_iff hd).mpr (hq i).2⟩, ?_⟩
    rw [heq]; ext a; rw [Finsupp.finsetSum_apply]
    rcases em (a ∈ Set.range (embedFinLE hd)) with ⟨b, rfl⟩ | hmem <;>
      simp [(embedSignomial_apply_eq hd _).1, (embedSignomial_apply_eq hd _).2,
        *, Finsupp.finsetSum_apply]
theorem isCircuitSignomial_projectSignomial_iff {d n : ℕ} [DecidableEq (Fin d → ℝ)]
    [DecidableEq (Fin n → ℝ)] (hd : d ≤ n) {f : RealSignomial n}
    (hf : ∀ a ∈ f.support, ∀ i : Fin n, d ≤ i.1 → a i = 0) :
    IsCircuitSignomial (projectSignomial hd f) ↔ IsCircuitSignomial f := by
  conv_rhs => rw [← embedSignomial_projectSignomial hd hf]
  exact (isCircuitSignomial_embedSignomial_iff hd).symm
/-- **Remark 3.8 (coordinate-projection invariance of SONC)**,
formalized under standard Lean axioms. -/
theorem isSONC_projectSignomial_iff {d n : ℕ} [DecidableEq (Fin d → ℝ)] [DecidableEq (Fin n → ℝ)]
    (hd : d ≤ n) {f : RealSignomial n}
    (hf : ∀ a ∈ f.support, ∀ i : Fin n, d ≤ i.1 → a i = 0) :
    IsSONC (projectSignomial hd f) ↔ IsSONC f := by
  conv_rhs => rw [← embedSignomial_projectSignomial hd hf]
  exact (isSONC_embedSignomial_iff hd).symm
theorem isSONCSignedSupport_image_embedFinLE_iff {d n : ℕ} [DecidableEq (Fin d → ℝ)]
    [DecidableEq (Fin n → ℝ)] (hd : d ≤ n) {Apos Aneg : Finset (Fin d → ℝ)} :
    IsSONCSignedSupport (Apos.image (embedFinLE hd)) (Aneg.image (embedFinLE hd)) ↔
      IsSONCSignedSupport Apos Aneg := by
  rw [isSONCSignedSupport_iff, isSONCSignedSupport_iff]
  refine ⟨fun h g hg hcop ↦ (isSONC_embedSignomial_iff hd).mp (h _ (mem_signomialSet_iff.mpr
      ((hasSignedSupport_embedSignomial_iff hd).mpr (mem_signomialSet_iff.mp hg)))
      ((isCopositive_embedSignomial_iff hd).mpr hcop)), fun h f hf hcop ↦ ?_⟩
  have hf_supp := mem_signomialSet_iff.mp hf
  have hf0 : ∀ a ∈ f.support, ∀ i : Fin n, d ≤ i.1 → a i = 0 := fun a ha i hi ↦ by
    rw [hf_supp.support_eq, Finset.mem_union] at ha
    rcases ha with ha | ha <;> obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha <;>
      exact embedFinLE_apply_ge hd b hi
  exact (isSONC_projectSignomial_iff hd hf0).mp (h _ (mem_signomialSet_iff.mpr <|
    (hasSignedSupport_embedSignomial_iff hd).mp <|
      (embedSignomial_projectSignomial hd hf0).symm ▸ hf_supp)
    ((isCopositive_projectSignomial_iff hd hf0).mpr hcop))
/-- **Remark 3.8 (coordinate-projection invariance of SONC signed supports)**, formalized under
standard Lean axioms. -/
theorem isSONCSignedSupport_project_iff {d n : ℕ} [DecidableEq (Fin d → ℝ)]
    [DecidableEq (Fin n → ℝ)] (hd : d ≤ n) {Apos Aneg : Finset (Fin n → ℝ)}
    (hpos0 : ∀ a ∈ Apos, ∀ i : Fin n, d ≤ i.1 → a i = 0)
    (hneg0 : ∀ b ∈ Aneg, ∀ i : Fin n, d ≤ i.1 → b i = 0) :
    IsSONCSignedSupport (Apos.image (projFinLE hd)) (Aneg.image (projFinLE hd)) ↔
      IsSONCSignedSupport Apos Aneg := by
  have himg (A : Finset (Fin n → ℝ)) (h0 : ∀ a ∈ A, ∀ i : Fin n, d ≤ i.1 → a i = 0) :
      (A.image (projFinLE hd)).image (embedFinLE hd) = A := by
    ext x; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, heq⟩ ↦ (heq ▸ embedFinLE_projFinLE_of_coord_zero hd
      (h0 a ha)) ▸ ha, fun hx ↦ ⟨projFinLE hd x, ⟨x, hx, rfl⟩,
      embedFinLE_projFinLE_of_coord_zero hd (h0 x hx)⟩⟩
  conv_rhs => rw [← himg Apos hpos0, ← himg Aneg hneg0]
  exact (isSONCSignedSupport_image_embedFinLE_iff hd).symm

end Remark38Invariance

/-! ### 4. Barycentric coordinates and critical system at $\mathbbm{1}$ (Lemma 3.10) -/

section BarycentricCriticalSystem

private lemma mem_affineSpan_of_mem_supportHull {n : ℕ} {V : Finset (Fin n → ℝ)}
    {b : Fin n → ℝ} (hb : b ∈ supportHull V) : b ∈ affineSpan ℝ (V : Set (Fin n → ℝ)) :=
  affineSpan_convexHull (𝕜 := ℝ) (V : Set (Fin n → ℝ)) ▸
    subset_affineSpan ℝ _ (supportHull_def V ▸ hb)
/-- Intrinsic barycentric coordinate $\lambda_a^b$ of $b \in \mathrm{aff}(V)$ at $a \in V$,
formalized under standard Lean axioms. -/
noncomputable def vertexBarycentricCoord {n : ℕ} (V : Finset (Fin n → ℝ)) (b a : Fin n → ℝ) :
    ℝ := by
  classical
  exact if h : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ)) ∧
      b ∈ affineSpan ℝ (V : Set (Fin n → ℝ)) ∧ a ∈ V then
    (eq_affineCombination_of_mem_affineSpan_of_fintype
      (Subtype.range_coe (s := (V : Set (Fin n → ℝ))) ▸ h.2.1)).choose ⟨a, h.2.2⟩
  else 0
theorem vertexBarycentricCoord_def {n : ℕ} (V : Finset (Fin n → ℝ)) (b a : Fin n → ℝ) :
    vertexBarycentricCoord V b a = (by
      classical
      exact if h : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ)) ∧
          b ∈ affineSpan ℝ (V : Set (Fin n → ℝ)) ∧ a ∈ V then
        (eq_affineCombination_of_mem_affineSpan_of_fintype
          (Subtype.range_coe (s := (V : Set (Fin n → ℝ))) ▸ h.2.1)).choose ⟨a, h.2.2⟩
      else 0) := by rfl
@[simp] theorem vertexBarycentricCoord_eq_zero_of_notMem {n : ℕ} {V : Finset (Fin n → ℝ)}
    {b a : Fin n → ℝ} (ha : a ∉ V) : vertexBarycentricCoord V b a = 0 := by
  classical
  simp [vertexBarycentricCoord_def, ha]
private lemma vertexBarycentricCoord_sum_and_comb {n : ℕ} {V : Finset (Fin n → ℝ)}
    (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ))) {b : Fin n → ℝ}
    (hb : b ∈ affineSpan ℝ (V : Set (Fin n → ℝ))) : (∑ a ∈ V, vertexBarycentricCoord V b a = 1) ∧
      (∑ a ∈ V, vertexBarycentricCoord V b a • a = b) := by
  classical
  have hb' : b ∈ affineSpan ℝ (Set.range (Subtype.val : ↥V → (Fin n → ℝ))) := by
    rwa [Subtype.range_coe]
  let w := (eq_affineCombination_of_mem_affineSpan_of_fintype hb').choose
  have hw_spec := (eq_affineCombination_of_mem_affineSpan_of_fintype hb').choose_spec
  have hw_eq (a : ↥V) : vertexBarycentricCoord V b a.1 = w a := by
    rw [vertexBarycentricCoord_def]; split_ifs with h <;> first | rfl | exact absurd ⟨hV, hb, a.2⟩ h
  rw [← sum_subtype_coe]; simp_rw [hw_eq]; refine ⟨hw_spec.1, ?_⟩
  rw [← sum_subtype_coe V (fun a ↦ vertexBarycentricCoord V b a • a)]; simp_rw [hw_eq]
  exact (Finset.univ.affineCombination_eq_linear_combination _ _ hw_spec.1).symm.trans
    hw_spec.2.symm
theorem sum_vertexBarycentricCoord {n : ℕ} {V : Finset (Fin n → ℝ)}
    (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ))) {b : Fin n → ℝ}
    (hb : b ∈ affineSpan ℝ (V : Set (Fin n → ℝ))) : ∑ a ∈ V, vertexBarycentricCoord V b a = 1 :=
  (vertexBarycentricCoord_sum_and_comb hV hb).1
theorem sum_vertexBarycentricCoord_smul {n : ℕ} {V : Finset (Fin n → ℝ)}
    (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ))) {b : Fin n → ℝ}
    (hb : b ∈ affineSpan ℝ (V : Set (Fin n → ℝ))) :
    ∑ a ∈ V, vertexBarycentricCoord V b a • a = b := (vertexBarycentricCoord_sum_and_comb hV hb).2
theorem eq_vertexBarycentricCoord_of_sum_eq_one {n : ℕ} {V : Finset (Fin n → ℝ)}
    (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ))) {b : Fin n → ℝ}
    {w : (Fin n → ℝ) → ℝ} (hsum : ∑ a ∈ V, w a = 1) (hcomb : ∑ a ∈ V, w a • a = b) :
    ∀ a ∈ V, w a = vertexBarycentricCoord V b a := fun a ha ↦ by
  have hw1 : ∑ u : ↥V, w u.1 = 1 := (sum_subtype_coe V w).trans hsum
  have hb : b ∈ affineSpan ℝ (V : Set (Fin n → ℝ)) := by
    rw [← (sum_subtype_coe V fun u ↦ w u • u).trans hcomb,
      ← Finset.univ.affineCombination_eq_linear_combination Subtype.val (fun u : ↥V ↦ w u.1) hw1,
      ← Subtype.range_coe (s := (V : Set (Fin n → ℝ)))]
    exact affineCombination_mem_affineSpan hw1 Subtype.val
  exact eq_of_affineIndependent_sum_eq hV
    (hw1.trans ((sum_subtype_coe V (vertexBarycentricCoord V b)).trans
      (sum_vertexBarycentricCoord hV hb)).symm)
    (((sum_subtype_coe V (fun u ↦ w u • u)).trans hcomb).trans
      ((sum_subtype_coe V (fun u ↦ vertexBarycentricCoord V b u • u)).trans
        (sum_vertexBarycentricCoord_smul hV hb)).symm) ⟨a, ha⟩
theorem vertexBarycentricCoord_eq_barycentricCoords {n : ℕ} {V : Finset (Fin n → ℝ)}
    (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ)))
    (e : Fin (n + 1) ≃ ↥V) (b : Fin n → ℝ) (i : Fin (n + 1)) :
    vertexBarycentricCoord V b (e i).1 = barycentricCoords (Subtype.val ∘ e) b i := by
  have haff := (affineIndependent_equiv e).mpr hV
  let w : (Fin n → ℝ) → ℝ := fun a ↦
    if ha : a ∈ V then barycentricCoords (Subtype.val ∘ e) b (e.symm ⟨a, ha⟩) else 0
  have hw_sum : ∑ a ∈ V, w a = 1 := by
    rw [← sum_subtype_coe V w, ← e.sum_comp]; simp [w, sum_barycentricCoords haff b]
  have hw_comb : ∑ a ∈ V, w a • a = b := by
    rw [← sum_subtype_coe V (fun a ↦ w a • a), ← e.sum_comp]
    simpa [w, Function.comp_apply] using sum_barycentricCoords_smul haff b
  simpa [w] using (eq_vertexBarycentricCoord_of_sum_eq_one hV hw_sum hw_comb (e i).1 (e i).2).symm
theorem vertexBarycentricCoord_nonneg_of_mem_supportHull {n : ℕ} {V : Finset (Fin n → ℝ)}
    (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ))) {b : Fin n → ℝ}
    (hb : b ∈ supportHull V) (a : Fin n → ℝ) : 0 ≤ vertexBarycentricCoord V b a := by
  by_cases ha : a ∈ V
  · obtain ⟨w, hw_nn, hw_sum, hw_comb⟩ := Finset.mem_convexHull'.mp (supportHull_def V ▸ hb)
    rw [← eq_vertexBarycentricCoord_of_sum_eq_one hV hw_sum hw_comb a ha]; exact hw_nn a ha
  · rw [vertexBarycentricCoord_eq_zero_of_notMem ha]
private lemma mem_supportHull_iff_of_subset {n : ℕ} {V W : Finset (Fin n → ℝ)}
    (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ))) (hWV : W ⊆ V)
    {x : Fin n → ℝ} (hx : x ∈ supportHull V) :
    x ∈ supportHull W ↔ ∀ a ∈ V, a ∉ W → vertexBarycentricCoord V x a = 0 := by
  have hx_aff := mem_affineSpan_of_mem_supportHull hx; refine ⟨fun hxW a haV haW ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨w, _, hw_sum, hw_comb⟩ := Finset.mem_convexHull'.mp (supportHull_def W ▸ hxW)
    let w' : (Fin n → ℝ) → ℝ := fun u ↦ if u ∈ W then w u else 0
    have h1 : ∑ u ∈ V, w' u = 1 :=
      (Finset.sum_subset hWV fun u _ hu ↦ by simp [w', hu]).symm.trans (by simpa [w'] using hw_sum)
    have h2 : ∑ u ∈ V, w' u • u = x :=
      (Finset.sum_subset hWV fun u _ hu ↦ by simp [w', hu]).symm.trans (by simpa [w'] using hw_comb)
    simpa [w', haW] using (eq_vertexBarycentricCoord_of_sum_eq_one hV h1 h2 a haV).symm
  · rw [← (Finset.sum_subset hWV fun u huV huW ↦ by rw [hz u huV huW, zero_smul]).trans
      (sum_vertexBarycentricCoord_smul hV hx_aff), supportHull_def]
    exact (convex_convexHull ℝ (W : Set (Fin n → ℝ))).sum_mem
      (fun u _ ↦ vertexBarycentricCoord_nonneg_of_mem_supportHull hV hx u)
      ((Finset.sum_subset hWV hz).trans (sum_vertexBarycentricCoord hV hx_aff))
      fun u hu ↦ subset_convexHull ℝ _ hu
theorem vertexBarycentricCoord_pos_iff_mem_minimalFace {n : ℕ} {V : Finset (Fin n → ℝ)}
    (hV : AffineIndependent ℝ (Subtype.val : ↥V → (Fin n → ℝ))) {b : Fin n → ℝ}
    (hb : b ∈ supportHull V) {a : Fin n → ℝ} (ha : a ∈ V) :
    0 < vertexBarycentricCoord V b a ↔ a ∈ Convex.minimalFace (supportHull V) b := by
  classical
  let W := V.filter fun u ↦ 0 < vertexBarycentricCoord V b u; let off := V.attach.filter (·.1 ∉ W)
  have hWV : W ⊆ V := Finset.filter_subset _ V; have hb_aff := mem_affineSpan_of_mem_supportHull hb
  have hzero (u : Fin n → ℝ) (huV : u ∈ V) (huW : u ∉ W) : vertexBarycentricCoord V b u = 0 :=
    le_antisymm (not_lt.mp fun hlt ↦ huW (Finset.mem_filter.mpr ⟨huV, hlt⟩))
      (vertexBarycentricCoord_nonneg_of_mem_supportHull hV hb u)
  have hb_intW : b ∈ intrinsicInterior ℝ (supportHull W) := by
    rw [supportHull_def, ← Subtype.range_coe (s := (W : Set (Fin n → ℝ)))]
    have hW1 : ∑ u : ↥W, vertexBarycentricCoord V b u.1 = 1 := (sum_subtype_coe W _).trans
      ((Finset.sum_subset hWV hzero).trans (sum_vertexBarycentricCoord hV hb_aff))
    have hW_aff : AffineIndependent ℝ (Subtype.val : ↥W → (Fin n → ℝ)) :=
      AffineIndepOn.mono (p := id) hV (Finset.coe_subset.mpr hWV)
    refine hW_aff.mem_intrinsicInterior_convexHull_iff.mpr
      ⟨fun u ↦ vertexBarycentricCoord V b u.1, fun u ↦ (Finset.mem_filter.mp u.2).2, hW1, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hW1,
      sum_subtype_coe W (fun u ↦ vertexBarycentricCoord V b u • u)]
    exact (Finset.sum_subset hWV fun u huV huW ↦ by rw [hzero u huV huW, zero_smul]).trans
      (sum_vertexBarycentricCoord_smul hV hb_aff)
  have hW_face : Convex.IsFace (supportHull V) (supportHull W) := by
    obtain ⟨f, hf, _, _⟩ := hV.exists_continuousAffineMap_apply_affineCombination
    have hf_hull {x : Fin n → ℝ} (hx : x ∈ supportHull V) (u : ↥V) :
        f u x = vertexBarycentricCoord V x u.1 := by
      have hx_aff := mem_affineSpan_of_mem_supportHull hx
      have hs1 : ∑ v : ↥V, vertexBarycentricCoord V x v.1 = 1 :=
        (sum_subtype_coe V _).trans (sum_vertexBarycentricCoord hV hx_aff)
      conv_lhs => rw [← (Finset.univ.affineCombination_eq_linear_combination _ _ hs1).trans
        ((sum_subtype_coe V (fun v ↦ vertexBarycentricCoord V x v • v)).trans
          (sum_vertexBarycentricCoord_smul hV hx_aff))]
      exact hf _ hs1 u
    let l : StrongDual ℝ (Fin n → ℝ) := -∑ u ∈ off, (f u).contLinear
    have hl_diff (z : Fin n → ℝ) (hz : z ∈ supportHull V) :
        l z = -∑ v ∈ off, vertexBarycentricCoord V z v.1 + ∑ v ∈ off, f v 0 := by
      dsimp [l]; rw [neg_apply, sum_apply, show (∑ v ∈ off, (f v).contLinear z) =
          ∑ v ∈ off, (vertexBarycentricCoord V z v.1 - f v 0) from Finset.sum_congr rfl fun v _ ↦ by
            have hd := congrFun (f v).decomp z
            simp only [Pi.add_apply, Function.const_apply] at hd; linarith [hf_hull hz v],
        Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg, add_comm]
    intro _; refine ⟨l, ?_⟩; ext x; refine ⟨fun hxW ↦ ?_, fun ⟨hxV, hmax⟩ ↦ ?_⟩
    · have hxV : x ∈ supportHull V := by
        rw [supportHull_def] at hxW ⊢; exact convexHull_mono (Finset.coe_subset.mpr hWV) hxW
      refine ⟨hxV, fun y hyV ↦ ?_⟩; rw [hl_diff x hxV, hl_diff y hyV]
      have hx0 : ∑ v ∈ off, vertexBarycentricCoord V x v.1 = 0 := Finset.sum_eq_zero fun v hv ↦
        (mem_supportHull_iff_of_subset hV hWV hxV).mp hxW v.1 v.2 (Finset.mem_filter.mp hv).2
      linarith [Finset.sum_nonneg (s := off) fun v _ ↦
        vertexBarycentricCoord_nonneg_of_mem_supportHull hV hyV v.1]
    · rw [mem_supportHull_iff_of_subset hV hWV hxV]; intro u huV huW
      have hle := hmax b hb; rw [hl_diff b hb, hl_diff x hxV,
        Finset.sum_eq_zero fun v hv ↦ hzero v.1 v.2 (Finset.mem_filter.mp hv).2,
        neg_zero, zero_add] at hle
      exact le_antisymm ((Finset.single_le_sum (fun v _ ↦
          vertexBarycentricCoord_nonneg_of_mem_supportHull hV hxV v.1)
          (Finset.mem_filter.mpr ⟨Finset.mem_attach V ⟨u, huV⟩, huW⟩)).trans (by linarith))
        (vertexBarycentricCoord_nonneg_of_mem_supportHull hV hxV u)
  rw [((Convex.eq_minimalFace_iff_mem_intrinsicInterior (isPolytope_supportHull V) hW_face hb).mpr
    hb_intW).symm]
  refine ⟨fun hpos ↦ subset_supportHull W (Finset.mem_filter.mpr ⟨ha, hpos⟩), fun haW ↦ ?_⟩
  by_contra hnot
  have hz := (mem_supportHull_iff_of_subset hV hWV (subset_supportHull V ha)).mp haW a ha
    fun h ↦ hnot (Finset.mem_filter.mp h).2
  have h1 : vertexBarycentricCoord V a a = 1 := by
    simpa using (eq_vertexBarycentricCoord_of_sum_eq_one hV (w := fun u ↦ if u = a then 1 else 0)
      (by simp [ha]) (by simp [ha]) a ha).symm
  linarith
/-- **Lemma 3.10 (coordinate-free form)**, formalized under standard
Lean axioms. -/
theorem one_mem_posSingSet_iff_vertexBarycentricCoord {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hext : IsExtendedCircuit Apos Aneg)
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg) :
    let c := nonsignedCoeff Apos Aneg f
    (1 : Fin n → ℝ) ∈ posSingSet f ↔ ∀ a : ↥Apos, c ⟨a.1, Finset.mem_union_left _ a.2⟩ =
      ∑ b : ↥Aneg, vertexBarycentricCoord Apos b.1 a.1 *
        c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
  intro c; have hf_supp := mem_signomialSet_iff.mp hf
  have haff := hext.affineIndependent; have hneg_hull := hext.neg_subset_supportHull
  have hpos (a : ↥Apos) : f a.1 = c ⟨a.1, Finset.mem_union_left _ a.2⟩ := by
    dsimp [c]
    rw [nonsignedCoeff_apply, abs_of_pos ((hasSignedSupport_iff.mp hf_supp).2.1 a.1 a.2)]
  have hneg (b : ↥Aneg) : -f b.1 = c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
    dsimp [c]
    rw [nonsignedCoeff_apply, abs_of_neg ((hasSignedSupport_iff.mp hf_supp).2.2.1 b.1 b.2)]
  rw [one_mem_posSingSet_iff_of_hasSignedSupport hf_supp, ← sum_subtype_coe Apos f,
    Finset.sum_congr rfl fun a _ ↦ hpos a, ← sum_subtype_coe Aneg (-f ·),
    Finset.sum_congr rfl fun b _ ↦ hneg b, ← sum_subtype_coe Apos fun a ↦ f a • a,
    Finset.sum_congr rfl fun a _ ↦ congrArg (· • a.1) (hpos a),
    ← sum_subtype_coe Aneg fun b ↦ (-f b) • b,
    Finset.sum_congr rfl fun b _ ↦ congrArg (· • b.1) (hneg b)]
  have hrhs1 : ∑ a : ↥Apos, (∑ b : ↥Aneg, vertexBarycentricCoord Apos b.1 a.1 *
      c ⟨b.1, Finset.mem_union_right _ b.2⟩) =
      ∑ b : ↥Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_mul, sum_subtype_coe Apos (vertexBarycentricCoord Apos b.1),
      sum_vertexBarycentricCoord haff (mem_affineSpan_of_mem_supportHull (hneg_hull b.2)), one_mul]
  have hrhs2 : ∑ a : ↥Apos, (∑ b : ↥Aneg, vertexBarycentricCoord Apos b.1 a.1 *
      c ⟨b.1, Finset.mem_union_right _ b.2⟩) • a.1 =
      ∑ b : ↥Aneg, c ⟨b.1, Finset.mem_union_right _ b.2⟩ • b.1 := by
    simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [mul_comm (vertexBarycentricCoord Apos b.1 _) _, mul_smul, ← Finset.smul_sum,
      sum_subtype_coe Apos (fun a ↦ vertexBarycentricCoord Apos b.1 a • a),
      sum_vertexBarycentricCoord_smul haff (mem_affineSpan_of_mem_supportHull (hneg_hull b.2))]
  exact ⟨fun ⟨h1, h2⟩ ↦ eq_of_affineIndependent_sum_eq haff (h1.trans hrhs1.symm)
    (h2.trans hrhs2.symm), fun h ↦ ⟨by rw [← hrhs1]; exact Finset.sum_congr rfl fun a _ ↦ h a,
      by rw [← hrhs2]; exact Finset.sum_congr rfl fun a _ ↦ congrArg (· • a.1) (h a)⟩⟩
theorem nonempty_equiv_fin_of_isExtendedCircuit_isFullDim {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hext : IsExtendedCircuit Apos Aneg)
    (hfull : IsFullDim (Apos ∪ Aneg)) : Nonempty (Fin (n + 1) ≃ ↥Apos) := by
  have hdim : supportDim Apos = n := by
    rw [supportDim_def, ← hext.supportHull_union_eq, ← supportDim_def]; exact isFullDim_iff.mp hfull
  have hcard : 1 ≤ Apos.card := Finset.card_pos.mpr hext.apos_nonempty
  have hdim_hull := affineDim_supportHull_of_affineIndependent hext.affineIndependent
    (show Apos.card = (Apos.card - 1) + 1 by omega)
  rw [← supportDim_def, hdim] at hdim_hull; exact ⟨(Fintype.equivFinOfCardEq (by simp; omega)).symm⟩
/-- **Lemma 3.10 (indexed-vertex form)**, formalized under standard
Lean axioms. -/
theorem one_mem_posSingSet_iff_barycentric_sum {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hext : IsExtendedCircuit Apos Aneg)
    (e : Fin (n + 1) ≃ ↥Apos) {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg) :
    let c := nonsignedCoeff Apos Aneg f
    (1 : Fin n → ℝ) ∈ posSingSet f ↔
      ∀ i : Fin (n + 1), c ⟨(e i).1, Finset.mem_union_left _ (e i).2⟩ =
        ∑ b : ↥Aneg, barycentricCoords (Subtype.val ∘ e) b.1 i *
          c ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
  intro c; have hiff := one_mem_posSingSet_iff_vertexBarycentricCoord hext hf
  dsimp only at hiff; rw [hiff]; refine ⟨fun h i ↦ ?_, fun h a ↦ ?_⟩
  · simp_rw [← vertexBarycentricCoord_eq_barycentricCoords hext.affineIndependent e _ i]; exact h _
  · have h' := h (e.symm a)
    simp_rw [← vertexBarycentricCoord_eq_barycentricCoords hext.affineIndependent e _
      (e.symm a), e.apply_symm_apply] at h'; exact h'

end BarycentricCriticalSystem

/-! ### 5. Proposition 3.11: SONC decomposition of singular extended-circuit signomials -/

section ExtendedCircuitSONCDecomposition

/-- Explicit circuit component $q_b(x) = c_b (\sum_{a \in \mathcal{A}_+} \lambda_a^b x^a - x^b)$
in Eq. (3.7), formalized under standard Lean
axioms. -/
noncomputable def extendedCircuitComponent {n : ℕ} (Apos : Finset (Fin n → ℝ)) (cb : ℝ)
    (b : Fin n → ℝ) : RealSignomial n :=
  cb • ((∑ a ∈ Apos, Finsupp.single a (vertexBarycentricCoord Apos b a)) - Finsupp.single b 1)
theorem extendedCircuitComponent_def {n : ℕ} (Apos : Finset (Fin n → ℝ)) (cb : ℝ) (b : Fin n → ℝ) :
    extendedCircuitComponent Apos cb b = cb • ((∑ a ∈ Apos, Finsupp.single a
      (vertexBarycentricCoord Apos b a)) - Finsupp.single b 1) := by rfl
theorem evalSignomial_extendedCircuitComponent {n : ℕ} (Apos : Finset (Fin n → ℝ))
    (cb : ℝ) (b x : Fin n → ℝ) : evalSignomial (extendedCircuitComponent Apos cb b) x =
      cb * ((∑ a ∈ Apos, vertexBarycentricCoord Apos b a * Signomial.monomialRpow a x) -
        Signomial.monomialRpow b x) := by
  rw [extendedCircuitComponent_def, evalSignomial_smul, evalSignomial_sub,
    evalSignomial_finset_sum, evalSignomial_single, one_mul]
  congr 2; exact Finset.sum_congr rfl fun a _ ↦ evalSignomial_single a _ x
theorem extendedCircuitComponent_eq_barycentricCoords {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    (haff : AffineIndependent ℝ (Subtype.val : ↥Apos → (Fin n → ℝ)))
    (e : Fin (n + 1) ≃ ↥Apos) (cb : ℝ) (b : Fin n → ℝ) :
    extendedCircuitComponent Apos cb b = cb • ((∑ i : Fin (n + 1),
      Finsupp.single (e i).1 (barycentricCoords (Subtype.val ∘ e) b i)) - Finsupp.single b 1) := by
  rw [extendedCircuitComponent_def]; congr 2
  rw [← sum_subtype_coe Apos (fun a ↦ Finsupp.single a (vertexBarycentricCoord Apos b a)),
    ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [vertexBarycentricCoord_eq_barycentricCoords haff e b i]
@[simp] theorem extendedCircuitComponent_apply_of_mem {n : ℕ} (Apos : Finset (Fin n → ℝ))
    {cb : ℝ} {b a : Fin n → ℝ} (hb : b ∉ Apos) (ha : a ∈ Apos) :
    extendedCircuitComponent Apos cb b a = cb * vertexBarycentricCoord Apos b a := by
  classical
  have hne : b ≠ a := fun h ↦ hb (h ▸ ha)
  rw [extendedCircuitComponent_def, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.coe_sub, Pi.sub_apply, Finsupp.finsetSum_apply]; simp [Finsupp.single_apply, ha, hne]
@[simp] theorem extendedCircuitComponent_apply_self {n : ℕ} (Apos : Finset (Fin n → ℝ))
    {cb : ℝ} {b : Fin n → ℝ} (hb : b ∉ Apos) :
    extendedCircuitComponent Apos cb b b = -cb := by
  classical
  rw [extendedCircuitComponent_def, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.coe_sub, Pi.sub_apply, Finsupp.finsetSum_apply,
    Finset.sum_eq_zero fun a ha ↦ Finsupp.single_eq_of_ne (fun h ↦ hb (by rw [h]; exact ha))]; simp
@[simp] theorem extendedCircuitComponent_apply_of_notMem {n : ℕ} (Apos : Finset (Fin n → ℝ))
    {cb : ℝ} {b x : Fin n → ℝ} (hx : x ∉ Apos) (hxb : x ≠ b) :
    extendedCircuitComponent Apos cb b x = 0 := by
  classical
  rw [extendedCircuitComponent_def, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.coe_sub, Pi.sub_apply, Finsupp.finsetSum_apply,
    Finset.sum_eq_zero fun a ha ↦ Finsupp.single_eq_of_ne (fun h ↦ hx (by rw [h]; exact ha))]
  simp [hxb.symm]
theorem hasSignedSupport_extendedCircuitComponent {n : ℕ} {Apos : Finset (Fin n → ℝ)}
    (haff : AffineIndependent ℝ (Subtype.val : ↥Apos → (Fin n → ℝ)))
    {b : Fin n → ℝ} (hb_hull : b ∈ supportHull Apos) (hb_not : b ∉ Apos)
    {cb : ℝ} (hcb : 0 < cb) : HasSignedSupport (extendedCircuitComponent Apos cb b)
      (truncSupport Apos (Convex.minimalFace (supportHull Apos) b)) {b} := by
  rw [hasSignedSupport_iff]
  refine ⟨Finset.disjoint_singleton_right.mpr fun h ↦ hb_not (mem_truncSupport_iff.mp h).1,
    fun a ha ↦ ?_, fun y hy ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
  · obtain ⟨haA, haF⟩ := mem_truncSupport_iff.mp ha
    rw [extendedCircuitComponent_apply_of_mem Apos hb_not haA]
    exact mul_pos hcb ((vertexBarycentricCoord_pos_iff_mem_minimalFace haff hb_hull haA).mpr haF)
  · rw [Finset.mem_singleton.mp hy, extendedCircuitComponent_apply_self Apos hb_not]
    exact neg_neg_of_pos hcb
  · by_cases hxA : x ∈ Apos
    · rw [extendedCircuitComponent_apply_of_mem Apos hb_not hxA, le_antisymm
        (not_lt.mp fun hlt ↦ hx1 (mem_truncSupport_iff.mpr ⟨hxA,
          (vertexBarycentricCoord_pos_iff_mem_minimalFace haff hb_hull hxA).mp hlt⟩))
        (vertexBarycentricCoord_nonneg_of_mem_supportHull haff hb_hull x), mul_zero]
    · exact extendedCircuitComponent_apply_of_notMem Apos hxA (fun h ↦ hx2 (by simp [h]))
theorem isCircuitSignomial_extendedCircuitComponent {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos : Finset (Fin n → ℝ)} (haff : AffineIndependent ℝ (Subtype.val : ↥Apos → (Fin n → ℝ)))
    {b : Fin n → ℝ} (hb_hull : b ∈ supportHull Apos) (hb_not : b ∉ Apos)
    {cb : ℝ} (hcb : 0 < cb) : IsCircuitSignomial (extendedCircuitComponent Apos cb b) := by
  rw [isCircuitSignomial_iff_of_hasSignedSupport
    (hasSignedSupport_extendedCircuitComponent haff hb_hull hb_not hcb)]
  let W := truncSupport Apos (Convex.minimalFace (supportHull Apos) b)
  have hW_sub : W ⊆ Apos := fun x hx ↦ (mem_truncSupport_iff.mp hx).1
  have hP := isPolytope_supportHull Apos
  have hb_intW : b ∈ intrinsicInterior ℝ (supportHull W) := by
    have hext := (Convex.isFace_minimalFace hP hb_hull).eq_convexHull_extremePoints hP
    rw [← polytopeVertices_def, polytopeVertices_supportHull_of_affineIndependent haff,
      show (Apos : Set (Fin n → ℝ)) ∩ Convex.minimalFace (supportHull Apos) b =
        (W : Set (Fin n → ℝ)) by ext x; simp [W, mem_truncSupport_iff], ← supportHull_def] at hext
    exact hext ▸ Convex.mem_intrinsicInterior_minimalFace hP hb_hull
  have hW_ne : W.Nonempty := by_contra fun hemp ↦ by
    rw [Finset.not_nonempty_iff_eq_empty] at hemp; have hm := intrinsicInterior_subset hb_intW
    rw [hemp, supportHull_def, Finset.coe_empty, convexHull_empty] at hm; exact hm
  exact isCircuit_of_affineIndependent_mem_intrinsicInterior (fun h ↦ hb_not (hW_sub h))
    hW_ne (AffineIndepOn.mono (p := id) haff (Finset.coe_subset.mpr hW_sub)) hb_intW
theorem one_mem_posSingSet_extendedCircuitComponent {n : ℕ}
    {Apos : Finset (Fin n → ℝ)} (haff : AffineIndependent ℝ (Subtype.val : ↥Apos → (Fin n → ℝ)))
    {b : Fin n → ℝ} (hb_hull : b ∈ supportHull Apos) (hb_not : b ∉ Apos) {cb : ℝ} (hcb : 0 < cb) :
    (1 : Fin n → ℝ) ∈ posSingSet (extendedCircuitComponent Apos cb b) := by
  let W := truncSupport Apos (Convex.minimalFace (supportHull Apos) b)
  have hW_sub : W ⊆ Apos := fun x hx ↦ (mem_truncSupport_iff.mp hx).1
  rw [one_mem_posSingSet_iff_of_hasSignedSupport
    (hasSignedSupport_extendedCircuitComponent haff hb_hull hb_not hcb)]
  have hb_aff := mem_affineSpan_of_mem_supportHull hb_hull
  have hzero (a : Fin n → ℝ) (haA : a ∈ Apos) (haW : a ∉ W) : vertexBarycentricCoord Apos b a = 0 :=
    le_antisymm (not_lt.mp fun hlt ↦ haW (mem_truncSupport_iff.mpr ⟨haA,
      (vertexBarycentricCoord_pos_iff_mem_minimalFace haff hb_hull haA).mp hlt⟩))
      (vertexBarycentricCoord_nonneg_of_mem_supportHull haff hb_hull a)
  simp only [Finset.sum_singleton, extendedCircuitComponent_apply_self Apos hb_not, neg_neg]
  refine ⟨by rw [Finset.sum_congr rfl (fun a ha ↦ extendedCircuitComponent_apply_of_mem Apos hb_not
      (hW_sub ha)), ← Finset.mul_sum, Finset.sum_subset hW_sub hzero,
      sum_vertexBarycentricCoord haff hb_aff, mul_one], ?_⟩
  rw [Finset.sum_congr rfl (fun a ha ↦ by
      rw [extendedCircuitComponent_apply_of_mem Apos hb_not (hW_sub ha)]),
    Finset.sum_subset hW_sub fun a haA haW ↦ by rw [hzero a haA haW, mul_zero, zero_smul]]
  simp_rw [mul_smul, ← Finset.smul_sum, sum_vertexBarycentricCoord_smul haff hb_aff]
theorem isCopositive_extendedCircuitComponent {n : ℕ}
    {Apos : Finset (Fin n → ℝ)} (haff : AffineIndependent ℝ (Subtype.val : ↥Apos → (Fin n → ℝ)))
    {b : Fin n → ℝ} (hb_hull : b ∈ supportHull Apos) (hb_not : b ∉ Apos)
    {cb : ℝ} (hcb : 0 < cb) : IsCopositive (extendedCircuitComponent Apos cb b) := by
  classical
  exact isCopositive_of_isCircuitSignomial_posSingSet_nonempty
    (isCircuitSignomial_extendedCircuitComponent haff hb_hull hb_not hcb)
    ⟨1, one_mem_posSingSet_extendedCircuitComponent haff hb_hull hb_not hcb⟩
theorem sum_extendedCircuitComponent_eq_of_one_mem_posSingSet {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hext : IsExtendedCircuit Apos Aneg)
    {f : RealSignomial n} (hf : f ∈ signomialSet Apos Aneg) (h1 : (1 : Fin n → ℝ) ∈ posSingSet f) :
    f = ∑ b : ↥Aneg, extendedCircuitComponent Apos
      (nonsignedCoeff Apos Aneg f ⟨b.1, Finset.mem_union_right _ b.2⟩) b.1 := by
  have hf_supp := mem_signomialSet_iff.mp hf; ext x; rw [Finsupp.finsetSum_apply]
  by_cases hxA : x ∈ Apos
  · rw [show f x = nonsignedCoeff Apos Aneg f ⟨x, Finset.mem_union_left _ hxA⟩ by
        rw [nonsignedCoeff_apply, abs_of_pos ((hasSignedSupport_iff.mp hf_supp).2.1 x hxA)],
      (one_mem_posSingSet_iff_vertexBarycentricCoord hext hf).mp h1 ⟨x, hxA⟩]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [extendedCircuitComponent_apply_of_mem Apos
        (Finset.disjoint_right.mp hext.disjoint b.2) hxA, mul_comm]
  · by_cases hxB : x ∈ Aneg
    · rw [show f x = -nonsignedCoeff Apos Aneg f ⟨x, Finset.mem_union_right _ hxB⟩ by
          rw [nonsignedCoeff_apply, abs_of_neg ((hasSignedSupport_iff.mp hf_supp).2.2.1 x hxB),
            neg_neg], Finset.sum_eq_single ⟨x, hxB⟩ (fun b _ hne ↦
          extendedCircuitComponent_apply_of_notMem Apos hxA fun h ↦ hne (Subtype.ext h.symm))
          (fun h ↦ absurd (Finset.mem_univ _) h),
        extendedCircuitComponent_apply_self Apos (Finset.disjoint_right.mp hext.disjoint hxB)]
    · rw [(hasSignedSupport_iff.mp hf_supp).2.2.2 x hxA hxB]
      exact (Finset.sum_eq_zero fun b _ ↦
        extendedCircuitComponent_apply_of_notMem Apos hxA fun h ↦ hxB (h ▸ b.2)).symm

/-- **Proposition 3.11 (explicit circuit decomposition)**:
for an extended circuit $(\mathcal{A}_+, \mathcal{A}_-)$ and $f \in
\mathcal{S}(\mathcal{A}_+, \mathcal{A}_-)$ with $\mathrm{Sing}_{>0}(f) \neq \varnothing$,
$f = \sum_{b \in \mathcal{A}_-} q_b$ with copositive circuit signomials $q_b$, formalized under
standard Lean axioms. -/
theorem exists_circuit_sum_of_isExtendedCircuit_posSingSet_nonempty {n : ℕ}
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℝ)}
    (hext : IsExtendedCircuit Apos Aneg) {f : RealSignomial n}
    (hf : f ∈ signomialSet Apos Aneg) (hnon : (posSingSet f).Nonempty) :
    ∃ q : ↥Aneg → RealSignomial n, f = ∑ b : ↥Aneg, q b ∧ ∀ b : ↥Aneg,
      HasSignedSupport (q b) (truncSupport Apos (Convex.minimalFace (supportHull Apos) b.1))
        {b.1} ∧ IsCircuitSignomial (q b) ∧ IsCopositive (q b) ∧
          posSingSet f ⊆ posSingSet (q b) := by
  obtain ⟨x₀, hx₀⟩ := hnon; have hx₀_orth := (mem_posSingSet_iff.mp hx₀).1
  have hinv_orth := Signomial.inv_mem_posOrthant hx₀_orth; let g := scaleSignomial x₀ f
  have hg_supp : HasSignedSupport g Apos Aneg :=
    (hasSignedSupport_scaleSignomial_iff hx₀_orth).mpr (mem_signomialSet_iff.mp hf)
  let q₀ : ↥Aneg → RealSignomial n := fun b ↦ extendedCircuitComponent Apos
    (nonsignedCoeff Apos Aneg g ⟨b.1, Finset.mem_union_right _ b.2⟩) b.1
  let q : ↥Aneg → RealSignomial n := fun b ↦ scaleSignomial x₀⁻¹ (q₀ b)
  have hsum_f : f = ∑ b : ↥Aneg, q b := by
    rw [← scaleSignomial_inv_cancel hx₀_orth f, show scaleSignomial x₀ f = g from rfl,
      sum_extendedCircuitComponent_eq_of_one_mem_posSingSet hext
        (mem_signomialSet_iff.mpr hg_supp) ((one_mem_posSingSet_scaleSignomial_iff hx₀_orth).mpr
        hx₀), scaleSignomial_finset_sum]
  have hq_props (b : ↥Aneg) : HasSignedSupport (q b)
      (truncSupport Apos (Convex.minimalFace (supportHull Apos) b.1)) {b.1} ∧
      IsCircuitSignomial (q b) ∧ IsCopositive (q b) := by
    have hb_hull := hext.neg_subset_supportHull b.2
    have hb_not := Finset.disjoint_right.mp hext.disjoint b.2
    have hcb : 0 < nonsignedCoeff Apos Aneg g ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
      rw [nonsignedCoeff_apply, abs_pos]; exact ((hasSignedSupport_iff.mp hg_supp).2.2.1 b.1 b.2).ne
    exact ⟨(hasSignedSupport_scaleSignomial_iff hinv_orth).mpr
        (hasSignedSupport_extendedCircuitComponent hext.affineIndependent hb_hull hb_not hcb),
      (isCircuitSignomial_scaleSignomial_iff hinv_orth).mpr
        (isCircuitSignomial_extendedCircuitComponent hext.affineIndependent hb_hull hb_not hcb),
      (isCopositive_scaleSignomial_iff hinv_orth).mpr
        (isCopositive_extendedCircuitComponent hext.affineIndependent hb_hull hb_not hcb)⟩
  refine ⟨q, hsum_f, fun b ↦ ⟨(hq_props b).1, (hq_props b).2.1, (hq_props b).2.2, fun x hx ↦ ?_⟩⟩
  obtain ⟨hx_orth, heval, _⟩ := mem_posSingSet_iff.mp hx
  rw [hsum_f, evalSignomial_finset_sum] at heval
  exact (mem_posSingSet_iff_mem_posZeroSet_of_isCopositive (hq_props b).2.2).mpr
    (mem_posZeroSet_iff.mpr ⟨hx_orth, (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦
      isCopositive_iff.mp (hq_props b').2.2 x hx_orth).mp heval b (Finset.mem_univ b)⟩)
/-- **Proposition 3.11 (SONC conclusion)**: any signomial
whose signed support is an extended circuit and which admits a positive singular zero is SONC,
formalized under standard Lean axioms. -/
theorem isSONC_of_isExtendedCircuit_posSingSet_nonempty {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hext : IsExtendedCircuit Apos Aneg) {f : RealSignomial n}
    (hf : f ∈ signomialSet Apos Aneg) (hnon : (posSingSet f).Nonempty) : IsSONC f := by
  obtain ⟨q, hsum, hq⟩ := exists_circuit_sum_of_isExtendedCircuit_posSingSet_nonempty hext hf hnon
  have hneg_ne : Aneg.Nonempty := by_contra fun hemp ↦ by
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : f = 0 := hsum.trans <| Finset.sum_eq_zero fun b _ ↦
      absurd (by simpa [hemp] using b.2 : b.1 ∈ (∅ : Finset (Fin n → ℝ))) (Finset.notMem_empty _)
    obtain ⟨a₀, ha₀⟩ := hext.apos_nonempty
    have hpos := (hasSignedSupport_iff.mp (mem_signomialSet_iff.mp hf)).2.1 a₀ ha₀
    rw [h0, Finsupp.zero_apply] at hpos; exact lt_irrefl 0 hpos
  have : Nonempty ↥Aneg := hneg_ne.to_subtype; rw [hsum]
  exact isSONC_finset_sum Finset.univ_nonempty fun b _ ↦ (hq b).2.1.isSONC (hq b).2.2.1

end ExtendedCircuitSONCDecomposition

end Papers.arxiv_2512_07373
