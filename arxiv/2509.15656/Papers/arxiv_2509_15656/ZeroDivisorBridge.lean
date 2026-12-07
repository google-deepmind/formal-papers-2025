module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
C S Preenu, R S Indu, and Sijo George,
"On the structure and skeletals of principal ideal graphs of inverse semigroups",
arXiv:2509.15656v1, https://arxiv.org/abs/2509.15656v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.Brandt
public import PaperLib.GroupTheory.Semigroup.MunnSemilattice
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Papers.arxiv_2509_15656.InverseSemigroup

/-!
# Complement of the Skeletal Graph and Zero-Divisor Graph Bridge

Formalizes Remark `\label{remark-one}` (lines 270–272) of
`main.tex` (C S Preenu, R S Indu, and Sijo George, "On the
structure and skeletals of principal ideal graphs of inverse semigroups", arXiv:2509.15656),
identifying $(\mathbf{smPiG}_{\mathcal{L}}(S))^c$ on the non-zero idempotents of an inverse
semigroup $S$ with a zero-divisor graph on all non-zero idempotents and bridging its non-isolated
induced subgraph to `SimpleGraph.zeroDivisorGraph`.

## Main declarations

- `Papers.arxiv_2509_15656.compl_nonzeroIdempotentGraph_adj`,
  `Papers.arxiv_2509_15656.compl_nonzeroIdempotentGraph_adj_iff_eq_zero`,
  `Papers.arxiv_2509_15656.compl_smPiGLIsoNonzeroIdempotent_adj_iff`: adjacency in the
  complement of the skeletal and non-zero idempotent graphs.
- `Papers.arxiv_2509_15656.WithOneIdempotent`: commutative monoid with zero obtained by
  adjoining a fresh multiplicative identity `1` to `Semigroup.IdempotentPoset S`.
- `Papers.arxiv_2509_15656.complSMPiGLInduceIsoZeroDivisor`,
  `Papers.arxiv_2509_15656.complSMPiGRInduceIsoZeroDivisor`,
  `Papers.arxiv_2509_15656.idempotentPosetCommMonoidWithZero`,
  `Papers.arxiv_2509_15656.complSMPiGLInduceIsoZeroDivisorIdempotentPoset`: graph isomorphisms
  between the non-isolated induced subgraph of $(\mathbf{smPiG}_{\mathcal{L}}(S))^c$ and
  `SimpleGraph.zeroDivisorGraph`.
- `Papers.arxiv_2509_15656.remark_one_partialPerm_fin2_witness`,
  `Papers.arxiv_2509_15656.remark_one_infSemigroup_bool_witness`,
  `Papers.arxiv_2509_15656.remark_one_brandt_witness`: separation and non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2509.15656`):
  - Remark 5.4 (`\label{remark-one}`, lines 270–272):
    `compl_nonzeroIdempotentGraph_adj`, `compl_nonzeroIdempotentGraph_adj_iff_eq_zero`,
    `compl_smPiGLIsoNonzeroIdempotent_adj_iff`, `WithOneIdempotent`,
    `complSMPiGLInduceIsoZeroDivisor`, `complSMPiGRInduceIsoZeroDivisor`,
    `idempotentPosetCommMonoidWithZero`, `complSMPiGLInduceIsoZeroDivisorIdempotentPoset`,
    `remark_one_partialPerm_fin2_witness`, `remark_one_infSemigroup_bool_witness`,
    `remark_one_brandt_witness`.
-/

public section

namespace Papers.arxiv_2509_15656

open Semigroup InverseSemigroup

/-! ### 1. Complement Adjacency and Adjoined-Identity Idempotent Monoid -/

section ComplementAndWithOneIdempotent

/-- Adjacency in `(nonzeroIdempotentGraph S)ᶜ` holds iff `e ≠ f` and `e.1 * f.1` is an
absorbing zero. -/
theorem compl_nonzeroIdempotentGraph_adj {S : Type*} [InverseSemigroup S]
    {e f : NonzeroIdempotent S} :
    (nonzeroIdempotentGraph S)ᶜ.Adj e f ↔ e ≠ f ∧ IsZeroElem (e.1 * f.1) := by
  rw [SimpleGraph.compl_adj, nonzeroIdempotentGraph_adj]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, by_contra fun hnz ↦ h ⟨hne, hnz⟩⟩,
    fun ⟨hne, hz⟩ ↦ ⟨hne, fun ⟨_, hnz⟩ ↦ hnz hz⟩⟩

/-- Adjacency in `(nonzeroIdempotentGraph S)ᶜ` for an inverse semigroup with absorbing zero $0$:
two non-zero idempotents are adjacent iff $e \ne f$ and $e f = 0$. -/
theorem compl_nonzeroIdempotentGraph_adj_iff_eq_zero {S : Type*} [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] {e f : NonzeroIdempotent S} :
    (nonzeroIdempotentGraph S)ᶜ.Adj e f ↔ e ≠ f ∧ e.1 * f.1 = 0 := by
  rw [compl_nonzeroIdempotentGraph_adj, isZeroElem_iff_eq_zero_of_isAbsorbingZero]

/-- Under `(smPiGLIsoNonzeroIdempotent S).compl : (smPiGL S)ᶜ ≃g (nonzeroIdempotentGraph S)ᶜ`,
adjacency in `(smPiGL S)ᶜ` holds iff the image idempotents are distinct and multiply to `0`. -/
theorem compl_smPiGLIsoNonzeroIdempotent_adj_iff {S : Type*} [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] {u v : NonzeroGreenLClass S} :
    (smPiGL S)ᶜ.Adj u v ↔
      (smPiGLIsoNonzeroIdempotent S).compl u ≠ (smPiGLIsoNonzeroIdempotent S).compl v ∧
        ((smPiGLIsoNonzeroIdempotent S).compl u).1 *
          ((smPiGLIsoNonzeroIdempotent S).compl v).1 = 0 := by
  rw [← (smPiGLIsoNonzeroIdempotent S).compl.map_adj_iff,
    compl_nonzeroIdempotentGraph_adj_iff_eq_zero]

/-- Adjoining a fresh multiplicative identity `1` to the idempotent semilattice
`Semigroup.IdempotentPoset S` of a semigroup `S`. -/
inductive WithOneIdempotent (S : Type*) [Semigroup S] where
  /-- The adjoined multiplicative identity `1`. -/
  | one : WithOneIdempotent S
  /-- Inclusion of an idempotent element `e ∈ E(S)`. -/
  | ofIdem (e : IdempotentPoset S) : WithOneIdempotent S

namespace WithOneIdempotent

section Basic
variable {S : Type*} [Semigroup S]

/-- Decidable equality on `WithOneIdempotent S` when `S` has decidable equality. -/
instance instDecidableEq [DecidableEq S] : DecidableEq (WithOneIdempotent S)
  | .one, .one => isTrue rfl
  | .one, .ofIdem _ => isFalse (fun h ↦ by cases h)
  | .ofIdem _, .one => isFalse (fun h ↦ by cases h)
  | .ofIdem e, .ofIdem f =>
    if h : e.val = f.val then isTrue (congrArg ofIdem (IdempotentPoset.ext h))
    else isFalse (fun heq ↦ h (congrArg IdempotentPoset.val (ofIdem.inj heq)))

/-- Multiplicative identity `1` in `WithOneIdempotent S`. -/
instance instOne : One (WithOneIdempotent S) := ⟨.one⟩

/-- Definitional expansion of `1 : WithOneIdempotent S`. -/
lemma one_def : (1 : WithOneIdempotent S) = .one := by rfl

@[simp] lemma one_ne_ofIdem (e : IdempotentPoset S) :
    (1 : WithOneIdempotent S) ≠ ofIdem e := fun h ↦ by rw [one_def] at h; cases h

@[simp] lemma ofIdem_ne_one (e : IdempotentPoset S) :
    ofIdem e ≠ (1 : WithOneIdempotent S) := fun h ↦ by rw [one_def] at h; cases h

@[grind =] lemma ofIdem_inj {e f : IdempotentPoset S} :
    ofIdem e = ofIdem f ↔ e = f := ⟨ofIdem.inj, fun h ↦ h ▸ rfl⟩

end Basic

section MulStructure
variable {S : Type*} [InverseSemigroup S]

/-- Multiplication on `WithOneIdempotent S` with `1` as two-sided identity. -/
instance instMul : Mul (WithOneIdempotent S) where
  mul
    | .one, y => y
    | x, .one => x
    | .ofIdem e, .ofIdem f =>
      .ofIdem ⟨e.val * f.val, InverseSemigroup.mul_mem_idempotents e.isIdempotent f.isIdempotent⟩

@[simp, grind =] lemma ofIdem_mul_ofIdem (e f : IdempotentPoset S) :
    ofIdem e * ofIdem f =
      ofIdem ⟨e.val * f.val, InverseSemigroup.mul_mem_idempotents e.isIdempotent f.isIdempotent⟩ :=
  by rfl

end MulStructure

section CommMonoidWithZeroStructure
variable {S : Type*} [InverseSemigroup S] [Zero S] [IsAbsorbingZero S]

/-- Absorbing zero element `0` in `WithOneIdempotent S`, represented by `ofIdem ⟨0, _⟩`. -/
instance instZero : Zero (WithOneIdempotent S) :=
  ⟨.ofIdem ⟨0, (IsAbsorbingZero.isZeroElem_zero (0 : S)).1⟩⟩

/-- Definitional expansion of `0 : WithOneIdempotent S`. -/
lemma zero_def :
    (0 : WithOneIdempotent S) = .ofIdem ⟨0, (IsAbsorbingZero.isZeroElem_zero (0 : S)).1⟩ := by
  rfl

@[simp, grind =] lemma ofIdem_eq_zero_iff {e : IdempotentPoset S} :
    ofIdem e = (0 : WithOneIdempotent S) ↔ e.val = 0 := by
  rw [zero_def, ofIdem_inj, IdempotentPoset.ext_iff]

/-- Commutative monoid with zero structure on `WithOneIdempotent S`. -/
instance instCommMonoidWithZero : CommMonoidWithZero (WithOneIdempotent S) where
  mul_assoc x y z := by
    cases x <;> cases y <;> cases z <;> try rfl
    exact congrArg ofIdem (IdempotentPoset.ext (mul_assoc _ _ _))
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_comm x y := by
    cases x <;> cases y <;> try rfl
    rename_i e f
    exact congrArg ofIdem
      (IdempotentPoset.ext (InverseSemigroup.comm_of_idempotent e.isIdempotent f.isIdempotent))
  zero_mul x := by
    cases x <;> try rfl
    rename_i e
    exact congrArg ofIdem (IdempotentPoset.ext (IsAbsorbingZero.isZeroElem_zero e.val).1)
  mul_zero x := by
    cases x <;> try rfl
    rename_i e
    exact congrArg ofIdem (IdempotentPoset.ext (IsAbsorbingZero.isZeroElem_zero e.val).2)

/-- `WithOneIdempotent S` is always nontrivial (`1 ≠ 0`). -/
instance instNontrivial : Nontrivial (WithOneIdempotent S) :=
  ⟨⟨1, 0, by rw [zero_def]; exact one_ne_ofIdem _⟩⟩

/-- Characterization of nonzero zero divisors of `WithOneIdempotent S`. -/
theorem mem_nonZeroZeroDivisors_iff {x : WithOneIdempotent S} :
    x ∈ Ring.nonZeroZeroDivisors (WithOneIdempotent S) ↔
      ∃ e : NonzeroIdempotent S, x = ofIdem ⟨e.1, e.2.2⟩ ∧
        ∃ f : NonzeroIdempotent S, e.1 * f.1 = 0 := by
  rw [Ring.mem_nonZeroZeroDivisors_iff]
  constructor
  · rintro ⟨hx0, y, hy0, hxy⟩
    cases x with
    | one =>
      rw [← one_def, one_mul] at hxy
      exact False.elim (hy0 hxy)
    | ofIdem e =>
      have he_nz : ¬ IsZeroElem e.val :=
        mt isZeroElem_iff_eq_zero_of_isAbsorbingZero.mp (mt ofIdem_eq_zero_iff.mpr hx0)
      cases y with
      | one =>
        rw [← one_def, mul_one] at hxy
        exact False.elim (hx0 hxy)
      | ofIdem f =>
        have hf_nz : ¬ IsZeroElem f.val :=
          mt isZeroElem_iff_eq_zero_of_isAbsorbingZero.mp (mt ofIdem_eq_zero_iff.mpr hy0)
        rw [ofIdem_mul_ofIdem, ofIdem_eq_zero_iff] at hxy
        exact ⟨⟨e.val, he_nz, e.isIdempotent⟩, rfl, ⟨f.val, hf_nz, f.isIdempotent⟩, hxy⟩
  · rintro ⟨e, rfl, f, hef⟩
    refine ⟨mt ofIdem_eq_zero_iff.mp (mt isZeroElem_iff_eq_zero_of_isAbsorbingZero.mpr e.2.1),
      ofIdem ⟨f.1, f.2.2⟩,
      mt ofIdem_eq_zero_iff.mp (mt isZeroElem_iff_eq_zero_of_isAbsorbingZero.mpr f.2.1), ?_⟩
    exact (ofIdem_mul_ofIdem ⟨e.1, e.2.2⟩ ⟨f.1, f.2.2⟩).trans (ofIdem_eq_zero_iff.mpr hef)

end CommMonoidWithZeroStructure

end WithOneIdempotent

end ComplementAndWithOneIdempotent

/-! ### 2. Zero-Divisor Graph Isomorphisms and Witnesses -/

section ZeroDivisorGraphBridge

/-- Distinctness of non-zero idempotents whose product is `0`. -/
theorem ne_of_nonzeroIdempotent_mul_eq_zero {S : Type*} [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] {e f : NonzeroIdempotent S} (hef : e.1 * f.1 = 0) : e ≠ f := by
  rintro rfl; exact e.2.1 (isZeroElem_iff_eq_zero_of_isAbsorbingZero.mpr (e.2.2.eq.symm.trans hef))

/-- Characterization of non-isolated vertices of `(nonzeroIdempotentGraph S)ᶜ`. -/
theorem exists_compl_adj_nonzeroIdempotent_iff {S : Type*} [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] (e : NonzeroIdempotent S) :
    (∃ f : NonzeroIdempotent S, (nonzeroIdempotentGraph S)ᶜ.Adj e f) ↔
      ∃ f : NonzeroIdempotent S, e.1 * f.1 = 0 :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f, (compl_nonzeroIdempotentGraph_adj_iff_eq_zero.mp hf).2⟩,
   fun ⟨f, hef⟩ ↦ ⟨f, compl_nonzeroIdempotentGraph_adj_iff_eq_zero.mpr
     ⟨ne_of_nonzeroIdempotent_mul_eq_zero hef, hef⟩⟩⟩

/-- Characterization of non-isolated vertices of `(smPiGL S)ᶜ` via idempotent annihilators. -/
theorem exists_compl_adj_smPiGL_iff {S : Type*} [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] (u : NonzeroGreenLClass S) :
    (∃ v, (smPiGL S)ᶜ.Adj u v) ↔
      ∃ f : NonzeroIdempotent S, (smPiGLIsoNonzeroIdempotent S u).1 * f.1 = 0 := by
  rw [← exists_compl_adj_nonzeroIdempotent_iff (smPiGLIsoNonzeroIdempotent S u)]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨smPiGLIsoNonzeroIdempotent S v,
      (smPiGLIsoNonzeroIdempotent S).compl.map_adj_iff.mpr hv⟩,
    fun ⟨f, hf⟩ ↦ ⟨(smPiGLIsoNonzeroIdempotent S).symm f,
      (smPiGLIsoNonzeroIdempotent S).compl.map_adj_iff.mp <| by
        simpa only [SimpleGraph.Iso.compl_apply, RelIso.apply_symm_apply] using hf⟩⟩

/-- Characterization of non-isolated vertices of `(smPiGR S)ᶜ` via idempotent annihilators. -/
theorem exists_compl_adj_smPiGR_iff {S : Type*} [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] (u : NonzeroGreenRClass S) :
    (∃ v, (smPiGR S)ᶜ.Adj u v) ↔
      ∃ f : NonzeroIdempotent S, (smPiGRIsoNonzeroIdempotent S u).1 * f.1 = 0 := by
  rw [← exists_compl_adj_nonzeroIdempotent_iff (smPiGRIsoNonzeroIdempotent S u)]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨smPiGRIsoNonzeroIdempotent S v,
      (smPiGRIsoNonzeroIdempotent S).compl.map_adj_iff.mpr hv⟩,
    fun ⟨f, hf⟩ ↦ ⟨(smPiGRIsoNonzeroIdempotent S).symm f,
      (smPiGRIsoNonzeroIdempotent S).compl.map_adj_iff.mp <| by
        simpa only [SimpleGraph.Iso.compl_apply, RelIso.apply_symm_apply] using hf⟩⟩

/-- Canonical graph isomorphism between the non-isolated (zero-divisor) induced subgraph of
$(\mathbf{smPiG}_{\mathcal{L}}(S))^c$ and `SimpleGraph.zeroDivisorGraph (WithOneIdempotent S)`
for any inverse semigroup $S$ with absorbing zero. -/
noncomputable def complSMPiGLInduceIsoZeroDivisor (S : Type*) [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] :
    (smPiGL S)ᶜ.induce {u | ∃ v, (smPiGL S)ᶜ.Adj u v} ≃g
      SimpleGraph.zeroDivisorGraph (WithOneIdempotent S) where
  toFun u :=
    let e := smPiGLIsoNonzeroIdempotent S u.1
    ⟨WithOneIdempotent.ofIdem ⟨e.1, e.2.2⟩,
      WithOneIdempotent.mem_nonZeroZeroDivisors_iff.mpr
        ⟨e, rfl, (exists_compl_adj_smPiGL_iff u.1).mp u.2⟩⟩
  invFun x :=
    match hx : x.1 with
    | .one => False.elim <| by
        rcases WithOneIdempotent.mem_nonZeroZeroDivisors_iff.mp x.2 with ⟨_, he, -⟩
        exact WithOneIdempotent.one_ne_ofIdem _ (WithOneIdempotent.one_def.trans (hx.symm.trans he))
    | .ofIdem e =>
      have hx_mem := WithOneIdempotent.mem_nonZeroZeroDivisors_iff.mp x.2
      have he_nz : ¬ IsZeroElem e.val := by
        rcases hx_mem with ⟨e', he', -⟩
        exact (WithOneIdempotent.ofIdem.inj (hx.symm.trans he')) ▸ e'.2.1
      ⟨(smPiGLIsoNonzeroIdempotent S).symm ⟨e.val, he_nz, e.isIdempotent⟩,
        (exists_compl_adj_smPiGL_iff _).mpr <| by
          rcases hx_mem with ⟨e'', he'', f, hf⟩
          have heq : e.val = e''.1 :=
            congrArg IdempotentPoset.val (WithOneIdempotent.ofIdem.inj (hx.symm.trans he''))
          exact ⟨f, by simpa only [RelIso.apply_symm_apply, ← heq] using hf⟩⟩
  left_inv u := Subtype.ext <| (smPiGLIsoNonzeroIdempotent S).symm_apply_apply u.1
  right_inv x := by
    rcases x with ⟨x, hx⟩
    cases x with
    | one =>
      exfalso; rcases WithOneIdempotent.mem_nonZeroZeroDivisors_iff.mp hx with ⟨_, he, -⟩
      exact WithOneIdempotent.one_ne_ofIdem _ (WithOneIdempotent.one_def.trans he)
    | ofIdem e =>
      apply Subtype.ext; dsimp only; congr 1; apply IdempotentPoset.ext
      change ((smPiGLIsoNonzeroIdempotent S) ((smPiGLIsoNonzeroIdempotent S).symm _)).1 = e.val
      simp only [RelIso.apply_symm_apply]
  map_rel_iff' {u v} := by
    dsimp only [Equiv.coe_fn_mk]
    rw [SimpleGraph.zeroDivisorGraph_adj, ne_eq, Subtype.ext_iff,
      WithOneIdempotent.ofIdem_inj, IdempotentPoset.ext_iff,
      WithOneIdempotent.ofIdem_mul_ofIdem, WithOneIdempotent.ofIdem_eq_zero_iff]
    change (smPiGLIsoNonzeroIdempotent S u.1).1 ≠ (smPiGLIsoNonzeroIdempotent S v.1).1 ∧
        (smPiGLIsoNonzeroIdempotent S u.1).1 * (smPiGLIsoNonzeroIdempotent S v.1).1 = 0 ↔
      (smPiGL S)ᶜ.Adj u.1 v.1
    rw [compl_smPiGLIsoNonzeroIdempotent_adj_iff]
    simp only [SimpleGraph.Iso.compl_apply, ne_eq, Subtype.ext_iff]

@[simp] theorem complSMPiGLInduceIsoZeroDivisor_apply_val {S : Type*} [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] (u : {u | ∃ v, (smPiGL S)ᶜ.Adj u v}) :
    (complSMPiGLInduceIsoZeroDivisor S u).1 =
      WithOneIdempotent.ofIdem
        ⟨(smPiGLIsoNonzeroIdempotent S u.1).1, (smPiGLIsoNonzeroIdempotent S u.1).2.2⟩ := by rfl

/-- Dual graph isomorphism between the non-isolated induced subgraph of
$(\mathbf{smPiG}_{\mathcal{R}}(S))^c$ and `SimpleGraph.zeroDivisorGraph (WithOneIdempotent S)`. -/
noncomputable def complSMPiGRInduceIsoZeroDivisor (S : Type*) [InverseSemigroup S] [Zero S]
    [IsAbsorbingZero S] :
    (smPiGR S)ᶜ.induce {u | ∃ v, (smPiGR S)ᶜ.Adj u v} ≃g
      SimpleGraph.zeroDivisorGraph (WithOneIdempotent S) :=
  let isoRL : (smPiGR S)ᶜ ≃g (smPiGL S)ᶜ :=
    SimpleGraph.Iso.compl ((smPiGRIsoNonzeroIdempotent S).trans (smPiGLIsoNonzeroIdempotent S).symm)
  have hbij : Set.BijOn isoRL {u | ∃ v, (smPiGR S)ᶜ.Adj u v}
      {u | ∃ v, (smPiGL S)ᶜ.Adj u v} :=
    ⟨fun _ ⟨v, hv⟩ ↦ ⟨isoRL v, isoRL.map_adj_iff.mpr hv⟩,
     fun _ _ _ _ h ↦ isoRL.injective h,
     fun y ⟨w, hw⟩ ↦ ⟨isoRL.symm y, ⟨isoRL.symm w, isoRL.symm.map_adj_iff.mpr hw⟩,
       RelIso.apply_symm_apply _ _⟩⟩
  (isoRL.induce hbij).trans (complSMPiGLInduceIsoZeroDivisor S)

/-- Explicit `CommMonoidWithZero` structure on `Semigroup.IdempotentPoset S` when `S` is an
inverse semigroup with two-sided identity `1` and absorbing zero `0`. -/
@[instance_reducible]
def idempotentPosetCommMonoidWithZero (S : Type*) [InverseSemigroup S] [One S] [Zero S]
    [IsTwoSidedOne S] [IsAbsorbingZero S] : CommMonoidWithZero (IdempotentPoset S) where
  mul e f := ⟨e.val * f.val, InverseSemigroup.mul_mem_idempotents e.isIdempotent f.isIdempotent⟩
  mul_assoc _ _ _ := IdempotentPoset.ext (mul_assoc _ _ _)
  one := ⟨1, (IsTwoSidedOne.one_mul (1 : S))⟩
  one_mul _ := IdempotentPoset.ext (IsTwoSidedOne.one_mul _)
  mul_one _ := IdempotentPoset.ext (IsTwoSidedOne.mul_one _)
  mul_comm e f :=
    IdempotentPoset.ext (InverseSemigroup.comm_of_idempotent e.isIdempotent f.isIdempotent)
  zero := ⟨0, (IsAbsorbingZero.isZeroElem_zero (0 : S)).1⟩
  zero_mul e := IdempotentPoset.ext (IsAbsorbingZero.isZeroElem_zero e.val).1
  mul_zero e := IdempotentPoset.ext (IsAbsorbingZero.isZeroElem_zero e.val).2

/-- Characterization of nonzero zero divisors of `IdempotentPoset S` under
`idempotentPosetCommMonoidWithZero`. -/
theorem mem_nonZeroZeroDivisors_idempotentPoset_iff {S : Type*} [InverseSemigroup S]
    [One S] [Zero S] [IsTwoSidedOne S] [IsAbsorbingZero S] {e : IdempotentPoset S} :
    e ∈ @Ring.nonZeroZeroDivisors (IdempotentPoset S) (idempotentPosetCommMonoidWithZero S) ↔
      ∃ (e' : NonzeroIdempotent S) (f : NonzeroIdempotent S),
        e.val = e'.1 ∧ e'.1 * f.1 = 0 := by
  let : CommMonoidWithZero (IdempotentPoset S) := idempotentPosetCommMonoidWithZero S
  rw [Ring.mem_nonZeroZeroDivisors_iff]
  constructor
  · rintro ⟨he0, f, hf0, hef⟩
    have he_nz : ¬ IsZeroElem e.val :=
      mt isZeroElem_iff_eq_zero_of_isAbsorbingZero.mp (fun h ↦ he0 (IdempotentPoset.ext h))
    have hf_nz : ¬ IsZeroElem f.val :=
      mt isZeroElem_iff_eq_zero_of_isAbsorbingZero.mp (fun h ↦ hf0 (IdempotentPoset.ext h))
    exact ⟨⟨e.val, he_nz, e.isIdempotent⟩, ⟨f.val, hf_nz, f.isIdempotent⟩, rfl,
      congrArg IdempotentPoset.val hef⟩
  · rintro ⟨e', f, he_eq, hef⟩
    have he0 : e.val ≠ 0 := he_eq ▸ mt isZeroElem_iff_eq_zero_of_isAbsorbingZero.mpr e'.2.1
    have hf0 : f.1 ≠ 0 := mt isZeroElem_iff_eq_zero_of_isAbsorbingZero.mpr f.2.1
    refine ⟨fun h ↦ he0 (congrArg IdempotentPoset.val h),
      ⟨f.1, f.2.2⟩, fun h ↦ hf0 (congrArg IdempotentPoset.val h), IdempotentPoset.ext ?_⟩
    change e.val * f.1 = 0; rw [he_eq, hef]

/-- Direct isomorphism from the non-isolated induced subgraph of
$(\mathbf{smPiG}_{\mathcal{L}}(S))^c$ to `SimpleGraph.zeroDivisorGraph (IdempotentPoset S)` when
$S$ is an inverse semigroup with two-sided identity `1` and absorbing zero `0`. -/
noncomputable def complSMPiGLInduceIsoZeroDivisorIdempotentPoset (S : Type*) [InverseSemigroup S]
    [One S] [Zero S] [IsTwoSidedOne S] [IsAbsorbingZero S] :
    (smPiGL S)ᶜ.induce {u | ∃ v, (smPiGL S)ᶜ.Adj u v} ≃g
      @SimpleGraph.zeroDivisorGraph (IdempotentPoset S) (idempotentPosetCommMonoidWithZero S) :=
  let : CommMonoidWithZero (IdempotentPoset S) := idempotentPosetCommMonoidWithZero S
  { toFun := fun u ↦
      let e := smPiGLIsoNonzeroIdempotent S u.1
      ⟨⟨e.1, e.2.2⟩,
        (mem_nonZeroZeroDivisors_idempotentPoset_iff (S := S)).mpr
          ⟨e, (exists_compl_adj_smPiGL_iff u.1).mp u.2 |> Classical.choose, rfl,
            (exists_compl_adj_smPiGL_iff u.1).mp u.2 |> Classical.choose_spec⟩⟩
    invFun := fun x ↦
      have hx := (mem_nonZeroZeroDivisors_idempotentPoset_iff (S := S)).mp x.2
      have he_nz : ¬ IsZeroElem x.1.val := by
        rcases hx with ⟨e', _, heq, -⟩; exact heq ▸ e'.2.1
      ⟨(smPiGLIsoNonzeroIdempotent S).symm ⟨x.1.val, he_nz, x.1.isIdempotent⟩,
        (exists_compl_adj_smPiGL_iff _).mpr <| by
          rcases hx with ⟨e', f, heq, hef⟩
          exact ⟨f, by simpa only [RelIso.apply_symm_apply, ← heq] using hef⟩⟩
    left_inv := fun u ↦ Subtype.ext <| (smPiGLIsoNonzeroIdempotent S).symm_apply_apply u.1
    right_inv := fun x ↦ Subtype.ext <| IdempotentPoset.ext <| by
      change ((smPiGLIsoNonzeroIdempotent S) ((smPiGLIsoNonzeroIdempotent S).symm _)).1 = x.1.val
      simp only [RelIso.apply_symm_apply]
    map_rel_iff' := fun {u v} ↦ by
      change (@SimpleGraph.zeroDivisorGraph (IdempotentPoset S)
          (idempotentPosetCommMonoidWithZero S)).Adj _ _ ↔ (smPiGL S)ᶜ.Adj u.1 v.1
      rw [@SimpleGraph.zeroDivisorGraph_adj _ (idempotentPosetCommMonoidWithZero S),
        ne_eq, Subtype.ext_iff, compl_smPiGLIsoNonzeroIdempotent_adj_iff]
      simp only [IdempotentPoset.ext_iff, SimpleGraph.Iso.compl_apply, ne_eq, Subtype.ext_iff]
      rfl }

/-- Separation witness on `PartialPerm (Fin 2)`: $(\mathbf{smPiG}_{\mathcal{L}})^c$ contains an
edge between the classes of `partialId {0}` and `partialId {1}`, while the class of `1` is an
isolated vertex. -/
theorem remark_one_partialPerm_fin2_witness :
    ∃ (u₀ u₁ u₂ : NonzeroGreenLClass (PartialPerm (Fin 2))),
      (smPiGL (PartialPerm (Fin 2)))ᶜ.Adj u₀ u₁ ∧
      ¬ (∃ v : NonzeroGreenLClass (PartialPerm (Fin 2)),
          (smPiGL (PartialPerm (Fin 2)))ᶜ.Adj u₂ v) ∧
      {u : NonzeroGreenLClass (PartialPerm (Fin 2)) |
          ∃ v, (smPiGL (PartialPerm (Fin 2)))ᶜ.Adj u v} ≠ Set.univ := by
  have hzero : IsZeroElem (PartialPerm.partialId (∅ : Set (Fin 2))) := fun _ ↦
    ⟨PartialPerm.ext_mem_iff fun _ _ ↦ by
        simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans,
          PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_empty_iff_false, false_and,
          exists_false],
     PartialPerm.ext_mem_iff fun _ _ ↦ by
        simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans,
          PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_empty_iff_false, false_and, and_false,
          exists_false]⟩
  have hnot_zero : ∀ {A : Set (Fin 2)}, A.Nonempty → ¬ IsZeroElem (PartialPerm.partialId A) :=
    fun ⟨a, ha⟩ hz ↦ by
      have heq := (hz (PartialPerm.partialId (∅ : Set (Fin 2)))).1
      have hmem : a ∈ (PartialPerm.partialId _).toPEquiv a :=
        PartialPerm.mem_toPEquiv_partialId_iff.mpr ⟨ha, rfl⟩
      rw [← heq] at hmem
      rcases (PEquiv.mem_trans _ _ _ _).mp hmem with ⟨b, -, hb⟩
      exact (PartialPerm.mem_toPEquiv_partialId_iff.mp hb).1
  let e0 : NonzeroIdempotent (PartialPerm (Fin 2)) :=
    ⟨PartialPerm.partialId {0}, hnot_zero ⟨0, rfl⟩, PartialPerm.partialId_mem_idempotents {0}⟩
  let e1 : NonzeroIdempotent (PartialPerm (Fin 2)) :=
    ⟨PartialPerm.partialId {1}, hnot_zero ⟨1, rfl⟩, PartialPerm.partialId_mem_idempotents {1}⟩
  let eOne : NonzeroIdempotent (PartialPerm (Fin 2)) :=
    ⟨1, by rw [PartialPerm.one_eq_partialId_univ]; exact hnot_zero ⟨0, Set.mem_univ 0⟩,
      mul_one (1 : PartialPerm (Fin 2))⟩
  let u₀ := (smPiGLIsoNonzeroIdempotent (PartialPerm (Fin 2))).symm e0
  let u₁ := (smPiGLIsoNonzeroIdempotent (PartialPerm (Fin 2))).symm e1
  let u₂ := (smPiGLIsoNonzeroIdempotent (PartialPerm (Fin 2))).symm eOne
  have hne01 : e0 ≠ e1 := fun h ↦ by
    have hset : ({0} : Set (Fin 2)) = {1} :=
      PartialPerm.partialId_injective (congrArg Subtype.val h)
    have hmem : (0 : Fin 2) ∈ ({0} : Set (Fin 2)) := rfl
    rw [hset] at hmem; exact absurd hmem (by decide)
  have hadj : (smPiGL (PartialPerm (Fin 2)))ᶜ.Adj u₀ u₁ := by
    rw [← (smPiGLIsoNonzeroIdempotent (PartialPerm (Fin 2))).compl.map_adj_iff]
    simp only [SimpleGraph.Iso.compl_apply, u₀, u₁, RelIso.apply_symm_apply]
    refine compl_nonzeroIdempotentGraph_adj.mpr ⟨hne01, ?_⟩
    have hinter : e0.1 * e1.1 = PartialPerm.partialId (∅ : Set (Fin 2)) := by
      change PartialPerm.partialId {0} * PartialPerm.partialId {1} = PartialPerm.partialId ∅
      rw [PartialPerm.partialId_mul_partialId]; congr 1; ext x; fin_cases x <;> decide
    exact hinter ▸ hzero
  have hisol : ¬ ∃ v, (smPiGL (PartialPerm (Fin 2)))ᶜ.Adj u₂ v := by
    rintro ⟨v, hv⟩
    rw [← (smPiGLIsoNonzeroIdempotent (PartialPerm (Fin 2))).compl.map_adj_iff] at hv
    simp only [SimpleGraph.Iso.compl_apply, u₂, RelIso.apply_symm_apply] at hv
    have hz := (compl_nonzeroIdempotentGraph_adj.mp hv).2
    change IsZeroElem ((1 : PartialPerm (Fin 2)) * (smPiGLIsoNonzeroIdempotent _ v).1) at hz
    rw [one_mul] at hz
    exact (smPiGLIsoNonzeroIdempotent _ v).2.1 hz
  refine ⟨u₀, u₁, u₂, hadj, hisol, fun huniv ↦ ?_⟩
  have hmem : u₂ ∈ ({u : NonzeroGreenLClass (PartialPerm (Fin 2)) |
      ∃ v, (smPiGL (PartialPerm (Fin 2)))ᶜ.Adj u v}) := by rw [huniv]; trivial
  exact hisol hmem

/-- Degenerate boundary separation witness on `InverseSemigroup.InfSemigroup Bool`:
`NonzeroGreenLClass` is nonempty, yet every vertex of $(\mathbf{smPiG}_{\mathcal{L}})^c$ is
isolated, so the non-isolated locus is empty. -/
theorem remark_one_infSemigroup_bool_witness :
    Nonempty (NonzeroGreenLClass (InfSemigroup Bool)) ∧
      {u : NonzeroGreenLClass (InfSemigroup Bool) |
        ∃ v, (smPiGL (InfSemigroup Bool))ᶜ.Adj u v} = ∅ := by
  have htrue : ¬ IsZeroElem (InfSemigroup.ofInf true) := fun hz ↦
    absurd (congrArg InfSemigroup.toInf (hz (InfSemigroup.ofInf false)).1) (by decide)
  refine ⟨⟨Quotient.mk (greenLSetoidNonzero _) ⟨InfSemigroup.ofInf true, htrue⟩⟩, ?_⟩
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨v, hv⟩
  rw [← (smPiGLIsoNonzeroIdempotent (InfSemigroup Bool)).compl.map_adj_iff] at hv
  apply (compl_nonzeroIdempotentGraph_adj.mp hv).1; apply nonzeroIdempotent_ext
  have hbool : ∀ w : NonzeroIdempotent (InfSemigroup Bool), w.1 = InfSemigroup.ofInf true :=
    fun w ↦ by
      cases hb : w.1.toInf with
      | true => exact InfSemigroup.ext hb
      | false =>
        exfalso; apply w.2.1; intro x
        refine ⟨InfSemigroup.ext ?_, InfSemigroup.ext ?_⟩ <;> simp [InfSemigroup.toInf_mul, hb]
  exact (hbool _).trans (hbool _).symm

/-- Active zero-divisor witness on `WithOneIdempotent (BrandtSemigroup (Multiplicative ℤ) (Fin 2))`:
`ofIdem (idem 0)` and `ofIdem (idem 1)` are adjacent in `SimpleGraph.zeroDivisorGraph`, whereas `1`
is not a zero divisor. -/
theorem remark_one_brandt_witness :
    let B := BrandtSemigroup (Multiplicative ℤ) (Fin 2)
    (∃ x y : Ring.nonZeroZeroDivisors (WithOneIdempotent B),
      (SimpleGraph.zeroDivisorGraph (WithOneIdempotent B)).Adj x y) ∧
    (1 : WithOneIdempotent B) ∉ Ring.nonZeroZeroDivisors (WithOneIdempotent B) := by
  intro B
  let e0 : NonzeroIdempotent B :=
    ⟨BrandtSemigroup.idem 0, mt isZeroElem_iff_eq_zero.mp (BrandtSemigroup.idem_ne_zero 0),
      BrandtSemigroup.isIdempotentElem_idem 0⟩
  let e1 : NonzeroIdempotent B :=
    ⟨BrandtSemigroup.idem 1, mt isZeroElem_iff_eq_zero.mp (BrandtSemigroup.idem_ne_zero 1),
      BrandtSemigroup.isIdempotentElem_idem 1⟩
  have h01 : e0.1 * e1.1 = 0 := BrandtSemigroup.idem_mul_idem_of_ne (by decide)
  have h10 : e1.1 * e0.1 = 0 := BrandtSemigroup.idem_mul_idem_of_ne (by decide)
  refine ⟨⟨⟨_, WithOneIdempotent.mem_nonZeroZeroDivisors_iff.mpr ⟨e0, rfl, e1, h01⟩⟩,
      ⟨_, WithOneIdempotent.mem_nonZeroZeroDivisors_iff.mpr ⟨e1, rfl, e0, h10⟩⟩,
      SimpleGraph.zeroDivisorGraph_adj.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · intro heq
    have hidem := congrArg IdempotentPoset.val
      (WithOneIdempotent.ofIdem.inj (congrArg Subtype.val heq))
    exact absurd (BrandtSemigroup.idem_inj.mp hidem) (by decide)
  · rw [WithOneIdempotent.ofIdem_mul_ofIdem, WithOneIdempotent.ofIdem_eq_zero_iff]; exact h01
  · intro h1; rcases WithOneIdempotent.mem_nonZeroZeroDivisors_iff.mp h1 with ⟨_, he, -⟩
    exact WithOneIdempotent.one_ne_ofIdem _ he

end ZeroDivisorGraphBridge

end Papers.arxiv_2509_15656
