module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
C S Preenu, R S Indu, and Sijo George,
"On the structure and skeletals of principal ideal graphs of inverse semigroups",
arXiv:2509.15656v1, https://arxiv.org/abs/2509.15656v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.GroupTheory.Semigroup.Brandt
public import PaperLib.GroupTheory.Semigroup.MunnSemilattice
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Papers.arxiv_2509_15656.InverseSemigroup

/-!
# Extremal Inverse Semigroups: Semilattices and Brandt Semigroups

Formalizes Subsection 5.2 (lines 321–354) of `main.tex`
(C S Preenu, R S Indu, and Sijo George, "On the structure and skeletals of principal ideal graphs
of inverse semigroups", arXiv:2509.15656), studying the two extremal families of inverse
semigroups: semilattices (commutative bands) and Brandt semigroups $B(G, I)$.

## Main declarations

- `Papers.arxiv_2509_15656.mPiGLIsoMPiGROfComm`,
  `Papers.arxiv_2509_15656.mPiGLIsoSMPiGLOfIsBand`,
  `Papers.arxiv_2509_15656.mPiGL_eq_top_of_comm_of_noZero`,
  `Papers.arxiv_2509_15656.smPiGL_eq_top_of_comm_of_noZero`, and specializations to
  all-idempotent inverse semigroups and `InverseSemigroup.InfSemigroup`.
- `Papers.arxiv_2509_15656.brandtNonzeroEquivSigma`,
  `Papers.arxiv_2509_15656.mPiGL_brandt_adj_iff`,
  `Papers.arxiv_2509_15656.mPiGL_brandt_adj_mk_iff`,
  `Papers.arxiv_2509_15656.mPiGLBrandtIsoDisjointUnion`,
  `Papers.arxiv_2509_15656.mPiGL_brandt_isClusterGraph`, and right-ideal duals.
- `Papers.arxiv_2509_15656.nonzeroGreenLClassEquivBrandt`,
  `Papers.arxiv_2509_15656.nonzeroGreenRClassEquivBrandt`,
  `Papers.arxiv_2509_15656.smPiGL_brandt_eq_bot`,
  `Papers.arxiv_2509_15656.smPiGR_brandt_eq_bot`,
  `Papers.arxiv_2509_15656.brandt_int_fin2_graph_witness`: Brandt semigroup skeletal null-graph
  theorems and concrete witness.

## Source correspondence

- `main.tex` (`arXiv:2509.15656`), Subsection 5.2 (lines 321–354):
  - Proposition 5.10 (L323–330): `mPiGLIsoMPiGROfComm`, `mPiGLIsoSMPiGLOfIsBand`,
    `mPiGL_eq_top_of_comm_of_noZero`, `smPiGL_eq_top_of_comm_of_noZero`,
    `mPiGLIsoMPiGROfAllIdempotent`, `mPiGLIsoSMPiGLOfAllIdempotent`,
    `mPiGL_eq_top_of_all_idempotent_of_noZero`, `mPiGLIsoMPiGROfInfSemigroup`,
    `mPiGLIsoSMPiGLOfInfSemigroup`, `mPiGL_infSemigroup_eq_top_of_noZero`,
    `mPiGL_infSemigroup_eq_top_of_not_exists_isBot`.
  - Theorem 5.11 (L331–344): `brandtNonzeroEquivSigma`, `mPiGL_brandt_adj_iff`,
    `mPiGL_brandt_adj_mk_iff`, `mPiGLBrandtIsoDisjointUnion`, `mPiGL_brandt_isClusterGraph`,
    `brandtNonzeroEquivSigmaRight`, `mPiGR_brandt_adj_iff`, `mPiGR_brandt_adj_mk_iff`,
    `mPiGRBrandtIsoDisjointUnion`, `mPiGR_brandt_isClusterGraph`.
  - Proposition 5.12 (L349–354): `nonzeroGreenLClassEquivBrandt`,
    `nonzeroGreenRClassEquivBrandt`, `smPiGL_brandt_eq_bot`, `smPiGR_brandt_eq_bot`,
    `brandt_int_fin2_graph_witness`.
-/

public section

namespace Papers.arxiv_2509_15656

open Semigroup InverseSemigroup

/-! ### 1. Extremal Case I: Semilattices (Commutative Bands) -/

section Semilattices

/-- In any commutative semigroup $S$, `leftPrincipalIdeal a = rightPrincipalIdeal a`. -/
theorem leftPrincipalIdeal_eq_rightPrincipalIdeal_of_comm {S : Type*} [CommSemigroup S]
    (a : S) : leftPrincipalIdeal a = rightPrincipalIdeal a := by
  ext c; simp only [mem_leftPrincipalIdeal_iff, mem_rightPrincipalIdeal_iff,
    greenLLE_iff_eq_or_exists_mul, greenRLE_iff_eq_or_exists_mul]
  exact or_congr_right (exists_congr fun u ↦ by rw [mul_comm])

/-- In any commutative band $S$, Green's $\mathcal{L}$-relation coincides with equality. -/
theorem greenL_iff_eq_of_comm_of_isBand {S : Type*} [CommSemigroup S] (hB : IsBand S)
    {a b : S} : GreenL a b ↔ a = b := by
  refine ⟨fun ⟨hab, hba⟩ ↦ ?_, fun h ↦ h ▸ GreenL.refl a⟩
  calc a = a * b := (IsIdempotentElem.mul_eq_left_of_greenLLE (hB b) hab).symm
    _ = b * a := mul_comm a b
    _ = b := IsIdempotentElem.mul_eq_left_of_greenLLE (hB a) hba

/-- For any commutative semigroup $S$, $\mathbf{mPiG}_{\mathcal{L}}(S) \simeq_g
\mathbf{mPiG}_{\mathcal{R}}(S)$. -/
def mPiGLIsoMPiGROfComm (S : Type*) [CommSemigroup S] : mPiGL S ≃g mPiGR S where
  toEquiv := Equiv.refl (Nonzero S)
  map_rel_iff' {a b} := by
    change (mPiGR S).Adj a b ↔ (mPiGL S).Adj a b
    simp only [mPiGR_adj, mPiGL_adj, leftPrincipalIdeal_eq_rightPrincipalIdeal_of_comm]

@[simp] theorem mPiGLIsoMPiGROfComm_apply {S : Type*} [CommSemigroup S] (a : Nonzero S) :
    mPiGLIsoMPiGROfComm S a = a := by rfl

@[simp] theorem mPiGLIsoMPiGROfComm_symm_apply {S : Type*} [CommSemigroup S] (a : Nonzero S) :
    (mPiGLIsoMPiGROfComm S).symm a = a := by rfl

/-- For any commutative band (semilattice) $S$, $\mathbf{mPiG}_{\mathcal{L}}(S) \simeq_g
\mathbf{smPiG}_{\mathcal{L}}(S)$. -/
def mPiGLIsoSMPiGLOfIsBand (S : Type*) [CommSemigroup S] (hB : Semigroup.IsBand S) :
    mPiGL S ≃g smPiGL S where
  toFun := Quotient.mk (greenLSetoidNonzero S)
  invFun := Quotient.lift id
    fun _ _ h ↦ Subtype.ext ((greenL_iff_eq_of_comm_of_isBand hB).mp (greenLSetoidNonzero_r.mp h))
  left_inv _ := rfl
  right_inv u := Quotient.inductionOn u fun _ ↦ rfl
  map_rel_iff' {a b} := by
    change (smPiGL S).Adj (Quotient.mk (greenLSetoidNonzero S) a)
      (Quotient.mk (greenLSetoidNonzero S) b) ↔ (mPiGL S).Adj a b
    rw [smPiGL_adj_mk_iff, mPiGL_adj, greenL_iff_eq_of_comm_of_isBand hB, ne_eq, Subtype.ext_iff]

@[simp] theorem mPiGLIsoSMPiGLOfIsBand_apply {S : Type*} [CommSemigroup S]
    (hB : Semigroup.IsBand S) (a : Nonzero S) :
    mPiGLIsoSMPiGLOfIsBand S hB a = Quotient.mk (greenLSetoidNonzero S) a := by rfl

@[simp] theorem mPiGLIsoSMPiGLOfIsBand_symm_apply {S : Type*} [CommSemigroup S]
    (hB : Semigroup.IsBand S) (a : Nonzero S) :
    (mPiGLIsoSMPiGLOfIsBand S hB).symm (Quotient.mk (greenLSetoidNonzero S) a) = a := by rfl

/-- For any commutative semigroup $S$ without an absorbing zero element,
$\mathbf{mPiG}_{\mathcal{L}}(S)$ is complete. -/
theorem mPiGL_eq_top_of_comm_of_noZero (S : Type*) [CommSemigroup S]
    (hno : ∀ z : S, ¬ IsZeroElem z) : mPiGL S = ⊤ := by
  rw [SimpleGraph.eq_top_iff_forall_ne_adj]
  intro a b hab
  refine mPiGL_adj.mpr ⟨hab, a.1 * b.1, hno (a.1 * b.1), ?_,
    mem_leftPrincipalIdeal_iff.mpr (greenLLE_mul_left _ _)⟩
  rw [mul_comm]; exact mem_leftPrincipalIdeal_iff.mpr (greenLLE_mul_left _ _)

/-- For any commutative semigroup $S$ without an absorbing zero element,
$\mathbf{smPiG}_{\mathcal{L}}(S)$ is complete. -/
theorem smPiGL_eq_top_of_comm_of_noZero (S : Type*) [CommSemigroup S]
    (hno : ∀ z : S, ¬ IsZeroElem z) : smPiGL S = ⊤ := by
  rw [SimpleGraph.eq_top_iff_forall_ne_adj]
  intro u v huv
  induction u, v using Quotient.inductionOn₂ with
  | h a b =>
    rw [smPiGL_adj_mk_iff]
    refine ⟨fun hL ↦ huv (Quotient.sound (greenLSetoidNonzero_r.mpr hL)),
      a.1 * b.1, hno (a.1 * b.1), ?_,
      mem_leftPrincipalIdeal_iff.mpr (greenLLE_mul_left _ _)⟩
    rw [mul_comm]; exact mem_leftPrincipalIdeal_iff.mpr (greenLLE_mul_left _ _)

/-- Specialization of $\mathbf{mPiG}_{\mathcal{L}}(S) \simeq_g \mathbf{mPiG}_{\mathcal{R}}(S)$ to
an inverse semigroup whose elements are all idempotent. -/
def mPiGLIsoMPiGROfAllIdempotent (S : Type*) [InverseSemigroup S]
    (hE : ∀ s : S, s ∈ idempotents S) : mPiGL S ≃g mPiGR S where
  toEquiv := Equiv.refl (Nonzero S)
  map_rel_iff' {a b} := by
    have hL : ∀ x : S, leftPrincipalIdeal x = rightPrincipalIdeal x := fun x ↦ by
      ext c; simp only [mem_leftPrincipalIdeal_iff, mem_rightPrincipalIdeal_iff,
        greenLLE_iff_eq_or_exists_mul, greenRLE_iff_eq_or_exists_mul]
      exact or_congr_right (exists_congr fun u ↦ by
        rw [InverseSemigroup.comm_of_idempotent (hE u) (hE x)])
    change (mPiGR S).Adj a b ↔ (mPiGL S).Adj a b
    simp only [mPiGR_adj, mPiGL_adj, hL]

/-- Specialization of $\mathbf{mPiG}_{\mathcal{L}}(S) \simeq_g \mathbf{smPiG}_{\mathcal{L}}(S)$ to
an inverse semigroup whose elements are all idempotent. -/
def mPiGLIsoSMPiGLOfAllIdempotent (S : Type*) [InverseSemigroup S]
    (hE : ∀ s : S, s ∈ idempotents S) : mPiGL S ≃g smPiGL S where
  toFun := Quotient.mk (greenLSetoidNonzero S)
  invFun := Quotient.lift id fun a b h ↦ Subtype.ext <| by
    have ha : star a.1 * a.1 = a.1 := by
      rw [star_eq_self_of_mem_idempotents (hE a.1), mem_idempotents_iff.mp (hE a.1)]
    have hb : star b.1 * b.1 = b.1 := by
      rw [star_eq_self_of_mem_idempotents (hE b.1), mem_idempotents_iff.mp (hE b.1)]
    simpa only [id_eq, ha, hb] using greenL_iff_star_mul_eq.mp (greenLSetoidNonzero_r.mp h)
  left_inv _ := rfl
  right_inv u := Quotient.inductionOn u fun _ ↦ rfl
  map_rel_iff' {a b} := by
    change (smPiGL S).Adj (Quotient.mk (greenLSetoidNonzero S) a)
      (Quotient.mk (greenLSetoidNonzero S) b) ↔ (mPiGL S).Adj a b
    rw [smPiGL_adj_mk_iff, mPiGL_adj, greenL_iff_star_mul_eq, ne_eq, Subtype.ext_iff]
    have ha : star a.1 * a.1 = a.1 := by
      rw [star_eq_self_of_mem_idempotents (hE a.1), mem_idempotents_iff.mp (hE a.1)]
    have hb : star b.1 * b.1 = b.1 := by
      rw [star_eq_self_of_mem_idempotents (hE b.1), mem_idempotents_iff.mp (hE b.1)]
    rw [ha, hb]

/-- Specialization of semilattice completeness to an all-idempotent inverse semigroup without
absorbing zero. -/
theorem mPiGL_eq_top_of_all_idempotent_of_noZero (S : Type*) [InverseSemigroup S]
    (hE : ∀ s : S, s ∈ idempotents S) (hno : ∀ z : S, ¬ IsZeroElem z) : mPiGL S = ⊤ :=
  SimpleGraph.eq_top_iff_forall_ne_adj.mpr fun x y hxy ↦
    (mPiGL_adj_of_isIdempotentElem (hE x.1) (hE y.1)).mpr ⟨hxy, hno _⟩

/-- Specialization of $\mathbf{mPiG}_{\mathcal{L}} \simeq_g \mathbf{mPiG}_{\mathcal{R}}$ to
`InverseSemigroup.InfSemigroup E` of a meet-semilattice `E`. -/
def mPiGLIsoMPiGROfInfSemigroup (E : Type*) [SemilatticeInf E] :
    mPiGL (InfSemigroup E) ≃g mPiGR (InfSemigroup E) :=
  mPiGLIsoMPiGROfComm (InfSemigroup E)

/-- Specialization of $\mathbf{mPiG}_{\mathcal{L}} \simeq_g \mathbf{smPiG}_{\mathcal{L}}$ to
`InverseSemigroup.InfSemigroup E` of a meet-semilattice `E`. -/
def mPiGLIsoSMPiGLOfInfSemigroup (E : Type*) [SemilatticeInf E] :
    mPiGL (InfSemigroup E) ≃g smPiGL (InfSemigroup E) :=
  mPiGLIsoSMPiGLOfIsBand (InfSemigroup E) fun a ↦ mem_idempotents_infSemigroup a

/-- An element `InfSemigroup.ofInf e` is an absorbing zero iff `e` is a bottom element of `E`. -/
theorem isZeroElem_ofInf_iff {E : Type*} [SemilatticeInf E] {e : E} :
    IsZeroElem (InfSemigroup.ofInf e) ↔ IsBot e := by
  rw [isZeroElem_iff]
  refine ⟨fun h a ↦ ?_, fun h x ↦ ?_⟩
  · have hmul := (h (InfSemigroup.ofInf a)).1
    rwa [InfSemigroup.ofInf_mul, InfSemigroup.ofInf_inj, inf_eq_left] at hmul
  · rw [← InfSemigroup.ofInf_toInf x, InfSemigroup.ofInf_mul, InfSemigroup.ofInf_mul,
      InfSemigroup.ofInf_inj, InfSemigroup.ofInf_inj, inf_eq_left, inf_eq_right]
    exact ⟨h x.toInf, h x.toInf⟩

/-- Specialization of semilattice completeness to `InverseSemigroup.InfSemigroup E` when there is no
absorbing zero. -/
theorem mPiGL_infSemigroup_eq_top_of_noZero (E : Type*) [SemilatticeInf E]
    (hno : ∀ z : InfSemigroup E, ¬ IsZeroElem z) : mPiGL (InfSemigroup E) = ⊤ :=
  mPiGL_eq_top_of_comm_of_noZero (InfSemigroup E) hno

/-- Order-theoretic form: if a meet-semilattice `E` has no bottom element, then
$\mathbf{mPiG}_{\mathcal{L}}(\mathrm{InfSemigroup}\,E)$ is complete. -/
theorem mPiGL_infSemigroup_eq_top_of_not_exists_isBot (E : Type*) [SemilatticeInf E]
    (hno : ¬ ∃ b : E, IsBot b) : mPiGL (InfSemigroup E) = ⊤ :=
  mPiGL_infSemigroup_eq_top_of_noZero E fun z hz ↦
    hno ⟨z.toInf, isZeroElem_ofInf_iff.mp (by simpa only [InfSemigroup.ofInf_toInf] using hz)⟩

end Semilattices

/-! ### 2. Extremal Case II: Brandt Semigroups -/

section BrandtSemigroups

/-- Every triple `BrandtSemigroup.mk i g j` is not an absorbing zero element. -/
theorem brandt_mk_not_isZeroElem {G I : Type*} [Group G] (i : I) (g : G) (j : I) :
    ¬ IsZeroElem (BrandtSemigroup.mk i g j) :=
  mt isZeroElem_iff_eq_zero.mp (BrandtSemigroup.mk_ne_zero i g j)

/-- Every idempotent `BrandtSemigroup.idem i` is not an absorbing zero element. -/
theorem brandt_idem_not_isZeroElem {G I : Type*} [Group G] (i : I) :
    ¬ IsZeroElem (BrandtSemigroup.idem (G := G) i) :=
  mt isZeroElem_iff_eq_zero.mp (BrandtSemigroup.idem_ne_zero i)

/-- Canonical bijection between non-zero elements of `BrandtSemigroup G I` and `Σ _ : I, I × G`,
grouping triples `(i, g, j)` by their right index `j`. -/
noncomputable def brandtNonzeroEquivSigma (G I : Type*) [Group G] :
    Nonzero (BrandtSemigroup G I) ≃ Σ _ : I, (I × G) where
  toFun a :=
    match h : a.1 with
    | .zero => False.elim (a.2 (isZeroElem_iff_eq_zero.mpr h))
    | .mk i g j => ⟨j, (i, g)⟩
  invFun p := ⟨BrandtSemigroup.mk p.2.1 p.2.2 p.1, brandt_mk_not_isZeroElem p.2.1 p.2.2 p.1⟩
  left_inv a := by
    rcases a with ⟨x, hx⟩; cases x
    exacts [False.elim (hx (isZeroElem_iff_eq_zero.mpr rfl)), rfl]
  right_inv := by rintro ⟨j, ⟨i, g⟩⟩; rfl

@[simp] theorem brandtNonzeroEquivSigma_apply_mk {G I : Type*} [Group G] (i : I) (g : G) (j : I)
    (ha : ¬ IsZeroElem (BrandtSemigroup.mk i g j)) :
    brandtNonzeroEquivSigma G I ⟨BrandtSemigroup.mk i g j, ha⟩ = ⟨j, (i, g)⟩ := by rfl

@[simp] theorem brandtNonzeroEquivSigma_symm_apply {G I : Type*} [Group G] (j i : I) (g : G) :
    (brandtNonzeroEquivSigma G I).symm ⟨j, (i, g)⟩ =
      ⟨BrandtSemigroup.mk i g j, brandt_mk_not_isZeroElem i g j⟩ := by rfl

/-- Adjacency in $\mathbf{mPiG}_{\mathcal{L}}(\mathcal{B}^0(G, I))$ holds iff vertices are
distinct and share the same right index in `I`. -/
theorem mPiGL_brandt_adj_iff {G I : Type*} [Group G] {a b : Nonzero (BrandtSemigroup G I)} :
    (mPiGL (BrandtSemigroup G I)).Adj a b ↔
      a ≠ b ∧ (brandtNonzeroEquivSigma G I a).1 = (brandtNonzeroEquivSigma G I b).1 := by
  rcases a with ⟨x, hx⟩; rcases b with ⟨y, hy⟩
  cases x <;> cases y
  exacts [False.elim (hx (isZeroElem_iff_eq_zero.mpr rfl)),
    False.elim (hx (isZeroElem_iff_eq_zero.mpr rfl)),
    False.elim (hy (isZeroElem_iff_eq_zero.mpr rfl)), by
      rw [mPiGL_adj_iff_ne_zero_inverse]
      simp only [BrandtSemigroup.star_mk, BrandtSemigroup.mk_mul_mk_ne_zero_iff,
        brandtNonzeroEquivSigma_apply_mk]]

/-- Explicit triple form: two non-zero elements `(i, g, j)` and `(k, h, l)` of a Brandt semigroup
are adjacent in $\mathbf{mPiG}_{\mathcal{L}}(\mathcal{B}^0(G, I))$ iff they are distinct and
$j = l$. -/
theorem mPiGL_brandt_adj_mk_iff {G I : Type*} [Group G] {i k j l : I} {g h : G}
    (ha : ¬ IsZeroElem (BrandtSemigroup.mk i g j))
    (hb : ¬ IsZeroElem (BrandtSemigroup.mk k h l)) :
    (mPiGL (BrandtSemigroup G I)).Adj ⟨BrandtSemigroup.mk i g j, ha⟩
        ⟨BrandtSemigroup.mk k h l, hb⟩ ↔
      BrandtSemigroup.mk i g j ≠ BrandtSemigroup.mk k h l ∧ j = l := by
  rw [mPiGL_brandt_adj_iff]
  simp only [ne_eq, Subtype.ext_iff, brandtNonzeroEquivSigma_apply_mk]

/-- Decomposition of $\mathbf{mPiG}_{\mathcal{L}}(\mathcal{B}^0(G, I))$ as an indexed disjoint
union of complete graphs on `I × G` indexed by the right index `I`. -/
noncomputable def mPiGLBrandtIsoDisjointUnion (G I : Type*) [Group G] :
    mPiGL (BrandtSemigroup G I) ≃g
      SimpleGraph.disjointUnion (fun _ : I ↦ (⊤ : SimpleGraph (I × G))) where
  toEquiv := brandtNonzeroEquivSigma G I
  map_rel_iff' {a b} := by
    change (SimpleGraph.disjointUnion (fun _ : I ↦ (⊤ : SimpleGraph (I × G)))).Adj
      (brandtNonzeroEquivSigma G I a) (brandtNonzeroEquivSigma G I b) ↔
        (mPiGL (BrandtSemigroup G I)).Adj a b
    rw [SimpleGraph.disjointUnion_adj, mPiGL_brandt_adj_iff,
      ← (brandtNonzeroEquivSigma G I).injective.ne_iff]
    rcases brandtNonzeroEquivSigma G I a with ⟨j, x⟩
    rcases brandtNonzeroEquivSigma G I b with ⟨l, y⟩
    by_cases hjl : j = l
    · subst hjl
      exact ⟨fun ⟨_, hne⟩ ↦ ⟨fun heq ↦ hne (congrArg Sigma.snd heq), rfl⟩,
        fun ⟨hne, _⟩ ↦ ⟨rfl, fun heq ↦ hne (congrArg (Sigma.mk j) heq)⟩⟩
    · exact ⟨fun ⟨h, _⟩ ↦ (hjl h).elim, fun ⟨_, h⟩ ↦ (hjl h).elim⟩

@[simp] theorem mPiGLBrandtIsoDisjointUnion_apply {G I : Type*} [Group G]
    (a : Nonzero (BrandtSemigroup G I)) :
    mPiGLBrandtIsoDisjointUnion G I a = brandtNonzeroEquivSigma G I a := by rfl

@[simp] theorem mPiGLBrandtIsoDisjointUnion_symm_apply {G I : Type*} [Group G]
    (p : Σ _ : I, I × G) :
    (mPiGLBrandtIsoDisjointUnion G I).symm p = (brandtNonzeroEquivSigma G I).symm p := by rfl

/-- The principal left ideal graph $\mathbf{mPiG}_{\mathcal{L}}(\mathcal{B}^0(G, I))$ is a
cluster graph (a disjoint union of cliques). -/
theorem mPiGL_brandt_isClusterGraph (G I : Type*) [Group G] :
    (mPiGL (BrandtSemigroup G I)).IsClusterGraph := by
  rw [(mPiGLBrandtIsoDisjointUnion G I).isClusterGraph_iff]
  rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ⟨hij, _⟩ ⟨hjk, _⟩ hxz
  dsimp only at hij hjk; subst hij hjk
  exact ⟨rfl, fun heq ↦ hxz (congrArg (Sigma.mk i) heq)⟩

/-- Canonical bijection between non-zero elements of `BrandtSemigroup G I` and `Σ _ : I, I × G`,
grouping triples `(i, g, j)` by their left index `i`. -/
noncomputable def brandtNonzeroEquivSigmaRight (G I : Type*) [Group G] :
    Nonzero (BrandtSemigroup G I) ≃ Σ _ : I, (I × G) where
  toFun a :=
    match h : a.1 with
    | .zero => False.elim (a.2 (isZeroElem_iff_eq_zero.mpr h))
    | .mk i g j => ⟨i, (j, g)⟩
  invFun p := ⟨BrandtSemigroup.mk p.1 p.2.2 p.2.1, brandt_mk_not_isZeroElem p.1 p.2.2 p.2.1⟩
  left_inv a := by
    rcases a with ⟨x, hx⟩; cases x
    exacts [False.elim (hx (isZeroElem_iff_eq_zero.mpr rfl)), rfl]
  right_inv := by rintro ⟨i, ⟨j, g⟩⟩; rfl

@[simp] theorem brandtNonzeroEquivSigmaRight_apply_mk {G I : Type*} [Group G]
    (i : I) (g : G) (j : I) (ha : ¬ IsZeroElem (BrandtSemigroup.mk i g j)) :
    brandtNonzeroEquivSigmaRight G I ⟨BrandtSemigroup.mk i g j, ha⟩ = ⟨i, (j, g)⟩ := by rfl

@[simp] theorem brandtNonzeroEquivSigmaRight_symm_apply {G I : Type*} [Group G]
    (i j : I) (g : G) :
    (brandtNonzeroEquivSigmaRight G I).symm ⟨i, (j, g)⟩ =
      ⟨BrandtSemigroup.mk i g j, brandt_mk_not_isZeroElem i g j⟩ := by rfl

/-- Adjacency in $\mathbf{mPiG}_{\mathcal{R}}(\mathcal{B}^0(G, I))$ holds iff vertices are
distinct and share the same left index in `I`. -/
theorem mPiGR_brandt_adj_iff {G I : Type*} [Group G] {a b : Nonzero (BrandtSemigroup G I)} :
    (mPiGR (BrandtSemigroup G I)).Adj a b ↔
      a ≠ b ∧ (brandtNonzeroEquivSigmaRight G I a).1 = (brandtNonzeroEquivSigmaRight G I b).1 := by
  rcases a with ⟨x, hx⟩; rcases b with ⟨y, hy⟩
  cases x <;> cases y
  exacts [False.elim (hx (isZeroElem_iff_eq_zero.mpr rfl)),
    False.elim (hx (isZeroElem_iff_eq_zero.mpr rfl)),
    False.elim (hy (isZeroElem_iff_eq_zero.mpr rfl)), by
      rw [mPiGR_adj_iff_ne_zero_inverse]
      simp only [BrandtSemigroup.star_mk, BrandtSemigroup.mk_mul_mk_ne_zero_iff,
        brandtNonzeroEquivSigmaRight_apply_mk]]

/-- Explicit triple form: two non-zero elements `(i, g, j)` and `(k, h, l)` of a Brandt semigroup
are adjacent in $\mathbf{mPiG}_{\mathcal{R}}(\mathcal{B}^0(G, I))$ iff they are distinct and
$i = k$. -/
theorem mPiGR_brandt_adj_mk_iff {G I : Type*} [Group G] {i k j l : I} {g h : G}
    (ha : ¬ IsZeroElem (BrandtSemigroup.mk i g j))
    (hb : ¬ IsZeroElem (BrandtSemigroup.mk k h l)) :
    (mPiGR (BrandtSemigroup G I)).Adj ⟨BrandtSemigroup.mk i g j, ha⟩
        ⟨BrandtSemigroup.mk k h l, hb⟩ ↔
      BrandtSemigroup.mk i g j ≠ BrandtSemigroup.mk k h l ∧ i = k := by
  rw [mPiGR_brandt_adj_iff]
  simp only [ne_eq, Subtype.ext_iff, brandtNonzeroEquivSigmaRight_apply_mk]

/-- Decomposition of $\mathbf{mPiG}_{\mathcal{R}}(\mathcal{B}^0(G, I))$ as an indexed disjoint
union of complete graphs on `I × G` indexed by the left index `I`. -/
noncomputable def mPiGRBrandtIsoDisjointUnion (G I : Type*) [Group G] :
    mPiGR (BrandtSemigroup G I) ≃g
      SimpleGraph.disjointUnion (fun _ : I ↦ (⊤ : SimpleGraph (I × G))) where
  toEquiv := brandtNonzeroEquivSigmaRight G I
  map_rel_iff' {a b} := by
    change (SimpleGraph.disjointUnion (fun _ : I ↦ (⊤ : SimpleGraph (I × G)))).Adj
      (brandtNonzeroEquivSigmaRight G I a) (brandtNonzeroEquivSigmaRight G I b) ↔
        (mPiGR (BrandtSemigroup G I)).Adj a b
    rw [SimpleGraph.disjointUnion_adj, mPiGR_brandt_adj_iff,
      ← (brandtNonzeroEquivSigmaRight G I).injective.ne_iff]
    rcases brandtNonzeroEquivSigmaRight G I a with ⟨i, x⟩
    rcases brandtNonzeroEquivSigmaRight G I b with ⟨k, y⟩
    by_cases hik : i = k
    · subst hik
      exact ⟨fun ⟨_, hne⟩ ↦ ⟨fun heq ↦ hne (congrArg Sigma.snd heq), rfl⟩,
        fun ⟨hne, _⟩ ↦ ⟨rfl, fun heq ↦ hne (congrArg (Sigma.mk i) heq)⟩⟩
    · exact ⟨fun ⟨h, _⟩ ↦ (hik h).elim, fun ⟨_, h⟩ ↦ (hik h).elim⟩

@[simp] theorem mPiGRBrandtIsoDisjointUnion_apply {G I : Type*} [Group G]
    (a : Nonzero (BrandtSemigroup G I)) :
    mPiGRBrandtIsoDisjointUnion G I a = brandtNonzeroEquivSigmaRight G I a := by rfl

@[simp] theorem mPiGRBrandtIsoDisjointUnion_symm_apply {G I : Type*} [Group G]
    (p : Σ _ : I, I × G) :
    (mPiGRBrandtIsoDisjointUnion G I).symm p = (brandtNonzeroEquivSigmaRight G I).symm p := by rfl

/-- The principal right ideal graph $\mathbf{mPiG}_{\mathcal{R}}(\mathcal{B}^0(G, I))$ is a
cluster graph (a disjoint union of cliques). -/
theorem mPiGR_brandt_isClusterGraph (G I : Type*) [Group G] :
    (mPiGR (BrandtSemigroup G I)).IsClusterGraph := by
  rw [(mPiGRBrandtIsoDisjointUnion G I).isClusterGraph_iff]
  rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩ ⟨hij, _⟩ ⟨hjk, _⟩ hxz
  dsimp only at hij hjk; subst hij hjk
  exact ⟨rfl, fun heq ↦ hxz (congrArg (Sigma.mk i) heq)⟩

/-- Canonical bijection between non-zero $\mathcal{L}$-classes of `BrandtSemigroup G I` and `I`,
sending the class of `(i, g, j)` to `j`. -/
noncomputable def nonzeroGreenLClassEquivBrandt (G I : Type*) [Group G] :
    NonzeroGreenLClass (BrandtSemigroup G I) ≃ I where
  toFun := Quotient.lift
    (fun a : Nonzero (BrandtSemigroup G I) ↦
      match h : a.1 with
      | .zero => False.elim (a.2 (isZeroElem_iff_eq_zero.mpr h))
      | .mk _ _ j => j)
    fun ⟨x, hx⟩ ⟨y, hy⟩ h ↦ by
      cases x <;> cases y
      exacts [False.elim (hx (isZeroElem_iff_eq_zero.mpr rfl)),
        False.elim (hx (isZeroElem_iff_eq_zero.mpr rfl)),
        False.elim (hy (isZeroElem_iff_eq_zero.mpr rfl)),
        BrandtSemigroup.greenL_mk_iff.mp (greenLSetoidNonzero_r.mp h)]
  invFun i :=
    Quotient.mk (greenLSetoidNonzero _) ⟨BrandtSemigroup.idem i, brandt_idem_not_isZeroElem i⟩
  left_inv u := Quotient.inductionOn u fun ⟨x, hx⟩ ↦ by
    cases x
    · exact False.elim (hx (isZeroElem_iff_eq_zero.mpr rfl))
    · exact Quotient.sound (greenLSetoidNonzero_r.mpr (BrandtSemigroup.greenL_mk_iff.mpr rfl))
  right_inv _ := rfl

@[simp] theorem nonzeroGreenLClassEquivBrandt_apply_mk {G I : Type*} [Group G]
    (i : I) (g : G) (j : I) (ha : ¬ IsZeroElem (BrandtSemigroup.mk i g j)) :
    nonzeroGreenLClassEquivBrandt G I
      (Quotient.mk (greenLSetoidNonzero _) ⟨BrandtSemigroup.mk i g j, ha⟩) = j := by rfl

@[simp] theorem nonzeroGreenLClassEquivBrandt_symm_apply {G I : Type*} [Group G] (i : I) :
    (nonzeroGreenLClassEquivBrandt G I).symm i =
      Quotient.mk (greenLSetoidNonzero _) ⟨BrandtSemigroup.idem i, brandt_idem_not_isZeroElem i⟩ :=
  by rfl

/-- Canonical bijection between non-zero $\mathcal{R}$-classes of `BrandtSemigroup G I` and `I`,
sending the class of `(i, g, j)` to `i`. -/
noncomputable def nonzeroGreenRClassEquivBrandt (G I : Type*) [Group G] :
    NonzeroGreenRClass (BrandtSemigroup G I) ≃ I where
  toFun := Quotient.lift
    (fun a : Nonzero (BrandtSemigroup G I) ↦
      match h : a.1 with
      | .zero => False.elim (a.2 (isZeroElem_iff_eq_zero.mpr h))
      | .mk i _ _ => i)
    fun ⟨x, hx⟩ ⟨y, hy⟩ h ↦ by
      cases x <;> cases y
      exacts [False.elim (hx (isZeroElem_iff_eq_zero.mpr rfl)),
        False.elim (hx (isZeroElem_iff_eq_zero.mpr rfl)),
        False.elim (hy (isZeroElem_iff_eq_zero.mpr rfl)),
        BrandtSemigroup.greenR_mk_iff.mp (greenRSetoidNonzero_r.mp h)]
  invFun i :=
    Quotient.mk (greenRSetoidNonzero _) ⟨BrandtSemigroup.idem i, brandt_idem_not_isZeroElem i⟩
  left_inv u := Quotient.inductionOn u fun ⟨x, hx⟩ ↦ by
    cases x
    · exact False.elim (hx (isZeroElem_iff_eq_zero.mpr rfl))
    · exact Quotient.sound (greenRSetoidNonzero_r.mpr (BrandtSemigroup.greenR_mk_iff.mpr rfl))
  right_inv _ := rfl

@[simp] theorem nonzeroGreenRClassEquivBrandt_apply_mk {G I : Type*} [Group G]
    (i : I) (g : G) (j : I) (ha : ¬ IsZeroElem (BrandtSemigroup.mk i g j)) :
    nonzeroGreenRClassEquivBrandt G I
      (Quotient.mk (greenRSetoidNonzero _) ⟨BrandtSemigroup.mk i g j, ha⟩) = i := by rfl

@[simp] theorem nonzeroGreenRClassEquivBrandt_symm_apply {G I : Type*} [Group G] (i : I) :
    (nonzeroGreenRClassEquivBrandt G I).symm i =
      Quotient.mk (greenRSetoidNonzero _) ⟨BrandtSemigroup.idem i, brandt_idem_not_isZeroElem i⟩ :=
  by rfl

/-- The skeletal graph $\mathbf{smPiG}_{\mathcal{L}}(\mathcal{B}^0(G, I))$ of any Brandt
semigroup is edgeless (`⊥`). -/
theorem smPiGL_brandt_eq_bot (G I : Type*) [Group G] :
    smPiGL (BrandtSemigroup G I) = ⊥ := by
  ext u v; simp only [SimpleGraph.bot_adj, iff_false]
  induction u, v using Quotient.inductionOn₂ with
  | h a b =>
    rw [smPiGL_adj_mk_iff]; rintro ⟨hnotL, hex⟩
    rcases a with ⟨x, hx⟩; rcases b with ⟨y, hy⟩
    cases x <;> cases y
    exacts [hx (isZeroElem_iff_eq_zero.mpr rfl), hx (isZeroElem_iff_eq_zero.mpr rfl),
      hy (isZeroElem_iff_eq_zero.mpr rfl), by
        have hne : (⟨BrandtSemigroup.mk _ _ _, hx⟩ : Nonzero (BrandtSemigroup G I)) ≠ ⟨_, hy⟩ :=
          fun heq ↦ hnotL (by rw [congrArg Subtype.val heq])
        exact hnotL (BrandtSemigroup.greenL_mk_iff.mpr
          ((mPiGL_brandt_adj_mk_iff hx hy).mp (mPiGL_adj.mpr ⟨hne, hex⟩)).2)]

/-- The skeletal graph $\mathbf{smPiG}_{\mathcal{R}}(\mathcal{B}^0(G, I))$ of any Brandt
semigroup is edgeless (`⊥`). -/
theorem smPiGR_brandt_eq_bot (G I : Type*) [Group G] :
    smPiGR (BrandtSemigroup G I) = ⊥ := by
  ext u v; simp only [SimpleGraph.bot_adj, iff_false]
  induction u, v using Quotient.inductionOn₂ with
  | h a b =>
    rw [smPiGR_adj_mk_iff]; rintro ⟨hnotR, hex⟩
    rcases a with ⟨x, hx⟩; rcases b with ⟨y, hy⟩
    cases x <;> cases y
    exacts [hx (isZeroElem_iff_eq_zero.mpr rfl), hx (isZeroElem_iff_eq_zero.mpr rfl),
      hy (isZeroElem_iff_eq_zero.mpr rfl), by
        have hne : (⟨BrandtSemigroup.mk _ _ _, hx⟩ : Nonzero (BrandtSemigroup G I)) ≠ ⟨_, hy⟩ :=
          fun heq ↦ hnotR (by rw [congrArg Subtype.val heq])
        exact hnotR (BrandtSemigroup.greenR_mk_iff.mpr
          ((mPiGR_brandt_adj_mk_iff hx hy).mp (mPiGR_adj.mpr ⟨hne, hex⟩)).2)]

/-- Non-vacuity witness on `BrandtSemigroup (Multiplicative ℤ) (Fin 2)`: `(0, 1, 0)` and `(1, 1, 0)`
are adjacent in $\mathbf{mPiG}_{\mathcal{L}}$ (same right index), `(0, 1, 0)` and `(0, 1, 1)` are
not adjacent (distinct right indices), and $\mathbf{smPiG}_{\mathcal{L}}$ is nontrivial yet
edgeless. -/
theorem brandt_int_fin2_graph_witness :
    let B := BrandtSemigroup (Multiplicative ℤ) (Fin 2)
    let a : Nonzero B := ⟨BrandtSemigroup.mk 0 1 0, brandt_mk_not_isZeroElem 0 1 0⟩
    let b : Nonzero B := ⟨BrandtSemigroup.mk 1 1 0, brandt_mk_not_isZeroElem 1 1 0⟩
    let c : Nonzero B := ⟨BrandtSemigroup.mk 0 1 1, brandt_mk_not_isZeroElem 0 1 1⟩
    (mPiGL B).Adj a b ∧ ¬ (mPiGL B).Adj a c ∧
      Nontrivial (NonzeroGreenLClass B) ∧ smPiGL B = ⊥ ∧ smPiGR B = ⊥ := by
  intro B a b c
  refine ⟨?_, ?_, ?_, smPiGL_brandt_eq_bot _ _, smPiGR_brandt_eq_bot _ _⟩
  · exact (mPiGL_brandt_adj_mk_iff a.2 b.2).mpr ⟨(by intro h; cases h), rfl⟩
  · intro hadj; exact absurd ((mPiGL_brandt_adj_mk_iff a.2 c.2).mp hadj).2 (by decide)
  · exact ⟨⟨Quotient.mk (greenLSetoidNonzero B) a, Quotient.mk (greenLSetoidNonzero B) c,
      fun h ↦ absurd (congrArg (nonzeroGreenLClassEquivBrandt (Multiplicative ℤ) (Fin 2)) h)
        (by decide)⟩⟩

end BrandtSemigroups

end Papers.arxiv_2509_15656
