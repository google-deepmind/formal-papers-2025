module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Purdy, Stefania Damato, "Distributive
   Laws of Monadic Containers", arXiv:2503.17191 (v2), https://arxiv.org/abs/2503.17191v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17191.DistributiveLaws

/-!
# Compatible Composites of Monadic Containers: Structure and Shape Associativity

Formalization of the compatible composite definition (`mainmatter/composite-monad-cont.tex:5`),
the composite multiplication and projection maps (`mainmatter/composite-monad-cont.tex:24–35`),
and the shape associativity derivation (`proofs/mnd-comp-assoc.tex`) of Chris
Purdy and Stefania Damato, *"Distributive Laws of Monadic Containers"* (`arXiv:2503.17191v2`).

## Main declarations

- `Papers.arxiv_2503_17191.compInlContainerHom`,
  `Papers.arxiv_2503_17191.compInrContainerHom`: canonical left and right container injections
  into `C_S.comp C_T`.
- `Papers.arxiv_2503_17191.CompatibleComposite`: compatible composite monadic container on
  `C_S.comp C_T` (`mainmatter/composite-monad-cont.tex:5`).
- `Papers.arxiv_2503_17191.CompatibleComposite.toMonadicContainer`,
  `Papers.arxiv_2503_17191.CompatibleComposite.inlHom`,
  `Papers.arxiv_2503_17191.CompatibleComposite.inrHom`: underlying monadic container and
  canonical monadic container injections.
- `Papers.arxiv_2503_17191.CompatibleComposite.compOfDistrLawSigma`,
  `Papers.arxiv_2503_17191.CompatibleComposite.compOfDistrLawPr`,
  `Papers.arxiv_2503_17191.CompatibleComposite.compOfDistrLaw_assoc_shape`: composite
  multiplication, projection decomposition, and associativity shape law induced by a distributive
  law `MonadicDistributiveLaw M_T M_S` (of `M_S` over `M_T` under Beck's convention).

## Source correspondence

- `mainmatter/composite-monad-cont.tex` and `proofs/mnd-comp-assoc.tex`:
  - Compatible composite definition (`mainmatter/composite-monad-cont.tex:5`):
    `CompatibleComposite`, `CompatibleComposite.toMonadicContainer`,
    `CompatibleComposite.inlHom`, `CompatibleComposite.inrHom`.
  - Composite multiplication and projection (`mainmatter/composite-monad-cont.tex:28–34`):
    `CompatibleComposite.compOfDistrLawSigma`, `CompatibleComposite.compOfDistrLawPr`.
  - Shape associativity derivation (`proofs/mnd-comp-assoc.tex`):
    `CompatibleComposite.compOfDistrLaw_assoc_shape`.

## Formalization notes

In v2, `mainmatter/distr-laws.tex:26` adopted Beck's convention so `MonadicDistributiveLaw M_T M_S`
is a distributive law of `M_S` over `M_T`, matching `mainmatter/composite-monad-cont.tex:25,42`,
while `mainmatter/composite-monad-cont.tex:44` still has swapped `ι^T`/`ι^S` unit shapes
(`(ι^T, λ_. s)` and `λ_. ι^S`) and `mainmatter/composite-monad-cont.tex:22,41–47` omits the
subsingleton unit-position hypotheses; see `Papers/arxiv_2503_17191/README.md`
`## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2503_17191

open CategoryTheory

universe u uA₁ uB₁ uA₂ uB₂

/-! ### 1. Compatible composite monadic containers -/

/-- Left canonical container morphism `C_S → C_S.comp C_T` sending `s ↦ ⟨s, fun _ ↦ M_T.ι⟩` and
projecting first positions. -/
@[expose]
def compInlContainerHom {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    (M_T : MonadicContainer C_T) : ContainerHom C_S (C_S.comp C_T) where
  fwd s := (⟨s, fun _ ↦ M_T.ι⟩ : (C_S.comp C_T).A)
  bwd _ pq := pq.1

/-- Right canonical container morphism `C_T → C_S.comp C_T` sending `t ↦ ⟨M_S.ι, fun _ ↦ t⟩` and
projecting second positions. -/
@[expose]
def compInrContainerHom {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    (M_S : MonadicContainer C_S) : ContainerHom C_T (C_S.comp C_T) where
  fwd t := (⟨M_S.ι, fun _ ↦ t⟩ : (C_S.comp C_T).A)
  bwd _ pq := pq.2

/-- A compatible composite monadic container of `(C_S, M_S)` over `(C_T, M_T)` on
`C_S.comp C_T` (`mainmatter/composite-monad-cont.tex:5`). -/
structure CompatibleComposite {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T) where
  /-- Composite multiplication shape map. -/
  σ : ∀ x : (C_S.comp C_T).A, ((C_S.comp C_T).B x → (C_S.comp C_T).A) → (C_S.comp C_T).A
  /-- Composite multiplication position decomposition map. -/
  pr : ∀ {x : (C_S.comp C_T).A} {g : (C_S.comp C_T).B x → (C_S.comp C_T).A},
    (C_S.comp C_T).B (σ x g) → Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (g pq)
  /-- Left unit shape law. -/
  left_unit_shape (x : (C_S.comp C_T).A) :
    σ ⟨M_S.ι, fun _ ↦ M_T.ι⟩ (fun _ ↦ x) = x
  /-- Left unit position law. -/
  left_unit_pos {x : (C_S.comp C_T).A}
      (pq : (C_S.comp C_T).B (σ ⟨M_S.ι, fun _ ↦ M_T.ι⟩ (fun _ ↦ x))) :
    (pr pq).2 ≍ pq
  /-- Right unit shape law. -/
  right_unit_shape (x : (C_S.comp C_T).A) :
    σ x (fun _ ↦ ⟨M_S.ι, fun _ ↦ M_T.ι⟩) = x
  /-- Right unit position law. -/
  right_unit_pos {x : (C_S.comp C_T).A}
      (pq : (C_S.comp C_T).B (σ x (fun _ ↦ ⟨M_S.ι, fun _ ↦ M_T.ι⟩))) :
    (pr pq).1 ≍ pq
  /-- Associativity shape law. -/
  assoc_shape (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
      (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    σ x (fun pq ↦ σ (f pq) (fun pq' ↦ g ⟨pq, pq'⟩)) = σ (σ x f) (g ∘ pr)
  /-- Associativity first position law. -/
  assoc_pos_1 {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
      {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
      (r : (C_S.comp C_T).B (σ x (fun pq ↦ σ (f pq) (fun pq' ↦ g ⟨pq, pq'⟩)))) :
    (pr r).1 = (pr (pr (assoc_shape x f g ▸ r)).1).1
  /-- Associativity middle position law. -/
  assoc_pos_21 {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
      {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
      (r : (C_S.comp C_T).B (σ x (fun pq ↦ σ (f pq) (fun pq' ↦ g ⟨pq, pq'⟩)))) :
    (pr (pr r).2).1 ≍ (pr (pr (assoc_shape x f g ▸ r)).1).2
  /-- Associativity inner position law. -/
  assoc_pos_22 {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
      {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
      (r : (C_S.comp C_T).B (σ x (fun pq ↦ σ (f pq) (fun pq' ↦ g ⟨pq, pq'⟩)))) :
    (pr (pr r).2).2 ≍ (pr (assoc_shape x f g ▸ r)).2
  /-- Left injection `σ`-compatibility. -/
  inl_map_σ (s : C_S.A) (g : C_S.B s → C_S.A) :
    (⟨M_S.σ s g, fun _ ↦ M_T.ι⟩ : (C_S.comp C_T).A) =
      σ ⟨s, fun _ ↦ M_T.ι⟩ (fun pq ↦ ⟨g pq.1, fun _ ↦ M_T.ι⟩)
  /-- Left injection first projection compatibility. -/
  inl_map_pr_1 {s : C_S.A} {g : C_S.B s → C_S.A}
      (q : (C_S.comp C_T).B ⟨M_S.σ s g, fun _ ↦ M_T.ι⟩) :
    (M_S.pr q.1).1 = (pr (inl_map_σ s g ▸ q)).1.1
  /-- Left injection second projection compatibility. -/
  inl_map_pr_2 {s : C_S.A} {g : C_S.B s → C_S.A}
      (q : (C_S.comp C_T).B ⟨M_S.σ s g, fun _ ↦ M_T.ι⟩) :
    (M_S.pr q.1).2 ≍ (pr (inl_map_σ s g ▸ q)).2.1
  /-- Right injection `σ`-compatibility. -/
  inr_map_σ (t : C_T.A) (g : C_T.B t → C_T.A) :
    (⟨M_S.ι, fun _ ↦ M_T.σ t g⟩ : (C_S.comp C_T).A) =
      σ (Sigma.mk M_S.ι (fun _ ↦ t)) (fun pq ↦ ⟨M_S.ι, fun _ ↦ g pq.2⟩)
  /-- Right injection first projection compatibility. -/
  inr_map_pr_1 {t : C_T.A} {g : C_T.B t → C_T.A}
      (q : (C_S.comp C_T).B ⟨M_S.ι, fun _ ↦ M_T.σ t g⟩) :
    (M_T.pr q.2).1 = (pr (inr_map_σ t g ▸ q)).1.2
  /-- Right injection second projection compatibility. -/
  inr_map_pr_2 {t : C_T.A} {g : C_T.B t → C_T.A}
      (q : (C_S.comp C_T).B ⟨M_S.ι, fun _ ↦ M_T.σ t g⟩) :
    (M_T.pr q.2).2 ≍ (pr (inr_map_σ t g ▸ q)).2.2
  /-- Middle unitary shape law (`mainmatter/composite-monad-cont.tex:16`). -/
  middle_shape (s : C_S.A) (f : C_S.B s → C_T.A) :
    σ ⟨s, fun _ ↦ M_T.ι⟩ (fun pq ↦ ⟨M_S.ι, fun _ ↦ f pq.1⟩) = ⟨s, f⟩
  /-- Middle unitary first position law (`mainmatter/composite-monad-cont.tex:17`). -/
  middle_pos_1 {s : C_S.A} {f : C_S.B s → C_T.A}
      (pq : (C_S.comp C_T).B ⟨s, f⟩) :
    (pr (x := ⟨s, fun _ ↦ M_T.ι⟩) (g := fun pq' ↦ ⟨M_S.ι, fun _ ↦ f pq'.1⟩)
      ((middle_shape s f).symm ▸ pq)).1.1 = pq.1
  /-- Middle unitary second position law (`mainmatter/composite-monad-cont.tex:17`). -/
  middle_pos_2 {s : C_S.A} {f : C_S.B s → C_T.A}
      (pq : (C_S.comp C_T).B ⟨s, f⟩) :
    (pr (x := ⟨s, fun _ ↦ M_T.ι⟩) (g := fun pq' ↦ ⟨M_S.ι, fun _ ↦ f pq'.1⟩)
      ((middle_shape s f).symm ▸ pq)).2.2 ≍ pq.2

namespace CompatibleComposite

/-- Extensionality for compatible composite monadic containers. -/
lemma ext {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {c₁ c₂ : CompatibleComposite M_S M_T}
    (hσ : ∀ x g, c₁.σ x g = c₂.σ x g)
    (hpr : ∀ x g (r : (C_S.comp C_T).B (c₁.σ x g)),
      c₁.pr r ≍ c₂.pr (hσ x g ▸ r)) :
    c₁ = c₂ := by
  cases c₁ with
  | mk σ₁ pr₁ a1 b1 c1 d1 e1 f1 g1 h1 i1 j1 k1 l1 m1 n1 o1 p1 q1 =>
  cases c₂ with
  | mk σ₂ pr₂ a2 b2 c2 d2 e2 f2 g2 h2 i2 j2 k2 l2 m2 n2 o2 p2 q2 =>
  dsimp at hσ hpr
  have hσ_eq : σ₁ = σ₂ := funext fun x ↦ funext fun g ↦ hσ x g
  subst hσ_eq
  have hpr_eq : @pr₁ = @pr₂ := by
    funext x g r
    exact eq_of_heq (hpr x g r)
  subst hpr_eq
  rfl

/-- The underlying monadic container on `C_S.comp C_T`. -/
@[expose]
def toMonadicContainer {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) : MonadicContainer (C_S.comp C_T) where
  ι := ⟨M_S.ι, fun _ ↦ M_T.ι⟩
  σ := c.σ
  pr := c.pr
  left_unit_shape := c.left_unit_shape
  left_unit_pos := c.left_unit_pos
  right_unit_shape := c.right_unit_shape
  right_unit_pos := c.right_unit_pos
  assoc_shape := c.assoc_shape
  assoc_pos_1 := c.assoc_pos_1
  assoc_pos_21 := c.assoc_pos_21
  assoc_pos_22 := c.assoc_pos_22

/-- Left monadic container morphism `M_S → c.toMonadicContainer`. -/
@[expose]
def inlHom {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) : MonadicContainerHom M_S c.toMonadicContainer where
  toLens := compInlContainerHom M_T
  map_ι := by dsimp [compInlContainerHom, toMonadicContainer]
  map_σ s g := by dsimp [compInlContainerHom, toMonadicContainer]; exact c.inl_map_σ s g
  map_pr_1 {s g} q := by
    dsimp [compInlContainerHom, toMonadicContainer]
    exact c.inl_map_pr_1 q
  map_pr_2 {s g} q := by
    dsimp [compInlContainerHom, toMonadicContainer]
    exact c.inl_map_pr_2 q

/-- Right monadic container morphism `M_T → c.toMonadicContainer`. -/
@[expose]
def inrHom {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (c : CompatibleComposite M_S M_T) : MonadicContainerHom M_T c.toMonadicContainer where
  toLens := compInrContainerHom M_S
  map_ι := by dsimp [compInrContainerHom, toMonadicContainer]
  map_σ t g := by dsimp [compInrContainerHom, toMonadicContainer]; exact c.inr_map_σ t g
  map_pr_1 {t g} q := by
    dsimp [compInrContainerHom, toMonadicContainer]
    exact c.inr_map_pr_1 q
  map_pr_2 {t g} q := by
    dsimp [compInrContainerHom, toMonadicContainer]
    exact c.inr_map_pr_2 q

/-! ### 2. Composite multiplication, projection, and shape associativity -/

/-- Composite multiplication shape induced by `d : MonadicDistributiveLaw M_T M_S`. -/
@[expose]
def compOfDistrLawSigma {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (g : (C_S.comp C_T).B x → (C_S.comp C_T).A) :
    (C_S.comp C_T).A :=
  ⟨M_S.σ x.1 (fun p ↦ d.u₁ (x.2 p) (fun q ↦ (g ⟨p, q⟩).1)),
   fun p ↦ M_T.σ
     (d.u₂ (x.2 (M_S.pr p).1) (fun q ↦ (g ⟨(M_S.pr p).1, q⟩).1) (M_S.pr p).2)
     (fun q ↦ (g ⟨(M_S.pr p).1, d.v₁ (M_S.pr p).2 q⟩).2 (d.v₂ (M_S.pr p).2 q))⟩

@[simp]
lemma compOfDistrLawSigma_apply {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (g : (C_S.comp C_T).B x → (C_S.comp C_T).A) :
    compOfDistrLawSigma d x g =
      ⟨M_S.σ x.1 (fun p ↦ d.u₁ (x.2 p) (fun q ↦ (g ⟨p, q⟩).1)),
       fun p ↦ M_T.σ
         (d.u₂ (x.2 (M_S.pr p).1) (fun q ↦ (g ⟨(M_S.pr p).1, q⟩).1) (M_S.pr p).2)
         (fun q ↦ (g ⟨(M_S.pr p).1, d.v₁ (M_S.pr p).2 q⟩).2 (d.v₂ (M_S.pr p).2 q))⟩ :=
  rfl

/-- Composite multiplication position projection induced by `d : MonadicDistributiveLaw M_T M_S`.
-/
@[expose]
def compOfDistrLawPr {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {g : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    (pq : (C_S.comp C_T).B (compOfDistrLawSigma d x g)) :
    Σ ab : (C_S.comp C_T).B x, (C_S.comp C_T).B (g ab) :=
  ⟨⟨(M_S.pr pq.1).1, d.v₁ (M_S.pr pq.1).2 (M_T.pr pq.2).1⟩,
   ⟨d.v₂ (M_S.pr pq.1).2 (M_T.pr pq.2).1, (M_T.pr pq.2).2⟩⟩

@[simp]
lemma compOfDistrLawPr_apply {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {g : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    (pq : (C_S.comp C_T).B (compOfDistrLawSigma d x g)) :
    compOfDistrLawPr d pq =
      ⟨⟨(M_S.pr pq.1).1, d.v₁ (M_S.pr pq.1).2 (M_T.pr pq.2).1⟩,
       ⟨d.v₂ (M_S.pr pq.1).2 (M_T.pr pq.2).1, (M_T.pr pq.2).2⟩⟩ :=
  rfl

lemma compA_eq_of_heq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {s₁ s₂ : C_S.A} {g₁ : C_S.B s₁ → C_T.A} {g₂ : C_S.B s₂ → C_T.A}
    (hs : s₁ = s₂) (hg : ∀ (p₁ : C_S.B s₁) (p₂ : C_S.B s₂), p₁ ≍ p₂ → g₁ p₁ = g₂ p₂) :
    (⟨s₁, g₁⟩ : (C_S.comp C_T).A) = ⟨s₂, g₂⟩ := by
  subst hs
  congr 1
  funext p
  exact hg p p HEq.rfl

lemma compB_heq_of_heq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {s₁ s₂ : C_S.A} {f₁ : C_S.B s₁ → C_T.A} {f₂ : C_S.B s₂ → C_T.A}
    (hs : s₁ = s₂) (hf : f₁ ≍ f₂)
    {p₁ : C_S.B s₁} {p₂ : C_S.B s₂} (hp : p₁ ≍ p₂)
    {q₁ : C_T.B (f₁ p₁)} {q₂ : C_T.B (f₂ p₂)} (hq : q₁ ≍ q₂) :
    (⟨p₁, q₁⟩ : (C_S.comp C_T).B ⟨s₁, f₁⟩) ≍ (⟨p₂, q₂⟩ : (C_S.comp C_T).B ⟨s₂, f₂⟩) := by
  subst hs
  cases eq_of_heq hf
  cases eq_of_heq hp
  cases eq_of_heq hq
  exact HEq.rfl

lemma compB_fst_heq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {s₁ s₂ : C_S.A} {f₁ : C_S.B s₁ → C_T.A} {f₂ : C_S.B s₂ → C_T.A}
    (hs : s₁ = s₂) (hf : f₁ ≍ f₂)
    {x₁ : (C_S.comp C_T).B ⟨s₁, f₁⟩} {x₂ : (C_S.comp C_T).B ⟨s₂, f₂⟩} (h : x₁ ≍ x₂) :
    x₁.1 ≍ x₂.1 := by
  subst hs
  cases eq_of_heq hf
  cases eq_of_heq h
  exact HEq.rfl

lemma compB_snd_heq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {s₁ s₂ : C_S.A} {f₁ : C_S.B s₁ → C_T.A} {f₂ : C_S.B s₂ → C_T.A}
    (hs : s₁ = s₂) (hf : f₁ ≍ f₂)
    {x₁ : (C_S.comp C_T).B ⟨s₁, f₁⟩} {x₂ : (C_S.comp C_T).B ⟨s₂, f₂⟩} (h : x₁ ≍ x₂) :
    x₁.2 ≍ x₂.2 := by
  subst hs
  cases eq_of_heq hf
  cases eq_of_heq h
  exact HEq.rfl

lemma compB_heq_unpack {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {x₁ x₂ : (C_S.comp C_T).A} (hx : x₁ = x₂)
    {y₁ : (C_S.comp C_T).B x₁} {y₂ : (C_S.comp C_T).B x₂} (h : y₁ ≍ y₂) :
    y₁.1 ≍ y₂.1 ∧ y₁.2 ≍ y₂.2 := by
  subst hx
  cases eq_of_heq h
  exact ⟨HEq.rfl, HEq.rfl⟩

lemma sigma_fst_eq_of_heq {α : Type*} {β₁ β₂ : α → Type u} (hβ : β₁ ≍ β₂)
    {x₁ : Σ a, β₁ a} {x₂ : Σ a, β₂ a} (h : x₁ ≍ x₂) :
    x₁.1 = x₂.1 := by
  cases eq_of_heq hβ
  cases eq_of_heq h
  rfl

lemma sigma_snd_heq_of_heq {α : Type*} {β₁ β₂ : α → Type u} (hβ : β₁ ≍ β₂)
    {x₁ : Σ a, β₁ a} {x₂ : Σ a, β₂ a} (h : x₁ ≍ x₂) :
    x₁.2 ≍ x₂.2 := by
  cases eq_of_heq hβ
  cases eq_of_heq h
  exact HEq.rfl

lemma sigma_B_fst_eq_of_heq {C : PFunctor.{uA₁, uB₁}} {α : Type*}
    {F₁ F₂ : α → C.A} (hF : F₁ = F₂)
    {x₁ : Σ a, C.B (F₁ a)} {x₂ : Σ a, C.B (F₂ a)} (h : x₁ ≍ x₂) :
    x₁.1 = x₂.1 := by
  subst hF
  cases eq_of_heq h
  rfl

lemma sigma_B_snd_heq_of_heq {C : PFunctor.{uA₁, uB₁}} {α : Type*}
    {F₁ F₂ : α → C.A} (hF : F₁ = F₂)
    {x₁ : Σ a, C.B (F₁ a)} {x₂ : Σ a, C.B (F₂ a)} (h : x₁ ≍ x₂) :
    x₁.2 ≍ x₂.2 := by
  subst hF
  cases eq_of_heq h
  exact HEq.rfl

lemma heq_left_unit_pos {C : PFunctor.{uA₁, uB₁}} (M : MonadicContainer C)
    {t : C.A} {g : C.B t → C.A} {s : C.A} (ht : t = M.ι) (hg : g ≍ (fun _ : C.B M.ι ↦ s))
    (q : C.B (M.σ t g)) : (M.pr q).2 ≍ q := by
  subst ht
  cases eq_of_heq hg
  exact M.left_unit_pos q

lemma heq_right_unit_pos {C : PFunctor.{uA₁, uB₁}} (M : MonadicContainer C)
    {t : C.A} {g : C.B t → C.A} (hg : g = fun _ ↦ M.ι) (q : C.B (M.σ t g)) :
    (M.pr q).1 ≍ q := by
  subst hg
  exact M.right_unit_pos q

lemma heq_M_pr {C : PFunctor.{uA₁, uB₁}} (M : MonadicContainer C)
    {s₁ s₂ : C.A} {g₁ : C.B s₁ → C.A} {g₂ : C.B s₂ → C.A}
    (hs : s₁ = s₂) (hg : g₁ ≍ g₂)
    {p₁ : C.B (M.σ s₁ g₁)} {p₂ : C.B (M.σ s₂ g₂)} (hp : p₁ ≍ p₂) :
    M.pr p₁ ≍ M.pr p₂ := by
  subst hs
  cases eq_of_heq hg
  cases eq_of_heq hp
  exact HEq.rfl

lemma sigmaT_eq_of_heq {C_T : PFunctor.{uA₂, uB₂}} (M_T : MonadicContainer C_T)
    {t₁ t₂ : C_T.A} {g₁ : C_T.B t₁ → C_T.A} {g₂ : C_T.B t₂ → C_T.A}
    (ht : t₁ = t₂) (hg : ∀ (q₁ : C_T.B t₁) (q₂ : C_T.B t₂), q₁ ≍ q₂ → g₁ q₁ = g₂ q₂) :
    M_T.σ t₁ g₁ = M_T.σ t₂ g₂ := by
  subst ht
  congr 1
  funext q
  exact hg q q HEq.rfl

/-- First intermediate shape in the shape associativity derivation (`proofs/mnd-comp-assoc.tex`). -/
@[expose]
def assocStep1A {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T)
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    (C_S.comp C_T).A :=
  ⟨M_S.σ x.1 (fun y ↦ d.u₁ (x.2 y) (fun z ↦
    M_S.σ (f ⟨y, z⟩).1 (fun y' ↦ d.u₁ ((f ⟨y, z⟩).2 y') (fun z' ↦ (g ⟨⟨y, z⟩, ⟨y', z'⟩⟩).1)))),
   fun y ↦ M_T.σ
     (M_T.σ
       (d.u₂ (x.2 (M_S.pr y).1)
         (fun z ↦ M_S.σ (f ⟨(M_S.pr y).1, z⟩).1
           (fun y' ↦ d.u₁ ((f ⟨(M_S.pr y).1, z⟩).2 y')
             (fun z' ↦ (g ⟨⟨(M_S.pr y).1, z⟩, ⟨y', z'⟩⟩).1)))
         (M_S.pr y).2)
       (fun z ↦ d.u₂ ((f ⟨(M_S.pr y).1, d.v₁ (M_S.pr y).2 z⟩).2 (M_S.pr (d.v₂ (M_S.pr y).2 z)).1)
         (fun z' ↦ (g ⟨⟨(M_S.pr y).1, d.v₁ (M_S.pr y).2 z⟩,
           ⟨(M_S.pr (d.v₂ (M_S.pr y).2 z)).1, z'⟩⟩).1)
         (M_S.pr (d.v₂ (M_S.pr y).2 z)).2))
     (fun z ↦ (g ⟨⟨(M_S.pr y).1, d.v₁ (M_S.pr y).2 (M_T.pr z).1⟩,
       ⟨(M_S.pr (d.v₂ (M_S.pr y).2 (M_T.pr z).1)).1,
        d.v₁ (M_S.pr (d.v₂ (M_S.pr y).2 (M_T.pr z).1)).2 (M_T.pr z).2⟩⟩).2
       (d.v₂ (M_S.pr (d.v₂ (M_S.pr y).2 (M_T.pr z).1)).2 (M_T.pr z).2))⟩

/-- Second intermediate shape in the shape associativity derivation
(`proofs/mnd-comp-assoc.tex`). -/
@[expose]
def assocStep2A {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T)
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    (C_S.comp C_T).A :=
  ⟨M_S.σ x.1 (fun y ↦ M_S.σ (d.u₁ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1)) (fun y' ↦
    d.u₁ (d.u₂ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1) y') (fun z ↦
      d.u₁ ((f ⟨y, d.v₁ y' z⟩).2 (d.v₂ y' z))
        (fun z' ↦ (g ⟨⟨y, d.v₁ y' z⟩, ⟨d.v₂ y' z, z'⟩⟩).1)))),
   fun y ↦ M_T.σ
     (M_T.σ
       (d.u₂
         (d.u₂ (x.2 (M_S.pr y).1) (fun z ↦ (f ⟨(M_S.pr y).1, z⟩).1) (M_S.pr (M_S.pr y).2).1)
         (fun z ↦ d.u₁ ((f ⟨(M_S.pr y).1, d.v₁ (M_S.pr (M_S.pr y).2).1 z⟩).2
           (d.v₂ (M_S.pr (M_S.pr y).2).1 z))
           (fun z' ↦ (g ⟨⟨(M_S.pr y).1, d.v₁ (M_S.pr (M_S.pr y).2).1 z⟩,
             ⟨d.v₂ (M_S.pr (M_S.pr y).2).1 z, z'⟩⟩).1))
         (M_S.pr (M_S.pr y).2).2)
       (fun z ↦ d.u₂
         ((f ⟨(M_S.pr y).1, d.v₁ (M_S.pr (M_S.pr y).2).1 (d.v₁ (M_S.pr (M_S.pr y).2).2 z)⟩).2
           (d.v₂ (M_S.pr (M_S.pr y).2).1 (d.v₁ (M_S.pr (M_S.pr y).2).2 z)))
         (fun z' ↦ (g ⟨⟨(M_S.pr y).1,
           d.v₁ (M_S.pr (M_S.pr y).2).1 (d.v₁ (M_S.pr (M_S.pr y).2).2 z)⟩,
           ⟨d.v₂ (M_S.pr (M_S.pr y).2).1 (d.v₁ (M_S.pr (M_S.pr y).2).2 z), z'⟩⟩).1)
         (d.v₂ (M_S.pr (M_S.pr y).2).2 z)))
     (fun z ↦ (g ⟨⟨(M_S.pr y).1,
       d.v₁ (M_S.pr (M_S.pr y).2).1 (d.v₁ (M_S.pr (M_S.pr y).2).2 (M_T.pr z).1)⟩,
       ⟨d.v₂ (M_S.pr (M_S.pr y).2).1 (d.v₁ (M_S.pr (M_S.pr y).2).2 (M_T.pr z).1),
        d.v₁ (d.v₂ (M_S.pr (M_S.pr y).2).2 (M_T.pr z).1) (M_T.pr z).2⟩⟩).2
       (d.v₂ (d.v₂ (M_S.pr (M_S.pr y).2).2 (M_T.pr z).1) (M_T.pr z).2))⟩

/-- Third intermediate shape in the shape associativity derivation (`proofs/mnd-comp-assoc.tex`). -/
@[expose]
def assocStep3A {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T)
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    (C_S.comp C_T).A :=
  ⟨M_S.σ x.1 (fun y ↦ M_S.σ (d.u₁ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1)) (fun y' ↦
    d.u₁ (M_T.σ (d.u₂ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1) y')
      (fun z ↦ (f ⟨y, d.v₁ y' z⟩).2 (d.v₂ y' z)))
      (fun z ↦ (g ⟨⟨y, d.v₁ y' (M_T.pr z).1⟩, ⟨d.v₂ y' (M_T.pr z).1, (M_T.pr z).2⟩⟩).1))),
   fun y ↦ M_T.σ
     (d.u₂
       (M_T.σ (d.u₂ (x.2 (M_S.pr y).1) (fun z ↦ (f ⟨(M_S.pr y).1, z⟩).1) (M_S.pr (M_S.pr y).2).1)
         (fun z ↦ (f ⟨(M_S.pr y).1, d.v₁ (M_S.pr (M_S.pr y).2).1 z⟩).2
           (d.v₂ (M_S.pr (M_S.pr y).2).1 z)))
       (fun z ↦ (g ⟨⟨(M_S.pr y).1, d.v₁ (M_S.pr (M_S.pr y).2).1 (M_T.pr z).1⟩,
         ⟨d.v₂ (M_S.pr (M_S.pr y).2).1 (M_T.pr z).1, (M_T.pr z).2⟩⟩).1)
       (M_S.pr (M_S.pr y).2).2)
     (fun z ↦ (g ⟨⟨(M_S.pr y).1,
       d.v₁ (M_S.pr (M_S.pr y).2).1 (M_T.pr (d.v₁ (M_S.pr (M_S.pr y).2).2 z)).1⟩,
       ⟨d.v₂ (M_S.pr (M_S.pr y).2).1 (M_T.pr (d.v₁ (M_S.pr (M_S.pr y).2).2 z)).1,
        (M_T.pr (d.v₁ (M_S.pr (M_S.pr y).2).2 z)).2⟩⟩).2
       (d.v₂ (M_S.pr (M_S.pr y).2).2 z))⟩

lemma assocStep01_eq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    compOfDistrLawSigma d x (fun pq ↦ compOfDistrLawSigma d (f pq) (fun pq' ↦ g ⟨pq, pq'⟩)) =
      assocStep1A M_S M_T d x f g := by
  dsimp [compOfDistrLawSigma, assocStep1A]
  congr 1
  funext y
  let t₀ := d.u₂ (x.2 (M_S.pr y).1)
    (fun z ↦ M_S.σ (f ⟨(M_S.pr y).1, z⟩).1
      (fun y' ↦ d.u₁ ((f ⟨(M_S.pr y).1, z⟩).2 y')
        (fun z' ↦ (g ⟨⟨(M_S.pr y).1, z⟩, ⟨y', z'⟩⟩).1)))
    (M_S.pr y).2
  let f₀ : C_T.B t₀ → C_T.A :=
    fun z ↦ d.u₂ ((f ⟨(M_S.pr y).1, d.v₁ (M_S.pr y).2 z⟩).2 (M_S.pr (d.v₂ (M_S.pr y).2 z)).1)
      (fun z' ↦ (g ⟨⟨(M_S.pr y).1, d.v₁ (M_S.pr y).2 z⟩,
        ⟨(M_S.pr (d.v₂ (M_S.pr y).2 z)).1, z'⟩⟩).1)
      (M_S.pr (d.v₂ (M_S.pr y).2 z)).2
  let g₀ : (Σ z : C_T.B t₀, C_T.B (f₀ z)) → C_T.A :=
    fun zz' ↦ (g ⟨⟨(M_S.pr y).1, d.v₁ (M_S.pr y).2 zz'.1⟩,
      ⟨(M_S.pr (d.v₂ (M_S.pr y).2 zz'.1)).1,
       d.v₁ (M_S.pr (d.v₂ (M_S.pr y).2 zz'.1)).2 zz'.2⟩⟩).2
      (d.v₂ (M_S.pr (d.v₂ (M_S.pr y).2 zz'.1)).2 zz'.2)
  exact M_T.assoc_shape t₀ f₀ g₀

private lemma assocStep12_fiber_aux {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (sT : C_T.A) (fT : C_T.B sT → C_S.A)
    (gT : (Σ z : C_T.B sT, C_S.B (fT z)) → C_S.A)
    (u₂Of : ∀ yz : (Σ z : C_T.B sT, C_S.B (fT z)), C_S.B (gT yz) → C_T.A)
    (kT : ∀ (yz : Σ z : C_T.B sT, C_S.B (fT z)) (w : C_S.B (gT yz)), C_T.B (u₂Of yz w) → C_T.A)
    (q₁ : C_S.B (d.u₁ sT (fun z ↦ M_S.σ (fT z) (fun y' ↦ gT ⟨z, y'⟩))))
    (q₂ : C_S.B (M_S.σ (d.u₁ sT fT) (fun y' ↦
      d.u₁ (d.u₂ sT fT y') (fun z ↦ gT ⟨d.v₁ y' z, d.v₂ y' z⟩))))
    (hq : q₁ ≍ q₂) :
    M_T.σ
      (M_T.σ (d.u₂ sT (fun z ↦ M_S.σ (fT z) (fun y' ↦ gT ⟨z, y'⟩)) q₁)
        (fun z ↦ u₂Of ⟨d.v₁ q₁ z, (M_S.pr (d.v₂ q₁ z)).1⟩ (M_S.pr (d.v₂ q₁ z)).2))
      (fun z ↦ kT ⟨d.v₁ q₁ (M_T.pr z).1, (M_S.pr (d.v₂ q₁ (M_T.pr z).1)).1⟩
        (M_S.pr (d.v₂ q₁ (M_T.pr z).1)).2 (M_T.pr z).2) =
    M_T.σ
      (M_T.σ
        (d.u₂ (d.u₂ sT fT (M_S.pr q₂).1)
          (fun z ↦ gT ⟨d.v₁ (M_S.pr q₂).1 z, d.v₂ (M_S.pr q₂).1 z⟩) (M_S.pr q₂).2)
        (fun z ↦ u₂Of
          ⟨d.v₁ (M_S.pr q₂).1 (d.v₁ (M_S.pr q₂).2 z),
           d.v₂ (M_S.pr q₂).1 (d.v₁ (M_S.pr q₂).2 z)⟩
          (d.v₂ (M_S.pr q₂).2 z)))
      (fun z ↦ kT
        ⟨d.v₁ (M_S.pr q₂).1 (d.v₁ (M_S.pr q₂).2 (M_T.pr z).1),
         d.v₂ (M_S.pr q₂).1 (d.v₁ (M_S.pr q₂).2 (M_T.pr z).1)⟩
        (d.v₂ (M_S.pr q₂).2 (M_T.pr z).1) (M_T.pr z).2) := by
  have hq_eq : d.mul_T_s₁ sT fT gT ▸ q₁ = q₂ :=
    eq_of_heq ((MonadicContainer.eqRec_heq _ q₁).trans hq)
  subst hq_eq
  let hs₂ := d.mul_T_s₂ sT fT gT q₁
  have hF_inner_pt :
      ∀ (u₁ : C_T.B (d.u₂ sT (fun z ↦ M_S.σ (fT z) (fun y' ↦ gT ⟨z, y'⟩)) q₁))
        (u₂ : C_T.B (d.u₂ (d.u₂ sT fT (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).1)
          (fun z ↦ gT ⟨d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).1 z,
            d.v₂ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).1 z⟩)
          (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).2)),
        u₁ ≍ u₂ →
        u₂Of ⟨d.v₁ q₁ u₁, (M_S.pr (d.v₂ q₁ u₁)).1⟩ (M_S.pr (d.v₂ q₁ u₁)).2 =
        u₂Of
          ⟨d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).1
              (d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).2 u₂),
           d.v₂ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).1
              (d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).2 u₂)⟩
          (d.v₂ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).2 u₂) := by
    intro u₁ u₂ hu
    have hu_eq : hs₂ ▸ u₁ = u₂ := eq_of_heq ((MonadicContainer.eqRec_heq hs₂ u₁).trans hu)
    subst hu_eq
    have hv1 : d.v₁ q₁ u₁ = d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).1
        (d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).2 (hs₂ ▸ u₁)) :=
      (d.mul_T_p₁ (f := fT) (g := gT) q₁ u₁).symm
    exact MonadicContainer.app_snd_eq_of_heq u₂Of
      (Sigma.ext hv1 (d.mul_T_p₂₁ (f := fT) (g := gT) q₁ u₁).symm)
      (d.mul_T_p₂₂ (f := fT) (g := gT) q₁ u₁).symm
  have hF_inner :
      (fun z ↦ u₂Of ⟨d.v₁ q₁ z, (M_S.pr (d.v₂ q₁ z)).1⟩ (M_S.pr (d.v₂ q₁ z)).2) ≍
      (fun z ↦ u₂Of
        ⟨d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).1
            (d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).2 z),
         d.v₂ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).1
            (d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).2 z)⟩
        (d.v₂ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).2 z)) :=
    Function.hfunext (congrArg C_T.B hs₂) (fun u₁ u₂ hu ↦ heq_of_eq (hF_inner_pt u₁ u₂ hu))
  have h_inner := sigmaT_eq_of_heq M_T hs₂ hF_inner_pt
  refine sigmaT_eq_of_heq M_T h_inner ?_
  intro z₁ z₂ hz
  have hpr_z := heq_M_pr M_T hs₂ hF_inner hz
  have hu_eq : hs₂ ▸ (M_T.pr z₁).1 = (M_T.pr z₂).1 :=
    eq_of_heq ((MonadicContainer.eqRec_heq hs₂ (M_T.pr z₁).1).trans
      (compB_fst_heq hs₂ hF_inner hpr_z))
  have hv1 : d.v₁ q₁ (M_T.pr z₁).1 = d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).1
      (d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).2 (M_T.pr z₂).1) := by
    rw [← hu_eq]
    exact (d.mul_T_p₁ (f := fT) (g := gT) q₁ (M_T.pr z₁).1).symm
  have hv2 : (M_S.pr (d.v₂ q₁ (M_T.pr z₁).1)).1 ≍
      d.v₂ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).1
        (d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).2 (M_T.pr z₂).1) := by
    rw [← hu_eq]
    exact (d.mul_T_p₂₁ (f := fT) (g := gT) q₁ (M_T.pr z₁).1).symm
  have hq2 := (d.mul_T_p₂₂ (f := fT) (g := gT) q₁ (M_T.pr z₁).1).symm
  rw [hu_eq] at hq2
  have hpr_snd : (M_T.pr z₁).2 ≍ (M_T.pr z₂).2 := compB_snd_heq hs₂ hF_inner hpr_z
  have ha :
      (⟨⟨d.v₁ q₁ (M_T.pr z₁).1, (M_S.pr (d.v₂ q₁ (M_T.pr z₁).1)).1⟩,
        (M_S.pr (d.v₂ q₁ (M_T.pr z₁).1)).2⟩ :
        Σ yz : (Σ z : C_T.B sT, C_S.B (fT z)), C_S.B (gT yz)) =
      ⟨⟨d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).1
          (d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).2 (M_T.pr z₂).1),
        d.v₂ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).1
          (d.v₁ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).2 (M_T.pr z₂).1)⟩,
       d.v₂ (M_S.pr (d.mul_T_s₁ sT fT gT ▸ q₁)).2 (M_T.pr z₂).1⟩ :=
    Sigma.ext (Sigma.ext hv1 hv2) hq2
  exact MonadicContainer.app_snd_eq_of_heq
    (fun (yzw : Σ yz : (Σ z : C_T.B sT, C_S.B (fT z)), C_S.B (gT yz))
      (c : C_T.B (u₂Of yzw.1 yzw.2)) ↦ kT yzw.1 yzw.2 c) ha hpr_snd

private lemma assocStep12_fiber {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A)
    (p₁ p₂ : C_S.B x.1) (hp : p₁ = p₂)
    (q₁ : C_S.B (d.u₁ (x.2 p₁) (fun z ↦
      M_S.σ (f ⟨p₁, z⟩).1 (fun y' ↦ d.u₁ ((f ⟨p₁, z⟩).2 y')
        (fun z' ↦ (g ⟨⟨p₁, z⟩, ⟨y', z'⟩⟩).1)))))
    (q₂ : C_S.B (M_S.σ (d.u₁ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1)) (fun y' ↦
      d.u₁ (d.u₂ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1) y') (fun z ↦
        d.u₁ ((f ⟨p₂, d.v₁ y' z⟩).2 (d.v₂ y' z))
          (fun z' ↦ (g ⟨⟨p₂, d.v₁ y' z⟩, ⟨d.v₂ y' z, z'⟩⟩).1)))))
    (hq : q₁ ≍ q₂) :
    M_T.σ
      (M_T.σ
        (d.u₂ (x.2 p₁)
          (fun z ↦ M_S.σ (f ⟨p₁, z⟩).1
            (fun y' ↦ d.u₁ ((f ⟨p₁, z⟩).2 y')
              (fun z' ↦ (g ⟨⟨p₁, z⟩, ⟨y', z'⟩⟩).1)))
          q₁)
        (fun z ↦ d.u₂ ((f ⟨p₁, d.v₁ q₁ z⟩).2 (M_S.pr (d.v₂ q₁ z)).1)
          (fun z' ↦ (g ⟨⟨p₁, d.v₁ q₁ z⟩,
            ⟨(M_S.pr (d.v₂ q₁ z)).1, z'⟩⟩).1)
          (M_S.pr (d.v₂ q₁ z)).2))
      (fun z ↦ (g ⟨⟨p₁, d.v₁ q₁ (M_T.pr z).1⟩,
        ⟨(M_S.pr (d.v₂ q₁ (M_T.pr z).1)).1,
         d.v₁ (M_S.pr (d.v₂ q₁ (M_T.pr z).1)).2 (M_T.pr z).2⟩⟩).2
        (d.v₂ (M_S.pr (d.v₂ q₁ (M_T.pr z).1)).2 (M_T.pr z).2)) =
    M_T.σ
      (M_T.σ
        (d.u₂
          (d.u₂ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1) (M_S.pr q₂).1)
          (fun z ↦ d.u₁ ((f ⟨p₂, d.v₁ (M_S.pr q₂).1 z⟩).2
            (d.v₂ (M_S.pr q₂).1 z))
            (fun z' ↦ (g ⟨⟨p₂, d.v₁ (M_S.pr q₂).1 z⟩,
              ⟨d.v₂ (M_S.pr q₂).1 z, z'⟩⟩).1))
          (M_S.pr q₂).2)
        (fun z ↦ d.u₂
          ((f ⟨p₂, d.v₁ (M_S.pr q₂).1 (d.v₁ (M_S.pr q₂).2 z)⟩).2
            (d.v₂ (M_S.pr q₂).1 (d.v₁ (M_S.pr q₂).2 z)))
          (fun z' ↦ (g ⟨⟨p₂,
            d.v₁ (M_S.pr q₂).1 (d.v₁ (M_S.pr q₂).2 z)⟩,
            ⟨d.v₂ (M_S.pr q₂).1 (d.v₁ (M_S.pr q₂).2 z), z'⟩⟩).1)
          (d.v₂ (M_S.pr q₂).2 z)))
      (fun z ↦ (g ⟨⟨p₂,
        d.v₁ (M_S.pr q₂).1 (d.v₁ (M_S.pr q₂).2 (M_T.pr z).1)⟩,
        ⟨d.v₂ (M_S.pr q₂).1 (d.v₁ (M_S.pr q₂).2 (M_T.pr z).1),
         d.v₁ (d.v₂ (M_S.pr q₂).2 (M_T.pr z).1) (M_T.pr z).2⟩⟩).2
        (d.v₂ (d.v₂ (M_S.pr q₂).2 (M_T.pr z).1) (M_T.pr z).2)) := by
  subst hp
  exact assocStep12_fiber_aux d (x.2 p₁) (fun z ↦ (f ⟨p₁, z⟩).1)
    (fun yz ↦ d.u₁ ((f ⟨p₁, yz.1⟩).2 yz.2) (fun z' ↦ (g ⟨⟨p₁, yz.1⟩, ⟨yz.2, z'⟩⟩).1))
    (fun yz w ↦ d.u₂ ((f ⟨p₁, yz.1⟩).2 yz.2)
      (fun z' ↦ (g ⟨⟨p₁, yz.1⟩, ⟨yz.2, z'⟩⟩).1) w)
    (fun yz w c ↦ (g ⟨⟨p₁, yz.1⟩, ⟨yz.2, d.v₁ w c⟩⟩).2 (d.v₂ w c))
    q₁ q₂ hq

lemma assocStep12_eq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    assocStep1A M_S M_T d x f g = assocStep2A M_S M_T d x f g := by
  have hF :
      (fun y : C_S.B x.1 ↦ d.u₁ (x.2 y) (fun z ↦
        M_S.σ (f ⟨y, z⟩).1 (fun y' ↦ d.u₁ ((f ⟨y, z⟩).2 y')
          (fun z' ↦ (g ⟨⟨y, z⟩, ⟨y', z'⟩⟩).1)))) =
      (fun y : C_S.B x.1 ↦ M_S.σ (d.u₁ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1)) (fun y' ↦
        d.u₁ (d.u₂ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1) y') (fun z ↦
          d.u₁ ((f ⟨y, d.v₁ y' z⟩).2 (d.v₂ y' z))
            (fun z' ↦ (g ⟨⟨y, d.v₁ y' z⟩, ⟨d.v₂ y' z, z'⟩⟩).1)))) :=
    funext fun y ↦ d.mul_T_s₁ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1)
      (fun yz ↦ d.u₁ ((f ⟨y, yz.1⟩).2 yz.2) (fun z' ↦ (g ⟨⟨y, yz.1⟩, ⟨yz.2, z'⟩⟩).1))
  refine compA_eq_of_heq (congrArg (M_S.σ x.1) hF) ?_
  intro y₁ y₂ hy
  have hpr := heq_M_pr M_S rfl (heq_of_eq hF) hy
  exact assocStep12_fiber d x f g (M_S.pr y₁).1 (M_S.pr y₂).1
    (sigma_B_fst_eq_of_heq hF hpr) (M_S.pr y₁).2 (M_S.pr y₂).2
    (sigma_B_snd_heq_of_heq hF hpr)

lemma assocStep23_shape_aux {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (t₀ : C_T.A) (f₀ : C_T.B t₀ → C_T.A)
    (g₀ : (Σ z : C_T.B t₀, C_T.B (f₀ z)) → C_S.A)
    (c₁ : C_S.B (d.u₁ (M_T.σ t₀ f₀) (g₀ ∘ M_T.pr))) :
    let hms := d.mul_S_s₁ t₀ f₀ g₀
    M_T.σ (d.u₂ t₀ (fun z ↦ d.u₁ (f₀ z) (fun z' ↦ g₀ ⟨z, z'⟩)) (hms ▸ c₁))
      (fun z ↦ d.u₂ (f₀ (d.v₁ (hms ▸ c₁) z))
        (fun z' ↦ g₀ ⟨d.v₁ (hms ▸ c₁) z, z'⟩) (d.v₂ (hms ▸ c₁) z)) =
    d.u₂ (M_T.σ t₀ f₀) (g₀ ∘ M_T.pr) c₁ :=
  (d.mul_S_s₂ t₀ f₀ g₀ c₁).symm

lemma assocStep23_fiber_aux {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (t₀ : C_T.A) (f₀ : C_T.B t₀ → C_T.A)
    (g₀ : (Σ z : C_T.B t₀, C_T.B (f₀ z)) → C_S.A)
    (h₀ : (Σ zz' : (Σ z : C_T.B t₀, C_T.B (f₀ z)), C_S.B (g₀ zz')) → C_T.A)
    (c₁ : C_S.B (d.u₁ (M_T.σ t₀ f₀) (g₀ ∘ M_T.pr)))
    (z₂ : C_T.B (M_T.σ (d.u₂ t₀ (fun z ↦ d.u₁ (f₀ z) (fun z' ↦ g₀ ⟨z, z'⟩))
        (d.mul_S_s₁ t₀ f₀ g₀ ▸ c₁))
      (fun z ↦ d.u₂ (f₀ (d.v₁ (d.mul_S_s₁ t₀ f₀ g₀ ▸ c₁) z))
        (fun z' ↦ g₀ ⟨d.v₁ (d.mul_S_s₁ t₀ f₀ g₀ ▸ c₁) z, z'⟩)
        (d.v₂ (d.mul_S_s₁ t₀ f₀ g₀ ▸ c₁) z))))
    (z₃ : C_T.B (d.u₂ (M_T.σ t₀ f₀) (g₀ ∘ M_T.pr) c₁))
    (hz : z₂ ≍ z₃) :
    h₀ ⟨⟨d.v₁ (d.mul_S_s₁ t₀ f₀ g₀ ▸ c₁) (M_T.pr z₂).1,
      d.v₁ (d.v₂ (d.mul_S_s₁ t₀ f₀ g₀ ▸ c₁) (M_T.pr z₂).1) (M_T.pr z₂).2⟩,
      d.v₂ (d.v₂ (d.mul_S_s₁ t₀ f₀ g₀ ▸ c₁) (M_T.pr z₂).1) (M_T.pr z₂).2⟩ =
    h₀ ⟨M_T.pr (d.v₁ c₁ z₃), d.v₂ c₁ z₃⟩ := by
  have hz_eq : d.mul_S_s₂ t₀ f₀ g₀ c₁ ▸ z₃ = z₂ :=
    eq_of_heq ((MonadicContainer.eqRec_heq _ z₃).trans hz.symm)
  subst hz_eq
  have hp1 := d.mul_S_p₁ c₁ z₃
  have hp21 := d.mul_S_p₂₁ c₁ z₃
  have hp22 := d.mul_S_p₂₂ c₁ z₃
  congr 1
  refine Sigma.ext ?_ ?_
  · refine Sigma.ext hp1.symm ?_
    exact hp21.symm
  · exact hp22.symm

private lemma assocStep23_fiber {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A)
    (p₂ : C_S.B x.1)
    (q₂₁ q₃₁ : C_S.B (d.u₁ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1))) (hq₁ : q₂₁ = q₃₁)
    (q₂₂ : C_S.B (d.u₁ (d.u₂ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1) q₂₁) (fun z ↦
      d.u₁ ((f ⟨p₂, d.v₁ q₂₁ z⟩).2 (d.v₂ q₂₁ z))
        (fun z' ↦ (g ⟨⟨p₂, d.v₁ q₂₁ z⟩, ⟨d.v₂ q₂₁ z, z'⟩⟩).1))))
    (q₃₂ : C_S.B (d.u₁ (M_T.σ (d.u₂ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1) q₃₁)
      (fun z ↦ (f ⟨p₂, d.v₁ q₃₁ z⟩).2 (d.v₂ q₃₁ z)))
      (fun z ↦ (g ⟨⟨p₂, d.v₁ q₃₁ (M_T.pr z).1⟩,
        ⟨d.v₂ q₃₁ (M_T.pr z).1, (M_T.pr z).2⟩⟩).1)))
    (hq₂ : q₂₂ ≍ q₃₂) :
    M_T.σ
      (M_T.σ
        (d.u₂
          (d.u₂ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1) q₂₁)
          (fun z ↦ d.u₁ ((f ⟨p₂, d.v₁ q₂₁ z⟩).2 (d.v₂ q₂₁ z))
            (fun z' ↦ (g ⟨⟨p₂, d.v₁ q₂₁ z⟩, ⟨d.v₂ q₂₁ z, z'⟩⟩).1))
          q₂₂)
        (fun z ↦ d.u₂
          ((f ⟨p₂, d.v₁ q₂₁ (d.v₁ q₂₂ z)⟩).2 (d.v₂ q₂₁ (d.v₁ q₂₂ z)))
          (fun z' ↦ (g ⟨⟨p₂, d.v₁ q₂₁ (d.v₁ q₂₂ z)⟩,
            ⟨d.v₂ q₂₁ (d.v₁ q₂₂ z), z'⟩⟩).1)
          (d.v₂ q₂₂ z)))
      (fun z ↦ (g ⟨⟨p₂, d.v₁ q₂₁ (d.v₁ q₂₂ (M_T.pr z).1)⟩,
        ⟨d.v₂ q₂₁ (d.v₁ q₂₂ (M_T.pr z).1),
         d.v₁ (d.v₂ q₂₂ (M_T.pr z).1) (M_T.pr z).2⟩⟩).2
        (d.v₂ (d.v₂ q₂₂ (M_T.pr z).1) (M_T.pr z).2)) =
    M_T.σ
      (d.u₂
        (M_T.σ (d.u₂ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1) q₃₁)
          (fun z ↦ (f ⟨p₂, d.v₁ q₃₁ z⟩).2 (d.v₂ q₃₁ z)))
        (fun z ↦ (g ⟨⟨p₂, d.v₁ q₃₁ (M_T.pr z).1⟩,
          ⟨d.v₂ q₃₁ (M_T.pr z).1, (M_T.pr z).2⟩⟩).1)
        q₃₂)
      (fun z ↦ (g ⟨⟨p₂, d.v₁ q₃₁ (M_T.pr (d.v₁ q₃₂ z)).1⟩,
        ⟨d.v₂ q₃₁ (M_T.pr (d.v₁ q₃₂ z)).1, (M_T.pr (d.v₁ q₃₂ z)).2⟩⟩).2
        (d.v₂ q₃₂ z)) := by
  subst hq₁
  let t₀ := d.u₂ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1) q₂₁
  let f₀ : C_T.B t₀ → C_T.A := fun z ↦ (f ⟨p₂, d.v₁ q₂₁ z⟩).2 (d.v₂ q₂₁ z)
  let g₀ : (Σ z : C_T.B t₀, C_T.B (f₀ z)) → C_S.A :=
    fun zz' ↦ (g ⟨⟨p₂, d.v₁ q₂₁ zz'.1⟩, ⟨d.v₂ q₂₁ zz'.1, zz'.2⟩⟩).1
  let h₀ : (Σ zz' : (Σ z : C_T.B t₀, C_T.B (f₀ z)), C_S.B (g₀ zz')) → C_T.A :=
    fun zzz ↦ (g ⟨⟨p₂, d.v₁ q₂₁ zzz.1.1⟩, ⟨d.v₂ q₂₁ zzz.1.1, zzz.1.2⟩⟩).2 zzz.2
  have hq_eq' : d.mul_S_s₁ t₀ f₀ g₀ ▸ q₃₂ = q₂₂ :=
    eq_of_heq ((MonadicContainer.eqRec_heq _ q₃₂).trans hq₂.symm)
  subst hq_eq'
  exact sigmaT_eq_of_heq M_T (assocStep23_shape_aux d t₀ f₀ g₀ q₃₂)
    (assocStep23_fiber_aux d t₀ f₀ g₀ h₀ q₃₂)

private lemma assocStep23_mid {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A)
    (p₂ p₃ : C_S.B x.1) (hp : p₂ = p₃)
    (bc₂ : C_S.B (M_S.σ (d.u₁ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1)) (fun y' ↦
      d.u₁ (d.u₂ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1) y') (fun z ↦
        d.u₁ ((f ⟨p₂, d.v₁ y' z⟩).2 (d.v₂ y' z))
          (fun z' ↦ (g ⟨⟨p₂, d.v₁ y' z⟩, ⟨d.v₂ y' z, z'⟩⟩).1)))))
    (bc₃ : C_S.B (M_S.σ (d.u₁ (x.2 p₃) (fun z ↦ (f ⟨p₃, z⟩).1)) (fun y' ↦
      d.u₁ (M_T.σ (d.u₂ (x.2 p₃) (fun z ↦ (f ⟨p₃, z⟩).1) y')
        (fun z ↦ (f ⟨p₃, d.v₁ y' z⟩).2 (d.v₂ y' z)))
        (fun z ↦ (g ⟨⟨p₃, d.v₁ y' (M_T.pr z).1⟩,
          ⟨d.v₂ y' (M_T.pr z).1, (M_T.pr z).2⟩⟩).1))))
    (hy2 : bc₂ ≍ bc₃) :
    M_T.σ
      (M_T.σ
        (d.u₂
          (d.u₂ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1) (M_S.pr bc₂).1)
          (fun z ↦ d.u₁ ((f ⟨p₂, d.v₁ (M_S.pr bc₂).1 z⟩).2
            (d.v₂ (M_S.pr bc₂).1 z))
            (fun z' ↦ (g ⟨⟨p₂, d.v₁ (M_S.pr bc₂).1 z⟩,
              ⟨d.v₂ (M_S.pr bc₂).1 z, z'⟩⟩).1))
          (M_S.pr bc₂).2)
        (fun z ↦ d.u₂
          ((f ⟨p₂, d.v₁ (M_S.pr bc₂).1 (d.v₁ (M_S.pr bc₂).2 z)⟩).2
            (d.v₂ (M_S.pr bc₂).1 (d.v₁ (M_S.pr bc₂).2 z)))
          (fun z' ↦ (g ⟨⟨p₂,
            d.v₁ (M_S.pr bc₂).1 (d.v₁ (M_S.pr bc₂).2 z)⟩,
            ⟨d.v₂ (M_S.pr bc₂).1 (d.v₁ (M_S.pr bc₂).2 z), z'⟩⟩).1)
          (d.v₂ (M_S.pr bc₂).2 z)))
      (fun z ↦ (g ⟨⟨p₂,
        d.v₁ (M_S.pr bc₂).1 (d.v₁ (M_S.pr bc₂).2 (M_T.pr z).1)⟩,
        ⟨d.v₂ (M_S.pr bc₂).1 (d.v₁ (M_S.pr bc₂).2 (M_T.pr z).1),
         d.v₁ (d.v₂ (M_S.pr bc₂).2 (M_T.pr z).1) (M_T.pr z).2⟩⟩).2
        (d.v₂ (d.v₂ (M_S.pr bc₂).2 (M_T.pr z).1) (M_T.pr z).2)) =
    M_T.σ
      (d.u₂
        (M_T.σ (d.u₂ (x.2 p₃) (fun z ↦ (f ⟨p₃, z⟩).1) (M_S.pr bc₃).1)
          (fun z ↦ (f ⟨p₃, d.v₁ (M_S.pr bc₃).1 z⟩).2
            (d.v₂ (M_S.pr bc₃).1 z)))
        (fun z ↦ (g ⟨⟨p₃, d.v₁ (M_S.pr bc₃).1 (M_T.pr z).1⟩,
          ⟨d.v₂ (M_S.pr bc₃).1 (M_T.pr z).1, (M_T.pr z).2⟩⟩).1)
        (M_S.pr bc₃).2)
      (fun z ↦ (g ⟨⟨p₃,
        d.v₁ (M_S.pr bc₃).1 (M_T.pr (d.v₁ (M_S.pr bc₃).2 z)).1⟩,
        ⟨d.v₂ (M_S.pr bc₃).1 (M_T.pr (d.v₁ (M_S.pr bc₃).2 z)).1,
         (M_T.pr (d.v₁ (M_S.pr bc₃).2 z)).2⟩⟩).2
        (d.v₂ (M_S.pr bc₃).2 z)) := by
  subst hp
  have hF_inner :
      (fun y' : C_S.B (d.u₁ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1)) ↦
        d.u₁ (d.u₂ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1) y') (fun z ↦
          d.u₁ ((f ⟨p₂, d.v₁ y' z⟩).2 (d.v₂ y' z))
            (fun z' ↦ (g ⟨⟨p₂, d.v₁ y' z⟩, ⟨d.v₂ y' z, z'⟩⟩).1))) =
      (fun y' : C_S.B (d.u₁ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1)) ↦
        d.u₁ (M_T.σ (d.u₂ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1) y')
          (fun z ↦ (f ⟨p₂, d.v₁ y' z⟩).2 (d.v₂ y' z)))
          (fun z ↦ (g ⟨⟨p₂, d.v₁ y' (M_T.pr z).1⟩,
            ⟨d.v₂ y' (M_T.pr z).1, (M_T.pr z).2⟩⟩).1)) :=
    funext fun y' ↦
      (d.mul_S_s₁ (d.u₂ (x.2 p₂) (fun z ↦ (f ⟨p₂, z⟩).1) y')
        (fun z ↦ (f ⟨p₂, d.v₁ y' z⟩).2 (d.v₂ y' z))
        (fun zz' ↦ (g ⟨⟨p₂, d.v₁ y' zz'.1⟩, ⟨d.v₂ y' zz'.1, zz'.2⟩⟩).1)).symm
  have hpr2 := heq_M_pr M_S rfl (heq_of_eq hF_inner) hy2
  exact assocStep23_fiber d x f g p₂ (M_S.pr bc₂).1 (M_S.pr bc₃).1
    (sigma_B_fst_eq_of_heq hF_inner hpr2) (M_S.pr bc₂).2 (M_S.pr bc₃).2
    (sigma_B_snd_heq_of_heq hF_inner hpr2)

lemma assocStep23_eq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    assocStep2A M_S M_T d x f g = assocStep3A M_S M_T d x f g := by
  have hF_outer :
      (fun y : C_S.B x.1 ↦ M_S.σ (d.u₁ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1)) (fun y' ↦
        d.u₁ (d.u₂ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1) y') (fun z ↦
          d.u₁ ((f ⟨y, d.v₁ y' z⟩).2 (d.v₂ y' z))
            (fun z' ↦ (g ⟨⟨y, d.v₁ y' z⟩, ⟨d.v₂ y' z, z'⟩⟩).1)))) =
      (fun y : C_S.B x.1 ↦ M_S.σ (d.u₁ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1)) (fun y' ↦
        d.u₁ (M_T.σ (d.u₂ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1) y')
          (fun z ↦ (f ⟨y, d.v₁ y' z⟩).2 (d.v₂ y' z)))
          (fun z ↦ (g ⟨⟨y, d.v₁ y' (M_T.pr z).1⟩,
            ⟨d.v₂ y' (M_T.pr z).1, (M_T.pr z).2⟩⟩).1))) :=
    funext fun y ↦ congrArg (M_S.σ (d.u₁ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1)))
      (funext fun y' ↦
        (d.mul_S_s₁ (d.u₂ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1) y')
          (fun z ↦ (f ⟨y, d.v₁ y' z⟩).2 (d.v₂ y' z))
          (fun zz' ↦ (g ⟨⟨y, d.v₁ y' zz'.1⟩, ⟨d.v₂ y' zz'.1, zz'.2⟩⟩).1)).symm)
  refine compA_eq_of_heq (congrArg (M_S.σ x.1) hF_outer) ?_
  intro y₂ y₃ hy
  have hpr := heq_M_pr M_S rfl (heq_of_eq hF_outer) hy
  exact assocStep23_mid d x f g (M_S.pr y₂).1 (M_S.pr y₃).1
    (sigma_B_fst_eq_of_heq hF_outer hpr) (M_S.pr y₂).2 (M_S.pr y₃).2
    (sigma_B_snd_heq_of_heq hF_outer hpr)

private lemma assocStep34_aux {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    (M_S : MonadicContainer C_S) (_M_T : MonadicContainer C_T)
    (s : C_S.A) (fS : C_S.B s → C_S.A)
    (gS : (Σ y : C_S.B s, C_S.B (fS y)) → C_S.A)
    (h_body : ∀ (a : C_S.B s) (b : C_S.B (fS a)) (_c : C_S.B (gS ⟨a, b⟩)), C_T.A) :
    (⟨M_S.σ s (fun y ↦ M_S.σ (fS y) (fun y' ↦ gS ⟨y, y'⟩)),
      fun y ↦ h_body (M_S.pr y).1 (M_S.pr (M_S.pr y).2).1 (M_S.pr (M_S.pr y).2).2⟩ :
        (C_S.comp C_T).A) =
    ⟨M_S.σ (M_S.σ s fS) (gS ∘ M_S.pr),
      fun y ↦ h_body (M_S.pr (M_S.pr y).1).1 (M_S.pr (M_S.pr y).1).2 (M_S.pr y).2⟩ := by
  have hs : M_S.σ s (fun y ↦ M_S.σ (fS y) (fun y' ↦ gS ⟨y, y'⟩)) =
      M_S.σ (M_S.σ s fS) (gS ∘ M_S.pr) := M_S.assoc_shape s fS gS
  refine compA_eq_of_heq hs ?_
  intro y₃ y₄ hy
  have hy_eq : hs ▸ y₃ = y₄ := eq_of_heq ((MonadicContainer.eqRec_heq hs y₃).trans hy)
  subst hy_eq
  have h1 : (M_S.pr y₃).1 = (M_S.pr (M_S.pr (hs ▸ y₃)).1).1 :=
    M_S.assoc_pos_1 (f := fS) (g := gS) y₃
  have h2 : (M_S.pr (M_S.pr y₃).2).1 ≍ (M_S.pr (M_S.pr (hs ▸ y₃)).1).2 :=
    M_S.assoc_pos_21 (f := fS) (g := gS) y₃
  have h3 : (M_S.pr (M_S.pr y₃).2).2 ≍ (M_S.pr (hs ▸ y₃)).2 :=
    M_S.assoc_pos_22 (f := fS) (g := gS) y₃
  exact MonadicContainer.app_snd_eq_of_heq
    (fun (ab : Σ a : C_S.B s, C_S.B (fS a)) (c : C_S.B (gS ab)) ↦ h_body ab.1 ab.2 c)
    (Sigma.ext h1 h2) h3

lemma assocStep34_eq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    assocStep3A M_S M_T d x f g =
      compOfDistrLawSigma d (compOfDistrLawSigma d x f) (g ∘ compOfDistrLawPr d) := by
  let fS : C_S.B x.1 → C_S.A := fun y ↦ d.u₁ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1)
  let gS : (Σ y : C_S.B x.1, C_S.B (fS y)) → C_S.A :=
    fun yz ↦ d.u₁ (M_T.σ (d.u₂ (x.2 yz.1) (fun z ↦ (f ⟨yz.1, z⟩).1) yz.2)
      (fun z ↦ (f ⟨yz.1, d.v₁ yz.2 z⟩).2 (d.v₂ yz.2 z)))
      (fun z ↦ (g ⟨⟨yz.1, d.v₁ yz.2 (M_T.pr z).1⟩, ⟨d.v₂ yz.2 (M_T.pr z).1, (M_T.pr z).2⟩⟩).1)
  let h_body : ∀ (a : C_S.B x.1) (b : C_S.B (fS a)) (c : C_S.B (gS ⟨a, b⟩)), C_T.A :=
    fun a b c ↦ M_T.σ
      (d.u₂
        (M_T.σ (d.u₂ (x.2 a) (fun z ↦ (f ⟨a, z⟩).1) b)
          (fun z ↦ (f ⟨a, d.v₁ b z⟩).2 (d.v₂ b z)))
        (fun z ↦ (g ⟨⟨a, d.v₁ b (M_T.pr z).1⟩, ⟨d.v₂ b (M_T.pr z).1, (M_T.pr z).2⟩⟩).1) c)
      (fun z ↦ (g ⟨⟨a, d.v₁ b (M_T.pr (d.v₁ c z)).1⟩,
        ⟨d.v₂ b (M_T.pr (d.v₁ c z)).1, (M_T.pr (d.v₁ c z)).2⟩⟩).2 (d.v₂ c z))
  exact assocStep34_aux M_S M_T x.1 fS gS h_body

/-- Composite associativity shape law (`proofs/mnd-comp-assoc.tex`). -/
lemma compOfDistrLaw_assoc_shape {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    compOfDistrLawSigma d x (fun pq ↦ compOfDistrLawSigma d (f pq) (fun pq' ↦ g ⟨pq, pq'⟩)) =
      compOfDistrLawSigma d (compOfDistrLawSigma d x f) (g ∘ compOfDistrLawPr d) :=
  (assocStep01_eq d x f g).trans
    ((assocStep12_eq d x f g).trans
      ((assocStep23_eq d x f g).trans (assocStep34_eq d x f g)))

end CompatibleComposite

end Papers.arxiv_2503_17191
