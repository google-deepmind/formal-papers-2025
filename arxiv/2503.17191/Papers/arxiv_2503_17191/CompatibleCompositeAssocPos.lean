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

public import Papers.arxiv_2503_17191.CompatibleComposites

/-!
# Composite Multiplication Position Associativity

Formalization of the position decomposition associativity laws (`assoc_pos_1`, `assoc_pos_21`,
`assoc_pos_22`) in `proofs/mnd-comp-assoc.tex` of Chris Purdy and Stefania Damato,
*"Distributive Laws of Monadic Containers"* (`arXiv:2503.17191v2`).

## Main declarations

- `Papers.arxiv_2503_17191.CompatibleComposite.compOfDistrLaw_assoc_pos`: combined position
  associativity theorem for `compOfDistrLawPr`.

## Source correspondence

- `proofs/mnd-comp-assoc.tex`: `CompatibleComposite.compOfDistrLaw_assoc_pos`.
-/

public section

namespace Papers.arxiv_2503_17191

universe u uA₁ uB₁ uA₂ uB₂

namespace CompatibleComposite

private lemma heq_M_pr_same_shape {C : PFunctor.{uA₁, uB₁}} (M : MonadicContainer C)
    (s : C.A) {g₁ g₂ : C.B s → C.A} (hg : g₁ = g₂)
    {p₁ : C.B (M.σ s g₁)} {p₂ : C.B (M.σ s g₂)} (hp : p₁ ≍ p₂) :
    M.pr p₁ ≍ M.pr p₂ := by
  subst hg
  cases eq_of_heq hp
  exact HEq.rfl

private lemma sigmaS_nest_heq {C_S : PFunctor.{uA₁, uB₁}} (M_S : MonadicContainer C_S)
    {s : C_S.A} {f : C_S.B s → C_S.A}
    {G₁ G₂ : ∀ a : C_S.B s, C_S.B (f a) → C_S.A} (hG : ∀ a y, G₁ a y = G₂ a y)
    {a₁ a₂ : C_S.B s} (ha : a₁ = a₂)
    {bc₁ : C_S.B (M_S.σ (f a₁) (G₁ a₁))} {bc₂ : C_S.B (M_S.σ (f a₂) (G₂ a₂))}
    (hbc : bc₁ ≍ bc₂) :
    (M_S.pr bc₁).1 ≍ (M_S.pr bc₂).1 ∧ (M_S.pr bc₁).2 ≍ (M_S.pr bc₂).2 := by
  subst ha
  have hF : G₁ a₁ = G₂ a₁ := funext (hG a₁)
  have hpr := heq_M_pr M_S rfl (heq_of_eq hF) hbc
  exact ⟨compB_fst_heq rfl (heq_of_eq hF) hpr, compB_snd_heq rfl (heq_of_eq hF) hpr⟩

private lemma monadic_assoc_pos_of_heq {C : PFunctor.{uA₁, uB₁}} (M : MonadicContainer C)
    (s : C.A) (f : C.B s → C.A) (g : (Σ p : C.B s, C.B (f p)) → C.A)
    (q₁ : C.B (M.σ s (fun p ↦ M.σ (f p) (fun p' ↦ g ⟨p, p'⟩))))
    (q₂ : C.B (M.σ (M.σ s f) (g ∘ M.pr)))
    (hq : q₁ ≍ q₂) :
    (M.pr q₁).1 = (M.pr (M.pr q₂).1).1 ∧
      (M.pr (M.pr q₁).2).1 ≍ (M.pr (M.pr q₂).1).2 ∧
      (M.pr (M.pr q₁).2).2 ≍ (M.pr q₂).2 := by
  have hs := M.assoc_shape s f g
  have hq_eq : hs ▸ q₁ = q₂ := eq_of_heq ((MonadicContainer.eqRec_heq hs q₁).trans hq)
  subst hq_eq
  exact ⟨M.assoc_pos_1 q₁, M.assoc_pos_21 q₁, M.assoc_pos_22 q₁⟩

private lemma mul_S_pos_of_heq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (t₀ : C_T.A) (f₀ : C_T.B t₀ → C_T.A)
    (g₀ : (Σ z : C_T.B t₀, C_T.B (f₀ z)) → C_S.A)
    (c₁ : C_S.B (d.u₁ t₀ (fun z ↦ d.u₁ (f₀ z) (fun z' ↦ g₀ ⟨z, z'⟩))))
    (c₂ : C_S.B (d.u₁ (M_T.σ t₀ f₀) (g₀ ∘ M_T.pr)))
    (hc : c₁ ≍ c₂)
    (u₁ : C_T.B (M_T.σ (d.u₂ t₀ (fun z ↦ d.u₁ (f₀ z) (fun z' ↦ g₀ ⟨z, z'⟩)) c₁)
      (fun z ↦ d.u₂ (f₀ (d.v₁ c₁ z)) (fun z' ↦ g₀ ⟨d.v₁ c₁ z, z'⟩) (d.v₂ c₁ z))))
    (u₂ : C_T.B (d.u₂ (M_T.σ t₀ f₀) (g₀ ∘ M_T.pr) c₂))
    (hu : u₁ ≍ u₂) :
    (M_T.pr (d.v₁ c₂ u₂)).1 = d.v₁ c₁ (M_T.pr u₁).1 ∧
      (M_T.pr (d.v₁ c₂ u₂)).2 ≍ d.v₁ (d.v₂ c₁ (M_T.pr u₁).1) (M_T.pr u₁).2 ∧
      d.v₂ c₂ u₂ ≍ d.v₂ (d.v₂ c₁ (M_T.pr u₁).1) (M_T.pr u₁).2 := by
  have hc_eq : d.mul_S_s₁ t₀ f₀ g₀ ▸ c₂ = c₁ :=
    eq_of_heq ((MonadicContainer.eqRec_heq _ c₂).trans hc.symm)
  subst hc_eq
  have hu_eq : d.mul_S_s₂ t₀ f₀ g₀ c₂ ▸ u₂ = u₁ :=
    eq_of_heq ((MonadicContainer.eqRec_heq _ u₂).trans hu.symm)
  subst hu_eq
  exact ⟨d.mul_S_p₁ c₂ u₂, d.mul_S_p₂₁ c₂ u₂, d.mul_S_p₂₂ c₂ u₂⟩

private def step01_t₀ {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A)
    (y : C_S.B x.1)
    (b : C_S.B (d.u₁ (x.2 y) (fun z ↦ M_S.σ (f ⟨y, z⟩).1
      (fun y' ↦ d.u₁ ((f ⟨y, z⟩).2 y')
        (fun z' ↦ (g ⟨⟨y, z⟩, ⟨y', z'⟩⟩).1))))) : C_T.A :=
  d.u₂ (x.2 y)
    (fun z ↦ M_S.σ (f ⟨y, z⟩).1
      (fun y' ↦ d.u₁ ((f ⟨y, z⟩).2 y')
        (fun z' ↦ (g ⟨⟨y, z⟩, ⟨y', z'⟩⟩).1)))
    b

private def step01_f₀ {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A)
    (y : C_S.B x.1)
    (b : C_S.B (d.u₁ (x.2 y) (fun z ↦ M_S.σ (f ⟨y, z⟩).1
      (fun y' ↦ d.u₁ ((f ⟨y, z⟩).2 y')
        (fun z' ↦ (g ⟨⟨y, z⟩, ⟨y', z'⟩⟩).1)))))
    (q : C_T.B (step01_t₀ d x f g y b)) : C_T.A :=
  d.u₂ ((f ⟨y, d.v₁ b q⟩).2 (M_S.pr (d.v₂ b q)).1)
    (fun z' ↦ (g ⟨⟨y, d.v₁ b q⟩, ⟨(M_S.pr (d.v₂ b q)).1, z'⟩⟩).1)
    (M_S.pr (d.v₂ b q)).2

private def step01_g₀ {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A)
    (y : C_S.B x.1)
    (b : C_S.B (d.u₁ (x.2 y) (fun z ↦ M_S.σ (f ⟨y, z⟩).1
      (fun y' ↦ d.u₁ ((f ⟨y, z⟩).2 y')
        (fun z' ↦ (g ⟨⟨y, z⟩, ⟨y', z'⟩⟩).1)))))
    (qq' : Σ q : C_T.B (step01_t₀ d x f g y b),
      C_T.B (step01_f₀ d x f g y b q)) : C_T.A :=
  (g ⟨⟨y, d.v₁ b qq'.1⟩,
    ⟨(M_S.pr (d.v₂ b qq'.1)).1,
     d.v₁ (M_S.pr (d.v₂ b qq'.1)).2 qq'.2⟩⟩).2
    (d.v₂ (M_S.pr (d.v₂ b qq'.1)).2 qq'.2)

private lemma assocPos_step01_fiber {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A)
    (p₁ p₂ : C_S.B (M_S.σ x.1 (fun y ↦ d.u₁ (x.2 y) (fun z ↦
      M_S.σ (f ⟨y, z⟩).1 (fun y' ↦ d.u₁ ((f ⟨y, z⟩).2 y')
        (fun z' ↦ (g ⟨⟨y, z⟩, ⟨y', z'⟩⟩).1))))))
    (hp : p₁ = p₂)
    (q₁ : C_T.B (M_T.σ (step01_t₀ d x f g (M_S.pr p₁).1 (M_S.pr p₁).2)
      (fun q ↦ M_T.σ (step01_f₀ d x f g (M_S.pr p₁).1 (M_S.pr p₁).2 q)
        (fun q' ↦ step01_g₀ d x f g (M_S.pr p₁).1 (M_S.pr p₁).2 ⟨q, q'⟩))))
    (q₂ : C_T.B (M_T.σ
      (M_T.σ (step01_t₀ d x f g (M_S.pr p₂).1 (M_S.pr p₂).2)
        (step01_f₀ d x f g (M_S.pr p₂).1 (M_S.pr p₂).2))
      (step01_g₀ d x f g (M_S.pr p₂).1 (M_S.pr p₂).2 ∘ M_T.pr)))
    (hq : q₁ ≍ q₂) :
    (M_S.pr p₁).1 = (M_S.pr p₂).1 ∧
      (M_S.pr p₁).2 ≍ (M_S.pr p₂).2 ∧
      (M_T.pr q₁).1 ≍ (M_T.pr (M_T.pr q₂).1).1 ∧
      (M_T.pr (M_T.pr q₁).2).1 ≍ (M_T.pr (M_T.pr q₂).1).2 ∧
      (M_T.pr (M_T.pr q₁).2).2 ≍ (M_T.pr q₂).2 := by
  subst hp
  obtain ⟨hq1, hq21, hq22⟩ :=
    monadic_assoc_pos_of_heq M_T
      (step01_t₀ d x f g (M_S.pr p₁).1 (M_S.pr p₁).2)
      (step01_f₀ d x f g (M_S.pr p₁).1 (M_S.pr p₁).2)
      (step01_g₀ d x f g (M_S.pr p₁).1 (M_S.pr p₁).2) q₁ q₂ hq
  exact ⟨rfl, HEq.rfl, heq_of_eq hq1, hq21, hq22⟩

/-! ### Step 1 -> 2 fiber decomposition -/

private structure Step12Params {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T)
    (d : MonadicDistributiveLaw M_T M_S) (sS : C_S.A) where
  tS : C_S.B sS → C_T.A
  fT : ∀ y : C_S.B sS, C_T.B (tS y) → C_S.A
  gT : ∀ y : C_S.B sS, (Σ z : C_T.B (tS y), C_S.B (fT y z)) → C_S.A
  u₂Of : ∀ (y : C_S.B sS) (yz : Σ z : C_T.B (tS y), C_S.B (fT y z)),
    C_S.B (gT y yz) → C_T.A
  kT : ∀ (y : C_S.B sS) (yz : Σ z : C_T.B (tS y), C_S.B (fT y z))
    (w : C_S.B (gT y yz)), C_T.B (u₂Of y yz w) → C_T.A

private def Step12Params.p1Fiber {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) (y : C_S.B sS) : C_S.A :=
  d.u₁ (P.tS y) (fun z ↦ M_S.σ (P.fT y z) (fun y' ↦ P.gT y ⟨z, y'⟩))

private def Step12Params.p2Fiber {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) (y : C_S.B sS) : C_S.A :=
  M_S.σ (d.u₁ (P.tS y) (P.fT y))
    (fun y' ↦ d.u₁ (d.u₂ (P.tS y) (P.fT y) y') (fun z ↦
      P.gT y ⟨d.v₁ y' z, d.v₂ y' z⟩))

private def Step12Params.q1At {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) (a : C_S.B sS) (b : C_S.B (P.p1Fiber a)) : C_T.A :=
  M_T.σ
    (M_T.σ
      (d.u₂ (P.tS a) (fun z ↦ M_S.σ (P.fT a z) (fun y' ↦ P.gT a ⟨z, y'⟩)) b)
      (fun z ↦ P.u₂Of a ⟨d.v₁ b z, (M_S.pr (d.v₂ b z)).1⟩ (M_S.pr (d.v₂ b z)).2))
    (fun z ↦ P.kT a ⟨d.v₁ b (M_T.pr z).1, (M_S.pr (d.v₂ b (M_T.pr z).1)).1⟩
      (M_S.pr (d.v₂ b (M_T.pr z).1)).2 (M_T.pr z).2)

private def Step12Params.q2At {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) (a : C_S.B sS) (b : C_S.B (P.p2Fiber a)) : C_T.A :=
  M_T.σ
    (M_T.σ
      (d.u₂ (d.u₂ (P.tS a) (P.fT a) (M_S.pr b).1)
        (fun z ↦ P.gT a ⟨d.v₁ (M_S.pr b).1 z, d.v₂ (M_S.pr b).1 z⟩) (M_S.pr b).2)
      (fun z ↦ P.u₂Of a ⟨d.v₁ (M_S.pr b).1 (d.v₁ (M_S.pr b).2 z),
        d.v₂ (M_S.pr b).1 (d.v₁ (M_S.pr b).2 z)⟩ (d.v₂ (M_S.pr b).2 z)))
    (fun z ↦ P.kT a ⟨d.v₁ (M_S.pr b).1 (d.v₁ (M_S.pr b).2 (M_T.pr z).1),
      d.v₂ (M_S.pr b).1 (d.v₁ (M_S.pr b).2 (M_T.pr z).1)⟩
      (d.v₂ (M_S.pr b).2 (M_T.pr z).1) (M_T.pr z).2)

private def step12ParamsOf {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    Step12Params M_S M_T d x.1 where
  tS := x.2
  fT y z := (f ⟨y, z⟩).1
  gT y yz := d.u₁ ((f ⟨y, yz.1⟩).2 yz.2) (fun z' ↦ (g ⟨⟨y, yz.1⟩, ⟨yz.2, z'⟩⟩).1)
  u₂Of y yz w := d.u₂ ((f ⟨y, yz.1⟩).2 yz.2) (fun z' ↦ (g ⟨⟨y, yz.1⟩, ⟨yz.2, z'⟩⟩).1) w
  kT y yz w u := (g ⟨⟨y, yz.1⟩, ⟨yz.2, d.v₁ w u⟩⟩).2 (d.v₂ w u)

section

variable {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
variable {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}

private lemma Step12Params.pFiber_eq {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) (a : C_S.B sS) : P.p1Fiber a = P.p2Fiber a :=
  d.mul_T_s₁ (P.tS a) (P.fT a) (P.gT a)

private def Step12Params.castFiber {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) (a : C_S.B sS) (b : C_S.B (P.p1Fiber a)) :
    C_S.B (P.p2Fiber a) :=
  P.pFiber_eq a ▸ b

private abbrev Step12Params.q1Mid {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) (a₁ : C_S.B sS) (b₁ : C_S.B (P.p1Fiber a₁)) :
    C_T.B (d.u₂ (P.tS a₁) (fun z ↦ M_S.σ (P.fT a₁ z) (fun y' ↦ P.gT a₁ ⟨z, y'⟩)) b₁) →
      C_T.A :=
  fun z ↦ P.u₂Of a₁ ⟨d.v₁ b₁ z, (M_S.pr (d.v₂ b₁ z)).1⟩ (M_S.pr (d.v₂ b₁ z)).2

private abbrev Step12Params.q2Mid {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) (a₁ : C_S.B sS) (b₂ : C_S.B (P.p2Fiber a₁)) :
    C_T.B (d.u₂ (d.u₂ (P.tS a₁) (P.fT a₁) (M_S.pr b₂).1)
      (fun z ↦ P.gT a₁ ⟨d.v₁ (M_S.pr b₂).1 z, d.v₂ (M_S.pr b₂).1 z⟩) (M_S.pr b₂).2) →
      C_T.A :=
  fun z ↦ P.u₂Of a₁ ⟨d.v₁ (M_S.pr b₂).1 (d.v₁ (M_S.pr b₂).2 z),
    d.v₂ (M_S.pr b₂).1 (d.v₁ (M_S.pr b₂).2 z)⟩ (d.v₂ (M_S.pr b₂).2 z)

private lemma Step12Params.qMid_props {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) (a₁ : C_S.B sS) (b₁ : C_S.B (P.p1Fiber a₁)) :
    M_T.σ _ (P.q1Mid a₁ b₁) = M_T.σ _ (P.q2Mid a₁ (P.castFiber a₁ b₁)) ∧
      P.q1Mid a₁ b₁ ≍ P.q2Mid a₁ (P.castFiber a₁ b₁) := by
  let hs₂ := d.mul_T_s₂ (P.tS a₁) (P.fT a₁) (P.gT a₁) b₁
  have hfn : ∀ u₁ u₂, u₁ ≍ u₂ → P.q1Mid a₁ b₁ u₁ = P.q2Mid a₁ (P.castFiber a₁ b₁) u₂ := by
    intro u₁ u₂ hu
    have hu_eq : hs₂ ▸ u₁ = u₂ := eq_of_heq ((MonadicContainer.eqRec_heq hs₂ u₁).trans hu)
    subst hu_eq
    exact MonadicContainer.app_snd_eq_of_heq (P.u₂Of a₁)
      (Sigma.ext (d.mul_T_p₁ (f := P.fT a₁) (g := P.gT a₁) b₁ u₁).symm
        (d.mul_T_p₂₁ (f := P.fT a₁) (g := P.gT a₁) b₁ u₁).symm)
      (d.mul_T_p₂₂ (f := P.fT a₁) (g := P.gT a₁) b₁ u₁).symm
  exact ⟨sigmaT_eq_of_heq M_T hs₂ hfn,
    Function.hfunext (congrArg C_T.B hs₂) fun u₁ u₂ hu ↦ heq_of_eq (hfn u₁ u₂ hu)⟩

private lemma Step12Params.kT_eq_of_heq {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) (a₁ : C_S.B sS) (b₁ : C_S.B (P.p1Fiber a₁))
    (hinner_F : P.q1Mid a₁ b₁ ≍ P.q2Mid a₁ (P.castFiber a₁ b₁))
    {z₁ : C_T.B (M_T.σ _ (P.q1Mid a₁ b₁))}
    {z₂ : C_T.B (M_T.σ _ (P.q2Mid a₁ (P.castFiber a₁ b₁)))} (hz : z₁ ≍ z₂) :
    P.kT a₁ ⟨d.v₁ b₁ (M_T.pr z₁).1, (M_S.pr (d.v₂ b₁ (M_T.pr z₁).1)).1⟩
        (M_S.pr (d.v₂ b₁ (M_T.pr z₁).1)).2 (M_T.pr z₁).2 =
      P.kT a₁
        ⟨d.v₁ (M_S.pr (P.castFiber a₁ b₁)).1 (d.v₁ (M_S.pr (P.castFiber a₁ b₁)).2 (M_T.pr z₂).1),
         d.v₂ (M_S.pr (P.castFiber a₁ b₁)).1 (d.v₁ (M_S.pr (P.castFiber a₁ b₁)).2 (M_T.pr z₂).1)⟩
        (d.v₂ (M_S.pr (P.castFiber a₁ b₁)).2 (M_T.pr z₂).1) (M_T.pr z₂).2 := by
  let b₂' : C_S.B (P.p2Fiber a₁) := P.castFiber a₁ b₁
  let hs₂ := d.mul_T_s₂ (P.tS a₁) (P.fT a₁) (P.gT a₁) b₁
  have hpr_z := heq_M_pr M_T hs₂ hinner_F hz
  have hu_eq : hs₂ ▸ (M_T.pr z₁).1 = (M_T.pr z₂).1 :=
    eq_of_heq ((MonadicContainer.eqRec_heq hs₂ (M_T.pr z₁).1).trans
      (compB_fst_heq hs₂ hinner_F hpr_z))
  have hv1 : d.v₁ b₁ (M_T.pr z₁).1 =
      d.v₁ (M_S.pr b₂').1 (d.v₁ (M_S.pr b₂').2 (M_T.pr z₂).1) := by
    rw [← hu_eq]; exact (d.mul_T_p₁ (f := P.fT a₁) (g := P.gT a₁) b₁ (M_T.pr z₁).1).symm
  have hv2 : (M_S.pr (d.v₂ b₁ (M_T.pr z₁).1)).1 ≍
      d.v₂ (M_S.pr b₂').1 (d.v₁ (M_S.pr b₂').2 (M_T.pr z₂).1) := by
    rw [← hu_eq]; exact (d.mul_T_p₂₁ (f := P.fT a₁) (g := P.gT a₁) b₁ (M_T.pr z₁).1).symm
  have hv3 : (M_S.pr (d.v₂ b₁ (M_T.pr z₁).1)).2 ≍
      d.v₂ (M_S.pr b₂').2 (M_T.pr z₂).1 := by
    rw [← hu_eq]; exact (d.mul_T_p₂₂ (f := P.fT a₁) (g := P.gT a₁) b₁ (M_T.pr z₁).1).symm
  have ha :
      (⟨⟨d.v₁ b₁ (M_T.pr z₁).1, (M_S.pr (d.v₂ b₁ (M_T.pr z₁).1)).1⟩,
        (M_S.pr (d.v₂ b₁ (M_T.pr z₁).1)).2⟩ :
        Σ yz : (Σ z : C_T.B (P.tS a₁), C_S.B (P.fT a₁ z)), C_S.B (P.gT a₁ yz)) =
      ⟨⟨d.v₁ (M_S.pr b₂').1 (d.v₁ (M_S.pr b₂').2 (M_T.pr z₂).1),
        d.v₂ (M_S.pr b₂').1 (d.v₁ (M_S.pr b₂').2 (M_T.pr z₂).1)⟩,
       d.v₂ (M_S.pr b₂').2 (M_T.pr z₂).1⟩ :=
    Sigma.ext (Sigma.ext hv1 hv2) hv3
  exact MonadicContainer.app_snd_eq_of_heq
    (fun (yzw : Σ yz : (Σ z : C_T.B (P.tS a₁), C_S.B (P.fT a₁ z)), C_S.B (P.gT a₁ yz))
      (c : C_T.B (P.u₂Of a₁ yzw.1 yzw.2)) ↦ P.kT a₁ yzw.1 yzw.2 c)
    ha (compB_snd_heq hs₂ hinner_F hpr_z)

private lemma Step12Params.fiber_at {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) {a₁ a₂ : C_S.B sS} (ha : a₁ = a₂)
    (b₁ : C_S.B (P.p1Fiber a₁)) (b₂ : C_S.B (P.p2Fiber a₂)) (hb : b₁ ≍ b₂)
    (q₁ : C_T.B (P.q1At a₁ b₁)) (q₂ : C_T.B (P.q2At a₂ b₂)) (hq : q₁ ≍ q₂) :
    d.v₁ b₁ (M_T.pr (M_T.pr q₁).1).1 ≍
      d.v₁ (M_S.pr b₂).1 (d.v₁ (M_S.pr b₂).2 (M_T.pr (M_T.pr q₂).1).1) ∧
      (M_S.pr (d.v₂ b₁ (M_T.pr (M_T.pr q₁).1).1)).1 ≍
        d.v₂ (M_S.pr b₂).1 (d.v₁ (M_S.pr b₂).2 (M_T.pr (M_T.pr q₂).1).1) ∧
      (M_S.pr (d.v₂ b₁ (M_T.pr (M_T.pr q₁).1).1)).2 ≍
        d.v₂ (M_S.pr b₂).2 (M_T.pr (M_T.pr q₂).1).1 ∧
      (M_T.pr (M_T.pr q₁).1).2 ≍ (M_T.pr (M_T.pr q₂).1).2 ∧
      (M_T.pr q₁).2 ≍ (M_T.pr q₂).2 := by
  subst ha
  have hq_eq : P.castFiber a₁ b₁ = b₂ := eq_of_heq ((MonadicContainer.eqRec_heq _ b₁).trans hb)
  subst hq_eq
  let b₂' : C_S.B (P.p2Fiber a₁) := P.castFiber a₁ b₁
  let hs₂ := d.mul_T_s₂ (P.tS a₁) (P.fT a₁) (P.gT a₁) b₁
  obtain ⟨hinner_eq, hinner_F⟩ := P.qMid_props a₁ b₁
  let K₁ : C_T.B (M_T.σ _ (P.q1Mid a₁ b₁)) → C_T.A :=
    fun z ↦ P.kT a₁ ⟨d.v₁ b₁ (M_T.pr z).1, (M_S.pr (d.v₂ b₁ (M_T.pr z).1)).1⟩
      (M_S.pr (d.v₂ b₁ (M_T.pr z).1)).2 (M_T.pr z).2
  let K₂ : C_T.B (M_T.σ _ (P.q2Mid a₁ b₂')) → C_T.A :=
    fun z ↦ P.kT a₁ ⟨d.v₁ (M_S.pr b₂').1 (d.v₁ (M_S.pr b₂').2 (M_T.pr z).1),
      d.v₂ (M_S.pr b₂').1 (d.v₁ (M_S.pr b₂').2 (M_T.pr z).1)⟩
      (d.v₂ (M_S.pr b₂').2 (M_T.pr z).1) (M_T.pr z).2
  have houter_F : K₁ ≍ K₂ := Function.hfunext (congrArg C_T.B hinner_eq) fun _ _ hz ↦
    heq_of_eq (P.kT_eq_of_heq a₁ b₁ hinner_F hz)
  have hpr_r := heq_M_pr M_T hinner_eq houter_F hq
  have hr1 : (M_T.pr q₁).1 ≍ (M_T.pr q₂).1 := compB_fst_heq hinner_eq houter_F hpr_r
  have hr2 : (M_T.pr q₁).2 ≍ (M_T.pr q₂).2 := compB_snd_heq hinner_eq houter_F hpr_r
  have hpr_r1 := heq_M_pr M_T hs₂ hinner_F hr1
  have hu_eq : hs₂ ▸ (M_T.pr (M_T.pr q₁).1).1 = (M_T.pr (M_T.pr q₂).1).1 :=
    eq_of_heq ((MonadicContainer.eqRec_heq hs₂ _).trans (compB_fst_heq hs₂ hinner_F hpr_r1))
  have hv1 : d.v₁ b₁ (M_T.pr (M_T.pr q₁).1).1 =
      d.v₁ (M_S.pr b₂').1 (d.v₁ (M_S.pr b₂').2 (M_T.pr (M_T.pr q₂).1).1) := by
    rw [← hu_eq]; exact (d.mul_T_p₁ (f := P.fT a₁) (g := P.gT a₁) b₁ _).symm
  have hv2 : (M_S.pr (d.v₂ b₁ (M_T.pr (M_T.pr q₁).1).1)).1 ≍
      d.v₂ (M_S.pr b₂').1 (d.v₁ (M_S.pr b₂').2 (M_T.pr (M_T.pr q₂).1).1) := by
    rw [← hu_eq]; exact (d.mul_T_p₂₁ (f := P.fT a₁) (g := P.gT a₁) b₁ _).symm
  have hv3 : (M_S.pr (d.v₂ b₁ (M_T.pr (M_T.pr q₁).1).1)).2 ≍
      d.v₂ (M_S.pr b₂').2 (M_T.pr (M_T.pr q₂).1).1 := by
    rw [← hu_eq]; exact (d.mul_T_p₂₂ (f := P.fT a₁) (g := P.gT a₁) b₁ _).symm
  exact ⟨heq_of_eq hv1, hv2, hv3, compB_snd_heq hs₂ hinner_F hpr_r1, hr2⟩

end

private lemma Step12Params.fiber {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS)
    (p₁ : C_S.B (M_S.σ sS P.p1Fiber)) (p₂ : C_S.B (M_S.σ sS P.p2Fiber)) (hp : p₁ ≍ p₂)
    (q₁ : C_T.B (P.q1At (M_S.pr p₁).1 (M_S.pr p₁).2))
    (q₂ : C_T.B (P.q2At (M_S.pr p₂).1 (M_S.pr p₂).2))
    (hq : q₁ ≍ q₂) :
    (M_S.pr p₁).1 = (M_S.pr p₂).1 ∧
      d.v₁ (M_S.pr p₁).2 (M_T.pr (M_T.pr q₁).1).1 ≍
        d.v₁ (M_S.pr (M_S.pr p₂).2).1
          (d.v₁ (M_S.pr (M_S.pr p₂).2).2 (M_T.pr (M_T.pr q₂).1).1) ∧
      (M_S.pr (d.v₂ (M_S.pr p₁).2 (M_T.pr (M_T.pr q₁).1).1)).1 ≍
        d.v₂ (M_S.pr (M_S.pr p₂).2).1
          (d.v₁ (M_S.pr (M_S.pr p₂).2).2 (M_T.pr (M_T.pr q₂).1).1) ∧
      (M_S.pr (d.v₂ (M_S.pr p₁).2 (M_T.pr (M_T.pr q₁).1).1)).2 ≍
        d.v₂ (M_S.pr (M_S.pr p₂).2).2 (M_T.pr (M_T.pr q₂).1).1 ∧
      (M_T.pr (M_T.pr q₁).1).2 ≍ (M_T.pr (M_T.pr q₂).1).2 ∧
      (M_T.pr q₁).2 ≍ (M_T.pr q₂).2 := by
  have hF : P.p1Fiber = P.p2Fiber := funext fun y ↦ d.mul_T_s₁ (P.tS y) (P.fT y) (P.gT y)
  have hpr := heq_M_pr M_S rfl (heq_of_eq hF) hp
  have h1 : (M_S.pr p₁).1 = (M_S.pr p₂).1 := sigma_B_fst_eq_of_heq hF hpr
  have h2 : (M_S.pr p₁).2 ≍ (M_S.pr p₂).2 := sigma_B_snd_heq_of_heq hF hpr
  exact ⟨h1, @Step12Params.fiber_at _ _ _ _ d sS P
    (M_S.pr p₁).1 (M_S.pr p₂).1 h1 (M_S.pr p₁).2 (M_S.pr p₂).2 h2 q₁ q₂ hq⟩

/-! ### Step 2 -> 3 fiber decomposition -/

private structure Step23Params {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T)
    (d : MonadicDistributiveLaw M_T M_S) (sS : C_S.A) where
  tS : C_S.B sS → C_T.A
  f₁ : ∀ y : C_S.B sS, C_T.B (tS y) → C_S.A
  f₀ : ∀ (y : C_S.B sS) (y' : C_S.B (d.u₁ (tS y) (f₁ y))),
    C_T.B (d.u₂ (tS y) (f₁ y) y') → C_T.A
  g₀ : ∀ (y : C_S.B sS) (y' : C_S.B (d.u₁ (tS y) (f₁ y))),
    (Σ z : C_T.B (d.u₂ (tS y) (f₁ y) y'), C_T.B (f₀ y y' z)) → C_S.A
  h₀ : ∀ (y : C_S.B sS) (y' : C_S.B (d.u₁ (tS y) (f₁ y)))
    (zz' : Σ z : C_T.B (d.u₂ (tS y) (f₁ y) y'), C_T.B (f₀ y y' z)),
    C_S.B (g₀ y y' zz') → C_T.A

private def Step23Params.p2Inner {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS) (a : C_S.B sS) (b : C_S.B (d.u₁ (P.tS a) (P.f₁ a))) : C_S.A :=
  d.u₁ (d.u₂ (P.tS a) (P.f₁ a) b) (fun z ↦ d.u₁ (P.f₀ a b z) (fun z' ↦ P.g₀ a b ⟨z, z'⟩))

private def Step23Params.p3Inner {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS) (a : C_S.B sS) (b : C_S.B (d.u₁ (P.tS a) (P.f₁ a))) : C_S.A :=
  d.u₁ (M_T.σ (d.u₂ (P.tS a) (P.f₁ a) b) (P.f₀ a b)) (P.g₀ a b ∘ M_T.pr)

private def Step23Params.p2Fiber {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS) (y : C_S.B sS) : C_S.A :=
  M_S.σ (d.u₁ (P.tS y) (P.f₁ y)) (P.p2Inner y)

private def Step23Params.p3Fiber {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS) (y : C_S.B sS) : C_S.A :=
  M_S.σ (d.u₁ (P.tS y) (P.f₁ y)) (P.p3Inner y)

private def Step23Params.q2At {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS)
    (a : C_S.B sS) (b : C_S.B (d.u₁ (P.tS a) (P.f₁ a))) (c : C_S.B (P.p2Inner a b)) : C_T.A :=
  M_T.σ
    (M_T.σ
      (d.u₂ (d.u₂ (P.tS a) (P.f₁ a) b)
        (fun z ↦ d.u₁ (P.f₀ a b z) (fun z' ↦ P.g₀ a b ⟨z, z'⟩)) c)
      (fun z ↦ d.u₂ (P.f₀ a b (d.v₁ c z))
        (fun z' ↦ P.g₀ a b ⟨d.v₁ c z, z'⟩) (d.v₂ c z)))
    (fun z ↦ P.h₀ a b
      ⟨d.v₁ c (M_T.pr z).1, d.v₁ (d.v₂ c (M_T.pr z).1) (M_T.pr z).2⟩
      (d.v₂ (d.v₂ c (M_T.pr z).1) (M_T.pr z).2))

private def Step23Params.q3At {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS)
    (a : C_S.B sS) (b : C_S.B (d.u₁ (P.tS a) (P.f₁ a))) (c : C_S.B (P.p3Inner a b)) : C_T.A :=
  M_T.σ
    (d.u₂ (M_T.σ (d.u₂ (P.tS a) (P.f₁ a) b) (P.f₀ a b)) (P.g₀ a b ∘ M_T.pr) c)
    (fun z ↦ P.h₀ a b (M_T.pr (d.v₁ c z)) (d.v₂ c z))

private def step23ParamsOf {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    Step23Params M_S M_T d x.1 where
  tS := x.2
  f₁ y z := (f ⟨y, z⟩).1
  f₀ y y' z := (f ⟨y, d.v₁ y' z⟩).2 (d.v₂ y' z)
  g₀ y y' zz' := (g ⟨⟨y, d.v₁ y' zz'.1⟩, ⟨d.v₂ y' zz'.1, zz'.2⟩⟩).1
  h₀ y y' zz' w := (g ⟨⟨y, d.v₁ y' zz'.1⟩, ⟨d.v₂ y' zz'.1, zz'.2⟩⟩).2 w

private lemma Step23Params.fiber_inner {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS)
    {a₁ a₂ : C_S.B sS} (ha : a₁ = a₂)
    {b₁ : C_S.B (d.u₁ (P.tS a₁) (P.f₁ a₁))} {b₂ : C_S.B (d.u₁ (P.tS a₂) (P.f₁ a₂))}
    (hb : b₁ ≍ b₂)
    (c₁ : C_S.B (P.p2Inner a₁ b₁)) (c₂ : C_S.B (P.p3Inner a₂ b₂)) (hc : c₁ ≍ c₂)
    (q₂ : C_T.B (P.q2At a₁ b₁ c₁)) (q₃ : C_T.B (P.q3At a₂ b₂ c₂)) (hq : q₂ ≍ q₃) :
    (M_T.pr (d.v₁ c₂ (M_T.pr q₃).1)).1 ≍ d.v₁ c₁ (M_T.pr (M_T.pr q₂).1).1 ∧
      (M_T.pr (d.v₁ c₂ (M_T.pr q₃).1)).2 ≍
        d.v₁ (d.v₂ c₁ (M_T.pr (M_T.pr q₂).1).1) (M_T.pr (M_T.pr q₂).1).2 ∧
      d.v₂ c₂ (M_T.pr q₃).1 ≍
        d.v₂ (d.v₂ c₁ (M_T.pr (M_T.pr q₂).1).1) (M_T.pr (M_T.pr q₂).1).2 ∧
      (M_T.pr q₂).2 ≍ (M_T.pr q₃).2 := by
  subst ha
  cases eq_of_heq hb
  dsimp only [Step23Params.p2Inner, Step23Params.p3Inner] at c₁ c₂ q₂ q₃ hc ⊢
  let t₀ := d.u₂ (P.tS a₁) (P.f₁ a₁) b₁
  let hms := d.mul_S_s₁ t₀ (P.f₀ a₁ b₁) (P.g₀ a₁ b₁)
  have hq_eq : hms ▸ c₂ = c₁ :=
    eq_of_heq ((MonadicContainer.eqRec_heq _ c₂).trans hc.symm)
  subst hq_eq
  let hs_aux := assocStep23_shape_aux d t₀ (P.f₀ a₁ b₁) (P.g₀ a₁ b₁) c₂
  have hf_aux :
      (fun z ↦ P.h₀ a₁ b₁
        ⟨d.v₁ (hms ▸ c₂) (M_T.pr z).1,
         d.v₁ (d.v₂ (hms ▸ c₂) (M_T.pr z).1) (M_T.pr z).2⟩
        (d.v₂ (d.v₂ (hms ▸ c₂) (M_T.pr z).1) (M_T.pr z).2)) ≍
      (fun z ↦ P.h₀ a₁ b₁ (M_T.pr (d.v₁ c₂ z)) (d.v₂ c₂ z)) :=
    Function.hfunext (congrArg C_T.B hs_aux) fun z₂ z₃ hz ↦
      heq_of_eq (by
        have h := assocStep23_fiber_aux d t₀ (P.f₀ a₁ b₁) (P.g₀ a₁ b₁)
          (fun zzw ↦ P.h₀ a₁ b₁ zzw.1 zzw.2) c₂ z₂ z₃ hz
        dsimp only at h
        exact h)
  have hmt : M_T.pr q₂ ≍ M_T.pr q₃ :=
    heq_M_pr M_T hs_aux hf_aux hq
  have h23_q1 : (M_T.pr q₂).1 ≍ (M_T.pr q₃).1 :=
    compB_fst_heq hs_aux hf_aux hmt
  have h23_q2 : (M_T.pr q₂).2 ≍ (M_T.pr q₃).2 :=
    compB_snd_heq hs_aux hf_aux hmt
  obtain ⟨hp1, hp21, hp22⟩ := mul_S_pos_of_heq d t₀ (P.f₀ a₁ b₁) (P.g₀ a₁ b₁)
    (hms ▸ c₂) c₂ hc (M_T.pr q₂).1 (M_T.pr q₃).1 h23_q1
  exact ⟨heq_of_eq hp1, hp21, hp22, h23_q2⟩

private lemma Step23Params.fiber_at {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS)
    {a₁ a₂ : C_S.B sS} (ha : a₁ = a₂)
    (bc₂ : C_S.B (P.p2Fiber a₁)) (bc₃ : C_S.B (P.p3Fiber a₂)) (hbc : bc₂ ≍ bc₃)
    (q₂ : C_T.B (P.q2At a₁ (M_S.pr bc₂).1 (M_S.pr bc₂).2))
    (q₃ : C_T.B (P.q3At a₂ (M_S.pr bc₃).1 (M_S.pr bc₃).2))
    (hq : q₂ ≍ q₃) :
    (M_S.pr bc₂).1 ≍ (M_S.pr bc₃).1 ∧
      (M_T.pr (d.v₁ (M_S.pr bc₃).2 (M_T.pr q₃).1)).1 ≍
        d.v₁ (M_S.pr bc₂).2 (M_T.pr (M_T.pr q₂).1).1 ∧
      (M_T.pr (d.v₁ (M_S.pr bc₃).2 (M_T.pr q₃).1)).2 ≍
        d.v₁ (d.v₂ (M_S.pr bc₂).2 (M_T.pr (M_T.pr q₂).1).1) (M_T.pr (M_T.pr q₂).1).2 ∧
      d.v₂ (M_S.pr bc₃).2 (M_T.pr q₃).1 ≍
        d.v₂ (d.v₂ (M_S.pr bc₂).2 (M_T.pr (M_T.pr q₂).1).1) (M_T.pr (M_T.pr q₂).1).2 ∧
      (M_T.pr q₂).2 ≍ (M_T.pr q₃).2 := by
  subst ha
  have hF_in : P.p2Inner a₁ = P.p3Inner a₁ := funext fun y' ↦
    (d.mul_S_s₁ (d.u₂ (P.tS a₁) (P.f₁ a₁) y') (P.f₀ a₁ y') (P.g₀ a₁ y')).symm
  have hpr2 := heq_M_pr M_S rfl (heq_of_eq hF_in) hbc
  have hb : (M_S.pr bc₂).1 = (M_S.pr bc₃).1 := sigma_B_fst_eq_of_heq hF_in hpr2
  have hc : (M_S.pr bc₂).2 ≍ (M_S.pr bc₃).2 := sigma_B_snd_heq_of_heq hF_in hpr2
  exact ⟨heq_of_eq hb, @Step23Params.fiber_inner _ _ _ _ d sS P a₁ a₁ rfl
    (M_S.pr bc₂).1 (M_S.pr bc₃).1 (heq_of_eq hb) (M_S.pr bc₂).2 (M_S.pr bc₃).2 hc q₂ q₃ hq⟩

private lemma Step23Params.fiber {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS)
    (p₂ : C_S.B (M_S.σ sS P.p2Fiber)) (p₃ : C_S.B (M_S.σ sS P.p3Fiber)) (hp : p₂ ≍ p₃)
    (q₂ : C_T.B (P.q2At (M_S.pr p₂).1 (M_S.pr (M_S.pr p₂).2).1 (M_S.pr (M_S.pr p₂).2).2))
    (q₃ : C_T.B (P.q3At (M_S.pr p₃).1 (M_S.pr (M_S.pr p₃).2).1 (M_S.pr (M_S.pr p₃).2).2))
    (hq : q₂ ≍ q₃) :
    (M_S.pr p₂).1 = (M_S.pr p₃).1 ∧
      (M_S.pr (M_S.pr p₂).2).1 ≍ (M_S.pr (M_S.pr p₃).2).1 ∧
      (M_T.pr (d.v₁ (M_S.pr (M_S.pr p₃).2).2 (M_T.pr q₃).1)).1 ≍
        d.v₁ (M_S.pr (M_S.pr p₂).2).2 (M_T.pr (M_T.pr q₂).1).1 ∧
      (M_T.pr (d.v₁ (M_S.pr (M_S.pr p₃).2).2 (M_T.pr q₃).1)).2 ≍
        d.v₁ (d.v₂ (M_S.pr (M_S.pr p₂).2).2 (M_T.pr (M_T.pr q₂).1).1) (M_T.pr (M_T.pr q₂).1).2 ∧
      d.v₂ (M_S.pr (M_S.pr p₃).2).2 (M_T.pr q₃).1 ≍
        d.v₂ (d.v₂ (M_S.pr (M_S.pr p₂).2).2 (M_T.pr (M_T.pr q₂).1).1) (M_T.pr (M_T.pr q₂).1).2 ∧
      (M_T.pr q₂).2 ≍ (M_T.pr q₃).2 := by
  have hF_out : P.p2Fiber = P.p3Fiber := funext fun y ↦
    congrArg (M_S.σ (d.u₁ (P.tS y) (P.f₁ y)))
      (funext fun y' ↦ (d.mul_S_s₁ (d.u₂ (P.tS y) (P.f₁ y) y') (P.f₀ y y') (P.g₀ y y')).symm)
  have hpr := heq_M_pr M_S rfl (heq_of_eq hF_out) hp
  have h1 : (M_S.pr p₂).1 = (M_S.pr p₃).1 := sigma_B_fst_eq_of_heq hF_out hpr
  have h2 : (M_S.pr p₂).2 ≍ (M_S.pr p₃).2 := sigma_B_snd_heq_of_heq hF_out hpr
  exact ⟨h1, @Step23Params.fiber_at _ _ _ _ d sS P
    (M_S.pr p₂).1 (M_S.pr p₃).1 h1 (M_S.pr p₂).2 (M_S.pr p₃).2 h2 q₂ q₃ hq⟩

/-! ### Step 3 -> 4 fiber decomposition and congruence -/

private structure Step34Params {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T) (s : C_S.A) where
  fS : C_S.B s → C_S.A
  gS : (Σ y : C_S.B s, C_S.B (fS y)) → C_S.A
  u_body : ∀ (a : C_S.B s) (b : C_S.B (fS a)) (_c : C_S.B (gS ⟨a, b⟩)), C_T.A
  g_body : ∀ (a : C_S.B s) (b : C_S.B (fS a)) (c : C_S.B (gS ⟨a, b⟩)),
    C_T.B (u_body a b c) → C_T.A

private def Step34Params.qAt {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T} {s : C_S.A}
    (P : Step34Params M_S M_T s)
    (a : C_S.B s) (b : C_S.B (P.fS a)) (c : C_S.B (P.gS ⟨a, b⟩)) : C_T.A :=
  M_T.σ (P.u_body a b c) (P.g_body a b c)

private def step34ParamsOf {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    Step34Params M_S M_T x.1 where
  fS y := d.u₁ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1)
  gS yz := d.u₁ (M_T.σ (d.u₂ (x.2 yz.1) (fun z ↦ (f ⟨yz.1, z⟩).1) yz.2)
    (fun z ↦ (f ⟨yz.1, d.v₁ yz.2 z⟩).2 (d.v₂ yz.2 z)))
    (fun z ↦ (g ⟨⟨yz.1, d.v₁ yz.2 (M_T.pr z).1⟩, ⟨d.v₂ yz.2 (M_T.pr z).1, (M_T.pr z).2⟩⟩).1)
  u_body a b c := d.u₂
    (M_T.σ (d.u₂ (x.2 a) (fun z ↦ (f ⟨a, z⟩).1) b)
      (fun z ↦ (f ⟨a, d.v₁ b z⟩).2 (d.v₂ b z)))
    (fun z ↦ (g ⟨⟨a, d.v₁ b (M_T.pr z).1⟩, ⟨d.v₂ b (M_T.pr z).1, (M_T.pr z).2⟩⟩).1)
    c
  g_body a b c z := (g ⟨⟨a, d.v₁ b (M_T.pr (d.v₁ c z)).1⟩,
    ⟨d.v₂ b (M_T.pr (d.v₁ c z)).1, (M_T.pr (d.v₁ c z)).2⟩⟩).2 (d.v₂ c z)

private lemma Step34Params.fiber_at {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T} {s : C_S.A}
    (P : Step34Params M_S M_T s)
    {a₁ a₂ : C_S.B s} (ha : a₁ = a₂)
    {b₁ : C_S.B (P.fS a₁)} {b₂ : C_S.B (P.fS a₂)} (hb : b₁ ≍ b₂)
    {c₁ : C_S.B (P.gS ⟨a₁, b₁⟩)} {c₂ : C_S.B (P.gS ⟨a₂, b₂⟩)} (hc : c₁ ≍ c₂)
    (q₃ : C_T.B (P.qAt a₁ b₁ c₁)) (q₄ : C_T.B (P.qAt a₂ b₂ c₂)) (hq : q₃ ≍ q₄) :
    (M_T.pr q₃).1 ≍ (M_T.pr q₄).1 ∧ (M_T.pr q₃).2 ≍ (M_T.pr q₄).2 := by
  subst ha
  cases eq_of_heq hb
  cases eq_of_heq hc
  cases eq_of_heq hq
  exact ⟨HEq.rfl, HEq.rfl⟩

private lemma Step34Params.fiber {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T} {s : C_S.A}
    (P : Step34Params M_S M_T s)
    (p₃ : C_S.B (M_S.σ s (fun y ↦ M_S.σ (P.fS y) (fun y' ↦ P.gS ⟨y, y'⟩))))
    (p₄ : C_S.B (M_S.σ (M_S.σ s P.fS) (P.gS ∘ M_S.pr)))
    (hp : p₃ ≍ p₄)
    (q₃ : C_T.B (P.qAt (M_S.pr p₃).1 (M_S.pr (M_S.pr p₃).2).1 (M_S.pr (M_S.pr p₃).2).2))
    (q₄ : C_T.B (P.qAt (M_S.pr (M_S.pr p₄).1).1 (M_S.pr (M_S.pr p₄).1).2 (M_S.pr p₄).2))
    (hq : q₃ ≍ q₄) :
    (M_S.pr p₃).1 = (M_S.pr (M_S.pr p₄).1).1 ∧
      (M_S.pr (M_S.pr p₃).2).1 ≍ (M_S.pr (M_S.pr p₄).1).2 ∧
      (M_S.pr (M_S.pr p₃).2).2 ≍ (M_S.pr p₄).2 ∧
      (M_T.pr q₃).1 ≍ (M_T.pr q₄).1 ∧
      (M_T.pr q₃).2 ≍ (M_T.pr q₄).2 := by
  obtain ⟨h1, h21, h22⟩ := monadic_assoc_pos_of_heq M_S s P.fS P.gS p₃ p₄ hp
  obtain ⟨hq1, hq2⟩ := @Step34Params.fiber_at _ _ _ _ s P
    (M_S.pr p₃).1 (M_S.pr (M_S.pr p₄).1).1 h1
    (M_S.pr (M_S.pr p₃).2).1 (M_S.pr (M_S.pr p₄).1).2 h21
    (M_S.pr (M_S.pr p₃).2).2 (M_S.pr p₄).2 h22 q₃ q₄ hq
  exact ⟨h1, h21, h22, hq1, hq2⟩

/-! ### Coordinate records, shape equalities, and triple bridges across Steps 0 -> 4 -/

private structure AssocTriple {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) where
  p : (C_S.comp C_T).B x
  m : (C_S.comp C_T).B (f p)
  l : (C_S.comp C_T).B (g ⟨p, m⟩)

private def triple0 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    (r₀ : (C_S.comp C_T).B
      (compOfDistrLawSigma d x (fun pq ↦ compOfDistrLawSigma d (f pq) (fun pq' ↦ g ⟨pq, pq'⟩)))) :
    AssocTriple x f g where
  p := (compOfDistrLawPr d r₀).1
  m := (compOfDistrLawPr d (compOfDistrLawPr d r₀).2).1
  l := (compOfDistrLawPr d (compOfDistrLawPr d r₀).2).2

private def triple4 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    (r₄ : (C_S.comp C_T).B
      (compOfDistrLawSigma d (compOfDistrLawSigma d x f) (g ∘ compOfDistrLawPr d))) :
    AssocTriple x f g where
  p := (compOfDistrLawPr d (compOfDistrLawPr d r₄).1).1
  m := (compOfDistrLawPr d (compOfDistrLawPr d r₄).1).2
  l := (compOfDistrLawPr d r₄).2

private structure Step12Coords {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) where
  a : C_S.B sS
  z : C_T.B (P.tS a)
  y' : C_S.B (P.fT a z)
  w : C_S.B (P.gT a ⟨z, y'⟩)
  u : C_T.B (P.u₂Of a ⟨z, y'⟩ w)
  v : C_T.B (P.kT a ⟨z, y'⟩ w u)

private lemma Step12Coords.ext {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    {P : Step12Params M_S M_T d sS} {c₁ c₂ : Step12Coords P}
    (ha : c₁.a = c₂.a) (hz : c₁.z ≍ c₂.z) (hy : c₁.y' ≍ c₂.y')
    (hw : c₁.w ≍ c₂.w) (hu : c₁.u ≍ c₂.u) (hv : c₁.v ≍ c₂.v) : c₁ = c₂ := by
  cases c₁; cases c₂; dsimp at ha hz hy hw hu hv
  subst ha; cases eq_of_heq hz; cases eq_of_heq hy
  cases eq_of_heq hw; cases eq_of_heq hu; cases eq_of_heq hv; rfl

private def Step12Params.coords1 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS)
    (p₁ : C_S.B (M_S.σ sS P.p1Fiber))
    (q₁ : C_T.B (P.q1At (M_S.pr p₁).1 (M_S.pr p₁).2)) : Step12Coords P where
  a := (M_S.pr p₁).1
  z := d.v₁ (M_S.pr p₁).2 (M_T.pr (M_T.pr q₁).1).1
  y' := (M_S.pr (d.v₂ (M_S.pr p₁).2 (M_T.pr (M_T.pr q₁).1).1)).1
  w := (M_S.pr (d.v₂ (M_S.pr p₁).2 (M_T.pr (M_T.pr q₁).1).1)).2
  u := (M_T.pr (M_T.pr q₁).1).2
  v := (M_T.pr q₁).2

private def Step12Params.coords2 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS)
    (p₂ : C_S.B (M_S.σ sS P.p2Fiber))
    (q₂ : C_T.B (P.q2At (M_S.pr p₂).1 (M_S.pr p₂).2)) : Step12Coords P where
  a := (M_S.pr p₂).1
  z := d.v₁ (M_S.pr (M_S.pr p₂).2).1 (d.v₁ (M_S.pr (M_S.pr p₂).2).2 (M_T.pr (M_T.pr q₂).1).1)
  y' := d.v₂ (M_S.pr (M_S.pr p₂).2).1 (d.v₁ (M_S.pr (M_S.pr p₂).2).2 (M_T.pr (M_T.pr q₂).1).1)
  w := d.v₂ (M_S.pr (M_S.pr p₂).2).2 (M_T.pr (M_T.pr q₂).1).1
  u := (M_T.pr (M_T.pr q₂).1).2
  v := (M_T.pr q₂).2

private lemma Step12Params.coords_eq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS)
    (p₁ : C_S.B (M_S.σ sS P.p1Fiber)) (p₂ : C_S.B (M_S.σ sS P.p2Fiber)) (hp : p₁ ≍ p₂)
    (q₁ : C_T.B (P.q1At (M_S.pr p₁).1 (M_S.pr p₁).2))
    (q₂ : C_T.B (P.q2At (M_S.pr p₂).1 (M_S.pr p₂).2)) (hq : q₁ ≍ q₂) :
    P.coords1 p₁ q₁ = P.coords2 p₂ q₂ := by
  have h := P.fiber p₁ p₂ hp q₁ q₂ hq
  exact Step12Coords.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

private def Step12Params.shape1 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) : (C_S.comp C_T).A :=
  ⟨M_S.σ sS P.p1Fiber, fun p ↦ P.q1At (M_S.pr p).1 (M_S.pr p).2⟩

private def Step12Params.shape2 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) : (C_S.comp C_T).A :=
  ⟨M_S.σ sS P.p2Fiber, fun p ↦ P.q2At (M_S.pr p).1 (M_S.pr p).2⟩

private lemma Step12Params.q1At_eq_q2At {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) {a₁ a₂ : C_S.B sS} (ha : a₁ = a₂)
    {b₁ : C_S.B (P.p1Fiber a₁)} {b₂ : C_S.B (P.p2Fiber a₂)} (hb : b₁ ≍ b₂) :
    P.q1At a₁ b₁ = P.q2At a₂ b₂ := by
  subst ha
  have hq_eq : P.castFiber a₁ b₁ = b₂ := eq_of_heq ((MonadicContainer.eqRec_heq _ b₁).trans hb)
  subst hq_eq
  obtain ⟨hinner_eq, hinner_F⟩ := P.qMid_props a₁ b₁
  exact sigmaT_eq_of_heq M_T hinner_eq fun _ _ hz ↦ P.kT_eq_of_heq a₁ b₁ hinner_F hz

private lemma Step12Params.shape_eq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step12Params M_S M_T d sS) : P.shape1 = P.shape2 := by
  have hF : P.p1Fiber = P.p2Fiber := funext fun y ↦ d.mul_T_s₁ (P.tS y) (P.fT y) (P.gT y)
  refine compA_eq_of_heq (congrArg (M_S.σ sS) hF) fun p₁ p₂ hp ↦ ?_
  have hpr := heq_M_pr M_S rfl (heq_of_eq hF) hp
  exact P.q1At_eq_q2At (sigma_B_fst_eq_of_heq hF hpr) (sigma_B_snd_heq_of_heq hF hpr)

private structure Step23Coords {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS) where
  a : C_S.B sS
  b' : C_S.B (d.u₁ (P.tS a) (P.f₁ a))
  q_in : C_T.B (d.u₂ (P.tS a) (P.f₁ a) b')
  u : C_T.B (P.f₀ a b' q_in)
  c_out : C_S.B (P.g₀ a b' ⟨q_in, u⟩)
  v : C_T.B (P.h₀ a b' ⟨q_in, u⟩ c_out)

private lemma Step23Coords.ext {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    {P : Step23Params M_S M_T d sS} {c₁ c₂ : Step23Coords P}
    (ha : c₁.a = c₂.a) (hb : c₁.b' ≍ c₂.b') (hq : c₁.q_in ≍ c₂.q_in)
    (hu : c₁.u ≍ c₂.u) (hc : c₁.c_out ≍ c₂.c_out) (hv : c₁.v ≍ c₂.v) : c₁ = c₂ := by
  cases c₁; cases c₂; dsimp at ha hb hq hu hc hv
  subst ha; cases eq_of_heq hb; cases eq_of_heq hq
  cases eq_of_heq hu; cases eq_of_heq hc; cases eq_of_heq hv; rfl

private def Step23Params.coords2 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS)
    (p₂ : C_S.B (M_S.σ sS P.p2Fiber))
    (q₂ : C_T.B (P.q2At (M_S.pr p₂).1 (M_S.pr (M_S.pr p₂).2).1 (M_S.pr (M_S.pr p₂).2).2)) :
    Step23Coords P where
  a := (M_S.pr p₂).1
  b' := (M_S.pr (M_S.pr p₂).2).1
  q_in := d.v₁ (M_S.pr (M_S.pr p₂).2).2 (M_T.pr (M_T.pr q₂).1).1
  u := d.v₁ (d.v₂ (M_S.pr (M_S.pr p₂).2).2 (M_T.pr (M_T.pr q₂).1).1) (M_T.pr (M_T.pr q₂).1).2
  c_out := d.v₂ (d.v₂ (M_S.pr (M_S.pr p₂).2).2 (M_T.pr (M_T.pr q₂).1).1) (M_T.pr (M_T.pr q₂).1).2
  v := (M_T.pr q₂).2

private def Step23Params.coords3 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS)
    (p₃ : C_S.B (M_S.σ sS P.p3Fiber))
    (q₃ : C_T.B (P.q3At (M_S.pr p₃).1 (M_S.pr (M_S.pr p₃).2).1 (M_S.pr (M_S.pr p₃).2).2)) :
    Step23Coords P where
  a := (M_S.pr p₃).1
  b' := (M_S.pr (M_S.pr p₃).2).1
  q_in := (M_T.pr (d.v₁ (M_S.pr (M_S.pr p₃).2).2 (M_T.pr q₃).1)).1
  u := (M_T.pr (d.v₁ (M_S.pr (M_S.pr p₃).2).2 (M_T.pr q₃).1)).2
  c_out := d.v₂ (M_S.pr (M_S.pr p₃).2).2 (M_T.pr q₃).1
  v := (M_T.pr q₃).2

private lemma Step23Params.coords_eq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS)
    (p₂ : C_S.B (M_S.σ sS P.p2Fiber)) (p₃ : C_S.B (M_S.σ sS P.p3Fiber)) (hp : p₂ ≍ p₃)
    (q₂ : C_T.B (P.q2At (M_S.pr p₂).1 (M_S.pr (M_S.pr p₂).2).1 (M_S.pr (M_S.pr p₂).2).2))
    (q₃ : C_T.B (P.q3At (M_S.pr p₃).1 (M_S.pr (M_S.pr p₃).2).1 (M_S.pr (M_S.pr p₃).2).2))
    (hq : q₂ ≍ q₃) :
    P.coords2 p₂ q₂ = P.coords3 p₃ q₃ := by
  have h := P.fiber p₂ p₃ hp q₂ q₃ hq
  exact Step23Coords.ext h.1 h.2.1 h.2.2.1.symm h.2.2.2.1.symm h.2.2.2.2.1.symm h.2.2.2.2.2

private def Step23Params.shape2 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS) : (C_S.comp C_T).A :=
  ⟨M_S.σ sS P.p2Fiber,
   fun p ↦ P.q2At (M_S.pr p).1 (M_S.pr (M_S.pr p).2).1 (M_S.pr (M_S.pr p).2).2⟩

private def Step23Params.shape3 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS) : (C_S.comp C_T).A :=
  ⟨M_S.σ sS P.p3Fiber,
   fun p ↦ P.q3At (M_S.pr p).1 (M_S.pr (M_S.pr p).2).1 (M_S.pr (M_S.pr p).2).2⟩

private lemma Step23Params.q2At_eq_q3At_inner
    {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS) {a₁ a₂ : C_S.B sS} (ha : a₁ = a₂)
    {b₁ : C_S.B (d.u₁ (P.tS a₁) (P.f₁ a₁))} {b₂ : C_S.B (d.u₁ (P.tS a₂) (P.f₁ a₂))}
    (hb : b₁ ≍ b₂)
    (c₁ : C_S.B (P.p2Inner a₁ b₁)) (c₂ : C_S.B (P.p3Inner a₂ b₂)) (hc : c₁ ≍ c₂) :
    P.q2At a₁ b₁ c₁ = P.q3At a₂ b₂ c₂ := by
  subst ha; cases eq_of_heq hb
  dsimp only [Step23Params.p2Inner, Step23Params.p3Inner, Step23Params.q2At, Step23Params.q3At]
    at c₁ c₂ hc ⊢
  let t₀ := d.u₂ (P.tS a₁) (P.f₁ a₁) b₁
  let hms := d.mul_S_s₁ t₀ (P.f₀ a₁ b₁) (P.g₀ a₁ b₁)
  have hq_eq : hms ▸ c₂ = c₁ := eq_of_heq ((MonadicContainer.eqRec_heq _ c₂).trans hc.symm)
  subst hq_eq
  refine sigmaT_eq_of_heq M_T (assocStep23_shape_aux d t₀ (P.f₀ a₁ b₁) (P.g₀ a₁ b₁) c₂) ?_
  intro z₂ z₃ hz
  exact assocStep23_fiber_aux d t₀ (P.f₀ a₁ b₁) (P.g₀ a₁ b₁)
    (fun zzw ↦ P.h₀ a₁ b₁ zzw.1 zzw.2) c₂ z₂ z₃ hz

private lemma Step23Params.shape_eq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S} {sS : C_S.A}
    (P : Step23Params M_S M_T d sS) : P.shape2 = P.shape3 := by
  have hF_out : P.p2Fiber = P.p3Fiber := funext fun y ↦
    congrArg (M_S.σ (d.u₁ (P.tS y) (P.f₁ y)))
      (funext fun y' ↦ (d.mul_S_s₁ (d.u₂ (P.tS y) (P.f₁ y) y') (P.f₀ y y') (P.g₀ y y')).symm)
  refine compA_eq_of_heq (congrArg (M_S.σ sS) hF_out) fun p₂ p₃ hp ↦ ?_
  have hpr := heq_M_pr M_S rfl (heq_of_eq hF_out) hp
  have ha : (M_S.pr p₂).1 = (M_S.pr p₃).1 := sigma_B_fst_eq_of_heq hF_out hpr
  have hbc : (M_S.pr p₂).2 ≍ (M_S.pr p₃).2 := sigma_B_snd_heq_of_heq hF_out hpr
  obtain ⟨hb, hc⟩ := sigmaS_nest_heq M_S
    (f := fun y ↦ d.u₁ (P.tS y) (P.f₁ y))
    (G₁ := P.p2Inner) (G₂ := P.p3Inner)
    (fun a y' ↦ (d.mul_S_s₁ (d.u₂ (P.tS a) (P.f₁ a) y') (P.f₀ a y') (P.g₀ a y')).symm)
    ha hbc
  exact P.q2At_eq_q3At_inner ha hb (M_S.pr (M_S.pr p₂).2).2 (M_S.pr (M_S.pr p₃).2).2 hc

private structure Step34Coords {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    (M_S : MonadicContainer C_S) (M_T : MonadicContainer C_T) {s : C_S.A}
    (P : Step34Params M_S M_T s) where
  a : C_S.B s
  b' : C_S.B (P.fS a)
  c : C_S.B (P.gS ⟨a, b'⟩)
  u : C_T.B (P.u_body a b' c)
  v : C_T.B (P.g_body a b' c u)

private lemma Step34Coords.ext {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T} {s : C_S.A}
    {P : Step34Params M_S M_T s} {c₁ c₂ : Step34Coords M_S M_T P}
    (ha : c₁.a = c₂.a) (hb : c₁.b' ≍ c₂.b') (hc : c₁.c ≍ c₂.c)
    (hu : c₁.u ≍ c₂.u) (hv : c₁.v ≍ c₂.v) : c₁ = c₂ := by
  cases c₁; cases c₂; dsimp at ha hb hc hu hv
  subst ha; cases eq_of_heq hb; cases eq_of_heq hc; cases eq_of_heq hu; cases eq_of_heq hv; rfl

private def Step34Params.coords3 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T} {s : C_S.A}
    (P : Step34Params M_S M_T s)
    (p₃ : C_S.B (M_S.σ s (fun y ↦ M_S.σ (P.fS y) (fun y' ↦ P.gS ⟨y, y'⟩))))
    (q₃ : C_T.B (P.qAt (M_S.pr p₃).1 (M_S.pr (M_S.pr p₃).2).1 (M_S.pr (M_S.pr p₃).2).2)) :
    Step34Coords M_S M_T P where
  a := (M_S.pr p₃).1
  b' := (M_S.pr (M_S.pr p₃).2).1
  c := (M_S.pr (M_S.pr p₃).2).2
  u := (M_T.pr q₃).1
  v := (M_T.pr q₃).2

private def Step34Params.coords4 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T} {s : C_S.A}
    (P : Step34Params M_S M_T s)
    (p₄ : C_S.B (M_S.σ (M_S.σ s P.fS) (P.gS ∘ M_S.pr)))
    (q₄ : C_T.B (P.qAt (M_S.pr (M_S.pr p₄).1).1 (M_S.pr (M_S.pr p₄).1).2 (M_S.pr p₄).2)) :
    Step34Coords M_S M_T P where
  a := (M_S.pr (M_S.pr p₄).1).1
  b' := (M_S.pr (M_S.pr p₄).1).2
  c := (M_S.pr p₄).2
  u := (M_T.pr q₄).1
  v := (M_T.pr q₄).2

private lemma Step34Params.coords_eq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T} {s : C_S.A}
    (P : Step34Params M_S M_T s)
    (p₃ : C_S.B (M_S.σ s (fun y ↦ M_S.σ (P.fS y) (fun y' ↦ P.gS ⟨y, y'⟩))))
    (p₄ : C_S.B (M_S.σ (M_S.σ s P.fS) (P.gS ∘ M_S.pr))) (hp : p₃ ≍ p₄)
    (q₃ : C_T.B (P.qAt (M_S.pr p₃).1 (M_S.pr (M_S.pr p₃).2).1 (M_S.pr (M_S.pr p₃).2).2))
    (q₄ : C_T.B (P.qAt (M_S.pr (M_S.pr p₄).1).1 (M_S.pr (M_S.pr p₄).1).2 (M_S.pr p₄).2))
    (hq : q₃ ≍ q₄) :
    P.coords3 p₃ q₃ = P.coords4 p₄ q₄ := by
  have h := P.fiber p₃ p₄ hp q₃ q₄ hq
  exact Step34Coords.ext h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

private def Step34Params.shape3 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T} {s : C_S.A}
    (P : Step34Params M_S M_T s) : (C_S.comp C_T).A :=
  ⟨M_S.σ s (fun y ↦ M_S.σ (P.fS y) (fun y' ↦ P.gS ⟨y, y'⟩)),
   fun p ↦ P.qAt (M_S.pr p).1 (M_S.pr (M_S.pr p).2).1 (M_S.pr (M_S.pr p).2).2⟩

private def Step34Params.shape4 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T} {s : C_S.A}
    (P : Step34Params M_S M_T s) : (C_S.comp C_T).A :=
  ⟨M_S.σ (M_S.σ s P.fS) (P.gS ∘ M_S.pr),
   fun p ↦ P.qAt (M_S.pr (M_S.pr p).1).1 (M_S.pr (M_S.pr p).1).2 (M_S.pr p).2⟩

private lemma Step34Params.shape_eq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T} {s : C_S.A}
    (P : Step34Params M_S M_T s) : P.shape3 = P.shape4 := by
  have hs := M_S.assoc_shape s P.fS P.gS
  refine compA_eq_of_heq hs fun y₃ y₄ hy ↦ ?_
  have hy_eq : hs ▸ y₃ = y₄ := eq_of_heq ((MonadicContainer.eqRec_heq hs y₃).trans hy)
  subst hy_eq
  exact MonadicContainer.app_snd_eq_of_heq
    (fun (ab : Σ a : C_S.B s, C_S.B (P.fS a)) (c : C_S.B (P.gS ab)) ↦ P.qAt ab.1 ab.2 c)
    (Sigma.ext (M_S.assoc_pos_1 y₃) (M_S.assoc_pos_21 y₃)) (M_S.assoc_pos_22 y₃)

private def toTriple12 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S}
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    (c : Step12Coords (step12ParamsOf d x f g)) : AssocTriple x f g where
  p := ⟨c.a, c.z⟩
  m := ⟨c.y', d.v₁ c.w c.u⟩
  l := ⟨d.v₂ c.w c.u, c.v⟩

private def toTriple23 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S}
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    (c : Step23Coords (step23ParamsOf d x f g)) : AssocTriple x f g where
  p := ⟨c.a, d.v₁ c.b' c.q_in⟩
  m := ⟨d.v₂ c.b' c.q_in, c.u⟩
  l := ⟨c.c_out, c.v⟩

private def toTriple34 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    {d : MonadicDistributiveLaw M_T M_S}
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    (c : Step34Coords M_S M_T (step34ParamsOf d x f g)) : AssocTriple x f g where
  p := ⟨c.a, d.v₁ c.b' (M_T.pr (d.v₁ c.c c.u)).1⟩
  m := ⟨d.v₂ c.b' (M_T.pr (d.v₁ c.c c.u)).1, (M_T.pr (d.v₁ c.c c.u)).2⟩
  l := ⟨d.v₂ c.c c.u, c.v⟩

private lemma p12_p1Fiber_eq_step0 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    (fun y ↦ d.u₁ (x.2 y) (fun z ↦ (compOfDistrLawSigma d (f ⟨y, z⟩)
      (fun pq' ↦ g ⟨⟨y, z⟩, pq'⟩)).1)) =
      (step12ParamsOf d x f g).p1Fiber :=
  rfl

private lemma step1A_eq_p12 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    assocStep1A M_S M_T d x f g = (step12ParamsOf d x f g).shape1 :=
  rfl

private lemma p12_p2Fiber_eq_p23 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    (step12ParamsOf d x f g).p2Fiber = (step23ParamsOf d x f g).p2Fiber :=
  rfl

private lemma p23_p3Fiber_eq_p34 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    (step23ParamsOf d x f g).p3Fiber =
      (fun y ↦ M_S.σ ((step34ParamsOf d x f g).fS y)
        (fun y' ↦ (step34ParamsOf d x f g).gS ⟨y, y'⟩)) :=
  rfl

private lemma step4A_eq_p34 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    compOfDistrLawSigma d (compOfDistrLawSigma d x f) (g ∘ compOfDistrLawPr d) =
      (step34ParamsOf d x f g).shape4 :=
  rfl

private lemma step01_q_fiber {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A)
    {a₀ a₁ : C_S.B x.1} (ha : a₀ = a₁)
    {b₀ : C_S.B (d.u₁ (x.2 a₀) (fun z ↦ M_S.σ (f ⟨a₀, z⟩).1
      (fun y' ↦ d.u₁ ((f ⟨a₀, z⟩).2 y')
        (fun z' ↦ (g ⟨⟨a₀, z⟩, ⟨y', z'⟩⟩).1))))}
    {b₁ : C_S.B (d.u₁ (x.2 a₁) (fun z ↦ M_S.σ (f ⟨a₁, z⟩).1
      (fun y' ↦ d.u₁ ((f ⟨a₁, z⟩).2 y')
        (fun z' ↦ (g ⟨⟨a₁, z⟩, ⟨y', z'⟩⟩).1))))}
    (hb : b₀ ≍ b₁)
    (q₀ : C_T.B (M_T.σ (step01_t₀ d x f g a₀ b₀)
      (fun q ↦ M_T.σ (step01_f₀ d x f g a₀ b₀ q)
        (fun q' ↦ step01_g₀ d x f g a₀ b₀ ⟨q, q'⟩))))
    (q₁ : C_T.B ((step12ParamsOf d x f g).q1At a₁ b₁))
    (hq : q₀ ≍ q₁) :
    (M_T.pr q₀).1 ≍ (M_T.pr (M_T.pr q₁).1).1 ∧
      (M_T.pr (M_T.pr q₀).2).1 ≍ (M_T.pr (M_T.pr q₁).1).2 ∧
      (M_T.pr (M_T.pr q₀).2).2 ≍ (M_T.pr q₁).2 := by
  subst ha; cases eq_of_heq hb
  obtain ⟨h1, h21, h22⟩ := monadic_assoc_pos_of_heq M_T
    (step01_t₀ d x f g a₀ b₀) (step01_f₀ d x f g a₀ b₀) (step01_g₀ d x f g a₀ b₀) q₀ q₁ hq
  exact ⟨heq_of_eq h1, h21, h22⟩

private lemma step01_triple_congr {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    {a₀ a₁ : C_S.B x.1} (ha : a₀ = a₁)
    {b₀ : C_S.B (d.u₁ (x.2 a₀) (fun z ↦ M_S.σ (f ⟨a₀, z⟩).1
      (fun y' ↦ d.u₁ ((f ⟨a₀, z⟩).2 y')
        (fun z' ↦ (g ⟨⟨a₀, z⟩, ⟨y', z'⟩⟩).1))))}
    {b₁ : C_S.B (d.u₁ (x.2 a₁) (fun z ↦ M_S.σ (f ⟨a₁, z⟩).1
      (fun y' ↦ d.u₁ ((f ⟨a₁, z⟩).2 y')
        (fun z' ↦ (g ⟨⟨a₁, z⟩, ⟨y', z'⟩⟩).1))))}
    (hb : b₀ ≍ b₁)
    {u₀ : C_T.B (step01_t₀ d x f g a₀ b₀)} {u₁ : C_T.B (step01_t₀ d x f g a₁ b₁)}
    (hu : u₀ ≍ u₁)
    {w₀ : C_T.B (step01_f₀ d x f g a₀ b₀ u₀)} {w₁ : C_T.B (step01_f₀ d x f g a₁ b₁ u₁)}
    (hw : w₀ ≍ w₁)
    {z₀ : C_T.B (step01_g₀ d x f g a₀ b₀ ⟨u₀, w₀⟩)}
    {z₁ : C_T.B (step01_g₀ d x f g a₁ b₁ ⟨u₁, w₁⟩)}
    (hz : z₀ ≍ z₁) :
    ({ p := ⟨a₀, d.v₁ b₀ u₀⟩,
       m := ⟨(M_S.pr (d.v₂ b₀ u₀)).1, d.v₁ (M_S.pr (d.v₂ b₀ u₀)).2 w₀⟩,
       l := ⟨d.v₂ (M_S.pr (d.v₂ b₀ u₀)).2 w₀, z₀⟩ } : AssocTriple x f g) =
    { p := ⟨a₁, d.v₁ b₁ u₁⟩,
      m := ⟨(M_S.pr (d.v₂ b₁ u₁)).1, d.v₁ (M_S.pr (d.v₂ b₁ u₁)).2 w₁⟩,
      l := ⟨d.v₂ (M_S.pr (d.v₂ b₁ u₁)).2 w₁, z₁⟩ } := by
  subst ha; cases eq_of_heq hb; cases eq_of_heq hu; cases eq_of_heq hw; cases eq_of_heq hz; rfl

private lemma bridge_0_1 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    (r₀ : (C_S.comp C_T).B
      (compOfDistrLawSigma d x (fun pq ↦ compOfDistrLawSigma d (f pq) (fun pq' ↦ g ⟨pq, pq'⟩))))
    (r₁ : (C_S.comp C_T).B (step12ParamsOf d x f g).shape1)
    (hr : r₀ ≍ r₁) :
    triple0 d r₀ = toTriple12 ((step12ParamsOf d x f g).coords1 r₁.1 r₁.2) := by
  have h := compB_heq_unpack ((assocStep01_eq d x f g).trans (step1A_eq_p12 d x f g)) hr
  have hpr := heq_M_pr M_S rfl (heq_of_eq (p12_p1Fiber_eq_step0 d x f g)) h.1
  have ha : (M_S.pr r₀.1).1 = (M_S.pr r₁.1).1 :=
    sigma_B_fst_eq_of_heq (p12_p1Fiber_eq_step0 d x f g) hpr
  have hb : (M_S.pr r₀.1).2 ≍ (M_S.pr r₁.1).2 :=
    sigma_B_snd_heq_of_heq (p12_p1Fiber_eq_step0 d x f g) hpr
  obtain ⟨hq1, hq21, hq22⟩ := step01_q_fiber d x f g ha hb r₀.2 r₁.2 h.2
  exact step01_triple_congr d ha hb hq1 hq21 hq22

private lemma double_sigma_MT_heq {C_T : PFunctor.{uA₂, uB₂}} (M_T : MonadicContainer C_T)
    {t₁ t₂ : C_T.A} (ht : t₁ = t₂)
    {f₁ : C_T.B t₁ → C_T.A} {f₂ : C_T.B t₂ → C_T.A} (hf : f₁ ≍ f₂)
    {g₁ : C_T.B (M_T.σ t₁ f₁) → C_T.A} {g₂ : C_T.B (M_T.σ t₂ f₂) → C_T.A} (hg : g₁ ≍ g₂)
    {q₁ : C_T.B (M_T.σ (M_T.σ t₁ f₁) g₁)} {q₂ : C_T.B (M_T.σ (M_T.σ t₂ f₂) g₂)} (hq : q₁ ≍ q₂) :
    (M_T.pr (M_T.pr q₁).1).1 ≍ (M_T.pr (M_T.pr q₂).1).1 ∧
      (M_T.pr (M_T.pr q₁).1).2 ≍ (M_T.pr (M_T.pr q₂).1).2 ∧
      (M_T.pr q₁).2 ≍ (M_T.pr q₂).2 := by
  subst ht; cases eq_of_heq hf; cases eq_of_heq hg; cases eq_of_heq hq
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

section

variable {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
variable {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}

private lemma p12_q2At_eq_p23_q2At
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    {a₁ a₂ : C_S.B x.1} (ha : a₁ = a₂)
    {b₁ : C_S.B (d.u₁ (x.2 a₁) (fun z ↦ (f ⟨a₁, z⟩).1))}
    {b₂ : C_S.B (d.u₁ (x.2 a₂) (fun z ↦ (f ⟨a₂, z⟩).1))} (hb : b₁ ≍ b₂)
    {c₁ : C_S.B (d.u₁ (d.u₂ (x.2 a₁) (fun z ↦ (f ⟨a₁, z⟩).1) b₁)
      (fun z ↦ d.u₁ ((f ⟨a₁, d.v₁ b₁ z⟩).2 (d.v₂ b₁ z))
        (fun z' ↦ (g ⟨⟨a₁, d.v₁ b₁ z⟩, ⟨d.v₂ b₁ z, z'⟩⟩).1)))}
    {c₂ : C_S.B ((step23ParamsOf d x f g).p2Inner a₂ b₂)} (hc : c₁ ≍ c₂) :
    M_T.σ
      (M_T.σ
        (d.u₂ (d.u₂ (x.2 a₁) (fun z ↦ (f ⟨a₁, z⟩).1) b₁)
          (fun z ↦ d.u₁ ((f ⟨a₁, d.v₁ b₁ z⟩).2 (d.v₂ b₁ z))
            (fun z' ↦ (g ⟨⟨a₁, d.v₁ b₁ z⟩, ⟨d.v₂ b₁ z, z'⟩⟩).1)) c₁)
        (fun z ↦ (step12ParamsOf d x f g).u₂Of a₁
          ⟨d.v₁ b₁ (d.v₁ c₁ z), d.v₂ b₁ (d.v₁ c₁ z)⟩ (d.v₂ c₁ z)))
      (fun z ↦ (step12ParamsOf d x f g).kT a₁
        ⟨d.v₁ b₁ (d.v₁ c₁ (M_T.pr z).1), d.v₂ b₁ (d.v₁ c₁ (M_T.pr z).1)⟩
        (d.v₂ c₁ (M_T.pr z).1) (M_T.pr z).2) =
    (step23ParamsOf d x f g).q2At a₂ b₂ c₂ := by
  subst ha; cases eq_of_heq hb; cases eq_of_heq hc; rfl

private lemma p12_p23_decompose
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    (p₁ : C_S.B (M_S.σ x.1 (step12ParamsOf d x f g).p2Fiber))
    (p₂ : C_S.B (M_S.σ x.1 (step23ParamsOf d x f g).p2Fiber))
    (hp : p₁ ≍ p₂) :
    (M_S.pr p₁).1 = (M_S.pr p₂).1 ∧
      (M_S.pr (M_S.pr p₁).2).1 ≍ (M_S.pr (M_S.pr p₂).2).1 ∧
      (M_S.pr (M_S.pr p₁).2).2 ≍ (M_S.pr (M_S.pr p₂).2).2 := by
  have hF := p12_p2Fiber_eq_p23 d x f g
  have hpr := heq_M_pr M_S rfl (heq_of_eq hF) hp
  have ha : (M_S.pr p₁).1 = (M_S.pr p₂).1 := sigma_B_fst_eq_of_heq hF hpr
  have hbc : (M_S.pr p₁).2 ≍ (M_S.pr p₂).2 := sigma_B_snd_heq_of_heq hF hpr
  obtain ⟨hb, hc⟩ := sigmaS_nest_heq M_S
    (f := fun y ↦ d.u₁ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1))
    (G₁ := fun a y' ↦ d.u₁ (d.u₂ (x.2 a) (fun z ↦ (f ⟨a, z⟩).1) y')
      (fun z ↦ (step12ParamsOf d x f g).gT a ⟨d.v₁ y' z, d.v₂ y' z⟩))
    (G₂ := (step23ParamsOf d x f g).p2Inner) (fun _ _ ↦ rfl) ha hbc
  exact ⟨ha, hb, hc⟩

private lemma p12_shape2_eq_p23_shape2
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    (step12ParamsOf d x f g).shape2 = (step23ParamsOf d x f g).shape2 := by
  refine compA_eq_of_heq (congrArg (M_S.σ x.1) (p12_p2Fiber_eq_p23 d x f g)) fun p₁ p₂ hp ↦ ?_
  obtain ⟨ha, hb, hc⟩ := p12_p23_decompose d p₁ p₂ hp
  exact p12_q2At_eq_p23_q2At d ha hb hc

private lemma p12_p23_q_fiber
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    {a₁ a₂ : C_S.B x.1} (ha : a₁ = a₂)
    {b₁ : C_S.B (d.u₁ (x.2 a₁) (fun z ↦ (f ⟨a₁, z⟩).1))}
    {b₂ : C_S.B (d.u₁ (x.2 a₂) (fun z ↦ (f ⟨a₂, z⟩).1))} (hb : b₁ ≍ b₂)
    {c₁ : C_S.B (d.u₁ (d.u₂ (x.2 a₁) (fun z ↦ (f ⟨a₁, z⟩).1) b₁)
      (fun z ↦ d.u₁ ((f ⟨a₁, d.v₁ b₁ z⟩).2 (d.v₂ b₁ z))
        (fun z' ↦ (g ⟨⟨a₁, d.v₁ b₁ z⟩, ⟨d.v₂ b₁ z, z'⟩⟩).1)))}
    {c₂ : C_S.B ((step23ParamsOf d x f g).p2Inner a₂ b₂)} (hc : c₁ ≍ c₂)
    (q₁ : C_T.B (M_T.σ
      (M_T.σ
        (d.u₂ (d.u₂ (x.2 a₁) (fun z ↦ (f ⟨a₁, z⟩).1) b₁)
          (fun z ↦ d.u₁ ((f ⟨a₁, d.v₁ b₁ z⟩).2 (d.v₂ b₁ z))
            (fun z' ↦ (g ⟨⟨a₁, d.v₁ b₁ z⟩, ⟨d.v₂ b₁ z, z'⟩⟩).1)) c₁)
        (fun z ↦ (step12ParamsOf d x f g).u₂Of a₁
          ⟨d.v₁ b₁ (d.v₁ c₁ z), d.v₂ b₁ (d.v₁ c₁ z)⟩ (d.v₂ c₁ z)))
      (fun z ↦ (step12ParamsOf d x f g).kT a₁
        ⟨d.v₁ b₁ (d.v₁ c₁ (M_T.pr z).1), d.v₂ b₁ (d.v₁ c₁ (M_T.pr z).1)⟩
        (d.v₂ c₁ (M_T.pr z).1) (M_T.pr z).2)))
    (q₂ : C_T.B ((step23ParamsOf d x f g).q2At a₂ b₂ c₂))
    (hq : q₁ ≍ q₂) :
    (M_T.pr (M_T.pr q₁).1).1 ≍ (M_T.pr (M_T.pr q₂).1).1 ∧
      (M_T.pr (M_T.pr q₁).1).2 ≍ (M_T.pr (M_T.pr q₂).1).2 ∧
      (M_T.pr q₁).2 ≍ (M_T.pr q₂).2 := by
  subst ha; cases eq_of_heq hb; cases eq_of_heq hc
  exact double_sigma_MT_heq M_T rfl HEq.rfl HEq.rfl hq

private lemma p12_p23_triple_congr
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    {a₁ a₂ : C_S.B x.1} (ha : a₁ = a₂)
    {b₁ : C_S.B (d.u₁ (x.2 a₁) (fun z ↦ (f ⟨a₁, z⟩).1))}
    {b₂ : C_S.B (d.u₁ (x.2 a₂) (fun z ↦ (f ⟨a₂, z⟩).1))} (hb : b₁ ≍ b₂)
    {c₁ : C_S.B (d.u₁ (d.u₂ (x.2 a₁) (fun z ↦ (f ⟨a₁, z⟩).1) b₁)
      (fun z ↦ d.u₁ ((f ⟨a₁, d.v₁ b₁ z⟩).2 (d.v₂ b₁ z))
        (fun z' ↦ (g ⟨⟨a₁, d.v₁ b₁ z⟩, ⟨d.v₂ b₁ z, z'⟩⟩).1)))}
    {c₂ : C_S.B ((step23ParamsOf d x f g).p2Inner a₂ b₂)} (hc : c₁ ≍ c₂)
    {u₁ : C_T.B (d.u₂ (d.u₂ (x.2 a₁) (fun z ↦ (f ⟨a₁, z⟩).1) b₁)
      (fun z ↦ d.u₁ ((f ⟨a₁, d.v₁ b₁ z⟩).2 (d.v₂ b₁ z))
        (fun z' ↦ (g ⟨⟨a₁, d.v₁ b₁ z⟩, ⟨d.v₂ b₁ z, z'⟩⟩).1)) c₁)}
    {u₂ : C_T.B (d.u₂ (d.u₂ (x.2 a₂) (fun z ↦ (f ⟨a₂, z⟩).1) b₂)
      (fun z ↦ d.u₁ ((step23ParamsOf d x f g).f₀ a₂ b₂ z)
        (fun z' ↦ (step23ParamsOf d x f g).g₀ a₂ b₂ ⟨z, z'⟩)) c₂)}
    (hu : u₁ ≍ u₂)
    {w₁ : C_T.B ((step12ParamsOf d x f g).u₂Of a₁
      ⟨d.v₁ b₁ (d.v₁ c₁ u₁), d.v₂ b₁ (d.v₁ c₁ u₁)⟩ (d.v₂ c₁ u₁))}
    {w₂ : C_T.B (d.u₂ ((step23ParamsOf d x f g).f₀ a₂ b₂ (d.v₁ c₂ u₂))
      (fun z' ↦ (step23ParamsOf d x f g).g₀ a₂ b₂ ⟨d.v₁ c₂ u₂, z'⟩) (d.v₂ c₂ u₂))}
    (hw : w₁ ≍ w₂)
    {v₁ : C_T.B ((step12ParamsOf d x f g).kT a₁
      ⟨d.v₁ b₁ (d.v₁ c₁ u₁), d.v₂ b₁ (d.v₁ c₁ u₁)⟩ (d.v₂ c₁ u₁) w₁)}
    {v₂ : C_T.B ((step23ParamsOf d x f g).h₀ a₂ b₂ ⟨d.v₁ c₂ u₂, d.v₁ (d.v₂ c₂ u₂) w₂⟩
      (d.v₂ (d.v₂ c₂ u₂) w₂))}
    (hv : v₁ ≍ v₂) :
    ({ p := ⟨a₁, d.v₁ b₁ (d.v₁ c₁ u₁)⟩,
       m := ⟨d.v₂ b₁ (d.v₁ c₁ u₁), d.v₁ (d.v₂ c₁ u₁) w₁⟩,
       l := ⟨d.v₂ (d.v₂ c₁ u₁) w₁, v₁⟩ } : AssocTriple x f g) =
    { p := ⟨a₂, d.v₁ b₂ (d.v₁ c₂ u₂)⟩,
      m := ⟨d.v₂ b₂ (d.v₁ c₂ u₂), d.v₁ (d.v₂ c₂ u₂) w₂⟩,
      l := ⟨d.v₂ (d.v₂ c₂ u₂) w₂, v₂⟩ } := by
  subst ha; cases eq_of_heq hb; cases eq_of_heq hc
  cases eq_of_heq hu; cases eq_of_heq hw; cases eq_of_heq hv; rfl

private lemma bridge_2_12_23
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    (r₁ : (C_S.comp C_T).B (step12ParamsOf d x f g).shape2)
    (r₂ : (C_S.comp C_T).B (step23ParamsOf d x f g).shape2)
    (hr : r₁ ≍ r₂) :
    toTriple12 ((step12ParamsOf d x f g).coords2 r₁.1 r₁.2) =
      toTriple23 ((step23ParamsOf d x f g).coords2 r₂.1 r₂.2) := by
  have h := compB_heq_unpack (p12_shape2_eq_p23_shape2 d x f g) hr
  obtain ⟨ha, hb, hc⟩ := p12_p23_decompose d r₁.1 r₂.1 h.1
  obtain ⟨hu, hw, hv⟩ := p12_p23_q_fiber d ha hb hc r₁.2 r₂.2 h.2
  exact p12_p23_triple_congr d ha hb hc hu hw hv

private lemma p23_p34_decompose
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    (p₁ : C_S.B (M_S.σ x.1 (step23ParamsOf d x f g).p3Fiber))
    (p₂ : C_S.B (M_S.σ x.1 (fun y ↦ M_S.σ ((step34ParamsOf d x f g).fS y)
      (fun y' ↦ (step34ParamsOf d x f g).gS ⟨y, y'⟩))))
    (hp : p₁ ≍ p₂) :
    (M_S.pr p₁).1 = (M_S.pr p₂).1 ∧
      (M_S.pr (M_S.pr p₁).2).1 ≍ (M_S.pr (M_S.pr p₂).2).1 ∧
      (M_S.pr (M_S.pr p₁).2).2 ≍ (M_S.pr (M_S.pr p₂).2).2 := by
  have hF := p23_p3Fiber_eq_p34 d x f g
  have hpr := heq_M_pr M_S rfl (heq_of_eq hF) hp
  have ha : (M_S.pr p₁).1 = (M_S.pr p₂).1 := sigma_B_fst_eq_of_heq hF hpr
  have hbc : (M_S.pr p₁).2 ≍ (M_S.pr p₂).2 := sigma_B_snd_heq_of_heq hF hpr
  obtain ⟨hb, hc⟩ := sigmaS_nest_heq M_S
    (f := fun y ↦ d.u₁ (x.2 y) (fun z ↦ (f ⟨y, z⟩).1))
    (G₁ := (step23ParamsOf d x f g).p3Inner)
    (G₂ := fun a y' ↦ (step34ParamsOf d x f g).gS ⟨a, y'⟩) (fun _ _ ↦ rfl) ha hbc
  exact ⟨ha, hb, hc⟩

private lemma p23_q3At_eq_p34_qAt
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    {a₁ a₂ : C_S.B x.1} (ha : a₁ = a₂)
    {b₁ : C_S.B (d.u₁ (x.2 a₁) (fun z ↦ (f ⟨a₁, z⟩).1))}
    {b₂ : C_S.B ((step34ParamsOf d x f g).fS a₂)} (hb : b₁ ≍ b₂)
    {c₁ : C_S.B ((step23ParamsOf d x f g).p3Inner a₁ b₁)}
    {c₂ : C_S.B ((step34ParamsOf d x f g).gS ⟨a₂, b₂⟩)} (hc : c₁ ≍ c₂) :
    (step23ParamsOf d x f g).q3At a₁ b₁ c₁ = (step34ParamsOf d x f g).qAt a₂ b₂ c₂ := by
  subst ha; cases eq_of_heq hb; cases eq_of_heq hc; rfl

private lemma p23_shape3_eq_p34_shape3
    (d : MonadicDistributiveLaw M_T M_S)
    (x : (C_S.comp C_T).A) (f : (C_S.comp C_T).B x → (C_S.comp C_T).A)
    (g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A) :
    (step23ParamsOf d x f g).shape3 = (step34ParamsOf d x f g).shape3 := by
  refine compA_eq_of_heq (congrArg (M_S.σ x.1) (p23_p3Fiber_eq_p34 d x f g)) fun p₁ p₂ hp ↦ ?_
  obtain ⟨ha, hb, hc⟩ := p23_p34_decompose d p₁ p₂ hp
  exact p23_q3At_eq_p34_qAt d ha hb hc

private lemma p23_p34_q_fiber
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    {a₁ a₂ : C_S.B x.1} (ha : a₁ = a₂)
    {b₁ : C_S.B (d.u₁ (x.2 a₁) (fun z ↦ (f ⟨a₁, z⟩).1))}
    {b₂ : C_S.B ((step34ParamsOf d x f g).fS a₂)} (hb : b₁ ≍ b₂)
    {c₁ : C_S.B ((step23ParamsOf d x f g).p3Inner a₁ b₁)}
    {c₂ : C_S.B ((step34ParamsOf d x f g).gS ⟨a₂, b₂⟩)} (hc : c₁ ≍ c₂)
    (q₁ : C_T.B ((step23ParamsOf d x f g).q3At a₁ b₁ c₁))
    (q₂ : C_T.B ((step34ParamsOf d x f g).qAt a₂ b₂ c₂))
    (hq : q₁ ≍ q₂) :
    (M_T.pr q₁).1 ≍ (M_T.pr q₂).1 ∧ (M_T.pr q₁).2 ≍ (M_T.pr q₂).2 := by
  subst ha; cases eq_of_heq hb; cases eq_of_heq hc; cases eq_of_heq hq
  exact ⟨HEq.rfl, HEq.rfl⟩

private lemma p23_p34_triple_congr
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    {a₁ a₂ : C_S.B x.1} (ha : a₁ = a₂)
    {b₁ : C_S.B (d.u₁ (x.2 a₁) (fun z ↦ (f ⟨a₁, z⟩).1))}
    {b₂ : C_S.B ((step34ParamsOf d x f g).fS a₂)} (hb : b₁ ≍ b₂)
    {c₁ : C_S.B ((step23ParamsOf d x f g).p3Inner a₁ b₁)}
    {c₂ : C_S.B ((step34ParamsOf d x f g).gS ⟨a₂, b₂⟩)} (hc : c₁ ≍ c₂)
    {u₁ : C_T.B (d.u₂ (M_T.σ (d.u₂ (x.2 a₁) (fun z ↦ (f ⟨a₁, z⟩).1) b₁)
      ((step23ParamsOf d x f g).f₀ a₁ b₁)) ((step23ParamsOf d x f g).g₀ a₁ b₁ ∘ M_T.pr) c₁)}
    {u₂ : C_T.B ((step34ParamsOf d x f g).u_body a₂ b₂ c₂)} (hu : u₁ ≍ u₂)
    {v₁ : C_T.B ((step23ParamsOf d x f g).h₀ a₁ b₁ (M_T.pr (d.v₁ c₁ u₁)) (d.v₂ c₁ u₁))}
    {v₂ : C_T.B ((step34ParamsOf d x f g).g_body a₂ b₂ c₂ u₂)} (hv : v₁ ≍ v₂) :
    ({ p := ⟨a₁, d.v₁ b₁ (M_T.pr (d.v₁ c₁ u₁)).1⟩,
       m := ⟨d.v₂ b₁ (M_T.pr (d.v₁ c₁ u₁)).1, (M_T.pr (d.v₁ c₁ u₁)).2⟩,
       l := ⟨d.v₂ c₁ u₁, v₁⟩ } : AssocTriple x f g) =
    { p := ⟨a₂, d.v₁ b₂ (M_T.pr (d.v₁ c₂ u₂)).1⟩,
      m := ⟨d.v₂ b₂ (M_T.pr (d.v₁ c₂ u₂)).1, (M_T.pr (d.v₁ c₂ u₂)).2⟩,
      l := ⟨d.v₂ c₂ u₂, v₂⟩ } := by
  subst ha; cases eq_of_heq hb; cases eq_of_heq hc; cases eq_of_heq hu; cases eq_of_heq hv; rfl

private lemma bridge_3_23_34
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    (r₂ : (C_S.comp C_T).B (step23ParamsOf d x f g).shape3)
    (r₃ : (C_S.comp C_T).B (step34ParamsOf d x f g).shape3)
    (hr : r₂ ≍ r₃) :
    toTriple23 ((step23ParamsOf d x f g).coords3 r₂.1 r₂.2) =
      toTriple34 ((step34ParamsOf d x f g).coords3 r₃.1 r₃.2) := by
  have h := compB_heq_unpack (p23_shape3_eq_p34_shape3 d x f g) hr
  obtain ⟨ha, hb, hc⟩ := p23_p34_decompose d r₂.1 r₃.1 h.1
  obtain ⟨hu, hv⟩ := p23_p34_q_fiber d ha hb hc r₂.2 r₃.2 h.2
  exact p23_p34_triple_congr d ha hb hc hu hv

private lemma step34_q_fiber
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    {p₃ : C_S.B (M_S.σ x.1 (step34ParamsOf d x f g).fS)}
    {p₄ : C_S.B (compOfDistrLawSigma d x f).1} (hp : p₃ = p₄)
    {c₃ : C_S.B (((step34ParamsOf d x f g).gS ∘ M_S.pr) p₃)}
    {c₄ : C_S.B (d.u₁ ((compOfDistrLawSigma d x f).2 p₄)
      (fun q ↦ ((g ∘ compOfDistrLawPr d) ⟨p₄, q⟩).1))}
    (hc : c₃ ≍ c₄)
    (q₃ : C_T.B ((step34ParamsOf d x f g).qAt (M_S.pr p₃).1 (M_S.pr p₃).2 c₃))
    (q₄ : C_T.B (M_T.σ
      (d.u₂ ((compOfDistrLawSigma d x f).2 p₄)
        (fun q ↦ ((g ∘ compOfDistrLawPr d) ⟨p₄, q⟩).1) c₄)
      (fun q ↦ ((g ∘ compOfDistrLawPr d) ⟨p₄, d.v₁ c₄ q⟩).2 (d.v₂ c₄ q))))
    (hq : q₃ ≍ q₄) :
    (M_T.pr q₃).1 ≍ (M_T.pr q₄).1 ∧ (M_T.pr q₃).2 ≍ (M_T.pr q₄).2 := by
  simp only [compOfDistrLawSigma_apply, Function.comp_apply] at p₃ p₄ hp c₃ c₄ hc q₃ q₄ hq ⊢
  dsimp only [step34ParamsOf, Step34Params.qAt] at p₃ p₄ hp c₃ c₄ hc q₃ q₄ hq ⊢
  subst hp; cases eq_of_heq hc; cases eq_of_heq hq
  exact ⟨HEq.rfl, HEq.rfl⟩

private lemma step34_triple_congr
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    {p₃ : C_S.B (M_S.σ x.1 (step34ParamsOf d x f g).fS)}
    {p₄ : C_S.B (compOfDistrLawSigma d x f).1} (hp : p₃ = p₄)
    {c₃ : C_S.B (((step34ParamsOf d x f g).gS ∘ M_S.pr) p₃)}
    {c₄ : C_S.B (d.u₁ ((compOfDistrLawSigma d x f).2 p₄)
      (fun q ↦ ((g ∘ compOfDistrLawPr d) ⟨p₄, q⟩).1))}
    (hc : c₃ ≍ c₄)
    {u₃ : C_T.B ((step34ParamsOf d x f g).u_body (M_S.pr p₃).1 (M_S.pr p₃).2 c₃)}
    {u₄ : C_T.B (d.u₂ ((compOfDistrLawSigma d x f).2 p₄)
      (fun q ↦ ((g ∘ compOfDistrLawPr d) ⟨p₄, q⟩).1) c₄)}
    (hu : u₃ ≍ u₄)
    {v₃ : C_T.B ((step34ParamsOf d x f g).g_body (M_S.pr p₃).1 (M_S.pr p₃).2 c₃ u₃)}
    {v₄ : C_T.B (((g ∘ compOfDistrLawPr d) ⟨p₄, d.v₁ c₄ u₄⟩).2 (d.v₂ c₄ u₄))}
    (hv : v₃ ≍ v₄) :
    ({ p := ⟨(M_S.pr p₃).1, d.v₁ (M_S.pr p₃).2 (M_T.pr (d.v₁ c₃ u₃)).1⟩,
       m := ⟨d.v₂ (M_S.pr p₃).2 (M_T.pr (d.v₁ c₃ u₃)).1, (M_T.pr (d.v₁ c₃ u₃)).2⟩,
       l := ⟨d.v₂ c₃ u₃, v₃⟩ } : AssocTriple x f g) =
    { p := (compOfDistrLawPr d ⟨p₄, d.v₁ c₄ u₄⟩).1,
      m := (compOfDistrLawPr d ⟨p₄, d.v₁ c₄ u₄⟩).2,
      l := ⟨d.v₂ c₄ u₄, v₄⟩ } := by
  simp only [compOfDistrLawSigma_apply, Function.comp_apply]
    at p₃ p₄ hp c₃ c₄ hc u₃ u₄ hu v₃ v₄ hv ⊢
  dsimp only [step34ParamsOf] at p₃ p₄ hp c₃ c₄ hc u₃ u₄ hu v₃ v₄ hv ⊢
  subst hp; cases eq_of_heq hc; cases eq_of_heq hu; cases eq_of_heq hv; rfl

private lemma bridge_3_4
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    (r₃ : (C_S.comp C_T).B (step34ParamsOf d x f g).shape4)
    (r₄ : (C_S.comp C_T).B
      (compOfDistrLawSigma d (compOfDistrLawSigma d x f) (g ∘ compOfDistrLawPr d)))
    (hr : r₃ ≍ r₄) :
    toTriple34 ((step34ParamsOf d x f g).coords4 r₃.1 r₃.2) = triple4 d r₄ := by
  have h := compB_heq_unpack (step4A_eq_p34 d x f g).symm hr
  have hs_in : M_S.σ x.1 (step34ParamsOf d x f g).fS = (compOfDistrLawSigma d x f).1 := rfl
  have hG :
      ((step34ParamsOf d x f g).gS ∘ M_S.pr) ≍
        (fun p ↦ d.u₁ ((compOfDistrLawSigma d x f).2 p)
          (fun q ↦ ((g ∘ compOfDistrLawPr d) ⟨p, q⟩).1)) := by
    simp only [compOfDistrLawSigma_apply]
    dsimp only [step34ParamsOf]
    exact HEq.rfl
  have hpr := heq_M_pr M_S hs_in hG h.1
  have hp_out : (M_S.pr r₃.1).1 = (M_S.pr r₄.1).1 :=
    eq_of_heq (compB_fst_heq hs_in hG hpr)
  have hc : (M_S.pr r₃.1).2 ≍ (M_S.pr r₄.1).2 := compB_snd_heq hs_in hG hpr
  obtain ⟨hu, hv⟩ := step34_q_fiber d hp_out hc r₃.2 r₄.2 h.2
  exact step34_triple_congr d hp_out hc hu hv

end

private lemma AssocTriple.proj_eq {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    {t₁ t₂ : AssocTriple x f g} (h : t₁ = t₂) :
    t₁.p = t₂.p ∧ t₁.m ≍ t₂.m ∧ t₁.l ≍ t₂.l := by
  subst h; exact ⟨rfl, HEq.rfl, HEq.rfl⟩

/-- Combined position associativity law for `compOfDistrLawPr` (`proofs/mnd-comp-assoc.tex`). -/
lemma compOfDistrLaw_assoc_pos {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {f : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    {g : (Σ pq : (C_S.comp C_T).B x, (C_S.comp C_T).B (f pq)) → (C_S.comp C_T).A}
    (r : (C_S.comp C_T).B
      (compOfDistrLawSigma d x (fun pq ↦ compOfDistrLawSigma d (f pq) (fun pq' ↦ g ⟨pq, pq'⟩)))) :
    (compOfDistrLawPr d r).1 =
        (compOfDistrLawPr d
          (compOfDistrLawPr d (compOfDistrLaw_assoc_shape d x f g ▸ r)).1).1 ∧
      (compOfDistrLawPr d (compOfDistrLawPr d r).2).1 ≍
        (compOfDistrLawPr d
          (compOfDistrLawPr d (compOfDistrLaw_assoc_shape d x f g ▸ r)).1).2 ∧
      (compOfDistrLawPr d (compOfDistrLawPr d r).2).2 ≍
        (compOfDistrLawPr d (compOfDistrLaw_assoc_shape d x f g ▸ r)).2 := by
  let P₁₂ := step12ParamsOf d x f g
  let P₂₃ := step23ParamsOf d x f g
  let P₃₄ := step34ParamsOf d x f g
  have h01 := (assocStep01_eq d x f g).trans (step1A_eq_p12 d x f g)
  have h12 := P₁₂.shape_eq
  have h2m := p12_shape2_eq_p23_shape2 d x f g
  have h23 := P₂₃.shape_eq
  have h3m := p23_shape3_eq_p34_shape3 d x f g
  have h34 := P₃₄.shape_eq
  have h4e := (step4A_eq_p34 d x f g).symm
  let r₁ := h01 ▸ r
  let r₂₁ := h12 ▸ r₁
  let r₂₂ := h2m ▸ r₂₁
  let r₃₂ := h23 ▸ r₂₂
  let r₃₃ := h3m ▸ r₃₂
  let r₄₃ := h34 ▸ r₃₃
  let r₄ := h4e ▸ r₄₃
  have hr01 : r ≍ r₁ := (MonadicContainer.eqRec_heq h01 r).symm
  have hr12 : r₁ ≍ r₂₁ := (MonadicContainer.eqRec_heq h12 r₁).symm
  have hr2m : r₂₁ ≍ r₂₂ := (MonadicContainer.eqRec_heq h2m r₂₁).symm
  have hr23 : r₂₂ ≍ r₃₂ := (MonadicContainer.eqRec_heq h23 r₂₂).symm
  have hr3m : r₃₂ ≍ r₃₃ := (MonadicContainer.eqRec_heq h3m r₃₂).symm
  have hr34 : r₃₃ ≍ r₄₃ := (MonadicContainer.eqRec_heq h34 r₃₃).symm
  have hr4e : r₄₃ ≍ r₄ := (MonadicContainer.eqRec_heq h4e r₄₃).symm
  have hr_chain : r ≍ r₄ :=
    hr01.trans (hr12.trans (hr2m.trans (hr23.trans (hr3m.trans (hr34.trans hr4e)))))
  have hr_eq : r₄ = compOfDistrLaw_assoc_shape d x f g ▸ r :=
    eq_of_heq (hr_chain.symm.trans
      (MonadicContainer.eqRec_heq (compOfDistrLaw_assoc_shape d x f g) r).symm)
  have hb01 := bridge_0_1 d r r₁ hr01
  have hb12 := congrArg toTriple12
    (P₁₂.coords_eq r₁.1 r₂₁.1 (compB_heq_unpack h12 hr12).1
      r₁.2 r₂₁.2 (compB_heq_unpack h12 hr12).2)
  have hb2m := bridge_2_12_23 d r₂₁ r₂₂ hr2m
  have hb23 := congrArg toTriple23
    (P₂₃.coords_eq r₂₂.1 r₃₂.1 (compB_heq_unpack h23 hr23).1
      r₂₂.2 r₃₂.2 (compB_heq_unpack h23 hr23).2)
  have hb3m := bridge_3_23_34 d r₃₂ r₃₃ hr3m
  have hb34 := congrArg toTriple34
    (P₃₄.coords_eq r₃₃.1 r₄₃.1 (compB_heq_unpack h34 hr34).1
      r₃₃.2 r₄₃.2 (compB_heq_unpack h34 hr34).2)
  have hb4e := bridge_3_4 d r₄₃ r₄ hr4e
  have htriple : triple0 d r = triple4 d r₄ :=
    hb01.trans (hb12.trans (hb2m.trans (hb23.trans (hb3m.trans (hb34.trans hb4e)))))
  rw [hr_eq] at htriple
  exact AssocTriple.proj_eq htriple

end CompatibleComposite

end Papers.arxiv_2503_17191
