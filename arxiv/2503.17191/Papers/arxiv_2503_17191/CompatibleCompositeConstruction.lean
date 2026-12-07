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

public import Papers.arxiv_2503_17191.CompatibleCompositeAssocPos

/-!
# Constructing a Compatible Composite from a Distributive Law

Formalization of Proposition `distr-law-to-composite`
(`mainmatter/composite-monad-cont.tex:24–39`) — proving the left/right unit, monadic container
morphism, and middle unitary laws of `mainmatter/composite-monad-cont.tex:13–18` — of Chris Purdy
and Stefania Damato, *"Distributive Laws of Monadic Containers"* (`arXiv:2503.17191v2`).

## Main declarations

- `Papers.arxiv_2503_17191.CompatibleComposite.ofDistributiveLaw`: constructs a compatible
  composite monadic container of `M_S` over `M_T` from any `MonadicDistributiveLaw M_T M_S`
  (a distributive law of `M_S` over `M_T` under Beck's convention).

## Source correspondence

- `mainmatter/composite-monad-cont.tex`:
  - Proposition `distr-law-to-composite` (`mainmatter/composite-monad-cont.tex:24–39`):
    `CompatibleComposite.ofDistributiveLaw`.
  - Left and right unit laws (`mainmatter/composite-monad-cont.tex:13,36–38`):
    `compOfDistrLaw_left_unit_shape`, `compOfDistrLaw_left_unit_pos`,
    `compOfDistrLaw_right_unit_shape`, `compOfDistrLaw_right_unit_pos`.
  - Left and right monadic container morphism laws (`mainmatter/composite-monad-cont.tex:14,36–38`):
    `compOfDistrLaw_inl_map_σ`, `compOfDistrLaw_inl_map_pr_1`, `compOfDistrLaw_inl_map_pr_2`,
    `compOfDistrLaw_inr_map_σ`, `compOfDistrLaw_inr_map_pr_1`, `compOfDistrLaw_inr_map_pr_2`.
  - Middle unitary laws (`mainmatter/composite-monad-cont.tex:15–18,36–38`):
    `compOfDistrLaw_middle_shape`, `compOfDistrLaw_middle_pos_1`, `compOfDistrLaw_middle_pos_2`.
-/

public section

namespace Papers.arxiv_2503_17191

universe u uA₁ uB₁ uA₂ uB₂

namespace CompatibleComposite

/-! ### 1. Left and right unit laws (`mainmatter/composite-monad-cont.tex:13,36–38`) -/

private lemma left_unit_pos_of_eq {C : PFunctor.{uA₁, uB₁}} (M : MonadicContainer C)
    {t : C.A} (ht : t = M.ι) {g : C.B t → C.A} {s : C.A}
    (hg : ∀ q, g q = s) (p : C.B (M.σ t g)) :
    (M.pr p).2 ≍ p := by
  subst ht
  have hg' : g = fun _ ↦ s := funext hg
  subst hg'
  exact M.left_unit_pos p

private lemma right_unit_pos_of_eq {C : PFunctor.{uA₁, uB₁}} (M : MonadicContainer C)
    {s : C.A} {g : C.B s → C.A} (hg : ∀ p, g p = M.ι) (p : C.B (M.σ s g)) :
    (M.pr p).1 ≍ p := by
  have hg' : g = fun _ ↦ M.ι := funext hg
  subst hg'
  exact M.right_unit_pos p

/-- Left unit shape law (`mainmatter/composite-monad-cont.tex:13,36–38`). -/
lemma compOfDistrLaw_left_unit_shape {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) (x : (C_S.comp C_T).A) :
    compOfDistrLawSigma d ⟨M_S.ι, fun _ ↦ M_T.ι⟩ (fun _ ↦ x) = x := by
  obtain ⟨s, f⟩ := x
  simp only [compOfDistrLawSigma_apply]
  have hs : M_S.σ M_S.ι (fun _ ↦ d.u₁ M_T.ι (fun _ ↦ s)) = s := by
    have hfun : (fun _ : C_S.B M_S.ι ↦ d.u₁ M_T.ι (fun _ ↦ s)) = fun _ ↦ s :=
      funext fun _ ↦ d.unit_ιS_s₁ s
    rw [hfun]
    exact M_S.left_unit_shape s
  refine compA_eq_of_heq hs ?_
  intro p₁ p₂ hp
  have hp_heq : (M_S.pr p₁).2 ≍ p₂ := (M_S.left_unit_pos p₁).trans hp
  have hu2 : d.u₂ M_T.ι (fun _ ↦ s) (M_S.pr p₁).2 = M_T.ι := d.unit_ιS_s₂ s (M_S.pr p₁).2
  have hinner :
      M_T.σ (d.u₂ M_T.ι (fun _ ↦ s) (M_S.pr p₁).2)
        (fun q ↦ f (d.v₂ (M_S.pr p₁).2 q)) =
      M_T.σ M_T.ι (fun _ ↦ f p₂) := by
    have hv : ∀ q : C_T.B (d.u₂ M_T.ι (fun _ ↦ s) (M_S.pr p₁).2),
        f (d.v₂ (M_S.pr p₁).2 q) = f p₂ := fun q ↦
      congrArg f (eq_of_heq ((d.unit_ιS_p₂ (M_S.pr p₁).2 q).trans hp_heq))
    have hfun : (fun q ↦ f (d.v₂ (M_S.pr p₁).2 q)) = fun _ ↦ f p₂ := funext hv
    rw [hfun]
    generalize d.u₂ M_T.ι (fun _ ↦ s) (M_S.pr p₁).2 = t' at hu2
    subst hu2
    rfl
  rw [hinner]
  exact M_T.left_unit_shape (f p₂)

/-- Left unit position law (`mainmatter/composite-monad-cont.tex:13,36–38`). -/
lemma compOfDistrLaw_left_unit_pos {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) {x : (C_S.comp C_T).A}
    (pq : (C_S.comp C_T).B (compOfDistrLawSigma d ⟨M_S.ι, fun _ ↦ M_T.ι⟩ (fun _ ↦ x))) :
    (compOfDistrLawPr d pq).2 ≍ pq := by
  obtain ⟨s, f⟩ := x
  simp only [compOfDistrLawPr_apply]
  have hs : M_S.σ M_S.ι (fun _ ↦ d.u₁ M_T.ι (fun _ ↦ s)) = s := by
    have hfun : (fun _ : C_S.B M_S.ι ↦ d.u₁ M_T.ι (fun _ ↦ s)) = fun _ ↦ s :=
      funext fun _ ↦ d.unit_ιS_s₁ s
    rw [hfun]
    exact M_S.left_unit_shape s
  have hf :
      (fun p : C_S.B (M_S.σ M_S.ι (fun _ ↦ d.u₁ M_T.ι (fun _ ↦ s))) ↦
        M_T.σ (d.u₂ M_T.ι (fun _ ↦ s) (M_S.pr p).2) (fun q ↦ f (d.v₂ (M_S.pr p).2 q))) ≍
      f := by
    refine Function.hfunext (congrArg C_S.B hs) ?_
    intro p₁ p₂ hp
    refine heq_of_eq ?_
    have hp_heq : (M_S.pr p₁).2 ≍ p₂ := (M_S.left_unit_pos p₁).trans hp
    have hu2 : d.u₂ M_T.ι (fun _ ↦ s) (M_S.pr p₁).2 = M_T.ι := d.unit_ιS_s₂ s (M_S.pr p₁).2
    have hinner :
        M_T.σ (d.u₂ M_T.ι (fun _ ↦ s) (M_S.pr p₁).2)
          (fun q ↦ f (d.v₂ (M_S.pr p₁).2 q)) =
        M_T.σ M_T.ι (fun _ ↦ f p₂) := by
      have hv : ∀ q : C_T.B (d.u₂ M_T.ι (fun _ ↦ s) (M_S.pr p₁).2),
          f (d.v₂ (M_S.pr p₁).2 q) = f p₂ := fun q ↦
        congrArg f (eq_of_heq ((d.unit_ιS_p₂ (M_S.pr p₁).2 q).trans hp_heq))
      have hfun : (fun q ↦ f (d.v₂ (M_S.pr p₁).2 q)) = fun _ ↦ f p₂ := funext hv
      rw [hfun]
      generalize d.u₂ M_T.ι (fun _ ↦ s) (M_S.pr p₁).2 = t' at hu2
      subst hu2
      rfl
    rw [hinner]
    exact M_T.left_unit_shape (f p₂)
  let pq1 : C_S.B (M_S.σ M_S.ι (fun _ ↦ d.u₁ M_T.ι (fun _ ↦ s))) := pq.1
  let pq2 : C_T.B (M_T.σ (d.u₂ M_T.ι (fun _ ↦ s) (M_S.pr pq.1).2)
      (fun q ↦ f (d.v₂ (M_S.pr pq.1).2 q))) := pq.2
  have hp1 : (M_S.pr pq.1).2 ≍ pq.1 := M_S.left_unit_pos pq1
  have hp2 : (M_T.pr pq.2).2 ≍ pq.2 :=
    left_unit_pos_of_eq M_T (d.unit_ιS_s₂ s (M_S.pr pq.1).2)
      (fun q ↦ congrArg f (eq_of_heq
        ((d.unit_ιS_p₂ (M_S.pr pq.1).2 q).trans
          (MonadicContainer.eqRec_heq (d.unit_ιS_s₁ s) (M_S.pr pq.1).2).symm)))
      pq2
  exact (compB_heq_of_heq hs hf
    (hp1.symm.trans (d.unit_ιS_p₂ (M_S.pr pq.1).2 (M_T.pr pq.2).1).symm) hp2.symm).symm

/-- Right unit shape law (`mainmatter/composite-monad-cont.tex:13,36–38`). -/
lemma compOfDistrLaw_right_unit_shape {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) (x : (C_S.comp C_T).A) :
    compOfDistrLawSigma d x (fun _ ↦ ⟨M_S.ι, fun _ ↦ M_T.ι⟩) = x := by
  obtain ⟨s, f⟩ := x
  simp only [compOfDistrLawSigma_apply]
  have hs : M_S.σ s (fun p ↦ d.u₁ (f p) (fun _ ↦ M_S.ι)) = s := by
    have hfun : (fun p ↦ d.u₁ (f p) (fun _ ↦ M_S.ι)) = fun _ ↦ M_S.ι :=
      funext fun p ↦ d.unit_ιT_s₁ (f p)
    rw [hfun]
    exact M_S.right_unit_shape s
  refine compA_eq_of_heq hs ?_
  intro p₁ p₂ hp
  rw [M_T.right_unit_shape, d.unit_ιT_s₂ (f (M_S.pr p₁).1) (M_S.pr p₁).2]
  have hp_pos : (M_S.pr p₁).1 = p₂ :=
    eq_of_heq ((right_unit_pos_of_eq M_S (fun p ↦ d.unit_ιT_s₁ (f p)) p₁).trans hp)
  rw [hp_pos]

/-- Right unit position law (`mainmatter/composite-monad-cont.tex:13,36–38`). -/
lemma compOfDistrLaw_right_unit_pos {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) {x : (C_S.comp C_T).A}
    (pq : (C_S.comp C_T).B (compOfDistrLawSigma d x (fun _ ↦ ⟨M_S.ι, fun _ ↦ M_T.ι⟩))) :
    (compOfDistrLawPr d pq).1 ≍ pq := by
  obtain ⟨s, f⟩ := x
  simp only [compOfDistrLawPr_apply]
  have hs : M_S.σ s (fun p ↦ d.u₁ (f p) (fun _ ↦ M_S.ι)) = s := by
    have hfun : (fun p ↦ d.u₁ (f p) (fun _ ↦ M_S.ι)) = fun _ ↦ M_S.ι :=
      funext fun p ↦ d.unit_ιT_s₁ (f p)
    rw [hfun]
    exact M_S.right_unit_shape s
  have hf :
      (fun p : C_S.B (M_S.σ s (fun p ↦ d.u₁ (f p) (fun _ ↦ M_S.ι))) ↦
        M_T.σ (d.u₂ (f (M_S.pr p).1) (fun _ ↦ M_S.ι) (M_S.pr p).2) (fun _ ↦ M_T.ι)) ≍
      f := by
    refine Function.hfunext (congrArg C_S.B hs) ?_
    intro p₁ p₂ hp
    refine heq_of_eq ?_
    rw [M_T.right_unit_shape, d.unit_ιT_s₂ (f (M_S.pr p₁).1) (M_S.pr p₁).2]
    have hp_pos : (M_S.pr p₁).1 = p₂ :=
      eq_of_heq ((right_unit_pos_of_eq M_S (fun p ↦ d.unit_ιT_s₁ (f p)) p₁).trans hp)
    rw [hp_pos]
  let pq1 : C_S.B (M_S.σ s (fun p ↦ d.u₁ (f p) (fun _ ↦ M_S.ι))) := pq.1
  let pq2 : C_T.B (M_T.σ (d.u₂ (f (M_S.pr pq.1).1) (fun _ ↦ M_S.ι) (M_S.pr pq.1).2)
      (fun _ ↦ M_T.ι)) := pq.2
  have hp1 : (M_S.pr pq.1).1 ≍ pq.1 := right_unit_pos_of_eq M_S (fun p ↦ d.unit_ιT_s₁ (f p)) pq1
  have hp2 : (M_T.pr pq.2).1 ≍ pq.2 := M_T.right_unit_pos pq2
  exact (compB_heq_of_heq hs hf hp1.symm
    (hp2.symm.trans (d.unit_ιT_p₁ (M_S.pr pq.1).2 (M_T.pr pq.2).1).symm)).symm

/-!
### 2. Left and right monadic container morphism laws
(`mainmatter/composite-monad-cont.tex:14,36–38`)
-/

/-- Left injection `σ`-compatibility (`mainmatter/composite-monad-cont.tex:14,36–38`). -/
lemma compOfDistrLaw_inl_map_σ {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) (s : C_S.A) (g : C_S.B s → C_S.A) :
    (⟨M_S.σ s g, fun _ ↦ M_T.ι⟩ : (C_S.comp C_T).A) =
      compOfDistrLawSigma d ⟨s, fun _ ↦ M_T.ι⟩ (fun pq ↦ ⟨g pq.1, fun _ ↦ M_T.ι⟩) := by
  simp only [compOfDistrLawSigma_apply]
  have hs : M_S.σ s g = M_S.σ s (fun p ↦ d.u₁ M_T.ι (fun _ ↦ g p)) := by
    congr 1
    funext p
    exact (d.unit_ιS_s₁ (g p)).symm
  refine compA_eq_of_heq hs ?_
  intro p₁ p₂ _
  rw [M_T.right_unit_shape, d.unit_ιS_s₂ (g (M_S.pr p₂).1) (M_S.pr p₂).2]

/-- Left injection first projection compatibility
(`mainmatter/composite-monad-cont.tex:14,36–38`). -/
lemma compOfDistrLaw_inl_map_pr_1 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) {s : C_S.A} {g : C_S.B s → C_S.A}
    (q : (C_S.comp C_T).B ⟨M_S.σ s g, fun _ ↦ M_T.ι⟩) :
    (M_S.pr q.1).1 =
      (compOfDistrLawPr d (compOfDistrLaw_inl_map_σ d s g ▸ q)).1.1 := by
  let q' := compOfDistrLaw_inl_map_σ d s g ▸ q
  have hq : q ≍ q' := (MonadicContainer.eqRec_heq (C := C_S.comp C_T)
    (compOfDistrLaw_inl_map_σ d s g) q).symm
  have hq1 : q.1 ≍ q'.1 := (compB_heq_unpack (compOfDistrLaw_inl_map_σ d s g) hq).1
  have hF : g = fun p ↦ d.u₁ M_T.ι (fun _ ↦ g p) := funext fun p ↦ (d.unit_ιS_s₁ (g p)).symm
  have hpr : M_S.pr q.1 ≍ M_S.pr q'.1 := heq_M_pr M_S rfl (heq_of_eq hF) hq1
  exact eq_of_heq (compB_fst_heq rfl (heq_of_eq hF) hpr)

/-- Left injection second projection compatibility
(`mainmatter/composite-monad-cont.tex:14,36–38`). -/
lemma compOfDistrLaw_inl_map_pr_2 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) {s : C_S.A} {g : C_S.B s → C_S.A}
    (q : (C_S.comp C_T).B ⟨M_S.σ s g, fun _ ↦ M_T.ι⟩) :
    (M_S.pr q.1).2 ≍
      (compOfDistrLawPr d (compOfDistrLaw_inl_map_σ d s g ▸ q)).2.1 := by
  let q' := compOfDistrLaw_inl_map_σ d s g ▸ q
  change (M_S.pr q.1).2 ≍ (compOfDistrLawPr d q').2.1
  rw [compOfDistrLawPr_apply]
  dsimp only
  have hq : q ≍ q' := (MonadicContainer.eqRec_heq (C := C_S.comp C_T)
    (compOfDistrLaw_inl_map_σ d s g) q).symm
  have hq1 : q.1 ≍ q'.1 := (compB_heq_unpack (compOfDistrLaw_inl_map_σ d s g) hq).1
  have hF : g = fun p ↦ d.u₁ M_T.ι (fun _ ↦ g p) := funext fun p ↦ (d.unit_ιS_s₁ (g p)).symm
  have hpr : M_S.pr q.1 ≍ M_S.pr q'.1 := heq_M_pr M_S rfl (heq_of_eq hF) hq1
  have hpr2 : (M_S.pr q.1).2 ≍ (M_S.pr q'.1).2 := compB_snd_heq rfl (heq_of_eq hF) hpr
  exact hpr2.trans (d.unit_ιS_p₂ (t := g (M_S.pr q'.1).1) (M_S.pr q'.1).2 (M_T.pr q'.2).1).symm

/-- Right injection `σ`-compatibility (`mainmatter/composite-monad-cont.tex:14,36–38`). -/
lemma compOfDistrLaw_inr_map_σ {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) (t : C_T.A) (g : C_T.B t → C_T.A) :
    (⟨M_S.ι, fun _ ↦ M_T.σ t g⟩ : (C_S.comp C_T).A) =
      compOfDistrLawSigma d ⟨M_S.ι, fun _ ↦ t⟩ (fun pq ↦ ⟨M_S.ι, fun _ ↦ g pq.2⟩) := by
  simp only [compOfDistrLawSigma_apply]
  have hs : M_S.ι = M_S.σ M_S.ι (fun _ ↦ d.u₁ t (fun _ ↦ M_S.ι)) := by
    have hfun : (fun _ : C_S.B M_S.ι ↦ d.u₁ t (fun _ ↦ M_S.ι)) = fun _ ↦ M_S.ι :=
      funext fun _ ↦ d.unit_ιT_s₁ t
    rw [hfun]
    exact (M_S.left_unit_shape M_S.ι).symm
  refine compA_eq_of_heq hs ?_
  intro _ p₂ _
  refine (sigmaT_eq_of_heq M_T (d.unit_ιT_s₂ t (M_S.pr p₂).2) fun q₁ q₂ hq ↦
    congrArg g (eq_of_heq ((d.unit_ιT_p₁ (M_S.pr p₂).2 q₁).trans hq))).symm

/-- Right injection first projection compatibility
(`mainmatter/composite-monad-cont.tex:14,36–38`). -/
lemma compOfDistrLaw_inr_map_pr_1 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) {t : C_T.A} {g : C_T.B t → C_T.A}
    (q : (C_S.comp C_T).B ⟨M_S.ι, fun _ ↦ M_T.σ t g⟩) :
    (M_T.pr q.2).1 =
      (compOfDistrLawPr d (compOfDistrLaw_inr_map_σ d t g ▸ q)).1.2 := by
  let q' := compOfDistrLaw_inr_map_σ d t g ▸ q
  have hq : q ≍ q' := (MonadicContainer.eqRec_heq (C := C_S.comp C_T)
    (compOfDistrLaw_inr_map_σ d t g) q).symm
  have hq2 : q.2 ≍ q'.2 := (compB_heq_unpack (compOfDistrLaw_inr_map_σ d t g) hq).2
  have hu2 : d.u₂ t (fun _ ↦ M_S.ι) (M_S.pr q'.1).2 = t := d.unit_ιT_s₂ t (M_S.pr q'.1).2
  have hf_heq : (fun r ↦ g (d.v₁ (M_S.pr q'.1).2 r)) ≍ g := by
    refine Function.hfunext (congrArg C_T.B hu2) ?_
    intro r₁ r₂ hr
    have hr_eq : d.v₁ (M_S.pr q'.1).2 r₁ = r₂ :=
      eq_of_heq ((d.unit_ιT_p₁ (M_S.pr q'.1).2 r₁).trans hr)
    exact heq_of_eq (congrArg g hr_eq)
  have hpr : M_T.pr q'.2 ≍ M_T.pr q.2 :=
    heq_M_pr M_T hu2 hf_heq hq2.symm
  have hpr1 : (M_T.pr q'.2).1 ≍ (M_T.pr q.2).1 := compB_fst_heq hu2 hf_heq hpr
  exact eq_of_heq (hpr1.symm.trans (d.unit_ιT_p₁ (M_S.pr q'.1).2 (M_T.pr q'.2).1).symm)

/-- Right injection second projection compatibility
(`mainmatter/composite-monad-cont.tex:14,36–38`). -/
lemma compOfDistrLaw_inr_map_pr_2 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) {t : C_T.A} {g : C_T.B t → C_T.A}
    (q : (C_S.comp C_T).B ⟨M_S.ι, fun _ ↦ M_T.σ t g⟩) :
    (M_T.pr q.2).2 ≍
      (compOfDistrLawPr d (compOfDistrLaw_inr_map_σ d t g ▸ q)).2.2 := by
  let q' := compOfDistrLaw_inr_map_σ d t g ▸ q
  have hq : q ≍ q' := (MonadicContainer.eqRec_heq (C := C_S.comp C_T)
    (compOfDistrLaw_inr_map_σ d t g) q).symm
  have hq2 : q.2 ≍ q'.2 := (compB_heq_unpack (compOfDistrLaw_inr_map_σ d t g) hq).2
  have hu2 : d.u₂ t (fun _ ↦ M_S.ι) (M_S.pr q'.1).2 = t := d.unit_ιT_s₂ t (M_S.pr q'.1).2
  have hf_heq : (fun r ↦ g (d.v₁ (M_S.pr q'.1).2 r)) ≍ g := by
    refine Function.hfunext (congrArg C_T.B hu2) ?_
    intro r₁ r₂ hr
    have hr_eq : d.v₁ (M_S.pr q'.1).2 r₁ = r₂ :=
      eq_of_heq ((d.unit_ιT_p₁ (M_S.pr q'.1).2 r₁).trans hr)
    exact heq_of_eq (congrArg g hr_eq)
  have hpr : M_T.pr q'.2 ≍ M_T.pr q.2 :=
    heq_M_pr M_T hu2 hf_heq hq2.symm
  exact (compB_snd_heq hu2 hf_heq hpr).symm

/-!
### 3. Middle unitary laws (`mainmatter/composite-monad-cont.tex:15–18,36–38`) and construction
-/

/-- Middle unitary shape law (`mainmatter/composite-monad-cont.tex:16,36–38`). -/
lemma compOfDistrLaw_middle_shape {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) (s : C_S.A) (f : C_S.B s → C_T.A) :
    compOfDistrLawSigma d ⟨s, fun _ ↦ M_T.ι⟩ (fun pq ↦ ⟨M_S.ι, fun _ ↦ f pq.1⟩) = ⟨s, f⟩ := by
  simp only [compOfDistrLawSigma_apply]
  have hs : M_S.σ s (fun _ ↦ d.u₁ M_T.ι (fun _ ↦ M_S.ι)) = s := by
    have hfun : (fun _ : C_S.B s ↦ d.u₁ M_T.ι (fun _ ↦ M_S.ι)) = fun _ ↦ M_S.ι :=
      funext fun _ ↦ d.unit_ιS_s₁ M_S.ι
    rw [hfun]
    exact M_S.right_unit_shape s
  refine compA_eq_of_heq hs ?_
  intro p₁ p₂ hp
  rw [d.unit_ιS_s₂ M_S.ι (M_S.pr p₁).2, M_T.left_unit_shape]
  have hp_pos : (M_S.pr p₁).1 = p₂ :=
    eq_of_heq ((right_unit_pos_of_eq M_S (fun _ ↦ d.unit_ιS_s₁ M_S.ι) p₁).trans hp)
  rw [hp_pos]

/-- Middle unitary first position law (`mainmatter/composite-monad-cont.tex:17,36–38`). -/
lemma compOfDistrLaw_middle_pos_1 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) {s : C_S.A} {f : C_S.B s → C_T.A}
    (pq : (C_S.comp C_T).B ⟨s, f⟩) :
    (compOfDistrLawPr d (x := ⟨s, fun _ ↦ M_T.ι⟩)
      (g := fun pq' ↦ ⟨M_S.ι, fun _ ↦ f pq'.1⟩)
      ((compOfDistrLaw_middle_shape d s f).symm ▸ pq)).1.1 = pq.1 := by
  let pq' := (compOfDistrLaw_middle_shape d s f).symm ▸ pq
  have hpq : pq' ≍ pq :=
    MonadicContainer.eqRec_heq (C := C_S.comp C_T)
      (compOfDistrLaw_middle_shape d s f).symm pq
  have hpq1 : pq'.1 ≍ pq.1 := (compB_heq_unpack (compOfDistrLaw_middle_shape d s f) hpq).1
  let pq1 : C_S.B (M_S.σ s (fun _ ↦ d.u₁ M_T.ι (fun _ ↦ M_S.ι))) := pq'.1
  exact eq_of_heq ((right_unit_pos_of_eq M_S (fun _ ↦ d.unit_ιS_s₁ M_S.ι) pq1).trans hpq1)

/-- Middle unitary second position law (`mainmatter/composite-monad-cont.tex:17,36–38`). -/
lemma compOfDistrLaw_middle_pos_2 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) {s : C_S.A} {f : C_S.B s → C_T.A}
    (pq : (C_S.comp C_T).B ⟨s, f⟩) :
    (compOfDistrLawPr d (x := ⟨s, fun _ ↦ M_T.ι⟩)
      (g := fun pq' ↦ ⟨M_S.ι, fun _ ↦ f pq'.1⟩)
      ((compOfDistrLaw_middle_shape d s f).symm ▸ pq)).2.2 ≍ pq.2 := by
  let pq' := (compOfDistrLaw_middle_shape d s f).symm ▸ pq
  have hpq : pq' ≍ pq :=
    MonadicContainer.eqRec_heq (C := C_S.comp C_T)
      (compOfDistrLaw_middle_shape d s f).symm pq
  have hpq2 : pq'.2 ≍ pq.2 := (compB_heq_unpack (compOfDistrLaw_middle_shape d s f) hpq).2
  let pq2 : C_T.B (M_T.σ (d.u₂ M_T.ι (fun _ ↦ M_S.ι) (M_S.pr pq'.1).2)
      (fun _ ↦ f (M_S.pr pq'.1).1)) := pq'.2
  exact (left_unit_pos_of_eq M_T (d.unit_ιS_s₂ M_S.ι (M_S.pr pq'.1).2) (fun _ ↦ rfl) pq2).trans
    hpq2

/-- Compatible composite monadic container of `M_S` over `M_T` constructed from a monadic
container distributive law `d : MonadicDistributiveLaw M_T M_S` (of `M_S` over `M_T` under Beck's
convention; Proposition 5.2 in `mainmatter/composite-monad-cont.tex:24–39`). -/
@[expose]
def ofDistributiveLaw {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) : CompatibleComposite M_S M_T where
  σ := compOfDistrLawSigma d
  pr := compOfDistrLawPr d
  left_unit_shape := compOfDistrLaw_left_unit_shape d
  left_unit_pos := compOfDistrLaw_left_unit_pos d
  right_unit_shape := compOfDistrLaw_right_unit_shape d
  right_unit_pos := compOfDistrLaw_right_unit_pos d
  assoc_shape := compOfDistrLaw_assoc_shape d
  assoc_pos_1 pq := (compOfDistrLaw_assoc_pos d pq).1
  assoc_pos_21 pq := (compOfDistrLaw_assoc_pos d pq).2.1
  assoc_pos_22 pq := (compOfDistrLaw_assoc_pos d pq).2.2
  inl_map_σ := compOfDistrLaw_inl_map_σ d
  inl_map_pr_1 := compOfDistrLaw_inl_map_pr_1 d
  inl_map_pr_2 := compOfDistrLaw_inl_map_pr_2 d
  inr_map_σ := compOfDistrLaw_inr_map_σ d
  inr_map_pr_1 := compOfDistrLaw_inr_map_pr_1 d
  inr_map_pr_2 := compOfDistrLaw_inr_map_pr_2 d
  middle_shape := compOfDistrLaw_middle_shape d
  middle_pos_1 := compOfDistrLaw_middle_pos_1 d
  middle_pos_2 := compOfDistrLaw_middle_pos_2 d

@[simp]
lemma ofDistributiveLaw_σ {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S) :
    (ofDistributiveLaw d).σ = compOfDistrLawSigma d :=
  rfl

@[simp]
lemma ofDistributiveLaw_pr {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_T M_S)
    {x : (C_S.comp C_T).A} {g : (C_S.comp C_T).B x → (C_S.comp C_T).A}
    (pq : (C_S.comp C_T).B (compOfDistrLawSigma d x g)) :
    (ofDistributiveLaw d).pr pq = compOfDistrLawPr d pq :=
  rfl

end CompatibleComposite

end Papers.arxiv_2503_17191
