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

public import Papers.arxiv_2503_17191.CompatibleCompositeConstruction

/-!
# No-Go Theorems for Distributive Laws of Monadic Containers

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Section 7 (`mainmatter/no-go-theorems.tex`) and Appendix B
(`proofs/no-go-proofs.tex`, `proofs/list-cont-s3.tex`) of Chris Purdy and Stefania Damato,
*"Distributive Laws of Monadic Containers"* (`arXiv:2503.17191v2`), establishing constant shapes as
left-zeros, the `(S3)` property (with both shape and position equations), the unconditional
composite `(S3)` lemma, the unconditional "too many constants" no-go theorem, and its instantiation
ruling out distributive laws of the list monadic container over multi-exception coproduct monadic
containers.

## Main declarations

- `Papers.arxiv_2503_17191.MonadicContainer.IsConstantShape`,
  `Papers.arxiv_2503_17191.MonadicContainer.constantShape_sigma_eq`: constant shapes (`P s ≃ ⊥`)
  and the left-zero law `σ s f = s`.
- `Papers.arxiv_2503_17191.MonadicContainer.SatisfiesS3At`,
  `Papers.arxiv_2503_17191.MonadicContainer.HasS3Property`: the `(S3)` property (including the
  position equation `(M.pr p').1 = p`) and its analysis for `listMonadicContainer`,
  `stateMonadicContainer`, and `coprodMonadicContainer`.
- `Papers.arxiv_2503_17191.composite_s3`: unconditional composite `(S3)` lemma.
- `Papers.arxiv_2503_17191.too_many_constants`: unconditional "too many constants" no-go theorem.
- `Papers.arxiv_2503_17191.no_list_over_coprod_distrLaw`: non-existence of distributive laws of
  `listMonadicContainer` over `coprodMonadicContainer E` when `E` has two distinct elements.
- `Papers.arxiv_2503_17191.compatibleComposite_direction_counterexample`,
  `Papers.arxiv_2503_17191.coprod_list_distrLaw_orientation`: orientation asymmetry between
  distributive laws of `coprodMonadicContainer Bool` over `listMonadicContainer` and the reverse
  direction.
- `Papers.arxiv_2503_17191.composite_s3_coprod_list_witness`,
  `Papers.arxiv_2503_17191.composite_s3_list_reader_witness`,
  `Papers.arxiv_2503_17191.too_many_constants_list_maybe_witness`: non-vacuity witnesses for
  `composite_s3` and `too_many_constants`.

## Source correspondence

- `mainmatter/no-go-theorems.tex`, `proofs/no-go-proofs.tex`, and
  `proofs/list-cont-s3.tex`:
  - Constant shapes and left-zero lemma (`mainmatter/no-go-theorems.tex:16–19`):
    `MonadicContainer.IsConstantShape`, `MonadicContainer.constantShape_sigma_eq`.
  - `(S3)` property and examples (`mainmatter/no-go-theorems.tex:21–39`,
    `proofs/list-cont-s3.tex`): `MonadicContainer.SatisfiesS3At`, `MonadicContainer.HasS3Property`,
    `listMonadicContainer_satisfiesS3At`, `listMonadicContainer_hasS3Property`,
    `stateMonadicContainer_s3_shape`, `stateMonadicContainer_satisfiesS3At_iff_subsingleton`,
    `stateMonadicContainer_hasS3Property_iff`,
    `stateMonadicContainer_not_hasS3Property_of_nontrivial`.
  - Composite `(S3)` (Lemma 7.3, `mainmatter/no-go-theorems.tex:41–52`,
    `proofs/no-go-proofs.tex:3–36`): `composite_s3`.
  - Too many constants (Theorem 7.4, `mainmatter/no-go-theorems.tex:54–59`,
    `proofs/no-go-proofs.tex:38–85`): `too_many_constants`.
  - List-over-coproduct no-go example (Example 7.5, `mainmatter/no-go-theorems.tex:64–66`):
    `no_list_over_coprod_distrLaw`.
-/

public section

namespace Papers.arxiv_2503_17191

universe u uA uB uA₁ uB₁ uA₂ uB₂

/-! ### 1. Constant shapes and `(S3)` property -/

namespace MonadicContainer

/-- A shape `s : C.A` is constant if its position type `C.B s` is empty (`P s ≃ ⊥`,
`mainmatter/no-go-theorems.tex:16–19`). -/
@[expose]
def IsConstantShape {C : PFunctor.{uA, uB}} (_M : MonadicContainer C) (s : C.A) : Prop :=
  IsEmpty (C.B s)

/-- Unfolding equivalence for `MonadicContainer.IsConstantShape`. -/
lemma isConstantShape_iff {C : PFunctor.{uA, uB}} (M : MonadicContainer C) (s : C.A) :
    M.IsConstantShape s ↔ IsEmpty (C.B s) :=
  Iff.rfl

/-- Constant shapes are left-zeros for `σ`: if `IsEmpty (C.B s)` then `M.σ s f = s` for all
`f : C.B s → C.A` (`mainmatter/no-go-theorems.tex:16–19`). -/
lemma constantShape_sigma_eq {C : PFunctor.{uA, uB}} (M : MonadicContainer C)
    {s : C.A} (hs : M.IsConstantShape s) (f : C.B s → C.A) :
    M.σ s f = s := by
  have hf : f = fun _ ↦ M.ι := funext fun p ↦ hs.elim p
  rw [hf, M.right_unit_shape]

/-- The `(S3)` property witnessed at `(s, f)`: `C.B s` is nonempty, and for every `p : C.B s`,
replacing the `p`-th branch of `f` with `M.ι` collapses `M.σ s fp` to `M.ι` and sends every
position `p' : C.B (M.σ s fp)` under `(M.pr p').1` to `p`
(`mainmatter/no-go-theorems.tex:21–37`). -/
@[expose]
def SatisfiesS3At {C : PFunctor.{uA, uB}} (M : MonadicContainer C)
    (s : C.A) (f : C.B s → C.A) : Prop :=
  Nonempty (C.B s) ∧
    ∀ p : C.B s,
      let fp : C.B s → C.A := fun p' ↦ by classical exact if p = p' then M.ι else f p'
      M.σ s fp = M.ι ∧ ∀ p' : C.B (M.σ s fp), (M.pr p').1 = p

/-- Unfolding equivalence for `MonadicContainer.SatisfiesS3At`. -/
lemma satisfiesS3At_iff {C : PFunctor.{uA, uB}} (M : MonadicContainer C)
    (s : C.A) (f : C.B s → C.A) :
    M.SatisfiesS3At s f ↔
      Nonempty (C.B s) ∧
        ∀ p : C.B s,
          let fp : C.B s → C.A := fun p' ↦ by classical exact if p = p' then M.ι else f p'
          M.σ s fp = M.ι ∧ ∀ p' : C.B (M.σ s fp), (M.pr p').1 = p :=
  Iff.rfl

/-- A monadic container satisfies the `(S3)` property if there exist `s` and `f` witnessing
`SatisfiesS3At s f` (`mainmatter/no-go-theorems.tex:21–37`). -/
@[expose]
def HasS3Property {C : PFunctor.{uA, uB}} (M : MonadicContainer C) : Prop :=
  ∃ s f, M.SatisfiesS3At s f

/-- Unfolding equivalence for `MonadicContainer.HasS3Property`. -/
lemma hasS3Property_iff {C : PFunctor.{uA, uB}} (M : MonadicContainer C) :
    M.HasS3Property ↔ ∃ s f, M.SatisfiesS3At s f :=
  Iff.rfl

end MonadicContainer

/-- Shape `0` is a constant shape of `listMonadicContainer`. -/
lemma listMonadicContainer_isConstantShape_zero :
    listMonadicContainer.IsConstantShape 0 :=
  ⟨Fin.elim0⟩

/-- Positive shapes `n + 1` are not constant shapes of `listMonadicContainer`. -/
lemma listMonadicContainer_not_isConstantShape_succ (n : ℕ) :
    ¬ listMonadicContainer.IsConstantShape (n + 1) :=
  fun h ↦ h.elim ⟨0, Nat.zero_lt_succ n⟩

/-- Exception shapes `.inr e` are constant shapes of `coprodMonadicContainer E`. -/
lemma coprodMonadicContainer_isConstantShape_inr (E : Type u) (e : E) :
    (coprodMonadicContainer E).IsConstantShape (.inr e) :=
  ⟨fun x ↦ PEmpty.elim x⟩

/-- `listMonadicContainer` satisfies `(S3)` (both shape and position equations) at every positive
length `n + 1` with `f = const 0` (`mainmatter/no-go-theorems.tex:39`,
`proofs/list-cont-s3.tex`). -/
lemma listMonadicContainer_satisfiesS3At (n : ℕ) :
    listMonadicContainer.SatisfiesS3At (n + 1) (fun _ ↦ 0) := by
  refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩⟩, fun p ↦ ?_⟩
  dsimp only
  refine ⟨?_, fun p' ↦ ?_⟩
  · rw [listMonadicContainer_σ]
    refine (Finset.sum_eq_single p
      (fun _ _ hb ↦ by
        split_ifs with h
        · exact absurd h.symm hb
        · rfl)
      (fun hp ↦ absurd (Finset.mem_univ _) hp)).trans ?_
    split_ifs with h
    · rfl
    · exact absurd rfl h
  · change (finSigmaFinEquiv.symm p').1 = p
    rcases finSigmaFinEquiv.symm p' with ⟨i, r⟩
    dsimp only
    by_contra hne
    split_ifs at r with hp
    · exact absurd hp.symm hne
    · exact Fin.elim0 r

/-- `listMonadicContainer` satisfies the `(S3)` property. -/
lemma listMonadicContainer_hasS3Property : listMonadicContainer.HasS3Property :=
  ⟨1, fun _ ↦ 0, listMonadicContainer_satisfiesS3At 0⟩

/-- `stateMonadicContainer S` satisfies the shape equation of `(S3)` at `id` with `f _ y = y` for
any type `S` (`mainmatter/no-go-theorems.tex:39`). -/
lemma stateMonadicContainer_s3_shape (S : Type u) (p : S) :
    (stateMonadicContainer S).σ _root_.id
        (fun p' ↦ by classical exact if p = p' then (stateMonadicContainer S).ι else fun y ↦ y) =
      (stateMonadicContainer S).ι := by
  funext x
  rw [stateMonadicContainer_σ]
  split_ifs <;> rfl

/-- For nonempty `S`, `stateMonadicContainer S` satisfies `(S3)` at `(id, fun _ y ↦ y)` if and
only if `S` is a subsingleton (`mainmatter/no-go-theorems.tex:39`). -/
lemma stateMonadicContainer_satisfiesS3At_iff_subsingleton (S : Type u) [Nonempty S] :
    (stateMonadicContainer S).SatisfiesS3At _root_.id (fun _ y ↦ y) ↔ Subsingleton S := by
  constructor
  · intro ⟨_, h⟩
    refine ⟨fun a b ↦ ?_⟩
    exact (h b).2 a
  · intro _
    refine ⟨inferInstance, fun p ↦ ⟨stateMonadicContainer_s3_shape S p, fun p' ↦ ?_⟩⟩
    exact Subsingleton.elim p' p

/-- `stateMonadicContainer S` satisfies `(S3)` if and only if `S` is nonempty and a subsingleton
(`mainmatter/no-go-theorems.tex:39`). -/
lemma stateMonadicContainer_hasS3Property_iff (S : Type u) :
    (stateMonadicContainer S).HasS3Property ↔ Nonempty S ∧ Subsingleton S := by
  constructor
  · rintro ⟨_, _, hne, h⟩
    refine ⟨hne, ⟨fun a b ↦ ?_⟩⟩
    exact (h b).2 a
  · rintro ⟨hne, hsub⟩
    have : Nonempty S := hne
    exact ⟨_root_.id, fun _ y ↦ y,
      (stateMonadicContainer_satisfiesS3At_iff_subsingleton S).mpr hsub⟩

/-- A nontrivial state type `S` violates the `(S3)` position equation and hence fails `(S3)`
(`mainmatter/no-go-theorems.tex:39`). -/
lemma stateMonadicContainer_not_hasS3Property_of_nontrivial (S : Type u) [Nontrivial S] :
    ¬ (stateMonadicContainer S).HasS3Property := by
  intro h
  have hsub : Subsingleton S := ((stateMonadicContainer_hasS3Property_iff S).mp h).2
  exact not_subsingleton S hsub

/-! ### 2. Composite `(S3)` and "too many constants" no-go theorem -/

/-- Helper transferring `IsConstantShape` across an equality of shapes. -/
private lemma isConstantShape_of_eq {C : PFunctor.{uA, uB}} {M : MonadicContainer C}
    {t t' : C.A} (ht : M.IsConstantShape t) (h : t' = t) :
    M.IsConstantShape t' := by
  subst h
  exact ht

/-- Composite `(S3)` lemma (Lemma 7.3, `mainmatter/no-go-theorems.tex:41–52`,
`proofs/no-go-proofs.tex:3–36`): if `M_S` satisfies `(S3)` at `(s, f)`, then any distributive law
`d` of `M_S` over `M_T` satisfies `d.u₁ s (fun p' ↦ if p' = p then t else M_T.ι) = t`. -/
theorem composite_s3 {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_S M_T)
    {s : C_S.A} {f : C_S.B s → C_S.A} (hS3 : M_S.SatisfiesS3At s f)
    (p : C_S.B s) (t : C_T.A) :
    d.u₁ s (fun p' ↦ by classical exact if p' = p then t else M_T.ι) = t := by
  classical
  let g_S : C_S.B s → C_S.A :=
    fun p' ↦ by classical exact if p = p' then M_S.ι else f p'
  let g_T : (Σ p' : C_S.B s, C_S.B (g_S p')) → C_T.A :=
    fun pq ↦ by classical exact if pq.1 = p then t else M_T.ι
  have hstep1 : (fun p' ↦ by classical exact if p' = p then t else M_T.ι) =
      fun p' ↦ d.u₁ (g_S p') (fun q' ↦ g_T ⟨p', q'⟩) := by
    funext p'
    by_cases hp' : p' = p
    · subst hp'
      have hgS : g_S p' = M_S.ι := by simp [g_S]
      have hgT : (fun q' ↦ g_T ⟨p', q'⟩) = fun _ ↦ t := funext fun _ ↦ by simp [g_T]
      have hu : ∀ (a : C_S.A) (ha : a = M_S.ι) (h' : C_S.B a → C_T.A) (hh : h' = fun _ ↦ t),
          t = d.u₁ a h' := by
        intro a ha h' hh
        subst ha; subst hh
        exact (d.unit_ιS_s₁ t).symm
      have hlhs : (by classical exact if p' = p' then t else M_T.ι) = t := by simp
      exact hlhs.trans (hu (g_S p') hgS _ hgT)
    · have hp'_symm : p ≠ p' := Ne.symm hp'
      have hgS : g_S p' = f p' := by simp [g_S, hp'_symm]
      have hgT : (fun q' ↦ g_T ⟨p', q'⟩) = fun _ ↦ M_T.ι := funext fun _ ↦ by simp [g_T, hp']
      have hu : ∀ (a : C_S.A) (ha : a = f p') (h' : C_S.B a → C_T.A) (hh : h' = fun _ ↦ M_T.ι),
          M_T.ι = d.u₁ a h' := by
        intro a ha h' hh
        subst ha; subst hh
        exact (d.unit_ιT_s₁ (f p')).symm
      have hlhs : (by classical exact if p' = p then t else M_T.ι) = M_T.ι := by simp [hp']
      exact hlhs.trans (hu (g_S p') hgS _ hgT)
  rw [hstep1, ← d.mul_S_s₁ s g_S g_T]
  obtain ⟨hσ, hpos⟩ := hS3.2 p
  have hconst : g_T ∘ M_S.pr = fun _ ↦ t := by
    funext q
    dsimp only [Function.comp, g_T]
    rw [hpos q]
    simp
  rw [hconst]
  have htrans : ∀ (s' : C_S.A) (hs' : s' = M_S.ι), d.u₁ s' (fun _ ↦ t) = t := by
    intro s' hs'
    subst hs'
    exact d.unit_ιS_s₁ t
  exact htrans (M_S.σ s g_S) hσ

/-- "Too many constants" no-go theorem (Theorem 7.4, `mainmatter/no-go-theorems.tex:54–59`,
`proofs/no-go-proofs.tex:38–85`): if `M_S` satisfies `(S3)` at `(s, f)` with two distinct positions
`p₁ ≠ p₂`, and `d` is a distributive law of `M_S` over `M_T`, then any two constant shapes `t₀, t₁`
in `M_T` are equal. -/
theorem too_many_constants {C_S : PFunctor.{uA₁, uB₁}} {C_T : PFunctor.{uA₂, uB₂}}
    {M_S : MonadicContainer C_S} {M_T : MonadicContainer C_T}
    (d : MonadicDistributiveLaw M_S M_T)
    {s : C_S.A} {f : C_S.B s → C_S.A} (hS3 : M_S.SatisfiesS3At s f)
    {p₁ p₂ : C_S.B s} (hp : p₁ ≠ p₂)
    {t₀ t₁ : C_T.A} (ht₀ : M_T.IsConstantShape t₀) (ht₁ : M_T.IsConstantShape t₁) :
    t₀ = t₁ := by
  classical
  have hhalf : ∀ {q₁ q₂ : C_S.B s} {c₀ c₁ : C_T.A},
      M_T.IsConstantShape c₀ →
      c₀ = d.u₁ s (fun y ↦ if y = q₁ then c₀ else if y = q₂ then c₁ else M_T.ι) := by
    intro q₁ q₂ c₀ c₁ hc₀
    let k₁ : C_S.B s → C_T.A := fun y ↦ if y = q₁ then c₀ else M_T.ι
    let k₂ : (Σ y : C_S.B s, C_T.B (k₁ y)) → C_T.A :=
      fun yz ↦ if yz.1 = q₂ then c₁ else M_T.ι
    have hσ_eq : (fun y ↦ M_T.σ (k₁ y) (fun z ↦ k₂ ⟨y, z⟩)) =
        fun y ↦ if y = q₁ then c₀ else if y = q₂ then c₁ else M_T.ι := by
      funext y
      by_cases hy₁ : y = q₁
      · subst hy₁
        have hk₁ : k₁ y = c₀ := by simp [k₁]
        have hk₀ : M_T.IsConstantShape (k₁ y) := isConstantShape_of_eq hc₀ hk₁
        simp [M_T.constantShape_sigma_eq hk₀, hk₁]
      · by_cases hy₂ : y = q₂
        · subst hy₂
          have hk₁ : k₁ y = M_T.ι := by simp [k₁, hy₁]
          have hk₂ : (fun z ↦ k₂ ⟨y, z⟩) = fun _ ↦ c₁ := funext fun _ ↦ by simp [k₂]
          rw [hk₂]
          have htr : ∀ (t' : C_T.A) (ht' : t' = M_T.ι), M_T.σ t' (fun _ ↦ c₁) = c₁ := by
            intro t' ht'
            subst ht'
            exact M_T.left_unit_shape c₁
          simp [htr (k₁ y) hk₁, hy₁]
        · have hk₁ : k₁ y = M_T.ι := by simp [k₁, hy₁]
          have hk₂ : (fun z ↦ k₂ ⟨y, z⟩) = fun _ ↦ M_T.ι := funext fun _ ↦ by simp [k₂, hy₂]
          rw [hk₂]
          have htr : ∀ (t' : C_T.A) (ht' : t' = M_T.ι), M_T.σ t' (fun _ ↦ M_T.ι) = M_T.ι := by
            intro t' ht'
            subst ht'
            exact M_T.left_unit_shape M_T.ι
          simp [htr (k₁ y) hk₁, hy₁, hy₂]
    have hcomp := composite_s3 d hS3 q₁ c₀
    have hcomp' : d.u₁ s k₁ = c₀ := by
      convert hcomp using 2
    have hconst_u : M_T.IsConstantShape (d.u₁ s k₁) := isConstantShape_of_eq hc₀ hcomp'
    calc
      c₀ = d.u₁ s k₁ := hcomp'.symm
      _ = M_T.σ (d.u₁ s k₁) (fun q ↦ d.u₁ (d.u₂ s k₁ q) (fun p ↦ k₂ ⟨d.v₁ q p, d.v₂ q p⟩)) :=
        (M_T.constantShape_sigma_eq hconst_u _).symm
      _ = d.u₁ s (fun y ↦ M_T.σ (k₁ y) (fun z ↦ k₂ ⟨y, z⟩)) :=
        (d.mul_T_s₁ s k₁ k₂).symm
      _ = d.u₁ s (fun y ↦ if y = q₁ then c₀ else if y = q₂ then c₁ else M_T.ι) := by
        rw [hσ_eq]
  have h₁ := hhalf (q₁ := p₁) (q₂ := p₂) (c₀ := t₀) (c₁ := t₁) ht₀
  have h₂ := hhalf (q₁ := p₂) (q₂ := p₁) (c₀ := t₁) (c₁ := t₀) ht₁
  have hfun : (fun y ↦ if y = p₁ then t₀ else if y = p₂ then t₁ else M_T.ι) =
      fun y ↦ if y = p₂ then t₁ else if y = p₁ then t₀ else M_T.ι := by
    funext y
    split_ifs with hy₁ hy₂ hy₂'
    · exact absurd (hy₁.symm.trans hy₂) hp
    · rfl
    · rfl
    · rfl
  exact h₁.trans ((congrArg (d.u₁ s) hfun).trans h₂.symm)

/-- Non-existence of a monadic container distributive law of `listMonadicContainer` over
`coprodMonadicContainer E` whenever `E` contains two distinct elements
(`mainmatter/no-go-theorems.tex:64–66`). -/
theorem no_list_over_coprod_distrLaw (E : Type u) (e₀ e₁ : E) (hne : e₀ ≠ e₁)
    (d : MonadicDistributiveLaw listMonadicContainer (coprodMonadicContainer E)) :
    False := by
  have hp : (⟨0, Nat.zero_lt_two⟩ : Fin 2) ≠ ⟨1, Nat.one_lt_two⟩ := by decide
  have ht₀ := coprodMonadicContainer_isConstantShape_inr E e₀
  have ht₁ := coprodMonadicContainer_isConstantShape_inr E e₁
  have heq := too_many_constants d (listMonadicContainer_satisfiesS3At 1) hp ht₀ ht₁
  exact hne (Sum.inr.inj heq)

/-- Counterexample showing that a compatible composite of `listMonadicContainer` over
`coprodMonadicContainer Bool` exists (via `coprodDistrLaw listMonadicContainer Bool`), whereas no
monadic container distributive law exists in the opposite direction
(`composite-monad-cont.tex:25,42`). -/
theorem compatibleComposite_direction_counterexample :
    Nonempty (CompatibleComposite listMonadicContainer (coprodMonadicContainer Bool)) ∧
      IsEmpty (MonadicDistributiveLaw listMonadicContainer (coprodMonadicContainer Bool)) :=
  ⟨⟨CompatibleComposite.ofDistributiveLaw (coprodDistrLaw listMonadicContainer Bool)⟩,
   ⟨fun d ↦ no_list_over_coprod_distrLaw Bool false true Bool.false_ne_true d⟩⟩

/-- Orientation asymmetry between `mainmatter/distr-laws.tex:26,76` and
`mainmatter/no-go-theorems.tex:42,55,65`: `coprodDistrLaw listMonadicContainer Bool` distributes
`coprodMonadicContainer Bool` over `listMonadicContainer`, whereas no monadic container
distributive law exists in the opposite direction `listMonadicContainer` over
`coprodMonadicContainer Bool`. -/
theorem coprod_list_distrLaw_orientation :
    Nonempty (MonadicDistributiveLaw (coprodMonadicContainer Bool) listMonadicContainer) ∧
      IsEmpty (MonadicDistributiveLaw listMonadicContainer (coprodMonadicContainer Bool)) :=
  ⟨⟨coprodDistrLaw listMonadicContainer Bool⟩,
   ⟨fun d ↦ no_list_over_coprod_distrLaw Bool false true Bool.false_ne_true d⟩⟩

/-- `coprodMonadicContainer E` satisfies `(S3)` (both shape and position equations) at
`.inl .unit` with `f _ = .inl .unit`. -/
lemma coprodMonadicContainer_satisfiesS3At (E : Type u) :
    (coprodMonadicContainer E).SatisfiesS3At (.inl .unit) (fun _ ↦ .inl .unit) := by
  refine ⟨⟨.unit⟩, fun p ↦ ?_⟩
  cases p
  dsimp only
  refine ⟨?_, fun _ ↦ rfl⟩
  rw [coprodMonadicContainer_σ_inl]
  split_ifs <;> rfl

/-- `coprodMonadicContainer E` satisfies the `(S3)` property. -/
lemma coprodMonadicContainer_hasS3Property (E : Type u) :
    (coprodMonadicContainer E).HasS3Property :=
  ⟨.inl .unit, fun _ ↦ .inl .unit, coprodMonadicContainer_satisfiesS3At E⟩

/-- Non-vacuity witness for `composite_s3`: `coprodMonadicContainer Bool` satisfies `(S3)` at
`.inl .unit`, and `coprodDistrLaw listMonadicContainer Bool` distributes it over
`listMonadicContainer` (which has non-trivial shape type `ℕ` and constant shape `0`). -/
theorem composite_s3_coprod_list_witness :
    (coprodDistrLaw listMonadicContainer Bool).u₁ (.inl .unit)
        (fun p' ↦ if p' = .unit then (5 : ℕ) else listMonadicContainer.ι) =
      5 := by
  convert composite_s3 (coprodDistrLaw listMonadicContainer Bool)
    (coprodMonadicContainer_satisfiesS3At Bool) .unit 5

/-- Non-vacuity witness for `composite_s3` with two distinct positions `p₁ ≠ p₂ : Fin 2`:
`listMonadicContainer` satisfies `(S3)` at `2`, while `readerDistrLaw Bool listMonadicContainer`
distributes `listMonadicContainer` over `readerMonadicContainer Bool` (which has no constant
shapes). -/
theorem composite_s3_list_reader_witness :
    let d := readerDistrLaw Bool listMonadicContainer
    (⟨0, Nat.zero_lt_two⟩ : Fin 2) ≠ ⟨1, Nat.one_lt_two⟩ ∧
      d.u₁ 2 (fun p' ↦
        if p' = ⟨0, Nat.zero_lt_two⟩ then .unit else (readerMonadicContainer Bool).ι) =
        PUnit.unit := by
  refine ⟨by decide, ?_⟩
  convert composite_s3 (readerDistrLaw Bool listMonadicContainer)
    (listMonadicContainer_satisfiesS3At 1) ⟨0, Nat.zero_lt_two⟩ PUnit.unit

/-! ### 3. Non-vacuity witness for `too_many_constants` -/

private lemma coprodB_heq {x y : PUnit.{1} ⊕ PUnit.{1}} (h : x = y)
    (a : (coprodContainer PUnit.{1}).B x) (b : (coprodContainer PUnit.{1}).B y) :
    a ≍ b := by
  subst h
  rcases x with _ | _
  · cases a; cases b; rfl
  · exact PEmpty.elim a

private lemma coprod_σ_eq_inl {x : PUnit.{1} ⊕ PUnit.{1}} (h : x = .inl .unit)
    (g : (coprodContainer PUnit.{1}).B x → PUnit.{1} ⊕ PUnit.{1})
    (q : (coprodContainer PUnit.{1}).B x) :
    (coprodMonadicContainer PUnit.{1}).σ x g = g q := by
  subst h
  cases q
  rfl

private lemma coprod_σ_eq_inr {x : PUnit.{1} ⊕ PUnit.{1}} (h : x = .inr .unit)
    (g : (coprodContainer PUnit.{1}).B x → PUnit.{1} ⊕ PUnit.{1}) :
    (coprodMonadicContainer PUnit.{1}).σ x g = .inr .unit := by
  subst h
  rfl

private noncomputable def listMaybeU₁ (n : ℕ) (f : Fin n → PUnit.{1} ⊕ PUnit.{1}) :
    PUnit.{1} ⊕ PUnit.{1} := by
  classical
  exact if ∃ i, f i = .inr .unit then .inr .unit else .inl .unit

private lemma listMaybeU₁_eq_inr_iff (n : ℕ) (f : Fin n → PUnit.{1} ⊕ PUnit.{1}) :
    listMaybeU₁ n f = .inr .unit ↔ ∃ i, f i = .inr .unit := by
  classical
  dsimp only [listMaybeU₁]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun h' ↦ absurd h' h⟩

private lemma listMaybeU₁_one (t : PUnit.{1} ⊕ PUnit.{1}) :
    listMaybeU₁ 1 (fun _ ↦ t) = t := by
  classical
  rcases t with u | e
  · cases u
    simp [listMaybeU₁]
  · cases e
    exact (listMaybeU₁_eq_inr_iff 1 (fun _ ↦ .inr .unit)).mpr ⟨0, rfl⟩

private lemma listMaybeU₁_const_inl (n : ℕ) :
    listMaybeU₁ n (fun _ ↦ .inl .unit) = .inl .unit := by
  classical
  simp [listMaybeU₁]

private noncomputable def listMaybeV₂ {n : ℕ} {f : Fin n → PUnit.{1} ⊕ PUnit.{1}}
    (q : (coprodContainer PUnit.{1}).B (listMaybeU₁ n f)) (p : Fin n) :
    (coprodContainer PUnit.{1}).B (f p) := by
  classical
  cases hfp : f p with
  | inl _ => exact .unit
  | inr e =>
    cases e
    have hu₁ : listMaybeU₁ n f = .inr .unit := (listMaybeU₁_eq_inr_iff n f).mpr ⟨p, hfp⟩
    have hbot : IsEmpty ((coprodContainer PUnit.{1}).B (listMaybeU₁ n f)) := by
      rw [hu₁]
      exact ⟨fun x ↦ PEmpty.elim x⟩
    exact hbot.elim q

private lemma listMaybe_mul_T_s₁ (n : ℕ) (f : Fin n → PUnit.{1} ⊕ PUnit.{1})
    (g : (Σ p : Fin n, (coprodContainer PUnit.{1}).B (f p)) → PUnit.{1} ⊕ PUnit.{1}) :
    listMaybeU₁ n
        (fun p ↦ (coprodMonadicContainer PUnit.{1}).σ (f p) (fun q' ↦ g ⟨p, q'⟩)) =
      (coprodMonadicContainer PUnit.{1}).σ (listMaybeU₁ n f)
        (fun q ↦ listMaybeU₁ n (fun p ↦ g ⟨p, listMaybeV₂ q p⟩)) := by
  classical
  by_cases hex : ∃ i : Fin n, f i = .inr .unit
  · obtain ⟨i, hi⟩ := hex
    have hLHS : listMaybeU₁ n (fun p ↦ (coprodMonadicContainer PUnit.{1}).σ (f p)
        (fun q' ↦ g ⟨p, q'⟩)) = .inr .unit :=
      (listMaybeU₁_eq_inr_iff n _).mpr ⟨i, coprod_σ_eq_inr hi _⟩
    have hRHS : listMaybeU₁ n f = .inr .unit := (listMaybeU₁_eq_inr_iff n f).mpr ⟨i, hi⟩
    exact hLHS.trans (coprod_σ_eq_inr hRHS _).symm
  · have h1 : listMaybeU₁ n f = .inl .unit := by simp [listMaybeU₁, hex]
    let q₀ : (coprodContainer PUnit.{1}).B (listMaybeU₁ n f) := h1.symm ▸ PUnit.unit
    have hRHS :
        (coprodMonadicContainer PUnit.{1}).σ (listMaybeU₁ n f)
            (fun q ↦ listMaybeU₁ n (fun p ↦ g ⟨p, listMaybeV₂ q p⟩)) =
          listMaybeU₁ n (fun p ↦ g ⟨p, listMaybeV₂ q₀ p⟩) :=
      coprod_σ_eq_inl h1 _ q₀
    have hfun : (fun p ↦ (coprodMonadicContainer PUnit.{1}).σ (f p) (fun q' ↦ g ⟨p, q'⟩)) =
        fun p ↦ g ⟨p, listMaybeV₂ q₀ p⟩ := by
      funext p
      by_cases hfp : f p = .inr .unit
      · exact absurd hfp fun h ↦ hex ⟨p, h⟩
      · have hfp_inl : f p = .inl .unit := by
          cases h : f p with
          | inl u => cases u; rfl
          | inr e => cases e; exact absurd h hfp
        exact coprod_σ_eq_inl hfp_inl (fun q' ↦ g ⟨p, q'⟩) (listMaybeV₂ q₀ p)
    rw [hRHS, hfun]

/-- Distributive law of `listMonadicContainer` over the Maybe monadic container
`coprodMonadicContainer PUnit.{1}` (which has a unique constant shape `.inr .unit`). -/
private noncomputable def listMaybeDistrLaw :
    MonadicDistributiveLaw listMonadicContainer (coprodMonadicContainer PUnit.{1}) where
  u₁ := listMaybeU₁
  u₂ n _ _ := n
  v₁ _ p := p
  v₂ := listMaybeV₂
  unit_ιS_s₁ := listMaybeU₁_one
  unit_ιS_s₂ _ _ := rfl
  unit_ιS_p₁ _ _ := HEq.rfl
  unit_ιS_p₂ {t} q _ := coprodB_heq (listMaybeU₁_one t).symm _ q
  unit_ιT_s₁ := listMaybeU₁_const_inl
  unit_ιT_s₂ _ _ := rfl
  unit_ιT_p₁ _ _ := HEq.rfl
  unit_ιT_p₂ {n} q _ := coprodB_heq (listMaybeU₁_const_inl n).symm _ q
  mul_S_s₁ n f g := by
    classical
    have hiff : (∃ q : Fin (listMonadicContainer.σ n f),
        g (listMonadicContainer.pr q) = .inr .unit) ↔
        ∃ p : Fin n, listMaybeU₁ (f p) (fun p' ↦ g ⟨p, p'⟩) = .inr .unit := by
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨(finSigmaFinEquiv.symm q).1,
          (listMaybeU₁_eq_inr_iff (f _) _).mpr ⟨(finSigmaFinEquiv.symm q).2, hq⟩⟩
      · rintro ⟨p, hp⟩
        obtain ⟨p', hp'⟩ := (listMaybeU₁_eq_inr_iff (f p) _).mp hp
        refine ⟨finSigmaFinEquiv ⟨p, p'⟩, ?_⟩
        change g (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨p, p'⟩)) = .inr .unit
        rw [Equiv.symm_apply_apply]
        exact hp'
    dsimp only [listMaybeU₁]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.mp h₁) h₂
    · exact absurd (hiff.mpr h₂) h₁
    · rfl
  mul_S_s₂ _ _ _ _ := rfl
  mul_S_p₁ _ _ := rfl
  mul_S_p₂₁ _ _ := HEq.rfl
  mul_S_p₂₂ _ _ := coprodB_heq rfl _ _
  mul_T_s₁ := listMaybe_mul_T_s₁
  mul_T_s₂ _ _ _ _ := rfl
  mul_T_p₁ _ _ := rfl
  mul_T_p₂₁ _ _ := coprodB_heq rfl _ _
  mul_T_p₂₂ {n f g} q p := by
    have hsig :
        (⟨p, listMaybeV₂
            ((coprodMonadicContainer PUnit.{1}).pr (listMaybe_mul_T_s₁ n f g ▸ q)).1 p⟩ :
            Σ p' : Fin n, (coprodContainer PUnit.{1}).B (f p')) =
          ⟨p, ((coprodMonadicContainer PUnit.{1}).pr (listMaybeV₂ q p)).1⟩ :=
      Sigma.ext rfl (coprodB_heq rfl _ _)
    exact coprodB_heq (congrArg g hsig) _ _

/-- Genuine non-vacuity witness for `too_many_constants`: `listMonadicContainer` satisfies `(S3)` at
`n = 2` with distinct positions `0 ≠ 1 : Fin 2`, and `listMaybeDistrLaw` distributes it over
`coprodMonadicContainer PUnit.{1}` (which has two distinct shapes `.inl .unit ≠ .inr .unit` and a
unique constant shape `.inr .unit`). -/
theorem too_many_constants_list_maybe_witness :
    ∃ (d : MonadicDistributiveLaw listMonadicContainer (coprodMonadicContainer PUnit.{1})),
      listMonadicContainer.SatisfiesS3At 2 (fun _ ↦ 0) ∧
        (⟨0, Nat.zero_lt_two⟩ : Fin 2) ≠ ⟨1, Nat.one_lt_two⟩ ∧
          (Sum.inl .unit : (coprodContainer PUnit.{1}).A) ≠ .inr .unit ∧
            (coprodMonadicContainer PUnit.{1}).IsConstantShape (.inr .unit) ∧
              d.u₁ 2 (fun _ ↦ .inl .unit) = .inl .unit ∧
                ∀ t₀ t₁ : (coprodContainer PUnit.{1}).A,
                  (coprodMonadicContainer PUnit.{1}).IsConstantShape t₀ →
                  (coprodMonadicContainer PUnit.{1}).IsConstantShape t₁ →
                  t₀ = t₁ := by
  refine ⟨listMaybeDistrLaw, listMonadicContainer_satisfiesS3At 1, by decide,
    Sum.inl_ne_inr, coprodMonadicContainer_isConstantShape_inr PUnit.{1} .unit,
    listMaybeDistrLaw.unit_ιT_s₁ 2, fun t₀ t₁ ht₀ ht₁ ↦ ?_⟩
  exact too_many_constants listMaybeDistrLaw (listMonadicContainer_satisfiesS3At 1)
    (by decide : (⟨0, Nat.zero_lt_two⟩ : Fin 2) ≠ ⟨1, Nat.one_lt_two⟩) ht₀ ht₁

end Papers.arxiv_2503_17191
