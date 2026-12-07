module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurenţiu Leuştean, "Notes on applicative
   matching logic", arXiv:2506.10088 (v3), https://arxiv.org/abs/2506.10088. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2506_10088.Language
public import Papers.arxiv_2506_10088.Subpatterns
public import Papers.arxiv_2506_10088.Variables
public import Papers.arxiv_2506_10088.BinderSpans
public import Papers.arxiv_2506_10088.SubstitutionEVar

import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Insert

/-!
# Set-Variable Substitution in AML

This module formalizes set-variable free-occurrence substitution (`subfS`), substitutability
(`IsFreeForS`), and bounded substitution (`subbS`) from Section 2.7 of Laurenţiu Leuştean,
*Notes on applicative matching logic* (`arXiv:2506.10088v3`), under standard Lean axioms.

## Source correspondence

- `AML-substitution-svar.tex`: `subfS`, `IsFreeForS`, `subbS`,
  `subbS_isFreeForS`.
- `AML-semantics-nu.tex:18`: `isFreeForS_neg_svar`.

## Source erratum verified here

- In `AML-substitution-svar.tex:79`, Example (i) claims that $X \notin FV(\varphi)$ implies $X$ is
  free for $\delta$ in $\varphi$. Under the paper's literal positional definition `IsFreeForS`,
  this fails for $\varphi = \mu V_0.\,\mu V_1.\,V_0$ and $\delta = V_1$ (witnessed by
  `not_isFreeForS_of_not_mem_freeSVar_counterexample`), because $V_0$ occurs free in the inner
  scope $\mu V_1.\,V_0$. The sharp repair `X ∉ occSVar φ` is proved in
  `isFreeForS_of_not_mem_occSVar`.
-/

public section

namespace Papers.arxiv_2506_10088

universe u

section SetVariableSubstitution

variable {Sig : Type u}

/-- Free-occurrence set-variable substitution `Subf^X_δ φ`
(`AML-substitution-svar.tex`). -/
def subfS (X : SVar) (δ φ : Pattern Sig) : Pattern Sig :=
  Pattern.fold (fun z => Pattern.evar z)
    (fun Z => if X = Z then δ else Pattern.svar Z) (fun σ => Pattern.const σ)
    (fun a b _ _ => Pattern.appl a b) (fun a b _ _ => Pattern.imp a b)
    (fun a z _ => Pattern.ex z a)
    (fun a Z ψ => if X = Z then Pattern.mu Z ψ else Pattern.mu Z a) φ

/-- Definitional unfolding of `subfS`. -/
theorem subfS_def (X : SVar) (δ φ : Pattern Sig) :
    subfS X δ φ =
      Pattern.fold (fun z => Pattern.evar z) (fun Z => if X = Z then δ else Pattern.svar Z)
        (fun σ => Pattern.const σ) (fun a b _ _ => Pattern.appl a b)
        (fun a b _ _ => Pattern.imp a b) (fun a z _ => Pattern.ex z a)
        (fun a Z ψ => if X = Z then Pattern.mu Z ψ else Pattern.mu Z a) φ := by
  rw [subfS]

theorem subfS_svar (X Z : SVar) (δ : Pattern Sig) :
    subfS X δ (Pattern.svar Z) = if X = Z then δ else Pattern.svar Z := by simp [subfS]

@[simp] theorem subfS_svar_self (X : SVar) (δ : Pattern Sig) :
    subfS X δ (Pattern.svar X) = δ := by simp [subfS]

@[simp] theorem subfS_svar_ne {X Z : SVar} (h : X ≠ Z) (δ : Pattern Sig) :
    subfS X δ (Pattern.svar Z) = Pattern.svar Z := by simp [subfS, h]

@[simp] theorem subfS_evar (X : SVar) (δ : Pattern Sig) (z : EVar) :
    subfS X δ (Pattern.evar z) = Pattern.evar z := by simp [subfS]

@[simp] theorem subfS_const (X : SVar) (δ : Pattern Sig) (σ : Sig) :
    subfS X δ (Pattern.const σ) = Pattern.const σ := by simp [subfS]

@[simp] theorem subfS_appl (X : SVar) (δ ψ χ : Pattern Sig) :
    subfS X δ (Pattern.appl ψ χ) = Pattern.appl (subfS X δ ψ) (subfS X δ χ) := by simp [subfS]

@[simp] theorem subfS_imp (X : SVar) (δ ψ χ : Pattern Sig) :
    subfS X δ (Pattern.imp ψ χ) = Pattern.imp (subfS X δ ψ) (subfS X δ χ) := by simp [subfS]

@[simp] theorem subfS_ex (X : SVar) (δ : Pattern Sig) (z : EVar) (ψ : Pattern Sig) :
    subfS X δ (Pattern.ex z ψ) = Pattern.ex z (subfS X δ ψ) := by simp [subfS]

theorem subfS_mu (X Z : SVar) (δ ψ : Pattern Sig) :
    subfS X δ (Pattern.mu Z ψ) =
      if X = Z then Pattern.mu Z ψ else Pattern.mu Z (subfS X δ ψ) := by simp [subfS]

@[simp] theorem subfS_mu_self (X : SVar) (δ ψ : Pattern Sig) :
    subfS X δ (Pattern.mu X ψ) = Pattern.mu X ψ := by simp [subfS]

@[simp] theorem subfS_mu_ne {X Z : SVar} (h : X ≠ Z) (δ ψ : Pattern Sig) :
    subfS X δ (Pattern.mu Z ψ) = Pattern.mu Z (subfS X δ ψ) := by simp [subfS, h]

/-- Uniqueness of `subfS` via the recursion principle on patterns. -/
theorem subfS_unique {X : SVar} {δ : Pattern Sig} (G : Pattern Sig → Pattern Sig)
    (hevar : ∀ z : EVar, G (Pattern.evar z) = Pattern.evar z)
    (hsvar : ∀ Z : SVar, G (Pattern.svar Z) = if X = Z then δ else Pattern.svar Z)
    (hconst : ∀ σ : Sig, G (Pattern.const σ) = Pattern.const σ)
    (happl : ∀ ψ χ : Pattern Sig, G (Pattern.appl ψ χ) = Pattern.appl (G ψ) (G χ))
    (himp : ∀ ψ χ : Pattern Sig, G (Pattern.imp ψ χ) = Pattern.imp (G ψ) (G χ))
    (hex : ∀ (z : EVar) (ψ : Pattern Sig), G (Pattern.ex z ψ) = Pattern.ex z (G ψ))
    (hmu : ∀ (Z : SVar) (ψ : Pattern Sig),
      G (Pattern.mu Z ψ) = if X = Z then Pattern.mu Z ψ else Pattern.mu Z (G ψ)) :
    G = subfS X δ := by
  funext φ; induction φ using Pattern.ind with
  | hevar _ => simp [hevar]
  | hsvar _ => simp [hsvar, subfS_svar]
  | hconst _ => simp [hconst]
  | happl _ _ ih1 ih2 => simp [happl, ih1, ih2]
  | himp _ _ ih1 ih2 => simp [himp, ih1, ih2]
  | hex _ _ ih => simp [hex, ih]
  | hmu _ _ ih => simp [hmu, subfS_mu, ih]

theorem subfS_isPattern (X : SVar) (δ φ : Pattern Sig) : IsPattern (subfS X δ φ).expr :=
  (subfS X δ φ).isPattern

@[simp] theorem subfS_self (X : SVar) (φ : Pattern Sig) : subfS X (Pattern.svar X) φ = φ := by
  induction φ using Pattern.ind with
  | hevar _ | hconst _ => simp
  | hsvar Z => by_cases h : X = Z <;> simp [h]
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex _ _ ih => simp [ih]
  | hmu Z _ ih => by_cases h : X = Z <;> simp [h, ih]

theorem subfS_of_not_mem_freeSVar {X : SVar} {δ φ : Pattern Sig} (h : X ∉ freeSVar φ) :
    subfS X δ φ = φ := by
  induction φ using Pattern.ind with
  | hevar _ | hconst _ => simp
  | hsvar _ => simp only [freeSVar_svar, Set.mem_singleton_iff] at h; exact subfS_svar_ne h δ
  | happl _ _ ih1 ih2 =>
    simp only [freeSVar_appl, Set.mem_union, not_or] at h; simp [ih1 h.1, ih2 h.2]
  | himp _ _ ih1 ih2 =>
    simp only [freeSVar_imp, Set.mem_union, not_or] at h; simp [ih1 h.1, ih2 h.2]
  | hex _ _ ih => simp only [freeSVar_ex] at h; simp [ih h]
  | hmu Z ψ ih =>
    by_cases hXZ : X = Z
    · subst hXZ; simp
    · simp only [freeSVar_mu, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at h
      exact (subfS_mu_ne hXZ δ ψ).trans (congrArg (Pattern.mu Z) (ih (fun hm => hXZ (h hm))))

theorem freeSVar_subfS_subset (X : SVar) (δ φ : Pattern Sig) :
    freeSVar (subfS X δ φ) ⊆ (freeSVar φ \ {X}) ∪ freeSVar δ := by
  induction φ using Pattern.ind with
  | hevar _ | hconst _ => simp
  | hsvar Z =>
    by_cases h : X = Z; · subst h; simp
    · intro Y hY; simp only [subfS_svar_ne h, freeSVar_svar, Set.mem_singleton_iff] at hY
      subst hY; exact Or.inl ⟨by simp, Ne.symm h⟩
  | happl _ _ ih1 ih2 =>
    rw [subfS_appl, freeSVar_appl, freeSVar_appl]
    exact Set.union_subset
      (ih1.trans (Set.union_subset_union_left _
        (Set.sdiff_subset_sdiff_left Set.subset_union_left)))
      (ih2.trans (Set.union_subset_union_left _
        (Set.sdiff_subset_sdiff_left Set.subset_union_right)))
  | himp _ _ ih1 ih2 =>
    rw [subfS_imp, freeSVar_imp, freeSVar_imp]
    exact Set.union_subset
      (ih1.trans (Set.union_subset_union_left _
        (Set.sdiff_subset_sdiff_left Set.subset_union_left)))
      (ih2.trans (Set.union_subset_union_left _
        (Set.sdiff_subset_sdiff_left Set.subset_union_right)))
  | hex _ _ ih => simpa using ih
  | hmu Z _ ih =>
    by_cases h : X = Z
    · subst h; simp only [subfS_mu_self, freeSVar_mu]; intro Y hY; exact Or.inl ⟨hY, hY.2⟩
    · simp only [subfS_mu_ne h, freeSVar_mu]; rintro Y ⟨hY, hYZ⟩
      rcases ih hY with ⟨hYψ, hYX⟩ | hYδ <;> [exact Or.inl ⟨⟨hYψ, hYZ⟩, hYX⟩; exact Or.inr hYδ]

theorem freeEVar_subfS_subset (X : SVar) (δ φ : Pattern Sig) :
    freeEVar (subfS X δ φ) ⊆ freeEVar φ ∪ freeEVar δ := by
  induction φ using Pattern.ind with
  | hevar _ | hconst _ => simp
  | hsvar Z => by_cases h : X = Z <;> simp [h]
  | happl _ _ ih1 ih2 =>
    rw [subfS_appl, freeEVar_appl, freeEVar_appl]
    exact Set.union_subset (ih1.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih2.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | himp _ _ ih1 ih2 =>
    rw [subfS_imp, freeEVar_imp, freeEVar_imp]
    exact Set.union_subset (ih1.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih2.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | hex _ _ ih =>
    intro y hy
    simp only [subfS_ex, freeEVar_ex, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hy ⊢
    rcases ih hy.1 with h1 | h1 <;> [exact Or.inl ⟨h1, hy.2⟩; exact Or.inr h1]
  | hmu Z _ ih =>
    by_cases h : X = Z
    · subst h; simp only [subfS_mu_self, freeEVar_mu]; exact Set.subset_union_left
    · simpa [h] using ih

theorem occSVar_subfS_subset (X : SVar) (δ φ : Pattern Sig) :
    occSVar (subfS X δ φ) ⊆ occSVar φ ∪ occSVar δ := by
  induction φ using Pattern.ind with
  | hevar _ | hconst _ => simp
  | hsvar Z => by_cases h : X = Z <;> simp [h]
  | happl _ _ ih1 ih2 =>
    rw [subfS_appl, occSVar_appl, occSVar_appl]
    exact Set.union_subset (ih1.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih2.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | himp _ _ ih1 ih2 =>
    rw [subfS_imp, occSVar_imp, occSVar_imp]
    exact Set.union_subset (ih1.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih2.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | hex _ _ ih => simpa using ih
  | hmu Z _ ih =>
    by_cases h : X = Z; · subst h; simp
    · simp only [subfS_mu_ne h, occSVar_mu]; rintro Y (rfl | hY)
      · exact Or.inl (Or.inl rfl)
      · rcases ih hY with h1 | h1 <;> simp [h1]

theorem occEVar_subfS_subset (X : SVar) (δ φ : Pattern Sig) :
    occEVar (subfS X δ φ) ⊆ occEVar φ ∪ occEVar δ := by
  induction φ using Pattern.ind with
  | hevar _ | hconst _ => simp
  | hsvar Z => by_cases h : X = Z <;> simp [h]
  | happl _ _ ih1 ih2 =>
    rw [subfS_appl, occEVar_appl, occEVar_appl]
    exact Set.union_subset (ih1.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih2.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | himp _ _ ih1 ih2 =>
    rw [subfS_imp, occEVar_imp, occEVar_imp]
    exact Set.union_subset (ih1.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih2.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | hex _ _ ih =>
    intro y hy; simp only [subfS_ex, occEVar_ex, Set.mem_insert_iff] at hy
    rcases hy with rfl | hy <;> [simp; (rcases ih hy with h1 | h1 <;> simp [h1])]
  | hmu Z _ ih =>
    by_cases h : X = Z
    · subst h; simp only [subfS_mu_self, occEVar_mu]; exact Set.subset_union_left
    · simpa [h] using ih

/-- Literal positional definition of "`X` is free for `δ` in `φ`"
(`AML-substitution-svar.tex:65-74`). -/
def IsFreeForS (X : SVar) (δ φ : Pattern Sig) : Prop :=
  (∀ (z : EVar) (i : ℕ) (θ : Pattern Sig),
    z ∈ freeEVar δ → IsQuantifierOnAt φ z i θ → X ∉ freeSVar θ) ∧
  (∀ (Z : SVar) (i : ℕ) (θ : Pattern Sig),
    Z ∈ freeSVar δ → IsBinderOnAt φ Z i θ → X ∉ freeSVar θ)

theorem isFreeForS_def (X : SVar) (δ φ : Pattern Sig) :
    IsFreeForS X δ φ =
      ((∀ (z : EVar) (i : ℕ) (θ : Pattern Sig),
        z ∈ freeEVar δ → IsQuantifierOnAt φ z i θ → X ∉ freeSVar θ) ∧
       (∀ (Z : SVar) (i : ℕ) (θ : Pattern Sig),
        Z ∈ freeSVar δ → IsBinderOnAt φ Z i θ → X ∉ freeSVar θ)) := by
  rw [IsFreeForS]

private theorem isFreeForS_atomic {s : Sym Sig} (hs : IsPattern [s])
    (X : SVar) (δ : Pattern Sig) : IsFreeForS X δ ⟨[s], hs⟩ ↔ True := by
  simp only [IsFreeForS, isQuantifierOnAt_iff_isHeadSpanAt, isBinderOnAt_iff_isHeadSpanAt,
    iff_true]
  exact ⟨fun _ _ _ _ hq => absurd hq (isHeadSpanAt_singleton hs),
    fun _ _ _ _ hb => absurd hb (isHeadSpanAt_singleton hs)⟩

@[simp] theorem isFreeForS_evar (X : SVar) (w : EVar) (δ : Pattern Sig) :
    IsFreeForS X δ (Pattern.evar w) ↔ True := isFreeForS_atomic (isPattern_evar w) X δ

@[simp] theorem isFreeForS_svar (X W : SVar) (δ : Pattern Sig) :
    IsFreeForS X δ (Pattern.svar W) ↔ True := isFreeForS_atomic (isPattern_svar W) X δ

@[simp] theorem isFreeForS_const (X : SVar) (σ : Sig) (δ : Pattern Sig) :
    IsFreeForS X δ (Pattern.const σ) ↔ True := isFreeForS_atomic (isPattern_const σ) X δ

private theorem isFreeForS_bin {s : Sym Sig} (hs1 : s ≠ .ex) (hs2 : s ≠ .mu)
    {X : SVar} {δ ψ χ : Pattern Sig} (hp : IsPattern (s :: (ψ.expr ++ χ.expr))) :
    IsFreeForS X δ ⟨s :: (ψ.expr ++ χ.expr), hp⟩ ↔ IsFreeForS X δ ψ ∧ IsFreeForS X δ χ := by
  simp only [IsFreeForS, isQuantifierOnAt_iff_isHeadSpanAt, isBinderOnAt_iff_isHeadSpanAt]
  have hq : ∀ z : EVar, (∀ i θ, IsHeadSpanAt ⟨s :: (ψ.expr ++ χ.expr), hp⟩ .ex (.evar z) i θ →
      X ∉ freeSVar θ) ↔
      (∀ i θ, IsHeadSpanAt ψ .ex (.evar z) i θ → X ∉ freeSVar θ) ∧
      (∀ i θ, IsHeadSpanAt χ .ex (.evar z) i θ → X ∉ freeSVar θ) :=
    fun z => isHeadSpanAt_bin hs1 hp
  have hb : ∀ Z : SVar, (∀ i θ, IsHeadSpanAt ⟨s :: (ψ.expr ++ χ.expr), hp⟩ .mu (.svar Z) i θ →
      X ∉ freeSVar θ) ↔
      (∀ i θ, IsHeadSpanAt ψ .mu (.svar Z) i θ → X ∉ freeSVar θ) ∧
      (∀ i θ, IsHeadSpanAt χ .mu (.svar Z) i θ → X ∉ freeSVar θ) :=
    fun Z => isHeadSpanAt_bin hs2 hp
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun z _ _ hz => ((hq z).mp (fun i θ h => h1 z i θ hz h)).1 _ _,
        fun Z _ _ hZ => ((hb Z).mp (fun i θ h => h2 Z i θ hZ h)).1 _ _⟩,
      ⟨fun z _ _ hz => ((hq z).mp (fun i θ h => h1 z i θ hz h)).2 _ _,
        fun Z _ _ hZ => ((hb Z).mp (fun i θ h => h2 Z i θ hZ h)).2 _ _⟩⟩
  · rintro ⟨⟨hψ1, hψ2⟩, ⟨hχ1, hχ2⟩⟩
    exact ⟨fun z _ _ hz => (hq z).mpr ⟨fun i θ => hψ1 z i θ hz, fun i θ => hχ1 z i θ hz⟩ _ _,
      fun Z _ _ hZ => (hb Z).mpr ⟨fun i θ => hψ2 Z i θ hZ, fun i θ => hχ2 Z i θ hZ⟩ _ _⟩

@[simp] theorem isFreeForS_appl (X : SVar) (δ ψ χ : Pattern Sig) :
    IsFreeForS X δ (Pattern.appl ψ χ) ↔ IsFreeForS X δ ψ ∧ IsFreeForS X δ χ :=
  isFreeForS_bin (by simp) (by simp) (Pattern.appl ψ χ).isPattern

@[simp] theorem isFreeForS_imp (X : SVar) (δ ψ χ : Pattern Sig) :
    IsFreeForS X δ (Pattern.imp ψ χ) ↔ IsFreeForS X δ ψ ∧ IsFreeForS X δ χ :=
  isFreeForS_bin (by simp) (by simp) (Pattern.imp ψ χ).isPattern

private theorem isHeadSpanAt_binder_not_freeSVar {s1 s2 sym0 sym1 : Sym Sig} (hs2 : s2 ≠ sym0)
    {ψ : Pattern Sig} (hhead : IsPattern (s1 :: s2 :: ψ.expr)) (X : SVar) :
    (∀ i θ, IsHeadSpanAt ⟨s1 :: s2 :: ψ.expr, hhead⟩ sym0 sym1 i θ → X ∉ freeSVar θ) ↔
      (s1 = sym0 → s2 = sym1 → X ∉ freeSVar ⟨s1 :: s2 :: ψ.expr, hhead⟩) ∧
      (∀ i θ, IsHeadSpanAt ψ sym0 sym1 i θ → X ∉ freeSVar θ) :=
  isHeadSpanAt_binder hs2 hhead

@[simp] theorem isFreeForS_ex (X : SVar) (w : EVar) (δ ψ : Pattern Sig) :
    IsFreeForS X δ (Pattern.ex w ψ) ↔
      (w ∈ freeEVar δ → X ∉ freeSVar ψ) ∧ IsFreeForS X δ ψ := by
  simp only [IsFreeForS, isQuantifierOnAt_iff_isHeadSpanAt, isBinderOnAt_iff_isHeadSpanAt]
  have hq : ∀ z : EVar, (∀ i θ, IsHeadSpanAt (Pattern.ex w ψ) .ex (.evar z) i θ →
      X ∉ freeSVar θ) ↔ (w = z → X ∉ freeSVar ψ) ∧
      (∀ i θ, IsHeadSpanAt ψ .ex (.evar z) i θ → X ∉ freeSVar θ) := fun z => by
    have h := isHeadSpanAt_binder_not_freeSVar (s1 := .ex) (s2 := .evar w) (sym0 := .ex)
      (sym1 := .evar z) (by simp) (Pattern.ex w ψ).isPattern X
    change (∀ i θ, IsHeadSpanAt (Pattern.ex w ψ) .ex (.evar z) i θ → X ∉ freeSVar θ) ↔
      ((Sym.ex : Sym Sig) = .ex → (Sym.evar w : Sym Sig) = .evar z →
        X ∉ freeSVar (Pattern.ex w ψ)) ∧
      (∀ i θ, IsHeadSpanAt ψ .ex (.evar z) i θ → X ∉ freeSVar θ) at h
    simpa [Sym.evar.injEq] using h
  have hb : ∀ Z : SVar, (∀ i θ, IsHeadSpanAt (Pattern.ex w ψ) .mu (.svar Z) i θ →
      X ∉ freeSVar θ) ↔ (∀ i θ, IsHeadSpanAt ψ .mu (.svar Z) i θ → X ∉ freeSVar θ) := fun Z => by
    have h := isHeadSpanAt_binder_not_freeSVar (s1 := .ex) (s2 := .evar w) (sym0 := .mu)
      (sym1 := .svar Z) (by simp) (Pattern.ex w ψ).isPattern X
    have hs1 : (Sym.ex : Sym Sig) ≠ .mu := by simp
    change (∀ i θ, IsHeadSpanAt (Pattern.ex w ψ) .mu (.svar Z) i θ → X ∉ freeSVar θ) ↔
      ((Sym.ex : Sym Sig) = .mu → (Sym.evar w : Sym Sig) = .svar Z →
        X ∉ freeSVar (Pattern.ex w ψ)) ∧
      (∀ i θ, IsHeadSpanAt ψ .mu (.svar Z) i θ → X ∉ freeSVar θ) at h
    simpa [hs1] using h
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hw => ((hq w).mp (fun i θ h => h1 w i θ hw h)).1 rfl,
      fun z _ _ hz => ((hq z).mp (fun i θ h => h1 z i θ hz h)).2 _ _,
      fun Z _ _ hZ => (hb Z).mp (fun i θ h => h2 Z i θ hZ h) _ _⟩
  · rintro ⟨h0, hψ1, hψ2⟩
    refine ⟨fun z _ _ hz => (hq z).mpr ⟨?_, fun i θ => hψ1 z i θ hz⟩ _ _,
      fun Z _ _ hZ => (hb Z).mpr (fun i θ => hψ2 Z i θ hZ) _ _⟩
    rintro rfl; exact h0 hz

@[simp] theorem isFreeForS_mu (X W : SVar) (δ ψ : Pattern Sig) :
    IsFreeForS X δ (Pattern.mu W ψ) ↔
      (W ∈ freeSVar δ → X ≠ W → X ∉ freeSVar ψ) ∧ IsFreeForS X δ ψ := by
  simp only [IsFreeForS, isQuantifierOnAt_iff_isHeadSpanAt, isBinderOnAt_iff_isHeadSpanAt]
  have hq : ∀ z : EVar, (∀ i θ, IsHeadSpanAt (Pattern.mu W ψ) .ex (.evar z) i θ →
      X ∉ freeSVar θ) ↔ (∀ i θ, IsHeadSpanAt ψ .ex (.evar z) i θ → X ∉ freeSVar θ) := fun z => by
    have h := isHeadSpanAt_binder_not_freeSVar (s1 := .mu) (s2 := .svar W) (sym0 := .ex)
      (sym1 := .evar z) (by simp) (Pattern.mu W ψ).isPattern X
    have hs1 : (Sym.mu : Sym Sig) ≠ .ex := by simp
    change (∀ i θ, IsHeadSpanAt (Pattern.mu W ψ) .ex (.evar z) i θ → X ∉ freeSVar θ) ↔
      ((Sym.mu : Sym Sig) = .ex → (Sym.svar W : Sym Sig) = .evar z →
        X ∉ freeSVar (Pattern.mu W ψ)) ∧
      (∀ i θ, IsHeadSpanAt ψ .ex (.evar z) i θ → X ∉ freeSVar θ) at h
    simpa [hs1] using h
  have hb : ∀ Z : SVar, (∀ i θ, IsHeadSpanAt (Pattern.mu W ψ) .mu (.svar Z) i θ →
      X ∉ freeSVar θ) ↔ (W = Z → X ∈ freeSVar ψ → X = W) ∧
      (∀ i θ, IsHeadSpanAt ψ .mu (.svar Z) i θ → X ∉ freeSVar θ) := fun Z => by
    have h := isHeadSpanAt_binder_not_freeSVar (s1 := .mu) (s2 := .svar W) (sym0 := .mu)
      (sym1 := .svar Z) (by simp) (Pattern.mu W ψ).isPattern X
    change (∀ i θ, IsHeadSpanAt (Pattern.mu W ψ) .mu (.svar Z) i θ → X ∉ freeSVar θ) ↔
      ((Sym.mu : Sym Sig) = .mu → (Sym.svar W : Sym Sig) = .svar Z →
        X ∉ freeSVar (Pattern.mu W ψ)) ∧
      (∀ i θ, IsHeadSpanAt ψ .mu (.svar Z) i θ → X ∉ freeSVar θ) at h
    simpa [Sym.svar.injEq] using h
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hW hXW hmem => hXW (((hb W).mp (fun i θ h => h2 W i θ hW h)).1 rfl hmem),
      fun z _ _ hz => (hq z).mp (fun i θ h => h1 z i θ hz h) _ _,
      fun Z _ _ hZ => ((hb Z).mp (fun i θ h => h2 Z i θ hZ h)).2 _ _⟩
  · rintro ⟨h0, hψ1, hψ2⟩
    refine ⟨fun z _ _ hz => (hq z).mpr (fun i θ => hψ1 z i θ hz) _ _,
      fun Z _ _ hZ => (hb Z).mpr ⟨?_, fun i θ => hψ2 Z i θ hZ⟩ _ _⟩
    rintro rfl hmem; by_contra hXW; exact h0 hZ hXW hmem

/-- Recursive characterization of `IsFreeForS` via `Pattern.fold`. -/
def IsFreeForSRec (X : SVar) (δ φ : Pattern Sig) : Prop :=
  Pattern.fold (fun _ => True) (fun _ => True) (fun _ => True)
    (fun a b _ _ => a ∧ b) (fun a b _ _ => a ∧ b)
    (fun a w ψ => (w ∈ freeEVar δ → X ∉ freeSVar ψ) ∧ a)
    (fun a W ψ => (W ∈ freeSVar δ → X ≠ W → X ∉ freeSVar ψ) ∧ a) φ

theorem isFreeForS_iff_rec (X : SVar) (δ φ : Pattern Sig) :
    IsFreeForS X δ φ ↔ IsFreeForSRec X δ φ := by
  induction φ using Pattern.ind <;> simp [IsFreeForSRec, *]

theorem isFreeForS_of_freeVars_subset_singleton {X : SVar} {δ φ : Pattern Sig}
    (hE : freeEVar δ = ∅) (hS : freeSVar δ ⊆ {X}) : IsFreeForS X δ φ := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex _ _ ih => simp [hE, ih]
  | hmu _ _ ih =>
    simp only [isFreeForS_mu, ih, and_true]
    intro hW hXW; exact absurd (Set.mem_singleton_iff.mp (hS hW)) hXW.symm

theorem isFreeForS_self (X : SVar) (φ : Pattern Sig) : IsFreeForS X (Pattern.svar X) φ :=
  isFreeForS_of_freeVars_subset_singleton (freeEVar_svar X) (by simp)

/-- `X` is always free for `¬ X := X → μ Z. Z` in any pattern `φ` (`AML-semantics-nu.tex:18`). -/
theorem isFreeForS_neg_svar (X Z : SVar) (φ : Pattern Sig) :
    IsFreeForS X (Pattern.imp (Pattern.svar X) (Pattern.mu Z (Pattern.svar Z))) φ :=
  isFreeForS_of_freeVars_subset_singleton (by simp) (by simp)

/-- Counterexample showing literal Example (i) (`AML-substitution-svar.tex:79`) fails when `X`
occurs free inside a nested binder scope, even though `X ∉ freeSVar φ`. -/
theorem not_isFreeForS_of_not_mem_freeSVar_counterexample :
    (0 : SVar) ∉ freeSVar (Pattern.mu 0 (Pattern.mu 1 (Pattern.svar 0)) : Pattern Sig) ∧
    ¬ IsFreeForS (Sig := Sig) 0 (Pattern.svar 1)
      (Pattern.mu 0 (Pattern.mu 1 (Pattern.svar 0))) := by
  simp

/-- Sharp repair of Example (i) (`AML-substitution-svar.tex:79`). -/
theorem isFreeForS_of_not_mem_occSVar {X : SVar} {δ φ : Pattern Sig} (h : X ∉ occSVar φ) :
    IsFreeForS X δ φ := by
  refine ⟨fun z i θ _ hq hmem => ?_, fun Z i θ _ hb hmem => ?_⟩
  · rw [isQuantifierOnAt_iff_isHeadSpanAt] at hq
    exact h ((isHeadSpanAt_subset_occVars (Or.inl rfl) hq).2 (freeSVar_subset_occSVar hmem))
  · rw [isBinderOnAt_iff_isHeadSpanAt] at hb
    exact h ((isHeadSpanAt_subset_occVars (Or.inr rfl) hb).2 (freeSVar_subset_occSVar hmem))

/-- Example (ii) (`AML-substitution-svar.tex:80`). -/
theorem isFreeForS_of_not_bound {X : SVar} {δ φ : Pattern Sig}
    (hE : ∀ z ∈ freeEVar δ, ¬ BoundEVar φ z)
    (hS : ∀ Z ∈ freeSVar δ, ¬ BoundSVar φ Z) :
    IsFreeForS X δ φ :=
  ⟨fun z _ _ hz hq => absurd (isQuantifierOnAt_boundEVar hq) (hE z hz),
   fun Z _ _ hZ hb => absurd (isBinderOnAt_boundSVar hb) (hS Z hZ)⟩

theorem isFreeForS_of_occ_not_bound {X : SVar} {δ φ : Pattern Sig}
    (hE : ∀ z ∈ occEVar δ, ¬ BoundEVar φ z)
    (hS : ∀ Z ∈ occSVar δ, ¬ BoundSVar φ Z) :
    IsFreeForS X δ φ :=
  isFreeForS_of_not_bound
    (fun z hz => hE z (freeEVar_subset_occEVar hz))
    (fun Z hZ => hS Z (freeSVar_subset_occSVar hZ))

/-- Example (iii) (`AML-substitution-svar.tex:81`). -/
theorem isFreeForS_of_empty_occVars {X : SVar} {δ φ : Pattern Sig}
    (hE : occEVar δ = ∅) (hS : occSVar δ = ∅) : IsFreeForS X δ φ :=
  isFreeForS_of_occ_not_bound (fun z hz => by simp [hE] at hz) (fun Z hZ => by simp [hS] at hZ)

theorem isFreeForS_svar_iff {X Y : SVar} {φ : Pattern Sig} :
    IsFreeForS X (Pattern.svar Y) φ ↔
      ∀ (i : ℕ) (θ : Pattern Sig), IsBinderOnAt φ Y i θ → X ∉ freeSVar θ := by
  simp only [IsFreeForS, freeEVar_svar, Set.mem_empty_iff_false, false_implies, implies_true,
    freeSVar_svar, Set.mem_singleton_iff, true_and]
  exact ⟨fun h i θ => h Y i θ rfl, by rintro h Z i θ rfl; exact h i θ⟩

/-- Bounded set-variable substitution `Subb^X_Y φ`
(`AML-substitution-svar.tex`). -/
def subbS (X Y : SVar) (φ : Pattern Sig) : Pattern Sig :=
  Pattern.fold
    (fun z => Pattern.evar z) (fun Z => Pattern.svar Z) (fun σ => Pattern.const σ)
    (fun a b _ _ => Pattern.appl a b) (fun a b _ _ => Pattern.imp a b)
    (fun a z _ => Pattern.ex z a)
    (fun a Z _ => if X = Z then Pattern.mu Y (subfS X (Pattern.svar Y) a) else Pattern.mu Z a)
    φ

theorem subbS_def (X Y : SVar) (φ : Pattern Sig) :
    subbS X Y φ =
      Pattern.fold (fun z => Pattern.evar z) (fun Z => Pattern.svar Z)
        (fun σ => Pattern.const σ) (fun a b _ _ => Pattern.appl a b)
        (fun a b _ _ => Pattern.imp a b) (fun a z _ => Pattern.ex z a)
        (fun a Z _ => if X = Z then Pattern.mu Y (subfS X (Pattern.svar Y) a)
          else Pattern.mu Z a) φ := by rw [subbS]

@[simp] theorem subbS_evar (X Y : SVar) (z : EVar) :
    subbS X Y (Pattern.evar z : Pattern Sig) = Pattern.evar z := by simp [subbS]

@[simp] theorem subbS_svar (X Y Z : SVar) :
    subbS X Y (Pattern.svar Z : Pattern Sig) = Pattern.svar Z := by simp [subbS]

@[simp] theorem subbS_const (X Y : SVar) (σ : Sig) :
    subbS X Y (Pattern.const σ) = Pattern.const σ := by simp [subbS]

@[simp] theorem subbS_appl (X Y : SVar) (ψ χ : Pattern Sig) :
    subbS X Y (Pattern.appl ψ χ) = Pattern.appl (subbS X Y ψ) (subbS X Y χ) := by simp [subbS]

@[simp] theorem subbS_imp (X Y : SVar) (ψ χ : Pattern Sig) :
    subbS X Y (Pattern.imp ψ χ) = Pattern.imp (subbS X Y ψ) (subbS X Y χ) := by simp [subbS]

@[simp] theorem subbS_ex (X Y : SVar) (z : EVar) (ψ : Pattern Sig) :
    subbS X Y (Pattern.ex z ψ) = Pattern.ex z (subbS X Y ψ) := by simp [subbS]

theorem subbS_mu (X Y Z : SVar) (ψ : Pattern Sig) :
    subbS X Y (Pattern.mu Z ψ) =
      if X = Z then Pattern.mu Y (subfS X (Pattern.svar Y) (subbS X Y ψ))
      else Pattern.mu Z (subbS X Y ψ) := by simp [subbS]

@[simp] theorem subbS_mu_self (X Y : SVar) (ψ : Pattern Sig) :
    subbS X Y (Pattern.mu X ψ) = Pattern.mu Y (subfS X (Pattern.svar Y) (subbS X Y ψ)) := by
  simp [subbS]

@[simp] theorem subbS_mu_ne {X Z : SVar} (h : X ≠ Z) (Y : SVar) (ψ : Pattern Sig) :
    subbS X Y (Pattern.mu Z ψ) = Pattern.mu Z (subbS X Y ψ) := by simp [subbS, h]

@[simp] theorem subbS_self (X : SVar) (φ : Pattern Sig) : subbS X X φ = φ := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex _ _ ih => simp [ih]
  | hmu Z _ ih => by_cases h : X = Z <;> [(subst h; simp [ih]); simp [h, ih]]

/-- Uniqueness of `subbS` via the recursion principle on patterns. -/
theorem subbS_unique {X Y : SVar} (G : Pattern Sig → Pattern Sig)
    (hevar : ∀ z : EVar, G (Pattern.evar z) = Pattern.evar z)
    (hsvar : ∀ Z : SVar, G (Pattern.svar Z) = Pattern.svar Z)
    (hconst : ∀ σ : Sig, G (Pattern.const σ) = Pattern.const σ)
    (happl : ∀ ψ χ : Pattern Sig, G (Pattern.appl ψ χ) = Pattern.appl (G ψ) (G χ))
    (himp : ∀ ψ χ : Pattern Sig, G (Pattern.imp ψ χ) = Pattern.imp (G ψ) (G χ))
    (hex : ∀ (z : EVar) (ψ : Pattern Sig), G (Pattern.ex z ψ) = Pattern.ex z (G ψ))
    (hmu : ∀ (Z : SVar) (ψ : Pattern Sig), G (Pattern.mu Z ψ) =
      if X = Z then Pattern.mu Y (subfS X (Pattern.svar Y) (G ψ)) else Pattern.mu Z (G ψ)) :
    G = subbS X Y := by
  funext φ; induction φ using Pattern.ind with
  | hevar _ => simp [hevar]
  | hsvar _ => simp [hsvar]
  | hconst _ => simp [hconst]
  | happl _ _ ih1 ih2 => simp [happl, ih1, ih2]
  | himp _ _ ih1 ih2 => simp [himp, ih1, ih2]
  | hex _ _ ih => simp [hex, ih]
  | hmu _ _ ih => simp [hmu, subbS_mu, ih]

theorem subbS_isPattern (X Y : SVar) (φ : Pattern Sig) : IsPattern (subbS X Y φ).expr :=
  (subbS X Y φ).isPattern

theorem subbS_of_not_occSVar {X Y : SVar} {φ : Pattern Sig} (h : X ∉ occSVar φ) :
    subbS X Y φ = φ := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    simp only [occSVar_appl, Set.mem_union, not_or] at h; simp [ih1 h.1, ih2 h.2]
  | himp _ _ ih1 ih2 =>
    simp only [occSVar_imp, Set.mem_union, not_or] at h; simp [ih1 h.1, ih2 h.2]
  | hex _ _ ih => simp only [occSVar_ex] at h; simp [ih h]
  | hmu _ _ ih =>
    simp only [occSVar_mu, Set.mem_insert_iff, not_or] at h; simp [h.1, ih h.2]

theorem freeSVar_subbS_subset (X Y : SVar) (φ : Pattern Sig) :
    freeSVar (subbS X Y φ) ⊆ freeSVar φ := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 => simp only [subbS_appl, freeSVar_appl]; exact Set.union_subset_union ih1 ih2
  | himp _ _ ih1 ih2 => simp only [subbS_imp, freeSVar_imp]; exact Set.union_subset_union ih1 ih2
  | hex _ _ ih => simpa using ih
  | hmu Z ψ ih =>
    by_cases hXZ : X = Z
    · subst hXZ; simp only [subbS_mu_self, freeSVar_mu]; rintro W ⟨hW, hWY⟩
      rcases freeSVar_subfS_subset X (Pattern.svar Y) (subbS X Y ψ) hW with ⟨h1, hWX⟩ | h1
      · exact ⟨ih h1, hWX⟩
      · simp only [freeSVar_svar, Set.mem_singleton_iff] at h1; exact absurd h1 hWY
    · simp only [subbS_mu_ne hXZ, freeSVar_mu]; exact Set.sdiff_subset_sdiff_left ih

private theorem mem_freeSVar_subfS_svar_ne {X Y W : SVar} {θ : Pattern Sig} (hWY : W ≠ Y) :
    W ∈ freeSVar (subfS X (Pattern.svar Y) θ) ↔ W ∈ freeSVar θ ∧ W ≠ X := by
  induction θ using Pattern.ind with
  | hevar _ | hconst _ => simp
  | hsvar Z =>
    by_cases hXZ : X = Z
    · subst hXZ; simp [hWY]
    · simp only [subfS_svar_ne hXZ, freeSVar_svar, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨h, fun hWX => hXZ (hWX.symm.trans h)⟩, fun h => h.1⟩
  | happl _ _ iha ihb => simp only [subfS_appl, freeSVar_appl, Set.mem_union, iha, ihb]; tauto
  | himp _ _ iha ihb => simp only [subfS_imp, freeSVar_imp, Set.mem_union, iha, ihb]; tauto
  | hex _ _ iha => simp [iha]
  | hmu Z _ iha =>
    by_cases hXZ : X = Z
    · subst hXZ; simp
    · simp only [subfS_mu_ne hXZ, freeSVar_mu, Set.mem_sdiff, Set.mem_singleton_iff, iha]; tauto

theorem mem_freeSVar_subbS_of_ne {X Y W : SVar} (φ : Pattern Sig) (hWY : W ≠ Y) :
    W ∈ freeSVar (subbS X Y φ) ↔ W ∈ freeSVar φ := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex _ _ ih => simp [ih]
  | hmu Z _ ih =>
    by_cases hXZ : X = Z
    · subst hXZ; simp only [subbS_mu_self, freeSVar_mu, Set.mem_sdiff, Set.mem_singleton_iff]
      rw [mem_freeSVar_subfS_svar_ne hWY, ih]; simp [hWY]
    · simp [hXZ, ih]

theorem freeSVar_subbS_of_not_mem {X Y : SVar} {φ : Pattern Sig} (hY : Y ∉ freeSVar φ) :
    freeSVar (subbS X Y φ) = freeSVar φ := by
  apply Set.Subset.antisymm (freeSVar_subbS_subset X Y φ)
  intro W hW; exact (mem_freeSVar_subbS_of_ne φ (by rintro rfl; exact hY hW)).mpr hW

@[simp] theorem freeEVar_subbS (X Y : SVar) (φ : Pattern Sig) :
    freeEVar (subbS X Y φ) = freeEVar φ := by
  have hsubf : ∀ (U V : SVar) (θ : Pattern Sig),
      freeEVar (subfS U (Pattern.svar V) θ) = freeEVar θ := by
    intro U V θ; induction θ using Pattern.ind with
    | hevar _ | hconst _ => simp
    | hsvar Z => by_cases h : U = Z <;> simp [h]
    | happl _ _ iha ihb | himp _ _ iha ihb => simp [iha, ihb]
    | hex _ _ iha => simp [iha]
    | hmu Z _ iha => by_cases h : U = Z <;> [(subst h; simp); simp [h, iha]]
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex _ _ ih => simp [ih]
  | hmu Z _ ih => by_cases h : X = Z <;> [(subst h; simp [hsubf, ih]); simp [h, ih]]

theorem occSVar_subbS_subset (X Y : SVar) (φ : Pattern Sig) :
    occSVar (subbS X Y φ) ⊆ insert Y (occSVar φ) := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    rw [subbS_appl, occSVar_appl, occSVar_appl]
    exact Set.union_subset (ih1.trans (Set.insert_subset_insert Set.subset_union_left))
      (ih2.trans (Set.insert_subset_insert Set.subset_union_right))
  | himp _ _ ih1 ih2 =>
    rw [subbS_imp, occSVar_imp, occSVar_imp]
    exact Set.union_subset (ih1.trans (Set.insert_subset_insert Set.subset_union_left))
      (ih2.trans (Set.insert_subset_insert Set.subset_union_right))
  | hex _ _ ih => simpa using ih
  | hmu Z ψ ih =>
    by_cases hXZ : X = Z
    · subst hXZ; simp only [subbS_mu_self, occSVar_mu]; rintro W (rfl | hW)
      · exact Or.inl rfl
      · rcases occSVar_subfS_subset X (Pattern.svar Y) (subbS X Y ψ) hW with h1 | h1
        · rcases ih h1 with rfl | h2 <;> simp [*]
        · simp only [occSVar_svar, Set.mem_singleton_iff] at h1; exact Or.inl h1
    · simp only [subbS_mu_ne hXZ, occSVar_mu]; rintro W (rfl | hW)
      · exact Or.inr (Or.inl rfl)
      · rcases ih hW with rfl | h1 <;> simp [*]

@[simp] theorem occEVar_subbS (X Y : SVar) (φ : Pattern Sig) :
    occEVar (subbS X Y φ) = occEVar φ := by
  have hsubf : ∀ (U V : SVar) (θ : Pattern Sig),
      occEVar (subfS U (Pattern.svar V) θ) = occEVar θ := by
    intro U V θ; induction θ using Pattern.ind with
    | hevar _ | hconst _ => simp
    | hsvar Z => by_cases h : U = Z <;> simp [h]
    | happl _ _ iha ihb | himp _ _ iha ihb => simp [iha, ihb]
    | hex _ _ iha => simp [iha]
    | hmu Z _ iha => by_cases h : U = Z <;> [(subst h; simp); simp [h, iha]]
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex _ _ ih => simp [ih]
  | hmu Z _ ih => by_cases h : X = Z <;> [(subst h; simp [hsubf, ih]); simp [h, ih]]

theorem boundSVar_subfS_svar {X Y W : SVar} {φ : Pattern Sig} :
    BoundSVar (subfS X (Pattern.svar Y) φ) W ↔ BoundSVar φ W := by
  induction φ using Pattern.ind with
  | hevar _ | hconst _ => simp
  | hsvar Z => by_cases h : X = Z <;> simp [h]
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex _ _ ih => simp [ih]
  | hmu Z _ ih => by_cases h : X = Z <;> [(subst h; simp); simp [h, ih]]

theorem boundEVar_subfS_svar {X Y : SVar} {w : EVar} {φ : Pattern Sig} :
    BoundEVar (subfS X (Pattern.svar Y) φ) w ↔ BoundEVar φ w := by
  induction φ using Pattern.ind with
  | hevar _ | hconst _ => simp
  | hsvar Z => by_cases h : X = Z <;> simp [h]
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex _ _ ih => simp [ih]
  | hmu Z _ ih => by_cases h : X = Z <;> [(subst h; simp); simp [h, ih]]

theorem not_boundSVar_subbS_self {X Y : SVar} (hXY : X ≠ Y) (φ : Pattern Sig) :
    ¬ BoundSVar (subbS X Y φ) X := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex _ _ ih => simp [ih]
  | hmu Z _ ih =>
    by_cases hXZ : X = Z
    · subst hXZ; simp [hXY, boundSVar_subfS_svar, ih]
    · simp [hXZ, ih]

theorem boundSVar_subbS_imp {X Y W : SVar} {φ : Pattern Sig}
    (h : BoundSVar (subbS X Y φ) W) : W = Y ∨ (W ≠ X ∧ BoundSVar φ W) := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp at h
  | happl _ _ ih1 ih2 =>
    rcases boundSVar_appl_iff.mp (by simpa using h) with h1 | h1 <;>
      [rcases ih1 h1 with rfl | ⟨hne, h2⟩; rcases ih2 h1 with rfl | ⟨hne, h2⟩] <;> simp [*]
  | himp _ _ ih1 ih2 =>
    rcases boundSVar_imp_iff.mp (by simpa using h) with h1 | h1 <;>
      [rcases ih1 h1 with rfl | ⟨hne, h2⟩; rcases ih2 h1 with rfl | ⟨hne, h2⟩] <;> simp [*]
  | hex _ _ ih => rcases ih (by simpa using h) with rfl | ⟨hne, h2⟩ <;> simp [*]
  | hmu Z _ ih =>
    by_cases hXZ : X = Z
    · subst hXZ; simp only [subbS_mu_self, boundSVar_mu_iff, boundSVar_subfS_svar] at h
      rcases h with rfl | h1; · exact Or.inl rfl
      · rcases ih h1 with rfl | ⟨hne, h2⟩ <;> simp [*]
    · simp only [subbS_mu_ne hXZ, boundSVar_mu_iff] at h
      rcases h with rfl | h1; · exact Or.inr ⟨Ne.symm hXZ, boundSVar_mu_iff.mpr (Or.inl rfl)⟩
      · rcases ih h1 with rfl | ⟨hne, h2⟩ <;> simp [*]

@[simp] theorem boundEVar_subbS (X Y : SVar) (w : EVar) (φ : Pattern Sig) :
    BoundEVar (subbS X Y φ) w ↔ BoundEVar φ w := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex _ _ ih => simp [ih]
  | hmu Z _ ih => by_cases h : X = Z <;> [(subst h; simp [boundEVar_subfS_svar, ih]); simp [h, ih]]

theorem not_mem_occSVar_subfS_subbS {X Y : SVar} (hXY : X ≠ Y) (φ : Pattern Sig) :
    X ∉ occSVar (subfS X (Pattern.svar Y) (subbS X Y φ)) := by
  induction φ using Pattern.ind with
  | hevar _ | hconst _ => simp
  | hsvar Z => by_cases h : X = Z <;> [(subst h; simp [hXY]); simp [h]]
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex _ _ ih => simp [ih]
  | hmu Z ψ ih =>
    by_cases hXZ : X = Z
    · subst hXZ
      have hXfree : X ∉ freeSVar (subfS X (Pattern.svar Y) (subbS X Y ψ)) :=
        fun hm => ih (freeSVar_subset_occSVar hm)
      rw [subbS_mu_self, subfS_mu_ne hXY, subfS_of_not_mem_freeSVar hXfree]; simp [hXY, ih]
    · simp [hXZ, ih]

/-- Proposition `\ref{subb-X-useful-1}` (`AML-substitution-svar.tex:135-159`): if `X ≠ Y` and
`Y` does not occur in `φ`, then `X` is free for `Y` in `Subb^X_Y φ`. -/
theorem subbS_isFreeForS {X Y : SVar} {φ : Pattern Sig} (hXY : X ≠ Y) (hY : Y ∉ occSVar φ) :
    IsFreeForS X (Pattern.svar Y) (subbS X Y φ) := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    simp only [occSVar_appl, Set.mem_union, not_or] at hY; simp [ih1 hY.1, ih2 hY.2]
  | himp _ _ ih1 ih2 =>
    simp only [occSVar_imp, Set.mem_union, not_or] at hY; simp [ih1 hY.1, ih2 hY.2]
  | hex _ _ ih => simp only [occSVar_ex] at hY; simp [ih hY]
  | hmu Z _ ih =>
    simp only [occSVar_mu, Set.mem_insert_iff, not_or] at hY
    by_cases hXZ : X = Z
    · subst hXZ; apply isFreeForS_of_not_mem_occSVar; simp [hXY, not_mem_occSVar_subfS_subbS hXY]
    · simp [hXZ, Ne.symm hY.1, ih hY.2]

end SetVariableSubstitution

end Papers.arxiv_2506_10088
