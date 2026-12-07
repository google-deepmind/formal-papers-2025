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

import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Insert

/-!
# Element-Variable Substitution in AML

This module formalizes element-variable free-occurrence substitution (`subfE`), substitutability
(`IsFreeForE`), and bounded substitution (`subbE`) from Section 2.6 of Laurenţiu Leuştean,
*Notes on applicative matching logic* (`arXiv:2506.10088v3`), under standard Lean axioms.

## Source correspondence

- `AML-substitution.tex`: `subfE`, `IsFreeForE`, `subbE`,
  `subbE_isFreeForE`.

## Source erratum verified here

- In `AML-substitution.tex:91`, Example (i) claims that $x \notin FV(\varphi)$ implies $x$ is
  free for $\delta$ in $\varphi$. Under the paper's literal positional definition `IsFreeForE`,
  this fails for $\varphi = \exists v_0.\,\exists v_1.\,v_0$ and $\delta = v_1$ (witnessed by
  `not_isFreeForE_of_not_mem_freeEVar_counterexample`), because $v_0$ occurs free in the inner
  scope $\exists v_1.\,v_0$. The sharp repair `x ∉ occEVar φ` is proved in
  `isFreeForE_of_not_mem_occEVar`.
-/

public section

namespace Papers.arxiv_2506_10088

universe u

section ElementVariableSubstitution

variable {Sig : Type u}

/-- Free-occurrence element-variable substitution `Subf^x_δ φ`
(`AML-substitution.tex`). -/
def subfE (x : EVar) (δ φ : Pattern Sig) : Pattern Sig :=
  Pattern.fold (fun z => if x = z then δ else Pattern.evar z)
    (fun Z => Pattern.svar Z) (fun σ => Pattern.const σ)
    (fun a b _ _ => Pattern.appl a b) (fun a b _ _ => Pattern.imp a b)
    (fun a z ψ => if x = z then Pattern.ex z ψ else Pattern.ex z a)
    (fun a X _ => Pattern.mu X a) φ

/-- Definitional unfolding of `subfE`. -/
theorem subfE_def (x : EVar) (δ φ : Pattern Sig) :
    subfE x δ φ =
      Pattern.fold (fun z => if x = z then δ else Pattern.evar z)
        (fun Z => Pattern.svar Z) (fun σ => Pattern.const σ)
        (fun a b _ _ => Pattern.appl a b) (fun a b _ _ => Pattern.imp a b)
        (fun a z ψ => if x = z then Pattern.ex z ψ else Pattern.ex z a)
        (fun a X _ => Pattern.mu X a) φ := by
  rw [subfE]

theorem subfE_evar (x z : EVar) (δ : Pattern Sig) :
    subfE x δ (Pattern.evar z) = if x = z then δ else Pattern.evar z := by simp [subfE]

@[simp] theorem subfE_evar_self (x : EVar) (δ : Pattern Sig) :
    subfE x δ (Pattern.evar x) = δ := by simp [subfE]

@[simp] theorem subfE_evar_ne {x z : EVar} (h : x ≠ z) (δ : Pattern Sig) :
    subfE x δ (Pattern.evar z) = Pattern.evar z := by simp [subfE, h]

@[simp] theorem subfE_svar (x : EVar) (δ : Pattern Sig) (Z : SVar) :
    subfE x δ (Pattern.svar Z) = Pattern.svar Z := by simp [subfE]

@[simp] theorem subfE_const (x : EVar) (δ : Pattern Sig) (σ : Sig) :
    subfE x δ (Pattern.const σ) = Pattern.const σ := by simp [subfE]

@[simp] theorem subfE_appl (x : EVar) (δ ψ χ : Pattern Sig) :
    subfE x δ (Pattern.appl ψ χ) = Pattern.appl (subfE x δ ψ) (subfE x δ χ) := by simp [subfE]

@[simp] theorem subfE_imp (x : EVar) (δ ψ χ : Pattern Sig) :
    subfE x δ (Pattern.imp ψ χ) = Pattern.imp (subfE x δ ψ) (subfE x δ χ) := by simp [subfE]

theorem subfE_ex (x z : EVar) (δ ψ : Pattern Sig) :
    subfE x δ (Pattern.ex z ψ) =
      if x = z then Pattern.ex z ψ else Pattern.ex z (subfE x δ ψ) := by simp [subfE]

@[simp] theorem subfE_ex_self (x : EVar) (δ ψ : Pattern Sig) :
    subfE x δ (Pattern.ex x ψ) = Pattern.ex x ψ := by simp [subfE]

@[simp] theorem subfE_ex_ne {x z : EVar} (h : x ≠ z) (δ ψ : Pattern Sig) :
    subfE x δ (Pattern.ex z ψ) = Pattern.ex z (subfE x δ ψ) := by simp [subfE, h]

@[simp] theorem subfE_mu (x : EVar) (δ : Pattern Sig) (X : SVar) (ψ : Pattern Sig) :
    subfE x δ (Pattern.mu X ψ) = Pattern.mu X (subfE x δ ψ) := by simp [subfE]

/-- Uniqueness of `subfE` via the recursion principle on patterns. -/
theorem subfE_unique {x : EVar} {δ : Pattern Sig} (G : Pattern Sig → Pattern Sig)
    (hevar : ∀ z : EVar, G (Pattern.evar z) = if x = z then δ else Pattern.evar z)
    (hsvar : ∀ Z : SVar, G (Pattern.svar Z) = Pattern.svar Z)
    (hconst : ∀ σ : Sig, G (Pattern.const σ) = Pattern.const σ)
    (happl : ∀ ψ χ : Pattern Sig, G (Pattern.appl ψ χ) = Pattern.appl (G ψ) (G χ))
    (himp : ∀ ψ χ : Pattern Sig, G (Pattern.imp ψ χ) = Pattern.imp (G ψ) (G χ))
    (hex : ∀ (z : EVar) (ψ : Pattern Sig),
      G (Pattern.ex z ψ) = if x = z then Pattern.ex z ψ else Pattern.ex z (G ψ))
    (hmu : ∀ (X : SVar) (ψ : Pattern Sig), G (Pattern.mu X ψ) = Pattern.mu X (G ψ)) :
    G = subfE x δ := by
  funext φ; induction φ using Pattern.ind with
  | hevar _ => simp [hevar, subfE_evar]
  | hsvar _ => simp [hsvar]
  | hconst _ => simp [hconst]
  | happl _ _ ih1 ih2 => simp [happl, ih1, ih2]
  | himp _ _ ih1 ih2 => simp [himp, ih1, ih2]
  | hex _ _ ih => simp [hex, subfE_ex, ih]
  | hmu _ _ ih => simp [hmu, ih]

theorem subfE_isPattern (x : EVar) (δ φ : Pattern Sig) : IsPattern (subfE x δ φ).expr :=
  (subfE x δ φ).isPattern

@[simp] theorem subfE_self (x : EVar) (φ : Pattern Sig) : subfE x (Pattern.evar x) φ = φ := by
  induction φ using Pattern.ind with
  | hevar z => by_cases h : x = z <;> simp [h]
  | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex z _ ih => by_cases h : x = z <;> simp [h, ih]
  | hmu _ _ ih => simp [ih]

theorem subfE_of_not_mem_freeEVar {x : EVar} {δ φ : Pattern Sig} (h : x ∉ freeEVar φ) :
    subfE x δ φ = φ := by
  induction φ using Pattern.ind with
  | hevar _ => simp only [freeEVar_evar, Set.mem_singleton_iff] at h; exact subfE_evar_ne h δ
  | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    simp only [freeEVar_appl, Set.mem_union, not_or] at h; simp [ih1 h.1, ih2 h.2]
  | himp _ _ ih1 ih2 =>
    simp only [freeEVar_imp, Set.mem_union, not_or] at h; simp [ih1 h.1, ih2 h.2]
  | hex z ψ ih =>
    by_cases hxz : x = z
    · subst hxz; simp
    · simp only [freeEVar_ex, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at h
      exact (subfE_ex_ne hxz δ ψ).trans (congrArg (Pattern.ex z) (ih (fun hm => hxz (h hm))))
  | hmu _ _ ih => simp only [freeEVar_mu] at h; simp [ih h]

theorem freeEVar_subfE_subset (x : EVar) (δ φ : Pattern Sig) :
    freeEVar (subfE x δ φ) ⊆ (freeEVar φ \ {x}) ∪ freeEVar δ := by
  induction φ using Pattern.ind with
  | hevar z =>
    by_cases h : x = z; · subst h; simp
    · intro y hy; simp only [subfE_evar_ne h, freeEVar_evar, Set.mem_singleton_iff] at hy
      subst hy; exact Or.inl ⟨by simp, Ne.symm h⟩
  | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    rw [subfE_appl, freeEVar_appl, freeEVar_appl]
    exact Set.union_subset
      (ih1.trans (Set.union_subset_union_left _
        (Set.sdiff_subset_sdiff_left Set.subset_union_left)))
      (ih2.trans (Set.union_subset_union_left _
        (Set.sdiff_subset_sdiff_left Set.subset_union_right)))
  | himp _ _ ih1 ih2 =>
    rw [subfE_imp, freeEVar_imp, freeEVar_imp]
    exact Set.union_subset
      (ih1.trans (Set.union_subset_union_left _
        (Set.sdiff_subset_sdiff_left Set.subset_union_left)))
      (ih2.trans (Set.union_subset_union_left _
        (Set.sdiff_subset_sdiff_left Set.subset_union_right)))
  | hex z _ ih =>
    by_cases h : x = z
    · subst h; simp only [subfE_ex_self, freeEVar_ex]; intro y hy; exact Or.inl ⟨hy, hy.2⟩
    · simp only [subfE_ex_ne h, freeEVar_ex]; rintro y ⟨hy, hyz⟩
      rcases ih hy with ⟨hyψ, hyx⟩ | hyδ <;> [exact Or.inl ⟨⟨hyψ, hyz⟩, hyx⟩; exact Or.inr hyδ]
  | hmu _ _ ih => simpa using ih

theorem freeSVar_subfE_subset (x : EVar) (δ φ : Pattern Sig) :
    freeSVar (subfE x δ φ) ⊆ freeSVar φ ∪ freeSVar δ := by
  induction φ using Pattern.ind with
  | hevar z => by_cases h : x = z <;> simp [h]
  | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    rw [subfE_appl, freeSVar_appl, freeSVar_appl]
    exact Set.union_subset (ih1.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih2.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | himp _ _ ih1 ih2 =>
    rw [subfE_imp, freeSVar_imp, freeSVar_imp]
    exact Set.union_subset (ih1.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih2.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | hex z _ ih =>
    by_cases h : x = z
    · subst h; simp only [subfE_ex_self, freeSVar_ex]; exact Set.subset_union_left
    · simpa [h] using ih
  | hmu _ _ ih =>
    intro Y hY
    simp only [subfE_mu, freeSVar_mu, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at hY ⊢
    rcases ih hY.1 with h1 | h1 <;> [exact Or.inl ⟨h1, hY.2⟩; exact Or.inr h1]

theorem occEVar_subfE_subset (x : EVar) (δ φ : Pattern Sig) :
    occEVar (subfE x δ φ) ⊆ occEVar φ ∪ occEVar δ := by
  induction φ using Pattern.ind with
  | hevar z => by_cases h : x = z <;> simp [h]
  | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    rw [subfE_appl, occEVar_appl, occEVar_appl]
    exact Set.union_subset (ih1.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih2.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | himp _ _ ih1 ih2 =>
    rw [subfE_imp, occEVar_imp, occEVar_imp]
    exact Set.union_subset (ih1.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih2.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | hex z _ ih =>
    by_cases h : x = z; · subst h; simp
    · simp only [subfE_ex_ne h, occEVar_ex]; rintro y (rfl | hy)
      · exact Or.inl (Or.inl rfl)
      · rcases ih hy with h1 | h1 <;> simp [h1]
  | hmu _ _ ih => simpa using ih

theorem occSVar_subfE_subset (x : EVar) (δ φ : Pattern Sig) :
    occSVar (subfE x δ φ) ⊆ occSVar φ ∪ occSVar δ := by
  induction φ using Pattern.ind with
  | hevar z => by_cases h : x = z <;> simp [h]
  | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    rw [subfE_appl, occSVar_appl, occSVar_appl]
    exact Set.union_subset (ih1.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih2.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | himp _ _ ih1 ih2 =>
    rw [subfE_imp, occSVar_imp, occSVar_imp]
    exact Set.union_subset (ih1.trans (Set.union_subset_union_left _ Set.subset_union_left))
      (ih2.trans (Set.union_subset_union_left _ Set.subset_union_right))
  | hex z _ ih =>
    by_cases h : x = z
    · subst h; simp only [subfE_ex_self, occSVar_ex]; exact Set.subset_union_left
    · simpa [h] using ih
  | hmu _ _ ih =>
    intro Y hY; simp only [subfE_mu, occSVar_mu, Set.mem_insert_iff] at hY
    rcases hY with rfl | hY <;> [simp; (rcases ih hY with h1 | h1 <;> simp [h1])]

/-- Literal positional definition of "`x` is free for `δ` in `φ`"
(`AML-substitution.tex:77-86`). -/
def IsFreeForE (x : EVar) (δ φ : Pattern Sig) : Prop :=
  (∀ (z : EVar) (i : ℕ) (θ : Pattern Sig),
    z ∈ freeEVar δ → IsQuantifierOnAt φ z i θ → x ∉ freeEVar θ) ∧
  (∀ (Z : SVar) (i : ℕ) (θ : Pattern Sig),
    Z ∈ freeSVar δ → IsBinderOnAt φ Z i θ → x ∉ freeEVar θ)

theorem isFreeForE_def (x : EVar) (δ φ : Pattern Sig) :
    IsFreeForE x δ φ =
      ((∀ (z : EVar) (i : ℕ) (θ : Pattern Sig),
        z ∈ freeEVar δ → IsQuantifierOnAt φ z i θ → x ∉ freeEVar θ) ∧
       (∀ (Z : SVar) (i : ℕ) (θ : Pattern Sig),
        Z ∈ freeSVar δ → IsBinderOnAt φ Z i θ → x ∉ freeEVar θ)) := by
  rw [IsFreeForE]

private theorem isFreeForE_atomic {s : Sym Sig} (hs : IsPattern [s])
    (x : EVar) (δ : Pattern Sig) : IsFreeForE x δ ⟨[s], hs⟩ ↔ True := by
  simp only [IsFreeForE, isQuantifierOnAt_iff_isHeadSpanAt, isBinderOnAt_iff_isHeadSpanAt,
    iff_true]
  exact ⟨fun _ _ _ _ hq => absurd hq (isHeadSpanAt_singleton hs),
    fun _ _ _ _ hb => absurd hb (isHeadSpanAt_singleton hs)⟩

@[simp] theorem isFreeForE_evar (x w : EVar) (δ : Pattern Sig) :
    IsFreeForE x δ (Pattern.evar w) ↔ True := isFreeForE_atomic (isPattern_evar w) x δ

@[simp] theorem isFreeForE_svar (x : EVar) (W : SVar) (δ : Pattern Sig) :
    IsFreeForE x δ (Pattern.svar W) ↔ True := isFreeForE_atomic (isPattern_svar W) x δ

@[simp] theorem isFreeForE_const (x : EVar) (σ : Sig) (δ : Pattern Sig) :
    IsFreeForE x δ (Pattern.const σ) ↔ True := isFreeForE_atomic (isPattern_const σ) x δ

private theorem isFreeForE_bin {s : Sym Sig} (hs1 : s ≠ .ex) (hs2 : s ≠ .mu)
    {x : EVar} {δ ψ χ : Pattern Sig} (hp : IsPattern (s :: (ψ.expr ++ χ.expr))) :
    IsFreeForE x δ ⟨s :: (ψ.expr ++ χ.expr), hp⟩ ↔ IsFreeForE x δ ψ ∧ IsFreeForE x δ χ := by
  simp only [IsFreeForE, isQuantifierOnAt_iff_isHeadSpanAt, isBinderOnAt_iff_isHeadSpanAt]
  have hq : ∀ z : EVar, (∀ i θ, IsHeadSpanAt ⟨s :: (ψ.expr ++ χ.expr), hp⟩ .ex (.evar z) i θ →
      x ∉ freeEVar θ) ↔
      (∀ i θ, IsHeadSpanAt ψ .ex (.evar z) i θ → x ∉ freeEVar θ) ∧
      (∀ i θ, IsHeadSpanAt χ .ex (.evar z) i θ → x ∉ freeEVar θ) :=
    fun z => isHeadSpanAt_bin hs1 hp
  have hb : ∀ Z : SVar, (∀ i θ, IsHeadSpanAt ⟨s :: (ψ.expr ++ χ.expr), hp⟩ .mu (.svar Z) i θ →
      x ∉ freeEVar θ) ↔
      (∀ i θ, IsHeadSpanAt ψ .mu (.svar Z) i θ → x ∉ freeEVar θ) ∧
      (∀ i θ, IsHeadSpanAt χ .mu (.svar Z) i θ → x ∉ freeEVar θ) :=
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

@[simp] theorem isFreeForE_appl (x : EVar) (δ ψ χ : Pattern Sig) :
    IsFreeForE x δ (Pattern.appl ψ χ) ↔ IsFreeForE x δ ψ ∧ IsFreeForE x δ χ :=
  isFreeForE_bin (by simp) (by simp) (Pattern.appl ψ χ).isPattern

@[simp] theorem isFreeForE_imp (x : EVar) (δ ψ χ : Pattern Sig) :
    IsFreeForE x δ (Pattern.imp ψ χ) ↔ IsFreeForE x δ ψ ∧ IsFreeForE x δ χ :=
  isFreeForE_bin (by simp) (by simp) (Pattern.imp ψ χ).isPattern

private theorem isHeadSpanAt_binder_not_freeEVar {s1 s2 sym0 sym1 : Sym Sig} (hs2 : s2 ≠ sym0)
    {ψ : Pattern Sig} (hhead : IsPattern (s1 :: s2 :: ψ.expr)) (x : EVar) :
    (∀ i θ, IsHeadSpanAt ⟨s1 :: s2 :: ψ.expr, hhead⟩ sym0 sym1 i θ → x ∉ freeEVar θ) ↔
      (s1 = sym0 → s2 = sym1 → x ∉ freeEVar ⟨s1 :: s2 :: ψ.expr, hhead⟩) ∧
      (∀ i θ, IsHeadSpanAt ψ sym0 sym1 i θ → x ∉ freeEVar θ) :=
  isHeadSpanAt_binder hs2 hhead

@[simp] theorem isFreeForE_ex (x w : EVar) (δ ψ : Pattern Sig) :
    IsFreeForE x δ (Pattern.ex w ψ) ↔
      (w ∈ freeEVar δ → x ≠ w → x ∉ freeEVar ψ) ∧ IsFreeForE x δ ψ := by
  simp only [IsFreeForE, isQuantifierOnAt_iff_isHeadSpanAt, isBinderOnAt_iff_isHeadSpanAt]
  have hq : ∀ z : EVar, (∀ i θ, IsHeadSpanAt (Pattern.ex w ψ) .ex (.evar z) i θ →
      x ∉ freeEVar θ) ↔ (w = z → x ∈ freeEVar ψ → x = w) ∧
      (∀ i θ, IsHeadSpanAt ψ .ex (.evar z) i θ → x ∉ freeEVar θ) := fun z => by
    have h := isHeadSpanAt_binder_not_freeEVar (s1 := .ex) (s2 := .evar w) (sym0 := .ex)
      (sym1 := .evar z) (by simp) (Pattern.ex w ψ).isPattern x
    change (∀ i θ, IsHeadSpanAt (Pattern.ex w ψ) .ex (.evar z) i θ → x ∉ freeEVar θ) ↔
      ((Sym.ex : Sym Sig) = .ex → (Sym.evar w : Sym Sig) = .evar z →
        x ∉ freeEVar (Pattern.ex w ψ)) ∧
      (∀ i θ, IsHeadSpanAt ψ .ex (.evar z) i θ → x ∉ freeEVar θ) at h
    simpa [Sym.evar.injEq] using h
  have hb : ∀ Z : SVar, (∀ i θ, IsHeadSpanAt (Pattern.ex w ψ) .mu (.svar Z) i θ →
      x ∉ freeEVar θ) ↔ (∀ i θ, IsHeadSpanAt ψ .mu (.svar Z) i θ → x ∉ freeEVar θ) := fun Z => by
    have h := isHeadSpanAt_binder_not_freeEVar (s1 := .ex) (s2 := .evar w) (sym0 := .mu)
      (sym1 := .svar Z) (by simp) (Pattern.ex w ψ).isPattern x
    change (∀ i θ, IsHeadSpanAt (Pattern.ex w ψ) .mu (.svar Z) i θ → x ∉ freeEVar θ) ↔
      ((Sym.ex : Sym Sig) = .mu → (Sym.evar w : Sym Sig) = .svar Z →
        x ∉ freeEVar (Pattern.ex w ψ)) ∧
      (∀ i θ, IsHeadSpanAt ψ .mu (.svar Z) i θ → x ∉ freeEVar θ) at h
    simpa [(by simp : (Sym.ex : Sym Sig) ≠ .mu)] using h
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hw hxw hmem => hxw (((hq w).mp (fun i θ h => h1 w i θ hw h)).1 rfl hmem),
      fun z _ _ hz => ((hq z).mp (fun i θ h => h1 z i θ hz h)).2 _ _,
      fun Z _ _ hZ => (hb Z).mp (fun i θ h => h2 Z i θ hZ h) _ _⟩
  · rintro ⟨h0, hψ1, hψ2⟩
    refine ⟨fun z _ _ hz => (hq z).mpr ⟨?_, fun i θ => hψ1 z i θ hz⟩ _ _,
      fun Z _ _ hZ => (hb Z).mpr (fun i θ => hψ2 Z i θ hZ) _ _⟩
    rintro rfl hmem; by_contra hxw; exact h0 hz hxw hmem

@[simp] theorem isFreeForE_mu (x : EVar) (W : SVar) (δ ψ : Pattern Sig) :
    IsFreeForE x δ (Pattern.mu W ψ) ↔
      (W ∈ freeSVar δ → x ∉ freeEVar ψ) ∧ IsFreeForE x δ ψ := by
  simp only [IsFreeForE, isQuantifierOnAt_iff_isHeadSpanAt, isBinderOnAt_iff_isHeadSpanAt]
  have hq : ∀ z : EVar, (∀ i θ, IsHeadSpanAt (Pattern.mu W ψ) .ex (.evar z) i θ →
      x ∉ freeEVar θ) ↔ (∀ i θ, IsHeadSpanAt ψ .ex (.evar z) i θ → x ∉ freeEVar θ) := fun z => by
    have h := isHeadSpanAt_binder_not_freeEVar (s1 := .mu) (s2 := .svar W) (sym0 := .ex)
      (sym1 := .evar z) (by simp) (Pattern.mu W ψ).isPattern x
    change (∀ i θ, IsHeadSpanAt (Pattern.mu W ψ) .ex (.evar z) i θ → x ∉ freeEVar θ) ↔
      ((Sym.mu : Sym Sig) = .ex → (Sym.svar W : Sym Sig) = .evar z →
        x ∉ freeEVar (Pattern.mu W ψ)) ∧
      (∀ i θ, IsHeadSpanAt ψ .ex (.evar z) i θ → x ∉ freeEVar θ) at h
    simpa [(by simp : (Sym.mu : Sym Sig) ≠ .ex)] using h
  have hb : ∀ Z : SVar, (∀ i θ, IsHeadSpanAt (Pattern.mu W ψ) .mu (.svar Z) i θ →
      x ∉ freeEVar θ) ↔ (W = Z → x ∉ freeEVar ψ) ∧
      (∀ i θ, IsHeadSpanAt ψ .mu (.svar Z) i θ → x ∉ freeEVar θ) := fun Z => by
    have h := isHeadSpanAt_binder_not_freeEVar (s1 := .mu) (s2 := .svar W) (sym0 := .mu)
      (sym1 := .svar Z) (by simp) (Pattern.mu W ψ).isPattern x
    change (∀ i θ, IsHeadSpanAt (Pattern.mu W ψ) .mu (.svar Z) i θ → x ∉ freeEVar θ) ↔
      ((Sym.mu : Sym Sig) = .mu → (Sym.svar W : Sym Sig) = .svar Z →
        x ∉ freeEVar (Pattern.mu W ψ)) ∧
      (∀ i θ, IsHeadSpanAt ψ .mu (.svar Z) i θ → x ∉ freeEVar θ) at h
    simpa [Sym.svar.injEq] using h
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hW => ((hb W).mp (fun i θ h => h2 W i θ hW h)).1 rfl,
      fun z _ _ hz => (hq z).mp (fun i θ h => h1 z i θ hz h) _ _,
      fun Z _ _ hZ => ((hb Z).mp (fun i θ h => h2 Z i θ hZ h)).2 _ _⟩
  · rintro ⟨h0, hψ1, hψ2⟩
    refine ⟨fun z _ _ hz => (hq z).mpr (fun i θ => hψ1 z i θ hz) _ _,
      fun Z _ _ hZ => (hb Z).mpr ⟨?_, fun i θ => hψ2 Z i θ hZ⟩ _ _⟩
    rintro rfl; exact h0 hZ

/-- Recursive characterization of `IsFreeForE` via `Pattern.fold`. -/
def IsFreeForERec (x : EVar) (δ φ : Pattern Sig) : Prop :=
  Pattern.fold (fun _ => True) (fun _ => True) (fun _ => True)
    (fun a b _ _ => a ∧ b) (fun a b _ _ => a ∧ b)
    (fun a w ψ => (w ∈ freeEVar δ → x ≠ w → x ∉ freeEVar ψ) ∧ a)
    (fun a W ψ => (W ∈ freeSVar δ → x ∉ freeEVar ψ) ∧ a) φ

theorem isFreeForE_iff_rec (x : EVar) (δ φ : Pattern Sig) :
    IsFreeForE x δ φ ↔ IsFreeForERec x δ φ := by
  induction φ using Pattern.ind <;> simp [IsFreeForERec, *]

theorem isFreeForE_self (x : EVar) (φ : Pattern Sig) : IsFreeForE x (Pattern.evar x) φ := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex _ _ ih =>
    simp only [isFreeForE_ex, freeEVar_evar, Set.mem_singleton_iff, ih, and_true]
    intro h1 h2; exact absurd h1.symm h2
  | hmu _ _ ih => simp [ih]

/-- Counterexample showing literal Example (i) (`AML-substitution.tex:91`) fails when `x` occurs
free inside a nested quantifier scope, even though `x ∉ freeEVar φ`. -/
theorem not_isFreeForE_of_not_mem_freeEVar_counterexample :
    (0 : EVar) ∉ freeEVar (Pattern.ex 0 (Pattern.ex 1 (Pattern.evar 0)) : Pattern Sig) ∧
    ¬ IsFreeForE (Sig := Sig) 0 (Pattern.evar 1)
      (Pattern.ex 0 (Pattern.ex 1 (Pattern.evar 0))) := by
  simp

/-- Sharp repair of Example (i) (`AML-substitution.tex:91`). -/
theorem isFreeForE_of_not_mem_occEVar {x : EVar} {δ φ : Pattern Sig} (h : x ∉ occEVar φ) :
    IsFreeForE x δ φ := by
  refine ⟨fun z i θ _ hq hmem => ?_, fun Z i θ _ hb hmem => ?_⟩
  · rw [isQuantifierOnAt_iff_isHeadSpanAt] at hq
    exact h ((isHeadSpanAt_subset_occVars (Or.inl rfl) hq).1 (freeEVar_subset_occEVar hmem))
  · rw [isBinderOnAt_iff_isHeadSpanAt] at hb
    exact h ((isHeadSpanAt_subset_occVars (Or.inr rfl) hb).1 (freeEVar_subset_occEVar hmem))

/-- Example (ii) (`AML-substitution.tex:92`). -/
theorem isFreeForE_of_not_bound {x : EVar} {δ φ : Pattern Sig}
    (hE : ∀ z ∈ freeEVar δ, ¬ BoundEVar φ z)
    (hS : ∀ Z ∈ freeSVar δ, ¬ BoundSVar φ Z) :
    IsFreeForE x δ φ :=
  ⟨fun z _ _ hz hq => absurd (isQuantifierOnAt_boundEVar hq) (hE z hz),
   fun Z _ _ hZ hb => absurd (isBinderOnAt_boundSVar hb) (hS Z hZ)⟩

theorem isFreeForE_of_occ_not_bound {x : EVar} {δ φ : Pattern Sig}
    (hE : ∀ z ∈ occEVar δ, ¬ BoundEVar φ z)
    (hS : ∀ Z ∈ occSVar δ, ¬ BoundSVar φ Z) :
    IsFreeForE x δ φ :=
  isFreeForE_of_not_bound
    (fun z hz => hE z (freeEVar_subset_occEVar hz))
    (fun Z hZ => hS Z (freeSVar_subset_occSVar hZ))

/-- Example (iii) (`AML-substitution.tex:93`). -/
theorem isFreeForE_of_empty_occVars {x : EVar} {δ φ : Pattern Sig}
    (hE : occEVar δ = ∅) (hS : occSVar δ = ∅) : IsFreeForE x δ φ :=
  isFreeForE_of_occ_not_bound (fun z hz => by simp [hE] at hz) (fun Z hZ => by simp [hS] at hZ)

/-- Fact (`AML-substitution.tex:97-104`). -/
theorem isFreeForE_evar_iff {x y : EVar} {φ : Pattern Sig} :
    IsFreeForE x (Pattern.evar y) φ ↔
      ∀ (i : ℕ) (θ : Pattern Sig), IsQuantifierOnAt φ y i θ → x ∉ freeEVar θ := by
  simp only [IsFreeForE, freeEVar_evar, Set.mem_singleton_iff, freeSVar_evar,
    Set.mem_empty_iff_false, false_implies, implies_true, and_true]
  exact ⟨fun h i θ => h y i θ rfl, by rintro h z i θ rfl; exact h i θ⟩

theorem isFreeForE_evar_of_forall {x y : EVar} {φ : Pattern Sig} (_hne : y ≠ x)
    (h : ∀ (i : ℕ) (θ : Pattern Sig), IsQuantifierOnAt φ y i θ → x ∉ freeEVar θ) :
    IsFreeForE x (Pattern.evar y) φ :=
  isFreeForE_evar_iff.mpr h

theorem not_isFreeForE_evar_of_exists {x y : EVar} {φ : Pattern Sig} (_hne : y ≠ x)
    (h : ∃ (i : ℕ) (θ : Pattern Sig), IsQuantifierOnAt φ y i θ ∧ x ∈ freeEVar θ) :
    ¬ IsFreeForE x (Pattern.evar y) φ := by
  rw [isFreeForE_evar_iff]; push Not; exact h

/-- Bounded element-variable substitution `Subb^x_y φ`
(`AML-substitution.tex`). -/
def subbE (x y : EVar) (φ : Pattern Sig) : Pattern Sig :=
  Pattern.fold (fun z => Pattern.evar z) (fun Z => Pattern.svar Z) (fun σ => Pattern.const σ)
    (fun a b _ _ => Pattern.appl a b) (fun a b _ _ => Pattern.imp a b)
    (fun a z _ => if x = z then Pattern.ex y (subfE x (Pattern.evar y) a) else Pattern.ex z a)
    (fun a X _ => Pattern.mu X a) φ

theorem subbE_def (x y : EVar) (φ : Pattern Sig) :
    subbE x y φ =
      Pattern.fold (fun z => Pattern.evar z) (fun Z => Pattern.svar Z)
        (fun σ => Pattern.const σ) (fun a b _ _ => Pattern.appl a b)
        (fun a b _ _ => Pattern.imp a b)
        (fun a z _ => if x = z then Pattern.ex y (subfE x (Pattern.evar y) a)
          else Pattern.ex z a)
        (fun a X _ => Pattern.mu X a) φ := by rw [subbE]

@[simp] theorem subbE_evar (x y z : EVar) :
    subbE x y (Pattern.evar z : Pattern Sig) = Pattern.evar z := by simp [subbE]

@[simp] theorem subbE_svar (x y : EVar) (Z : SVar) :
    subbE x y (Pattern.svar Z : Pattern Sig) = Pattern.svar Z := by simp [subbE]

@[simp] theorem subbE_const (x y : EVar) (σ : Sig) :
    subbE x y (Pattern.const σ) = Pattern.const σ := by simp [subbE]

@[simp] theorem subbE_appl (x y : EVar) (ψ χ : Pattern Sig) :
    subbE x y (Pattern.appl ψ χ) = Pattern.appl (subbE x y ψ) (subbE x y χ) := by simp [subbE]

@[simp] theorem subbE_imp (x y : EVar) (ψ χ : Pattern Sig) :
    subbE x y (Pattern.imp ψ χ) = Pattern.imp (subbE x y ψ) (subbE x y χ) := by simp [subbE]

theorem subbE_ex (x y z : EVar) (ψ : Pattern Sig) :
    subbE x y (Pattern.ex z ψ) =
      if x = z then Pattern.ex y (subfE x (Pattern.evar y) (subbE x y ψ))
      else Pattern.ex z (subbE x y ψ) := by simp [subbE]

@[simp] theorem subbE_ex_self (x y : EVar) (ψ : Pattern Sig) :
    subbE x y (Pattern.ex x ψ) = Pattern.ex y (subfE x (Pattern.evar y) (subbE x y ψ)) := by
  simp [subbE]

@[simp] theorem subbE_ex_ne {x z : EVar} (h : x ≠ z) (y : EVar) (ψ : Pattern Sig) :
    subbE x y (Pattern.ex z ψ) = Pattern.ex z (subbE x y ψ) := by simp [subbE, h]

@[simp] theorem subbE_mu (x y : EVar) (X : SVar) (ψ : Pattern Sig) :
    subbE x y (Pattern.mu X ψ) = Pattern.mu X (subbE x y ψ) := by simp [subbE]

@[simp] theorem subbE_self (x : EVar) (φ : Pattern Sig) : subbE x x φ = φ := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex z _ ih => by_cases h : x = z <;> [(subst h; simp [ih]); simp [h, ih]]
  | hmu _ _ ih => simp [ih]

/-- Uniqueness of `subbE` via the recursion principle on patterns. -/
theorem subbE_unique {x y : EVar} (G : Pattern Sig → Pattern Sig)
    (hevar : ∀ z : EVar, G (Pattern.evar z) = Pattern.evar z)
    (hsvar : ∀ Z : SVar, G (Pattern.svar Z) = Pattern.svar Z)
    (hconst : ∀ σ : Sig, G (Pattern.const σ) = Pattern.const σ)
    (happl : ∀ ψ χ : Pattern Sig, G (Pattern.appl ψ χ) = Pattern.appl (G ψ) (G χ))
    (himp : ∀ ψ χ : Pattern Sig, G (Pattern.imp ψ χ) = Pattern.imp (G ψ) (G χ))
    (hex : ∀ (z : EVar) (ψ : Pattern Sig), G (Pattern.ex z ψ) =
      if x = z then Pattern.ex y (subfE x (Pattern.evar y) (G ψ)) else Pattern.ex z (G ψ))
    (hmu : ∀ (X : SVar) (ψ : Pattern Sig), G (Pattern.mu X ψ) = Pattern.mu X (G ψ)) :
    G = subbE x y := by
  funext φ
  induction φ using Pattern.ind with
  | hevar _ => simp [hevar]
  | hsvar _ => simp [hsvar]
  | hconst _ => simp [hconst]
  | happl _ _ ih1 ih2 => simp [happl, ih1, ih2]
  | himp _ _ ih1 ih2 => simp [himp, ih1, ih2]
  | hex _ _ ih => simp [hex, subbE_ex, ih]
  | hmu _ _ ih => simp [hmu, ih]

theorem subbE_isPattern (x y : EVar) (φ : Pattern Sig) : IsPattern (subbE x y φ).expr :=
  (subbE x y φ).isPattern

theorem subbE_of_not_occEVar {x y : EVar} {φ : Pattern Sig} (h : x ∉ occEVar φ) :
    subbE x y φ = φ := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    simp only [occEVar_appl, Set.mem_union, not_or] at h; simp [ih1 h.1, ih2 h.2]
  | himp _ _ ih1 ih2 =>
    simp only [occEVar_imp, Set.mem_union, not_or] at h; simp [ih1 h.1, ih2 h.2]
  | hex _ _ ih =>
    simp only [occEVar_ex, Set.mem_insert_iff, not_or] at h; simp [h.1, ih h.2]
  | hmu _ _ ih => simp only [occEVar_mu] at h; simp [ih h]

theorem freeEVar_subbE_subset (x y : EVar) (φ : Pattern Sig) :
    freeEVar (subbE x y φ) ⊆ freeEVar φ := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 => simp only [subbE_appl, freeEVar_appl]; exact Set.union_subset_union ih1 ih2
  | himp _ _ ih1 ih2 => simp only [subbE_imp, freeEVar_imp]; exact Set.union_subset_union ih1 ih2
  | hex z ψ ih =>
    by_cases hxz : x = z
    · subst hxz; simp only [subbE_ex_self, freeEVar_ex]
      rintro w ⟨hw, hwy⟩
      rcases freeEVar_subfE_subset x (Pattern.evar y) (subbE x y ψ) hw with ⟨h1, hwx⟩ | h1
      · exact ⟨ih h1, hwx⟩
      · simp only [freeEVar_evar, Set.mem_singleton_iff] at h1; exact absurd h1 hwy
    · simp only [subbE_ex_ne hxz, freeEVar_ex]; exact Set.sdiff_subset_sdiff_left ih
  | hmu _ _ ih => simpa using ih

private theorem mem_freeEVar_subfE_evar_ne {x y w : EVar} {θ : Pattern Sig} (hwy : w ≠ y) :
    w ∈ freeEVar (subfE x (Pattern.evar y) θ) ↔ w ∈ freeEVar θ ∧ w ≠ x := by
  induction θ using Pattern.ind with
  | hevar z =>
    by_cases hxz : x = z
    · subst hxz; simp [hwy]
    · simp only [subfE_evar_ne hxz, freeEVar_evar, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨h, fun hwx => hxz (hwx.symm.trans h)⟩, fun h => h.1⟩
  | hsvar _ | hconst _ => simp
  | happl _ _ iha ihb => simp only [subfE_appl, freeEVar_appl, Set.mem_union, iha, ihb]; tauto
  | himp _ _ iha ihb => simp only [subfE_imp, freeEVar_imp, Set.mem_union, iha, ihb]; tauto
  | hex z _ iha =>
    by_cases hxz : x = z
    · subst hxz; simp
    · simp only [subfE_ex_ne hxz, freeEVar_ex, Set.mem_sdiff, Set.mem_singleton_iff, iha]; tauto
  | hmu _ _ iha => simp [iha]

theorem mem_freeEVar_subbE_of_ne {x y w : EVar} (φ : Pattern Sig) (hwy : w ≠ y) :
    w ∈ freeEVar (subbE x y φ) ↔ w ∈ freeEVar φ := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex z _ ih =>
    by_cases hxz : x = z
    · subst hxz; simp only [subbE_ex_self, freeEVar_ex, Set.mem_sdiff, Set.mem_singleton_iff]
      rw [mem_freeEVar_subfE_evar_ne hwy, ih]; simp [hwy]
    · simp [hxz, ih]
  | hmu _ _ ih => simp [ih]

theorem freeEVar_subbE_of_not_mem {x y : EVar} {φ : Pattern Sig} (hy : y ∉ freeEVar φ) :
    freeEVar (subbE x y φ) = freeEVar φ := by
  apply Set.Subset.antisymm (freeEVar_subbE_subset x y φ)
  intro w hw; exact (mem_freeEVar_subbE_of_ne φ (by rintro rfl; exact hy hw)).mpr hw

@[simp] theorem freeSVar_subbE (x y : EVar) (φ : Pattern Sig) :
    freeSVar (subbE x y φ) = freeSVar φ := by
  have hsubf : ∀ (u v : EVar) (θ : Pattern Sig),
      freeSVar (subfE u (Pattern.evar v) θ) = freeSVar θ := by
    intro u v θ; induction θ using Pattern.ind with
    | hevar z => by_cases h : u = z <;> simp [h]
    | hsvar _ | hconst _ => simp
    | happl _ _ iha ihb | himp _ _ iha ihb => simp [iha, ihb]
    | hex z _ iha => by_cases h : u = z <;> [(subst h; simp); simp [h, iha]]
    | hmu _ _ iha => simp [iha]
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex z _ ih => by_cases h : x = z <;> [(subst h; simp [hsubf, ih]); simp [h, ih]]
  | hmu _ _ ih => simp [ih]

theorem occEVar_subbE_subset (x y : EVar) (φ : Pattern Sig) :
    occEVar (subbE x y φ) ⊆ insert y (occEVar φ) := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    intro w hw; simp only [subbE_appl, occEVar_appl, Set.mem_union] at hw
    rcases hw with hw | hw <;> [rcases ih1 hw with rfl | h1;
      rcases ih2 hw with rfl | h1] <;> simp [*]
  | himp _ _ ih1 ih2 =>
    intro w hw; simp only [subbE_imp, occEVar_imp, Set.mem_union] at hw
    rcases hw with hw | hw <;> [rcases ih1 hw with rfl | h1;
      rcases ih2 hw with rfl | h1] <;> simp [*]
  | hex z ψ ih =>
    by_cases hxz : x = z
    · subst hxz; simp only [subbE_ex_self, occEVar_ex]
      rintro w (rfl | hw); · exact Or.inl rfl
      · rcases occEVar_subfE_subset x (Pattern.evar y) (subbE x y ψ) hw with h1 | h1
        · rcases ih h1 with rfl | h2 <;> simp [*]
        · simp only [occEVar_evar, Set.mem_singleton_iff] at h1; exact Or.inl h1
    · simp only [subbE_ex_ne hxz, occEVar_ex]; rintro w (rfl | hw)
      · exact Or.inr (Or.inl rfl)
      · rcases ih hw with rfl | h1 <;> simp [*]
  | hmu _ _ ih => simpa using ih

@[simp] theorem occSVar_subbE (x y : EVar) (φ : Pattern Sig) :
    occSVar (subbE x y φ) = occSVar φ := by
  have hsubf : ∀ (u v : EVar) (θ : Pattern Sig),
      occSVar (subfE u (Pattern.evar v) θ) = occSVar θ := by
    intro u v θ; induction θ using Pattern.ind with
    | hevar z => by_cases h : u = z <;> simp [h]
    | hsvar _ | hconst _ => simp
    | happl _ _ iha ihb | himp _ _ iha ihb => simp [iha, ihb]
    | hex z _ iha => by_cases h : u = z <;> [(subst h; simp); simp [h, iha]]
    | hmu _ _ iha => simp [iha]
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex z _ ih => by_cases h : x = z <;> [(subst h; simp [hsubf, ih]); simp [h, ih]]
  | hmu _ _ ih => simp [ih]

theorem boundEVar_subfE_evar {x y w : EVar} {φ : Pattern Sig} :
    BoundEVar (subfE x (Pattern.evar y) φ) w ↔ BoundEVar φ w := by
  induction φ using Pattern.ind with
  | hevar z => by_cases h : x = z <;> simp [h]
  | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex z _ ih => by_cases h : x = z <;> [(subst h; simp); simp [h, ih]]
  | hmu _ _ ih => simp [ih]

theorem boundSVar_subfE_evar {x y : EVar} {W : SVar} {φ : Pattern Sig} :
    BoundSVar (subfE x (Pattern.evar y) φ) W ↔ BoundSVar φ W := by
  induction φ using Pattern.ind with
  | hevar z => by_cases h : x = z <;> simp [h]
  | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex z _ ih => by_cases h : x = z <;> [(subst h; simp); simp [h, ih]]
  | hmu _ _ ih => simp [ih]

theorem not_boundEVar_subbE_self {x y : EVar} (hxy : x ≠ y) (φ : Pattern Sig) :
    ¬ BoundEVar (subbE x y φ) x := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex z _ ih =>
    by_cases hxz : x = z
    · subst hxz; simp [hxy, boundEVar_subfE_evar, ih]
    · simp [hxz, ih]
  | hmu _ _ ih => simp [ih]

theorem boundEVar_subbE_imp {x y w : EVar} {φ : Pattern Sig}
    (h : BoundEVar (subbE x y φ) w) : w = y ∨ (w ≠ x ∧ BoundEVar φ w) := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp at h
  | happl _ _ ih1 ih2 =>
    rcases boundEVar_appl_iff.mp (by simpa using h) with h1 | h1 <;>
      [rcases ih1 h1 with rfl | ⟨hne, h2⟩; rcases ih2 h1 with rfl | ⟨hne, h2⟩] <;> simp [*]
  | himp _ _ ih1 ih2 =>
    rcases boundEVar_imp_iff.mp (by simpa using h) with h1 | h1 <;>
      [rcases ih1 h1 with rfl | ⟨hne, h2⟩; rcases ih2 h1 with rfl | ⟨hne, h2⟩] <;> simp [*]
  | hex z _ ih =>
    by_cases hxz : x = z
    · subst hxz; simp only [subbE_ex_self, boundEVar_ex_iff, boundEVar_subfE_evar] at h
      rcases h with rfl | h1; · exact Or.inl rfl
      · rcases ih h1 with rfl | ⟨hne, h2⟩ <;> simp [*]
    · simp only [subbE_ex_ne hxz, boundEVar_ex_iff] at h
      rcases h with rfl | h1; · exact Or.inr ⟨Ne.symm hxz, boundEVar_ex_iff.mpr (Or.inl rfl)⟩
      · rcases ih h1 with rfl | ⟨hne, h2⟩ <;> simp [*]
  | hmu _ _ ih => rcases ih (by simpa using h) with rfl | ⟨hne, h2⟩ <;> simp [*]

@[simp] theorem boundSVar_subbE (x y : EVar) (W : SVar) (φ : Pattern Sig) :
    BoundSVar (subbE x y φ) W ↔ BoundSVar φ W := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex z _ ih => by_cases h : x = z <;> [(subst h; simp [boundSVar_subfE_evar, ih]); simp [h, ih]]
  | hmu _ _ ih => simp [ih]

theorem not_mem_occEVar_subfE_subbE {x y : EVar} (hxy : x ≠ y) (φ : Pattern Sig) :
    x ∉ occEVar (subfE x (Pattern.evar y) (subbE x y φ)) := by
  induction φ using Pattern.ind with
  | hevar z => by_cases h : x = z <;> [(subst h; simp [hxy]); simp [h]]
  | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 | himp _ _ ih1 ih2 => simp [ih1, ih2]
  | hex z ψ ih =>
    by_cases hxz : x = z
    · subst hxz
      have hxfree : x ∉ freeEVar (subfE x (Pattern.evar y) (subbE x y ψ)) :=
        fun hm => ih (freeEVar_subset_occEVar hm)
      rw [subbE_ex_self, subfE_ex_ne hxy, subfE_of_not_mem_freeEVar hxfree]; simp [hxy, ih]
    · simp [hxz, ih]
  | hmu _ _ ih => simp [ih]

/-- Proposition `\ref{subb-useful-1}` (`AML-substitution.tex:160-184`): if `x ≠ y` and `y` does
not occur in `φ`, then `x` is free for `y` in `Subb^x_y φ`. -/
theorem subbE_isFreeForE {x y : EVar} {φ : Pattern Sig} (hxy : x ≠ y) (hy : y ∉ occEVar φ) :
    IsFreeForE x (Pattern.evar y) (subbE x y φ) := by
  induction φ using Pattern.ind with
  | hevar _ | hsvar _ | hconst _ => simp
  | happl _ _ ih1 ih2 =>
    simp only [occEVar_appl, Set.mem_union, not_or] at hy; simp [ih1 hy.1, ih2 hy.2]
  | himp _ _ ih1 ih2 =>
    simp only [occEVar_imp, Set.mem_union, not_or] at hy; simp [ih1 hy.1, ih2 hy.2]
  | hex z _ ih =>
    simp only [occEVar_ex, Set.mem_insert_iff, not_or] at hy
    by_cases hxz : x = z
    · subst hxz; apply isFreeForE_of_not_mem_occEVar; simp [hxy, not_mem_occEVar_subfE_subbE hxy]
    · simp [hxz, Ne.symm hy.1, ih hy.2]
  | hmu _ _ ih => simp only [occEVar_mu] at hy; simp [ih hy]

end ElementVariableSubstitution

end Papers.arxiv_2506_10088
