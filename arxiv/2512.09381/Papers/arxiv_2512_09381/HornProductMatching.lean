module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guram Bezhanishvili and Mashiath Khan, "Finite axiomatization of GL x S5 and Grz x S5",
arXiv:2512.09381 (v4), https://arxiv.org/abs/2512.09381v4. Original paper copyright (c) 2025
Guram Bezhanishvili and Mashiath Khan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_09381.Syntax
public import Papers.arxiv_2512_09381.Frames
public import Papers.arxiv_2512_09381.Semantics
public import Papers.arxiv_2512_09381.CanonicalModel
public import Papers.arxiv_2512_09381.FiniteDepthCompleteness
public import Papers.arxiv_2512_09381.LocalTabularity
public import Papers.arxiv_2512_09381.ProductUnraveling

import PaperLib.ModelTheory.Saturation.ElementaryExtension
import Mathlib.Logic.Relation
import Mathlib.ModelTheory.Satisfiability

/-!
# Fine's Canonicity, Horn Product Matching, and Finite-Depth Axiomatizations (`arXiv:2512.09381`)

Unconditional formalization of Theorem 3.8, the accompanying product-matching
remark for $\mathbf{K}$, $\mathbf{K4}$, $\mathbf{S4}$, and $\mathbf{S5}$, Corollary 3.10, and
Theorem 3.19:

1. **First-order translation of closed unimodal formulas and Fine's $d$-persistence / canonicity**:
   Every closed unimodal formula translates to an equivalent `kripkeLang.Sentence`, so every
   Horn-axiomatizable unimodal logic `L` has an elementary class of Kripke frames. Using
   first-order compactness and Chang–Keisler $\aleph_0$-saturated elementary extensions
   (`FirstOrder.Language.exists_elementaryEmbedding_isLambdaSaturated_aleph0_sameUniv`), every
   point-generated subframe of the canonical 2-frame of `monadicBarcanExt L` is a surjective
   p-morphic image of a point-generated subframe of an `L`-frame. Hence the canonical 2-frame of
   `monadicBarcanExt L` validates `monadicBarcanExt L`, yielding unconditional Kripke completeness
   and unconditional universe-polymorphic product matching (`isProductMatching_horn`).
2. **$\mathbf{S5}$ Horn axiomatizability and Remark 3.9 (lines 556–568)**:
   Euclidean universal Horn sentence `euclidHornSentence`, frame correspondence for `uAxS55`,
   `isHornAxiomatizable_s5`, and product matching for $\mathbf{K}$, $\mathbf{K4}$, $\mathbf{S4}$,
   and $\mathbf{S5}$ in any universe.
3. **Corollary 3.10 and Theorem 3.19**:
   Horn axiomatizability and product matching of $\mathbf{GL}[n]$ ($n \ge 1$), giving
   $\mathbf{GL}[n] \times \mathbf{S5} = \mathbf{MGLB}[n]$, and the finite-depth axiomatization
   $\mathbf{Grz}[n] \times \mathbf{S5} = \mathbf{M}^+\mathbf{GrzB}[n]$ via the splitting
   translation $(-)^+$ and reflexivization.

## Main declarations

- `s5AllAxioms_subset_monadicBarcanExt`,
  `closedToFOBounded`, `closedToFO`, `satisfiesFO_closedToFO_iff`,
  `canonicalFrame_validates_monadicBarcanExt_of_isHornAxiomatizable`,
  `complete_monadicBarcanExt_of_isHornAxiomatizable`,
  `isProductMatching_horn`.
- `euclidHornSentence`, `isHornSentence_euclidHornSentence`,
  `satisfiesFO_euclidHornSentence_iff`, `frameValid_uAxS55_iff`,
  `isHornAxiomatizable_s5`, `isProductMatching_k`, `isProductMatching_k4`,
  `isProductMatching_s4`, `isProductMatching_s5`.
- `isHornAxiomatizable_gl_withDepth`, `isProductMatching_gl_withDepth`,
  `productLogic_gl_withDepth_eq_mglb`, `productLogic_grz_withDepth_eq_mplusgrzb`.

## Source correspondence

Corresponds to `Product_Logics/Product_Logics.tex`
(`arXiv:2512.09381v4`):

- Theorem 3.8 (`\label{Horn}`, lines 552–554): `isProductMatching_horn`.
- Remark 3.9 (lines 556–568): `isHornAxiomatizable_s5`, `isProductMatching_k`,
  `isProductMatching_k4`, `isProductMatching_s4`, `isProductMatching_s5`.
- Corollary 3.10 (`\label{matching_GLn}`, lines 601–604): `isHornAxiomatizable_gl_withDepth`,
  `isProductMatching_gl_withDepth`, `productLogic_gl_withDepth_eq_mglb`.
- Theorem 3.19 (`\label{axiomatization_n}`, lines 772–801):
  `productLogic_grz_withDepth_eq_mplusgrzb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_09381

universe u

open FirstOrder FirstOrder.Language

/-! ### Part 1: Closed Formulas in First-Order Logic and Fine's Canonicity -/

section ClosedFOAndCanonicity

/-- Inclusion of `S5AllAxioms` into `monadicBarcanExt L`. -/
theorem s5AllAxioms_subset_monadicBarcanExt (L : Set (UnimodalFormula ℕ)) :
    S5AllAxioms ⊆ monadicBarcanExt L :=
  fun _ h ↦ Derives.ax (Or.inl (Or.inr h))

/-- First-order bounded-formula translation of a unimodal formula `χ` at bound variable `x`
(interpreting propositional variables as `⊥`, hence exact on closed unimodal formulas). -/
def closedToFOBounded : ∀ {n : ℕ}, Fin n → UnimodalFormula ℕ → kripkeLang.BoundedFormula Empty n
  | _, _, .var _ => ⊥
  | _, _, .bot => ⊥
  | _, x, .imp φ ψ => (closedToFOBounded x φ).imp (closedToFOBounded x ψ)
  | n, x, .box φ =>
    ((kripkeRelSym.boundedFormula₂ (Term.var (Sum.inr (Fin.castSucc x)))
        (Term.var (Sum.inr (Fin.last n)))).imp
      (closedToFOBounded (Fin.last n) φ)).all

/-- First-order sentence corresponding to frame validity of a closed unimodal formula `χ`:
`∀ x, ST_x(χ)`. -/
def closedToFO (χ : UnimodalFormula ℕ) : kripkeLang.Sentence :=
  (closedToFOBounded (n := 1) 0 χ).all

private lemma realizeFO_closedToFOBounded_iff (F : KripkeFrame.{u})
    (v : ℕ → Set F.World) :
    ∀ {χ : UnimodalFormula ℕ}, IsClosedUnimodal χ →
      ∀ {n : ℕ} (x : Fin n) (xs : Fin n → F.World),
        F.RealizeFO (closedToFOBounded x χ) Empty.elim xs ↔
          UnimodalFormula.satisfies F.rel v (xs x) χ := by
  let _ : kripkeLang.Structure F.World := F.foStructure
  intro χ hcl
  induction hcl with
  | bot =>
    intro n x xs
    change (⊥ : kripkeLang.BoundedFormula Empty n).Realize Empty.elim xs ↔ False
    simp
  | imp _ _ ih₁ ih₂ =>
    intro n x xs
    change ((closedToFOBounded x _).imp (closedToFOBounded x _)).Realize Empty.elim xs ↔ _
    rw [BoundedFormula.realize_imp, UnimodalFormula.satisfies_imp]
    exact imp_congr (ih₁ x xs) (ih₂ x xs)
  | box _ ih =>
    intro n x xs
    change (((kripkeRelSym.boundedFormula₂ (Term.var (Sum.inr (Fin.castSucc x)))
        (Term.var (Sum.inr (Fin.last n)))).imp
      (closedToFOBounded (Fin.last n) _)).all).Realize Empty.elim xs ↔ _
    rw [BoundedFormula.realize_all, UnimodalFormula.satisfies_box]
    refine forall_congr' fun y ↦ ?_
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_rel₂]
    have hrel :
        @Structure.RelMap kripkeLang F.World F.foStructure 2 kripkeRelSym
          ![@Term.realize kripkeLang F.World F.foStructure _ (Sum.elim Empty.elim (Fin.snoc xs y))
              (Term.var (Sum.inr (Fin.castSucc x))),
            @Term.realize kripkeLang F.World F.foStructure _ (Sum.elim Empty.elim (Fin.snoc xs y))
              (Term.var (Sum.inr (Fin.last n)))] ↔
          F.rel (xs x) y := by
      simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    refine imp_congr hrel ?_
    have hih := ih (Fin.last n) (Fin.snoc xs y)
    rw [KripkeFrame.realizeFO_def, Fin.snoc_last] at hih
    exact hih

/-- For every closed unimodal formula `χ`, `closedToFO χ` characterizes unimodal frame validity on
every Kripke frame `F`. -/
theorem satisfiesFO_closedToFO_iff (F : KripkeFrame.{u}) {χ : UnimodalFormula ℕ}
    (hcl : IsClosedUnimodal χ) :
    F.SatisfiesFO (closedToFO χ) ↔ UnimodalFormula.FrameValid F.rel χ := by
  let _ : kripkeLang.Structure F.World := F.foStructure
  change ((closedToFOBounded (n := 1) 0 χ).all).Realize default Fin.elim0 ↔ _
  have hdef : (default : Empty → F.World) = Empty.elim := funext fun e ↦ Empty.elim e
  rw [hdef, BoundedFormula.realize_all]
  constructor
  · intro h v w
    exact (realizeFO_closedToFOBounded_iff F v hcl (0 : Fin 1) (Fin.snoc Fin.elim0 w)).mp (h w)
  · intro h w
    exact (realizeFO_closedToFOBounded_iff F (fun _ ↦ ∅) hcl (0 : Fin 1) (Fin.snoc Fin.elim0 w)).mpr
      (h (fun _ ↦ ∅) w)

private lemma exists_foTheory_of_isHornAxiomatizable {L : Set (UnimodalFormula ℕ)}
    (hL : IsHornAxiomatizable L) :
    ∃ T : Set kripkeLang.Sentence,
      ∀ F : KripkeFrame.{0}, F.Validates L ↔ ∀ σ ∈ T, F.SatisfiesFO σ := by
  classical
  obtain ⟨_, C, H, hC, hH, hAx⟩ := hL
  let T : Set kripkeLang.Sentence :=
    (closedToFO '' C) ∪
      {σ | ∃ (χ : UnimodalFormula ℕ) (hχ : χ ∈ H), σ = (hH χ hχ).choose}
  refine ⟨T, fun F ↦ ?_⟩
  rw [hAx F]
  constructor
  · rintro ⟨hFC, hFH⟩ σ (⟨χ, hχ, rfl⟩ | ⟨χ, hχ, rfl⟩)
    · exact (satisfiesFO_closedToFO_iff F (hC χ hχ)).mpr (hFC χ hχ)
    · exact ((hH χ hχ).choose_spec.2 F).mp (hFH χ hχ)
  · intro hFT
    refine ⟨fun χ hχ ↦ (satisfiesFO_closedToFO_iff F (hC χ hχ)).mp (hFT _ (Or.inl ⟨χ, hχ, rfl⟩)),
      fun χ hχ ↦ ((hH χ hχ).choose_spec.2 F).mpr (hFT _ (Or.inr ⟨χ, hχ, rfl⟩))⟩

/-! #### Auxiliary First-Order Signature and Compactness for Fine's Canonicity -/

private inductive FineFn : ℕ → Type
  | root : FineFn 0

private inductive FineRel : ℕ → Type
  | acc : FineRel 2
  | pred : Formula ℕ → FineRel 1

private abbrev fineLang : FirstOrder.Language.{0, 0} := ⟨FineFn, FineRel⟩

private noncomputable def fineToKripkeLHom : kripkeLang →ᴸ fineLang where
  onFunction := fun {_} f ↦ Empty.elim f
  onRelation := fun {_} rel ↦ match rel with
    | .R => FineRel.acc

private def fineRootTerm {α : Type*} : fineLang.Term α :=
  Constants.term (L := fineLang) FineFn.root

private def finePredFormula {α : Type*} (φ : Formula ℕ) (t : fineLang.Term α) :
    fineLang.Formula α :=
  Relations.formula₁ (L := fineLang) (FineRel.pred φ) t

private def fineAccFormula {α : Type*} (t₁ t₂ : fineLang.Term α) :
    fineLang.Formula α :=
  Relations.formula₂ (L := fineLang) FineRel.acc t₁ t₂

private def fineRootSentence (φ : Formula ℕ) : fineLang.Sentence :=
  finePredFormula φ fineRootTerm

private def fineToBF1 {I : Type*} (φ : fineLang.Formula (I ⊕ Unit)) :
    fineLang.BoundedFormula I 1 :=
  BoundedFormula.relabel (Sum.map id (fun _ ↦ (0 : Fin 1))) φ

private lemma realize_fineAll_toBF1 {M : Type*} [fineLang.Structure M] {I : Type*}
    (φ : fineLang.Formula (I ⊕ Unit)) (v : I → M) :
    Formula.Realize (fineToBF1 φ).all v ↔ ∀ x : M, φ.Realize (Sum.elim v (fun _ : Unit ↦ x)) := by
  simp only [fineToBF1, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_relabel]
  refine forall_congr' fun x ↦ iff_of_eq ?_
  congr 1
  · funext s
    cases s with
    | inl i => simp
    | inr u => cases u; simp [Fin.snoc]
  · funext i
    exact Fin.elim0 i

private def fineAllSentence (φ : fineLang.Formula Unit) : fineLang.Sentence :=
  (fineToBF1 (I := Empty) (φ.relabel (fun _ ↦ Sum.inr ()))).all

private lemma realize_fineAllSentence {M : Type*} [fineLang.Structure M]
    (φ : fineLang.Formula Unit) :
    M ⊨ fineAllSentence φ ↔ ∀ x : M, φ.Realize (fun _ ↦ x) := by
  change Formula.Realize (fineToBF1 (I := Empty) (φ.relabel (fun _ ↦ Sum.inr ()))).all default ↔ _
  rw [realize_fineAll_toBF1]
  refine forall_congr' fun x ↦ ?_
  rw [Formula.realize_relabel]
  rfl

private def fineBotAx : fineLang.Sentence :=
  fineAllSentence (∼(finePredFormula .bot (.var ())))

private def fineImpAx (φ ψ : Formula ℕ) : fineLang.Sentence :=
  fineAllSentence
    ((finePredFormula (φ.imp ψ) (.var ())).iff
      ((finePredFormula φ (.var ())).imp (finePredFormula ψ (.var ()))))

private def fineBoxAx (φ : Formula ℕ) : fineLang.Sentence :=
  fineAllSentence
    ((finePredFormula φ.box (.var ())).iff
      (fineToBF1
        ((fineAccFormula (.var (Sum.inl ())) (.var (Sum.inr ()))).imp
          (finePredFormula φ (.var (Sum.inr ()))))).all)

private noncomputable def finePointTheory (T : Set kripkeLang.Sentence) (A : Set (Formula ℕ))
    (x₀ : MaxConsistent A) : fineLang.Theory :=
  (fineToKripkeLHom.onSentence '' T) ∪
    {fineBotAx} ∪
    (Set.range fun p : Formula ℕ × Formula ℕ ↦ fineImpAx p.1 p.2) ∪
    (Set.range fun φ : Formula ℕ ↦ fineBoxAx φ) ∪
    (fineRootSentence '' x₀.carrier)

@[instance_reducible]
private noncomputable def fineStructOfKripke (F : KripkeFrame.{0}) (v : Formula ℕ → Set F.World)
    (r : F.World) : fineLang.Structure F.World where
  funMap
    | .root, _ => r
  RelMap
    | .acc, xs => F.rel (xs 0) (xs 1)
    | .pred φ, xs => xs 0 ∈ v φ

private lemma fineStructOfKripke_isExpansion (F : KripkeFrame.{0}) (v : Formula ℕ → Set F.World)
    (r : F.World) :
    @LHom.IsExpansionOn kripkeLang fineLang fineToKripkeLHom F.World F.foStructure
      (fineStructOfKripke F v r) := by
  let _ : kripkeLang.Structure F.World := F.foStructure
  let _ : fineLang.Structure F.World := fineStructOfKripke F v r
  refine ⟨fun f _ ↦ Empty.elim f, fun {n} rel xs ↦ ?_⟩
  cases rel with
  | R => rfl

private lemma realize_fineRootSentence_iff {M : Type*} [fineLang.Structure M] (φ : Formula ℕ) :
    M ⊨ fineRootSentence φ ↔
      @Structure.RelMap fineLang M _ 1 (FineRel.pred φ)
        ![@Structure.funMap fineLang M _ 0 FineFn.root Fin.elim0] := by
  change Formula.Realize (Relations.formula₁ (L := fineLang) (FineRel.pred φ)
    (Constants.term (L := fineLang) FineFn.root)) default ↔ _
  rw [Formula.realize_rel₁, Term.realize_constants]
  rfl

private lemma fineRootSentence_injective : Function.Injective fineRootSentence := by
  intro φ ψ h
  let F : KripkeFrame.{0} := ⟨Unit, fun _ _ ↦ False⟩
  let _ : fineLang.Structure Unit :=
    fineStructOfKripke F (fun α ↦ if α = φ then Set.univ else ∅) ()
  have hφ : Unit ⊨ fineRootSentence φ := by
    rw [realize_fineRootSentence_iff]
    change () ∈ (if φ = φ then (Set.univ : Set Unit) else ∅)
    simp
  have hψ : Unit ⊨ fineRootSentence ψ := h ▸ hφ
  have hmem := (realize_fineRootSentence_iff ψ).mp hψ
  change () ∈ (if ψ = φ then (Set.univ : Set Unit) else ∅) at hmem
  by_contra hne
  have hne' : ψ ≠ φ := Ne.symm hne
  simp [hne'] at hmem

private def fineValuationOfUni (F : KripkeFrame.{0}) (v : ℕ → Set F.World)
    (atomIdx : Formula ℕ → ℕ) : Formula ℕ → Set F.World
  | .var p => v (atomIdx (.var p))
  | .bot => ∅
  | .imp α β =>
    {w | w ∈ fineValuationOfUni F v atomIdx α → w ∈ fineValuationOfUni F v atomIdx β}
  | .box α => {w | ∀ y, F.rel w y → y ∈ fineValuationOfUni F v atomIdx α}
  | .all α => v (atomIdx (.all α))

private def biToUni (atomIdx : Formula ℕ → ℕ) : Formula ℕ → UnimodalFormula ℕ
  | .var p => .var (atomIdx (.var p))
  | .bot => .bot
  | .imp α β => (biToUni atomIdx α).imp (biToUni atomIdx β)
  | .box α => (biToUni atomIdx α).box
  | .all α => .var (atomIdx (.all α))

private lemma mem_fineValuationOfUni_iff (F : KripkeFrame.{0}) (v : ℕ → Set F.World)
    (atomIdx : Formula ℕ → ℕ) (φ : Formula ℕ) (w : F.World) :
    w ∈ fineValuationOfUni F v atomIdx φ ↔
      UnimodalFormula.satisfies F.rel v w (biToUni atomIdx φ) := by
  induction φ generalizing w with
  | var _ => rfl
  | bot => rfl
  | imp α β ih₁ ih₂ =>
    change (w ∈ fineValuationOfUni F v atomIdx α → w ∈ fineValuationOfUni F v atomIdx β) ↔ _
    exact imp_congr (ih₁ w) (ih₂ w)
  | box α ih =>
    change (∀ y, F.rel w y → y ∈ fineValuationOfUni F v atomIdx α) ↔ _
    exact forall₂_congr fun y _ ↦ ih y
  | all _ => rfl

private lemma subst_toMonadicBox_biToUni {S : Finset (Formula ℕ)}
    (hclosed : Formula.IsSubformulaClosed S) :
    let atomIdx : Formula ℕ → ℕ := fun ψ ↦ S.toList.idxOf ψ
    let invSub : ℕ → Formula ℕ := fun k ↦ if h : k < S.toList.length then S.toList[k] else .bot
    ∀ ψ ∈ S, (toMonadicBox (biToUni atomIdx ψ)).subst invSub = ψ := by
  classical
  intro atomIdx invSub ψ hψ
  induction ψ with
  | var p =>
    have hmem : Formula.var p ∈ S.toList := Finset.mem_toList.mpr hψ
    have hlt : atomIdx (.var p) < S.toList.length := List.idxOf_lt_length_of_mem hmem
    have hcard : S.toList.idxOf (Formula.var p) < S.card := by
      simpa [Finset.length_toList] using hlt
    simp [biToUni, invSub, atomIdx, hcard]
  | bot => rfl
  | imp α β ih₁ ih₂ =>
    simp [biToUni, ih₁ (hclosed.mem_left hψ), ih₂ (hclosed.mem_right hψ)]
  | box α ih =>
    simp [biToUni, ih (hclosed.mem_of_box hψ)]
  | all α _ =>
    have hmem : Formula.all α ∈ S.toList := Finset.mem_toList.mpr hψ
    have hlt : atomIdx (.all α) < S.toList.length := List.idxOf_lt_length_of_mem hmem
    have hcard : S.toList.idxOf (Formula.all α) < S.card := by
      simpa [Finset.length_toList] using hlt
    simp [biToUni, invSub, atomIdx, hcard]

private lemma isSatisfiable_finePointTheory {L : Set (UnimodalFormula ℕ)}
    (hL : IsHornAxiomatizable L)
    {T : Set kripkeLang.Sentence}
    (hT : ∀ F : KripkeFrame.{0}, F.Validates L ↔ ∀ σ ∈ T, F.SatisfiesFO σ)
    (x₀ : MaxConsistent (monadicBarcanExt L)) :
    (finePointTheory T (monadicBarcanExt L) x₀).IsSatisfiable := by
  classical
  rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
  intro T₀ hT₀
  let φs : Finset (Formula ℕ) :=
    T₀.biUnion fun s ↦
      if h : ∃ φ ∈ x₀.carrier, fineRootSentence φ = s then {h.choose} else ∅
  have hφs_mem : ∀ φ ∈ φs, φ ∈ x₀.carrier := by
    intro φ hφ
    rw [Finset.mem_biUnion] at hφ
    obtain ⟨s, -, hs⟩ := hφ
    split_ifs at hs with hex
    · rw [Finset.mem_singleton] at hs
      exact hs ▸ hex.choose_spec.1
    · exact False.elim (Finset.notMem_empty _ hs)
  let θ : Formula ℕ := Formula.conjList φs.toList
  have hθ_mem : θ ∈ x₀.carrier :=
    (x₀.conjList_mem_iff _).mpr fun φ hφ ↦ hφs_mem φ (Finset.mem_toList.mp hφ)
  let sub : Finset (Formula ℕ) := θ.subformulas
  let atomIdx : Formula ℕ → ℕ := fun ψ ↦ sub.toList.idxOf ψ
  let invSub : ℕ → Formula ℕ := fun k ↦
    if h : k < sub.toList.length then sub.toList[k] else .bot
  have hInv := subst_toMonadicBox_biToUni (Formula.isSubformulaClosed_subformulas θ)
  have hNotNeg : (biToUni atomIdx θ).neg ∉ L := by
    intro hNegL
    have hDer : Derives (monadicBarcanExt L) (toMonadicBox (biToUni atomIdx θ).neg) :=
      .ax (Derives.ax (Or.inl (Or.inl ⟨_, hNegL, rfl⟩)))
    have hSubDer : Derives (monadicBarcanExt L)
        ((toMonadicBox (biToUni atomIdx θ).neg).subst invSub) := .subst invSub hDer
    have hθNeg : θ.neg ∈ x₀.carrier := by
      rw [toMonadicBox_neg, Formula.subst_neg,
        hInv θ (Formula.self_mem_subformulas θ)] at hSubDer
      exact x₀.mem_of_derives hSubDer
    exact (x₀.neg_mem_iff θ).mp hθNeg hθ_mem
  have hNotValid : ¬ ∀ F : KripkeFrame.{0}, F.Validates L →
      UnimodalFormula.FrameValid F.rel (biToUni atomIdx θ).neg :=
    fun h ↦ hNotNeg ((hL.1 (biToUni atomIdx θ).neg).mpr h)
  push Not at hNotValid
  obtain ⟨F, hFL, hRef⟩ := hNotValid
  rw [UnimodalFormula.frameValid_iff] at hRef
  push Not at hRef
  obtain ⟨v₀, r, hr⟩ := hRef
  rw [UnimodalFormula.satisfies_neg, not_not] at hr
  have hNe : Nonempty F.World := ⟨r⟩
  let v : Formula ℕ → Set F.World := fineValuationOfUni F v₀ atomIdx
  let _ : fineLang.Structure F.World := fineStructOfKripke F v r
  let _ : kripkeLang.Structure F.World := F.foStructure
  have _ : fineToKripkeLHom.IsExpansionOn F.World := fineStructOfKripke_isExpansion F v r
  have hθr : r ∈ v θ := (mem_fineValuationOfUni_iff F v₀ atomIdx θ r).mpr hr
  have hφs_r : ∀ φ ∈ φs, r ∈ v φ := by
    have hlist : ∀ l : List (Formula ℕ), r ∈ v (Formula.conjList l) → ∀ φ ∈ l, r ∈ v φ := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons α tl ih =>
        intro hmem φ hφ
        rw [Formula.conjList_cons] at hmem
        have hpair : r ∈ v α ∧ r ∈ v (Formula.conjList tl) := by
          change ¬ (r ∈ v α → ¬ (r ∈ v (Formula.conjList tl))) at hmem
          tauto
        rcases List.mem_cons.mp hφ with rfl | htl
        · exact hpair.1
        · exact ih hpair.2 φ htl
    exact fun φ hφ ↦ hlist φs.toList hθr φ (Finset.mem_toList.mpr hφ)
  have hMod : F.World ⊨ (T₀ : fineLang.Theory) := by
    rw [Theory.model_iff]
    intro s hs
    have hsFull := hT₀ hs
    rcases hsFull with ((((⟨σ, hσ, rfl⟩ | rfl) | ⟨⟨α, β⟩, rfl⟩) | ⟨α, rfl⟩) | ⟨φ, hφx₀, rfl⟩)
    · rw [LHom.realize_onSentence]
      exact (hT F).mp hFL σ hσ
    · rw [fineBotAx, realize_fineAllSentence]
      intro w hw
      exact hw
    · change F.World ⊨ fineImpAx α β
      rw [fineImpAx, realize_fineAllSentence]
      intro w
      simp only [finePredFormula, Formula.realize_iff, Formula.realize_imp, Formula.realize_rel₁,
        Term.realize_var]
      exact Iff.rfl
    · change F.World ⊨ fineBoxAx α
      rw [fineBoxAx, realize_fineAllSentence]
      intro w
      rw [Formula.realize_iff, realize_fineAll_toBF1]
      simp only [finePredFormula, fineAccFormula, Formula.realize_imp, Formula.realize_rel₁,
        Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
      exact Iff.rfl
    · have hex : ∃ ψ ∈ x₀.carrier, fineRootSentence ψ = fineRootSentence φ := ⟨φ, hφx₀, rfl⟩
      have hch_mem : hex.choose ∈ φs := by
        rw [Finset.mem_biUnion]
        refine ⟨fineRootSentence φ, hs, ?_⟩
        simp only [hex, dite_true, Finset.mem_singleton]
      have hEq_choose : hex.choose = φ := fineRootSentence_injective hex.choose_spec.2
      have hrφ : r ∈ v φ := hEq_choose ▸ hφs_r hex.choose hch_mem
      rw [realize_fineRootSentence_iff]
      exact hrφ
  exact Theory.Model.isSatisfiable F.World

private def fineKripkeOfStruct (M : Type 0) [fineLang.Structure M] : KripkeFrame.{0} where
  World := M
  rel x y := @Structure.RelMap fineLang M _ 2 FineRel.acc ![x, y]

private lemma fineKripkeOfStruct_satisfiesFO_iff (M : Type 0) [fineLang.Structure M]
    (σ : kripkeLang.Sentence) :
    (fineKripkeOfStruct M).SatisfiesFO σ ↔ M ⊨ fineToKripkeLHom.onSentence σ := by
  let F := fineKripkeOfStruct M
  let _ : kripkeLang.Structure M := F.foStructure
  have _ : fineToKripkeLHom.IsExpansionOn M := by
    refine ⟨fun f _ ↦ Empty.elim f, fun {n} rel xs ↦ ?_⟩
    cases rel with
    | R =>
      have hxs : ![xs 0, xs 1] = xs := by
        funext i
        rcases i with ⟨val, hlt⟩
        match val, hlt with
        | 0, _ => rfl
        | 1, _ => rfl
      change @Structure.RelMap fineLang M _ 2 FineRel.acc xs =
        @Structure.RelMap fineLang M _ 2 FineRel.acc ![xs 0, xs 1]
      rw [hxs]
  exact (@LHom.realize_onSentence kripkeLang fineLang M F.foStructure _ fineToKripkeLHom _ σ).symm

/-- Generated subframe `{w : F.World // Relation.ReflTransGen F.rel r w}` of a Kripke frame `F`
rooted at `r`. -/
private def genSubframe (F : KripkeFrame.{0}) (r : F.World) : KripkeFrame.{0} where
  World := {w : F.World // Relation.ReflTransGen F.rel r w}
  rel x y := F.rel x.1 y.1

private lemma genSubframe_isPMorphism (F : KripkeFrame.{0}) (r : F.World) :
    (genSubframe F r).IsPMorphism F (fun x : (genSubframe F r).World ↦ x.1) :=
  ⟨fun _ _ h ↦ h, fun x y' hxy' ↦ ⟨⟨y', x.2.tail hxy'⟩, hxy', rfl⟩⟩

private lemma genSubframe_frameValid {F : KripkeFrame.{0}} {r : F.World}
    {χ : UnimodalFormula ℕ} (hF : UnimodalFormula.FrameValid F.rel χ) :
    UnimodalFormula.FrameValid (genSubframe F r).rel χ := by
  classical
  intro v x
  let incl : (genSubframe F r).World → F.World := fun y ↦ y.1
  let v' : ℕ → Set F.World := fun p ↦ {w | ∃ h : Relation.ReflTransGen F.rel r w, ⟨w, h⟩ ∈ v p}
  have hpull : (fun p ↦ incl ⁻¹' v' p) = v := by
    funext p
    ext y
    exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨y.2, hy⟩⟩
  have hpm := (genSubframe_isPMorphism F r).satisfies_iff v' x χ
  have hsat : UnimodalFormula.satisfies (genSubframe F r).rel (fun p ↦ incl ⁻¹' v' p) x χ :=
    hpm.mpr (hF v' x.1)
  rwa [hpull] at hsat

private lemma genSubframe_validates {F : KripkeFrame.{0}} {r : F.World}
    {L : Set (UnimodalFormula ℕ)} (hF : F.Validates L) :
    (genSubframe F r).Validates L :=
  fun _ hχ ↦ genSubframe_frameValid (hF _ hχ)

private lemma fine_world_consistent {L : Set (UnimodalFormula ℕ)}
    {T : Set kripkeLang.Sentence} {M : Type 0} [fineLang.Structure M]
    {x₀ : MaxConsistent (monadicBarcanExt L)}
    (hMod : M ⊨ finePointTheory T (monadicBarcanExt L) x₀) :
    let R := (fineKripkeOfStruct M).rel
    let P : M → Formula ℕ → Prop := fun w φ ↦
      @Structure.RelMap fineLang M _ 1 (FineRel.pred φ) ![w]
    let c : M := @Structure.funMap fineLang M _ 0 FineFn.root Fin.elim0
    (∀ w, ¬ P w .bot) ∧
    (∀ w φ ψ, P w (φ.imp ψ) ↔ (P w φ → P w ψ)) ∧
    (∀ w φ, P w φ.box ↔ ∀ y, R w y → P y φ) ∧
    (∀ φ ∈ x₀.carrier, P c φ) := by
  have hmem : ∀ s ∈ finePointTheory T (monadicBarcanExt L) x₀, M ⊨ s :=
    fun s hs ↦ Theory.Model.realize_of_mem s hs
  refine ⟨fun w ↦ ?_, fun w φ ψ ↦ ?_, fun w φ ↦ ?_, fun φ hφ ↦ ?_⟩
  · have hbot := hmem fineBotAx (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
    have h := (realize_fineAllSentence _).mp hbot w
    simpa [finePredFormula] using h
  · have h := (realize_fineAllSentence _).mp
      (hmem (fineImpAx φ ψ) (Or.inl (Or.inl (Or.inr ⟨(φ, ψ), rfl⟩)))) w
    simpa [finePredFormula] using h
  · have h := (realize_fineAllSentence _).mp
      (hmem (fineBoxAx φ) (Or.inl (Or.inr ⟨φ, rfl⟩))) w
    rw [Formula.realize_iff, realize_fineAll_toBF1] at h
    simpa [finePredFormula, fineAccFormula, fineKripkeOfStruct] using h
  · exact (realize_fineRootSentence_iff φ).mp (hmem (fineRootSentence φ) (Or.inr ⟨φ, hφ, rfl⟩))

private lemma fine_reachable_mem_logic {L : Set (UnimodalFormula ℕ)}
    {T : Set kripkeLang.Sentence} {M : Type 0} [fineLang.Structure M]
    {x₀ : MaxConsistent (monadicBarcanExt L)}
    (hMod : M ⊨ finePointTheory T (monadicBarcanExt L) x₀) :
    let R := (fineKripkeOfStruct M).rel
    let P : M → Formula ℕ → Prop := fun w φ ↦
      @Structure.RelMap fineLang M _ 1 (FineRel.pred φ) ![w]
    let c : M := @Structure.funMap fineLang M _ 0 FineFn.root Fin.elim0
    ∀ w : M, Relation.ReflTransGen R c w →
      ∀ φ : Formula ℕ, Derives (monadicBarcanExt L) φ → P w φ := by
  intro R P c w hw
  have hP := fine_world_consistent hMod
  induction hw with
  | refl =>
    intro φ hφ
    exact hP.2.2.2 φ (x₀.mem_of_derives hφ)
  | @tail u v _ huv ih =>
    intro φ hφ
    exact (hP.2.2.1 u φ).mp (ih φ.box (.necBox hφ)) v huv

private lemma fine_reachable_maxConsistent {L : Set (UnimodalFormula ℕ)}
    {T : Set kripkeLang.Sentence} {M : Type 0} [fineLang.Structure M]
    {x₀ : MaxConsistent (monadicBarcanExt L)}
    (hMod : M ⊨ finePointTheory T (monadicBarcanExt L) x₀)
    {w : M} (hw : Relation.ReflTransGen (fineKripkeOfStruct M).rel
      (@Structure.funMap fineLang M _ 0 FineFn.root Fin.elim0) w) :
    let P : M → Formula ℕ → Prop := fun z φ ↦
      @Structure.RelMap fineLang M _ 1 (FineRel.pred φ) ![z]
    ∃ x : MaxConsistent (monadicBarcanExt L), x.carrier = {φ | P w φ} := by
  intro P
  have hP := fine_world_consistent hMod
  have hThm := fine_reachable_mem_logic hMod w hw
  have hLD : ∀ φ, LocalDerives (monadicBarcanExt L) {ψ | P w ψ} φ → P w φ := by
    intro φ hd
    induction hd with
    | thm h => exact hThm _ h
    | hyp h => exact h
    | mp _ _ ih₁ ih₂ => exact (hP.2.1 w _ _).mp ih₁ ih₂
  have hCons : Consistent (monadicBarcanExt L) {ψ | P w ψ} := fun hbot ↦ hP.1 w (hLD .bot hbot)
  refine ⟨⟨{ψ | P w ψ}, hCons, fun Γ hsub hΓ ↦ Set.Subset.antisymm (fun φ hφΓ ↦ ?_) hsub⟩, rfl⟩
  by_contra hnot
  have hneg : P w φ.neg := (hP.2.1 w φ .bot).mpr fun hφ ↦ False.elim (hnot hφ)
  exact hΓ (.mp (.hyp (hsub hneg)) (.hyp hφΓ))

/-- Fine's $d$-persistence / canonicity for `monadicBarcanExt L`: whenever `L` is Horn
axiomatizable, the canonical 2-frame of `monadicBarcanExt L` validates `monadicBarcanExt L`. -/
theorem canonicalFrame_validates_monadicBarcanExt_of_isHornAxiomatizable
    {L : Set (UnimodalFormula ℕ)} (hL : IsHornAxiomatizable L) :
    (canonicalFrame (monadicBarcanExt L) (s5AllAxioms_subset_monadicBarcanExt L)).Validates
      (monadicBarcanExt L) := by
  classical
  have hS5 := s5AllAxioms_subset_monadicBarcanExt L
  let C := canonicalFrame (monadicBarcanExt L) hS5
  change C.Validates (monadicBarcanExt L)
  rw [monadicBarcanExt_def, TwoFrame.validates_normalLogic_iff]
  rintro ψ ((⟨χ, hχL, rfl⟩ | hψS5) | hcom)
  · rw [validOnFrame_toMonadicBox_iff]
    intro v x₀
    obtain ⟨T, hT⟩ := exists_foTheory_of_isHornAxiomatizable hL
    have hSat := isSatisfiable_finePointTheory hL hT x₀
    obtain ⟨M₀⟩ := hSat
    let M : Type 0 := M₀.Carrier
    let _ : fineLang.Structure M := M₀.struc
    have hModM : M ⊨ finePointTheory T (monadicBarcanExt L) x₀ := M₀.is_model
    obtain ⟨MStar, hStrStar, e, hAleph0⟩ :=
      exists_elementaryEmbedding_isLambdaSaturated_aleph0_sameUniv fineLang M
    let _ : fineLang.Structure MStar := hStrStar
    have hModStar : MStar ⊨ finePointTheory T (monadicBarcanExt L) x₀ := by
      rw [Theory.model_iff]
      intro s hs
      exact (e.map_sentence s).mp (Theory.Model.realize_of_mem s hs)
    have hStarL : (fineKripkeOfStruct MStar).Validates L := by
      rw [hT]
      intro σ hσ
      rw [fineKripkeOfStruct_satisfiesFO_iff]
      exact hModStar.realize_of_mem (fineToKripkeLHom.onSentence σ)
        (Or.inl (Or.inl (Or.inl (Or.inl ⟨σ, hσ, rfl⟩))))
    let KStar : KripkeFrame.{0} := fineKripkeOfStruct MStar
    let cStar : KStar.World := @Structure.funMap fineLang MStar hStrStar 0 FineFn.root Fin.elim0
    let Y₀ : KripkeFrame.{0} := genSubframe KStar cStar
    have hY₀L : Y₀.Validates L := genSubframe_validates hStarL
    let F₀ : KripkeFrame.{0} := genSubframe C.toKripkeFrame x₀
    let PStar : MStar → Formula ℕ → Prop := fun w φ ↦
      @Structure.RelMap fineLang MStar hStrStar 1 (FineRel.pred φ) ![w]
    have hPStar := fine_world_consistent hModStar
    have hPStar_bot : ∀ w : MStar, ¬ PStar w .bot := hPStar.1
    have hPStar_imp : ∀ (w : MStar) (φ ψ : Formula ℕ),
        PStar w (φ.imp ψ) ↔ (PStar w φ → PStar w ψ) := hPStar.2.1
    have hPStar_box : ∀ (w : MStar) (φ : Formula ℕ),
        PStar w φ.box ↔ ∀ y : MStar, KStar.rel w y → PStar y φ := hPStar.2.2.1
    have hPStar_root : ∀ φ ∈ x₀.carrier, PStar cStar φ := hPStar.2.2.2
    let worldOf : Y₀.World → MaxConsistent (monadicBarcanExt L) := fun w ↦
      (fine_reachable_maxConsistent hModStar w.2).choose
    have hworldOf_spec : ∀ w : Y₀.World, (worldOf w).carrier = {φ | PStar w.1 φ} := fun w ↦
      (fine_reachable_maxConsistent hModStar w.2).choose_spec
    let rootY : Y₀.World := ⟨cStar, Relation.ReflTransGen.refl⟩
    have hworldOf_root : worldOf rootY = x₀ := by
      ext φ
      rw [hworldOf_spec rootY]
      change PStar cStar φ ↔ φ ∈ x₀.carrier
      refine ⟨fun h ↦ ?_, hPStar_root φ⟩
      by_contra hnot
      have hneg := hPStar_root φ.neg ((x₀.neg_mem_iff φ).mpr hnot)
      exact hPStar_bot cStar ((hPStar_imp cStar φ .bot).mp hneg h)
    have hworldOf_forth : ∀ u v : Y₀.World, Y₀.rel u v →
        canonicalR (monadicBarcanExt L) (worldOf u) (worldOf v) := by
      intro u v huv φ hφbox
      rw [hworldOf_spec] at hφbox ⊢
      exact (hPStar_box u.1 φ).mp hφbox v.1 huv
    have hworldOf_reach : ∀ w : Y₀.World,
        Relation.ReflTransGen C.toKripkeFrame.rel x₀ (worldOf w) := by
      rintro ⟨w, hw⟩
      induction hw with
      | refl =>
        change Relation.ReflTransGen C.toKripkeFrame.rel x₀ (worldOf rootY)
        rw [hworldOf_root]
        exact .refl
      | @tail u v hu huv ih =>
        exact ih.tail (hworldOf_forth ⟨u, hu⟩ ⟨v, hu.tail huv⟩ huv)
    let f : Y₀.World → F₀.World := fun w ↦ ⟨worldOf w, hworldOf_reach w⟩
    have hf_pm : Y₀.IsPMorphism F₀ f := by
      refine ⟨fun u v huv ↦ hworldOf_forth u v huv, ?_⟩
      rintro u ⟨y', hy'⟩ hR
      let uM : MStar := u.1
      let a : Unit → MStar := fun _ ↦ uM
      let p : Set (fineLang.Formula (Unit ⊕ Unit)) :=
        {ψ | ∃ l : List (Formula ℕ), (∀ φ ∈ l, φ ∈ y'.carrier) ∧
          ∀ z : MStar, KStar.rel uM z →
            (∀ φ ∈ l, PStar z φ) → ψ.Realize (Sum.elim a (fun _ ↦ z))}
      have h_top : (⊤ : fineLang.Formula (Unit ⊕ Unit)) ∈ p :=
        ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), fun _ _ _ ↦ by simp⟩
      have h_inf : ∀ ψ₁ ∈ p, ∀ ψ₂ ∈ p, ψ₁ ⊓ ψ₂ ∈ p := by
        rintro ψ₁ ⟨l₁, hl₁, h₁⟩ ψ₂ ⟨l₂, hl₂, h₂⟩
        refine ⟨l₁ ++ l₂, fun φ hφ ↦ (List.mem_append.mp hφ).elim (hl₁ φ) (hl₂ φ),
          fun z huz hz ↦ Formula.realize_inf.mpr
            ⟨h₁ z huz fun φ hφ ↦ hz φ (List.mem_append_left l₂ hφ),
             h₂ z huz fun φ hφ ↦ hz φ (List.mem_append_right l₁ hφ)⟩⟩
      have h_conj_real : ∀ (z : MStar) (l : List (Formula ℕ)),
          PStar z (Formula.conjList l) ↔ ∀ φ ∈ l, PStar z φ := by
        intro z l
        induction l with
        | nil =>
          rw [Formula.conjList_nil, Formula.top_def, Formula.neg_def]
          exact ⟨fun _ _ h ↦ False.elim (List.not_mem_nil h), fun _ ↦
            (hPStar_imp z .bot .bot).mpr id⟩
        | cons α tl ih =>
          rw [Formula.conjList_cons, Formula.and_def, Formula.neg_def, Formula.neg_def]
          simp only [hPStar_imp, hPStar_bot, ih, List.mem_cons, forall_eq_or_imp]
          tauto
      have h_sat : ∀ ψ ∈ p, ∃ z : MStar, ψ.Realize (Sum.elim a (fun _ ↦ z)) := by
        rintro ψ ⟨l, hl, hψ⟩
        have hconj_y' : Formula.conjList l ∈ y'.carrier := (y'.conjList_mem_iff l).mpr hl
        have hdia_u : (Formula.conjList l).dia ∈ (worldOf u).carrier :=
          canonicalR_iff_dia.mp hR (Formula.conjList l) hconj_y'
        rw [hworldOf_spec] at hdia_u
        have hnotbox : ¬ PStar uM (Formula.conjList l).neg.box := by
          intro hbox
          exact hPStar_bot uM ((hPStar_imp uM _ .bot).mp hdia_u hbox)
        rw [hPStar_box uM] at hnotbox
        push Not at hnotbox
        obtain ⟨z, huz, hznotneg⟩ := hnotbox
        have hzconj : PStar z (Formula.conjList l) := by
          by_contra hnot
          exact hznotneg ((hPStar_imp z _ .bot).mpr fun h ↦ False.elim (hnot h))
        exact ⟨z, hψ z huz ((h_conj_real z l).mp hzconj)⟩
      have hUnitLt : Cardinal.mk Unit < Cardinal.aleph0 :=
        Cardinal.lt_aleph0_iff_finite.mpr inferInstance
      obtain ⟨z, hz⟩ :=
        ((FirstOrder.Language.isLambdaSaturated_iff_forall_isDirectedOneType).mp hAleph0)
          hUnitLt a p ⟨h_top, h_inf, h_sat⟩
      have huz : KStar.rel uM z := by
        have hmemAcc : fineAccFormula (.var (Sum.inl ())) (.var (Sum.inr ())) ∈ p :=
          ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), fun w huw _ ↦ by
            simpa [fineAccFormula, KStar, fineKripkeOfStruct, a] using huw⟩
        simpa [fineAccFormula, KStar, fineKripkeOfStruct, a] using hz _ hmemAcc
      have hz_mem : ∀ φ ∈ y'.carrier, PStar z φ := by
        intro φ hφ
        have hmemPred : finePredFormula φ (.var (Sum.inr ())) ∈ p :=
          ⟨[φ], by simpa using hφ, fun w _ hw ↦ by
            simpa [finePredFormula] using hw φ List.mem_cons_self⟩
        simpa [finePredFormula] using hz _ hmemPred
      let v : Y₀.World := ⟨z, u.2.tail huz⟩
      refine ⟨v, huz, Subtype.ext ?_⟩
      change worldOf v = y'
      ext φ
      rw [hworldOf_spec v]
      change PStar z φ ↔ φ ∈ y'.carrier
      refine ⟨fun hPφ ↦ ?_, hz_mem φ⟩
      by_contra hnot
      have hPneg := hz_mem φ.neg ((y'.neg_mem_iff φ).mpr hnot)
      exact hPStar_bot z ((hPStar_imp z φ .bot).mp hPneg hPφ)
    have hf_surj : Function.Surjective f := by
      rintro ⟨y, hy⟩
      induction hy with
      | refl => exact ⟨rootY, Subtype.ext hworldOf_root⟩
      | @tail u' v' hu' huv' ih =>
        obtain ⟨u, hu⟩ := ih
        have hR' : F₀.rel (f u) ⟨v', hu'.tail huv'⟩ := by
          change C.R (f u).1 v'
          rw [hu]
          exact huv'
        obtain ⟨v, -, hv⟩ := hf_pm.back hR'
        exact ⟨v, hv⟩
    have hF₀L : F₀.Validates L := hf_pm.validates_of_surjective hf_surj hY₀L
    have hF₀χ : UnimodalFormula.FrameValid F₀.rel χ := hF₀L χ hχL
    exact ((genSubframe_isPMorphism C.toKripkeFrame x₀).satisfies_iff v ⟨x₀, .refl⟩ χ).mp
      (hF₀χ (fun p ↦ (fun y : F₀.World ↦ y.1) ⁻¹' v p) ⟨x₀, .refl⟩)
  · exact validOnFrame_S5AllAxioms C ψ hψS5
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcom
    rcases hcom with rfl | rfl
    · exact (validOnFrame_comL_iff C 0).mpr
        (canonicalFrame_leftComm hS5 (.ax (Derives.ax (Or.inr (Or.inl rfl)))))
    · exact (validOnFrame_comR_iff C 0).mpr
        (canonicalFrame_rightComm hS5 (.ax (Derives.ax (Or.inr (Or.inr rfl)))))

/-- Unconditional Kripke completeness of `monadicBarcanExt L` for every Horn-axiomatizable
unimodal logic `L`. -/
theorem complete_monadicBarcanExt_of_isHornAxiomatizable
    {L : Set (UnimodalFormula ℕ)} (hL : IsHornAxiomatizable L) {φ : Formula ℕ}
    (h : ∀ F : TwoFrame.{0}, F.Validates (monadicBarcanExt L) → φ.ValidOnFrame F) :
    φ ∈ monadicBarcanExt L := by
  by_contra hnot
  have hnotDer : ¬ Derives (monadicBarcanExt L) φ := by
    intro hd
    exact hnot (derives_normalLogic_iff.mp hd)
  obtain ⟨x, hx⟩ := exists_maxConsistent_not_mem hnotDer
  have hCanValid := canonicalFrame_validates_monadicBarcanExt_of_isHornAxiomatizable hL
  have hφValid := h _ hCanValid
  exact hx ((satisfies_canonicalModel_iff (s5AllAxioms_subset_monadicBarcanExt L) x φ).mp
    (hφValid (canonicalVal (monadicBarcanExt L)) x))

/-- Theorem 3.8: Every Horn-axiomatizable unimodal logic `L` is product matching
with $\mathbf{S5}$ in every universe `u`. -/
theorem isProductMatching_horn {L : Set (UnimodalFormula ℕ)} (hL : IsHornAxiomatizable L) :
    IsProductMatching.{u} L := by
  have h0 : IsProductMatching.{0} L :=
    isProductMatching_of_isHornAxiomatizable hL
      fun _ h ↦ complete_monadicBarcanExt_of_isHornAxiomatizable hL h
  rw [isProductMatching_iff] at h0 ⊢
  refine Set.Subset.antisymm ?_ (monadicBarcanExt_subset_productLogic.{u} L)
  have hlift : productLogic.{u} L ⊆ productLogic.{0} L := productLogic_ulift_subset.{0, u} L
  exact hlift.trans h0.subset

end ClosedFOAndCanonicity

/-! ### Part 2: $\mathbf{S5}$ Horn Axiomatizability and Remark (lines 556–568) -/

section S5HornAndRemark

/-- Universal positive Horn sentence expressing the Euclidean property:
$\forall x \forall y \forall z\, (R(z, x) \land R(z, y) \to R(x, y))$. -/
def euclidHornSentence : kripkeLang.Sentence :=
  hornSentence (m := 1)
    ((kripkeRelSym.boundedFormula₂ (Term.var (Sum.inr (2 : Fin 3)))
        (Term.var (Sum.inr (0 : Fin 3)))) ⊓
      (kripkeRelSym.boundedFormula₂ (Term.var (Sum.inr (2 : Fin 3)))
        (Term.var (Sum.inr (1 : Fin 3)))))

/-- `euclidHornSentence` is a positive universal Horn sentence. -/
theorem isHornSentence_euclidHornSentence : IsHornSentence euclidHornSentence :=
  ⟨1, _, IsPositiveFO.inf (IsPositiveFO.rel _ _) (IsPositiveFO.rel _ _), rfl⟩

/-- `euclidHornSentence` characterizes Euclidean accessibility on a `KripkeFrame`. -/
theorem satisfiesFO_euclidHornSentence_iff (F : KripkeFrame.{u}) :
    F.SatisfiesFO euclidHornSentence ↔
      ∀ x y z : F.World, F.rel z x → F.rel z y → F.rel x y := by
  rw [euclidHornSentence, satisfiesFO_hornSentence_iff]
  constructor
  · intro h x y z hzx hzy
    let xs : Fin 3 → F.World := ![x, y, z]
    let _ : kripkeLang.Structure F.World := F.foStructure
    have hreal : F.RealizeFO
        ((kripkeRelSym.boundedFormula₂ (Term.var (Sum.inr (2 : Fin 3)))
            (Term.var (Sum.inr (0 : Fin 3)))) ⊓
          (kripkeRelSym.boundedFormula₂ (Term.var (Sum.inr (2 : Fin 3)))
            (Term.var (Sum.inr (1 : Fin 3)))))
        Empty.elim xs := by
      rw [KripkeFrame.realizeFO_def, BoundedFormula.realize_inf,
        BoundedFormula.realize_rel₂, BoundedFormula.realize_rel₂]
      exact ⟨hzx, hzy⟩
    exact h xs hreal
  · intro hE xs hreal
    let _ : kripkeLang.Structure F.World := F.foStructure
    rw [KripkeFrame.realizeFO_def, BoundedFormula.realize_inf,
      BoundedFormula.realize_rel₂, BoundedFormula.realize_rel₂] at hreal
    exact hE (xs 0) (xs 1) (xs 2) hreal.1 hreal.2

/-- Frame correspondence for the unimodal Euclidean axiom `uAxS55`:
`FrameValid F.rel (uAxS55 p) ↔ ∀ x y z, F.rel z x → F.rel z y → F.rel x y`. -/
theorem frameValid_uAxS55_iff {P : Type*} (F : KripkeFrame.{u}) (p : P) :
    UnimodalFormula.FrameValid F.rel (uAxS55 p) ↔
      ∀ x y z : F.World, F.rel z x → F.rel z y → F.rel x y := by
  rw [uAxS55_def]
  constructor
  · intro h x y z hzx hzy
    let v : P → Set F.World := fun _ ↦ {y}
    have hdia : (UnimodalFormula.diamond (.var p)).satisfies F.rel v z :=
      (UnimodalFormula.satisfies_diamond _ _ _ _).mpr ⟨y, hzy, rfl⟩
    have hbox := h v z hdia x hzx
    obtain ⟨w, hxw, hw⟩ := (UnimodalFormula.satisfies_diamond _ _ _ _).mp hbox
    have hwy : w = y := hw
    exact hwy ▸ hxw
  · intro hE v z hdia x hzx
    obtain ⟨y, hzy, hy⟩ := (UnimodalFormula.satisfies_diamond _ _ _ _).mp hdia
    exact (UnimodalFormula.satisfies_diamond _ _ _ _).mpr ⟨y, hE x y z hzx hzy, hy⟩

private def projForgetAll : Formula ℕ → UnimodalFormula ℕ
  | .var p => .var p
  | .bot => .bot
  | .imp α β => (projForgetAll α).imp (projForgetAll β)
  | .box α => (projForgetAll α).box
  | .all α => projForgetAll α

private lemma projForgetAll_toMonadicBox (ψ : UnimodalFormula ℕ) :
    projForgetAll (toMonadicBox ψ) = ψ := by
  induction ψ with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [projForgetAll, ih₁, ih₂]
  | box _ ih => simp [projForgetAll, ih]

private lemma projForgetAll_subst (σ : ℕ → Formula ℕ) (ψ : Formula ℕ) :
    projForgetAll (ψ.subst σ) = unimodalSubst (fun p ↦ projForgetAll (σ p)) (projForgetAll ψ) := by
  induction ψ with
  | var _ => rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [projForgetAll, ih₁, ih₂]
  | box _ ih => simp [projForgetAll, ih]
  | all _ ih => simp [projForgetAll, ih]

private lemma unimodalDerives_id (A : Set (UnimodalFormula ℕ)) (χ : UnimodalFormula ℕ) :
    UnimodalDerives A (χ.imp χ) :=
  .mp (.mp (.s χ (χ.imp χ) χ) (.k χ (χ.imp χ))) (.k χ χ)

private lemma isKripkeComplete_s5 : IsKripkeComplete.{0} (UnimodalLogic S5Axioms) := by
  intro φ
  constructor
  · intro hφ F hF
    exact hF φ hφ
  · intro hSem
    rw [mem_unimodalLogic_iff]
    by_contra hnot
    have hproj_der : ∀ {ψ : Formula ℕ},
        Derives ((toMonadicBox '' S5Axioms) ∪ S5AllAxioms) ψ →
        UnimodalDerives S5Axioms (projForgetAll ψ) := by
      intro ψ hd
      induction hd with
      | ax h =>
        rcases h with ⟨χ, hχ, rfl⟩ | hS5
        · rw [projForgetAll_toMonadicBox]; exact .ax hχ
        · simp only [S5AllAxioms_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hS5
          rcases hS5 with rfl | rfl | rfl
          · exact unimodalDerives_id S5Axioms (.var 0)
          · exact unimodalDerives_id S5Axioms (.var 0)
          · exact unimodalDerives_id S5Axioms (UnimodalFormula.var 0).neg.neg
      | k _ _ => exact .k _ _
      | s _ _ _ => exact .s _ _ _
      | dne _ => exact .dne _
      | boxK _ _ => exact .boxK _ _
      | allK α β => exact unimodalDerives_id S5Axioms ((projForgetAll α).imp (projForgetAll β))
      | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
      | subst σ _ ih => rw [projForgetAll_subst]; exact .subst _ ih
      | necBox _ ih => exact .necBox ih
      | necAll _ ih => exact ih
    let A : Set (Formula ℕ) := (toMonadicBox '' S5Axioms) ∪ S5AllAxioms
    have hS5sub : S5AllAxioms ⊆ A := Set.subset_union_right
    have hnotA : ¬ Derives A (toMonadicBox φ) := fun hd ↦ by
      have hu := hproj_der hd
      rw [projForgetAll_toMonadicBox] at hu
      exact hnot hu
    obtain ⟨x, hx⟩ := exists_maxConsistent_not_mem hnotA
    let F : KripkeFrame.{0} := (canonicalFrame A hS5sub).toKripkeFrame
    have hT : Derives A (axT 0) :=
      .ax (Or.inl ⟨uAxS5T 0, by simp [S5Axioms_def], rfl⟩)
    have h4 : Derives A (ax4 0) :=
      .ax (Or.inl ⟨uAxS54 0, by simp [S5Axioms_def], rfl⟩)
    have h5 : Derives A (toMonadicBox (uAxS55 0)) :=
      .ax (Or.inl ⟨uAxS55 0, by simp [S5Axioms_def], rfl⟩)
    have hFRefl : F.IsRefl := canonicalFrame_isRefl hS5sub hT
    have hFTrans : F.IsTrans := canonicalFrame_isTrans hS5sub h4
    have hFEucl : ∀ a b c : MaxConsistent A, canonicalR A c a → canonicalR A c b →
        canonicalR A a b := by
      intro a b c hca hcb
      rw [canonicalR_iff_dia]
      intro ψ hψb
      have hdia_c : ψ.dia ∈ c.carrier := canonicalR_iff_dia.mp hcb ψ hψb
      have h5sub : Derives A (ψ.dia.imp ψ.dia.box) := by
        simpa [uAxS55_def, toMonadicBox_imp, toMonadicBox_box, toMonadicBox_diamond] using
          Derives.subst (fun _ ↦ ψ) h5
      have hbox_c : ψ.dia.box ∈ c.carrier :=
        c.mem_of_localDerives (.mp (.thm h5sub) (.hyp hdia_c))
      exact hca ψ.dia hbox_c
    have hFVal : F.Validates (UnimodalLogic S5Axioms) := by
      rw [KripkeFrame.validates_unimodalLogic_iff, S5Axioms_def]
      rintro χ (rfl | rfl | rfl)
      · exact (frameValid_uAxT_iff F 0).mpr hFRefl
      · exact (frameValid_uAx4_iff F 0).mpr hFTrans
      · exact (frameValid_uAxS55_iff F 0).mpr fun a b c hca hcb ↦ hFEucl a b c hca hcb
    have hsat := hSem F hFVal (canonicalVal A) x
    have hmsat : (toMonadicBox φ).Satisfies (canonicalFrame A hS5sub) (canonicalVal A) x :=
      (satisfies_toMonadicBox_iff (canonicalFrame A hS5sub) (canonicalVal A) x φ).mpr hsat
    exact hx ((satisfies_canonicalModel_iff hS5sub x (toMonadicBox φ)).mp hmsat)

/-- $\mathbf{S5}$ is Horn axiomatizable. -/
theorem isHornAxiomatizable_s5 : IsHornAxiomatizable (UnimodalLogic S5Axioms) := by
  refine ⟨isKripkeComplete_s5, ∅, S5Axioms, fun _ h ↦ False.elim h, fun χ hχ ↦ ?_, fun F ↦ ?_⟩
  · simp only [S5Axioms_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hχ
    rcases hχ with rfl | rfl | rfl
    · refine ⟨reflHornSentence, isHornSentence_reflHornSentence, fun F ↦ ?_⟩
      change UnimodalFormula.FrameValid F.rel (uAxT 0) ↔ F.SatisfiesFO reflHornSentence
      rw [frameValid_uAxT_iff, satisfiesFO_reflHornSentence_iff]
    · refine ⟨transHornSentence, isHornSentence_transHornSentence, fun F ↦ ?_⟩
      change UnimodalFormula.FrameValid F.rel (uAx4 0) ↔ F.SatisfiesFO transHornSentence
      rw [frameValid_uAx4_iff, satisfiesFO_transHornSentence_iff]
    · refine ⟨euclidHornSentence, isHornSentence_euclidHornSentence, fun F ↦ ?_⟩
      rw [frameValid_uAxS55_iff, satisfiesFO_euclidHornSentence_iff]
  · rw [KripkeFrame.validates_unimodalLogic_iff]
    exact ⟨fun h ↦ ⟨fun _ h' ↦ False.elim h', fun χ hχ ↦ h χ hχ⟩, fun ⟨_, hH⟩ χ hχ ↦ hH χ hχ⟩

/-- Remark (lines 556–568): $\mathbf{K} \times \mathbf{S5}$ is product matching in every universe.
-/
theorem isProductMatching_k : IsProductMatching.{u} (UnimodalLogic KAxioms) :=
  isProductMatching_horn.{u} isHornAxiomatizable_k

/-- Remark (lines 556–568): $\mathbf{K4} \times \mathbf{S5}$ is product matching in every universe.
-/
theorem isProductMatching_k4 : IsProductMatching.{u} (UnimodalLogic K4Axioms) :=
  isProductMatching_horn.{u} isHornAxiomatizable_k4

/-- Remark (lines 556–568): $\mathbf{S4} \times \mathbf{S5}$ is product matching in every universe.
-/
theorem isProductMatching_s4 : IsProductMatching.{u} (UnimodalLogic S4Axioms) :=
  isProductMatching_horn.{u} isHornAxiomatizable_s4

/-- Remark (lines 556–568): $\mathbf{S5} \times \mathbf{S5}$ is product matching in every universe.
-/
theorem isProductMatching_s5 : IsProductMatching.{u} (UnimodalLogic S5Axioms) :=
  isProductMatching_horn.{u} isHornAxiomatizable_s5

end S5HornAndRemark

/-! ### Part 3: Corollary 3.10 (`matching_GLn`) & Theorem 3.19 (`axiomatization_n`) -/

section FiniteDepthProductMatching

/-- For every $n \ge 1$, $\mathbf{GL}[n]$ is Horn axiomatizable. -/
theorem isHornAxiomatizable_gl_withDepth {n : ℕ} (hn : 1 ≤ n) :
    IsHornAxiomatizable (UnimodalLogic (unimodalWithDepth GLAxioms n)) := by
  rw [unimodalLogic_gl_withDepth_eq hn]
  exact isHornAxiomatizable_k4_negDiaIterTop n

/-- Corollary 3.10: For every $n \ge 1$,
$\mathbf{GL}[n] \times \mathbf{S5}$ is product matching in every universe `u`. -/
theorem isProductMatching_gl_withDepth {n : ℕ} (hn : 1 ≤ n) :
    IsProductMatching.{u} (UnimodalLogic (unimodalWithDepth GLAxioms n)) :=
  isProductMatching_horn.{u} (isHornAxiomatizable_gl_withDepth hn)

/-- Explicit axiomatization form of Corollary 3.10: for every $n \ge 1$,
$\mathbf{GL}[n] \times \mathbf{S5} = \mathbf{MGLB}[n]$ in every universe `u`. -/
theorem productLogic_gl_withDepth_eq_mglb {n : ℕ} (hn : 1 ≤ n) :
    productLogic.{u} (UnimodalLogic (unimodalWithDepth GLAxioms n)) =
      NormalLogic (withDepth MGLBAxioms n) := by
  rw [(isProductMatching_gl_withDepth.{u} hn), monadicBarcanExt_gl_withDepth n]

/-- Theorem 3.19: For every $n \ge 1$,
$\mathbf{Grz}[n] \times \mathbf{S5} = \mathbf{M}^+\mathbf{GrzB}[n]$ in every universe `u`. -/
theorem productLogic_grz_withDepth_eq_mplusgrzb {n : ℕ} (hn : 1 ≤ n) :
    productLogic.{u} (UnimodalLogic (unimodalWithDepth GrzAxioms n)) =
      NormalLogic (withDepth MPlusGrzBAxioms n) := by
  apply Set.Subset.antisymm
  · intro φ hφ
    by_contra hnot
    have hnotPlus : φ.splitTrans ∉ NormalLogic (withDepth MGLBAxioms n) := fun h ↦
      hnot ((mem_mplusgrzb_withDepth_iff_splitTrans hn φ).mpr h)
    rw [← productLogic_gl_withDepth_eq_mglb.{u} hn, mem_productLogic_iff] at hnotPlus
    push Not at hnotPlus
    obtain ⟨F, G, hE, hFGLn, hRef⟩ := hnotPlus
    obtain ⟨hFGL, hFDepth⟩ := (kripkeFrame_validates_GL_withDepth_iff F n).mp hFGLn
    have hRefRefl : ¬ φ.ValidOnFrame (F.refl.prod G hE) := by
      rw [← KripkeFrame.prod_refl_eq F G hE, ← Formula.validOnFrame_splitTrans_iff_refl]
      exact hRef
    have hFReflGrzn : F.refl.Validates (UnimodalLogic (unimodalWithDepth GrzAxioms n)) :=
      (kripkeFrame_validates_Grz_withDepth_iff F.refl n).mpr
        ⟨KripkeFrame.refl_isGrzFrame_of_isGLFrame hFGL, KripkeFrame.refl_depthLe hFDepth⟩
    exact hRefRefl (hφ F.refl G hE hFReflGrzn)
  · intro φ hφ F G hE hFGrzn
    obtain ⟨hFGrz, hFDepth⟩ := (kripkeFrame_validates_Grz_withDepth_iff F n).mp hFGrzn
    have hProdPlus : (F.prod G hE).IsMPlusGrzBFrame := prod_isMPlusGrzBFrame hFGrz G hE
    have hProdDepth : (F.prod G hE).DepthLe n := by
      rw [← validOnFrame_bd_iff, ← toMonadicBox_unimodalBd]
      exact validOnFrame_toMonadicBox_prod G hE ((frameValid_unimodalBd_iff F n).mpr hFDepth)
    have hProdVal : (F.prod G hE).Validates (withDepth MPlusGrzBAxioms n) := by
      rintro ψ (hψ | rfl)
      · exact ((validates_mplusgrzb_iff (F.prod G hE)).mpr hProdPlus) ψ (.ax hψ)
      · exact (validOnFrame_bd_iff (F.prod G hE) n).mpr hProdDepth
    exact hφ.validOnFrame hProdVal

end FiniteDepthProductMatching

end Papers.arxiv_2512_09381
