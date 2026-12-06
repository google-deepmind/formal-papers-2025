module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07838.ForestAlgebra
import Mathlib.Tactic.Ring

/-!
# Shuffle Word Algebra $T(A)$ and Arborification Map $\mathfrak{a}$

This module formalizes the word algebra $T(A)$ with its commutative shuffle product $\shuffle$,
the left-concatenation map $\mathcal{M}_c$, the order-graded and full arborification maps
$\mathfrak{a}_n, \mathfrak{a} : \mathcal{H}_2 \to T(A)$ (`\eqref{arbo_new}`), the
shuffle-morphism property $\mathfrak{a}(F_1 \cdot F_2) = \mathfrak{a}(F_1) \shuffle
\mathfrak{a}(F_2)$, word-length and alphabet-letter support invariants, and the concrete cubic
NLS arborification computations from Sections 3 and 5.

## Main declarations

- `Word`, `WordAlg`, `wordBasis`, `emptyWord`, `liftWordLin`, `wordAlg_induction_linear`,
  `wordAlg_linearMap_ext`, `prependWordAlg`, `concatLin`, `shuffleWord`, `shuffleMul`,
  `shuffleMul_comm`: word algebra $T(A)$, concatenation $\mathcal{M}_c$, and commutative shuffle
  product $\shuffle$.
- `ordHomogSubmodule`, `rightH2Submodule`, `deltaBCK_mem_ordHomog`, `graftAdj_mem_ordHomog`,
  `graftAdj_mem_rightH2`: order-homogeneity and $\mathcal{H}_2$-invariance of
  $\Delta_{\mathrm{BCK}}$ and $\curvearrowright^*$.
- `arboOrd`, `arbo`, `arboOrd_eq_zero_of_ne`, `arboOrd_eq_ite`, `arboOrd_one_eq_concat_projA`,
  `arbo_eq_concat_graftAdj`, `arbo_of_isLetter`, `arbo_mul_of_isForestH2`: graded and full
  arborification maps and the shuffle morphism property.
- `arboOrd_mem_length_letters`, `arbo_forestBasis_mem_length_letters`: every word in the support
  of $\mathfrak{a}_n(x)$ (resp. $\mathfrak{a}(F)$) has length $n$ (resp. $|F|_{\mathrm{ord}}$)
  and consists exclusively of letters in $A$.
- `isLetter_nlsCorolla`, `arbo_nlsCorolla`, `arbo_nlsT2Inner`: cubic NLS arborification examples.

## Source correspondence

- Word algebra $T(A)$, shuffle product $\shuffle$, and arborification `\eqref{arbo_new}`
  (`arXiv:2511.07838`, Section 3): `WordAlg`, `shuffleMul`, `arboOrd`, `arbo`,
  `arbo_mul_of_isForestH2`.
- Cubic NLS arborification examples (`arXiv:2511.07838`, Section 3 and Section 5, Example
  `discretisation_int`): `arbo_nlsCorolla`, `arbo_nlsT2Inner`.

## Formalization Notes

None (uses the corrected right-factor derivation rule for $\curvearrowright^*$ from
`ForestAlgebra.lean`, whose necessity is established in `CoproductCoassoc.lean`).
-/

public section

namespace Papers.arxiv_2511_07838

open scoped TensorProduct

/-! ### 1. Word algebra $T(A)$, concatenation $\mathcal{M}_c$, and shuffle product $\shuffle$ -/

/-- Word $w = T_p \cdots T_1$ over decorated trees, stored with head = leftmost letter $T_p$
and empty list `[]` representing the empty word $\varepsilon$. -/
abbrev Word (ι : Type*) := List (DecTree ι)

/-- Linear span $T(A)$ of words over decorated trees (`Word ι →₀ ℂ`). -/
abbrev WordAlg (ι : Type*) := Word ι →₀ ℂ

/-- Basis vector of a word $w$ in `WordAlg ι`. -/
noncomputable def wordBasis {ι : Type*} (w : Word ι) : WordAlg ι :=
  Finsupp.single w (1 : ℂ)

theorem wordBasis_def {ι : Type*} (w : Word ι) :
    wordBasis w = Finsupp.single w (1 : ℂ) := by rfl

/-- Empty word basis vector $\varepsilon \in T(A)$. -/
noncomputable def emptyWord {ι : Type*} : WordAlg ι := wordBasis []

theorem emptyWord_def {ι : Type*} : emptyWord (ι := ι) = wordBasis [] := by rfl

/-- Linear lift of a function `f : Word ι → M` to `WordAlg ι →ₗ[ℂ] M`. -/
noncomputable def liftWordLin {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : Word ι → M) : WordAlg ι →ₗ[ℂ] M :=
  Finsupp.lsum ℂ fun w : Word ι ↦ LinearMap.toSpanSingleton ℂ M (f w)

@[simp]
theorem liftWordLin_wordBasis {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : Word ι → M) (w : Word ι) :
    liftWordLin f (wordBasis w) = f w := by
  simp [liftWordLin, wordBasis_def]

/-- Linear induction principle on `WordAlg ι`. -/
theorem wordAlg_induction_linear {ι : Type*} {P : WordAlg ι → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (w : Word ι) (c : ℂ), P (c • wordBasis w)) (x : WordAlg ι) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact h0
  | add a b ha hb => exact hadd a b ha hb
  | single w c =>
    have hw : Finsupp.single w c = c • wordBasis w := by simp [wordBasis_def]
    rw [hw]
    exact hsmul w c

/-- Two `ℂ`-linear maps out of `WordAlg ι` are equal if they agree on all `wordBasis w`. -/
theorem wordAlg_linearMap_ext {ι M : Type*} [AddCommMonoid M] [Module ℂ M]
    {f g : WordAlg ι →ₗ[ℂ] M} (h : ∀ w : Word ι, f (wordBasis w) = g (wordBasis w)) :
    f = g := by
  apply LinearMap.ext
  intro x
  induction x using wordAlg_induction_linear with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | hsmul w c => simp [h w]

/-- Left-prepending a letter $a$ to every word in $T(A)$: $w \mapsto a w$. -/
noncomputable def prependWordAlg {ι : Type*} (a : DecTree ι) :
    WordAlg ι →ₗ[ℂ] WordAlg ι :=
  liftWordLin fun w ↦ wordBasis (a :: w)

@[simp]
theorem prependWordAlg_wordBasis {ι : Type*} (a : DecTree ι) (w : Word ι) :
    prependWordAlg a (wordBasis w) = wordBasis (a :: w) := by
  simp [prependWordAlg]

theorem prependWordAlg_eq_mapDomain {ι : Type*} (a : DecTree ι) (x : WordAlg ι) :
    prependWordAlg a x = Finsupp.mapDomain (List.cons a) x := by
  induction x using wordAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂, Finsupp.mapDomain_add]
  | hsmul w c =>
    rw [map_smul, prependWordAlg_wordBasis, wordBasis_def, wordBasis_def,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_single]

/-- Left-concatenation map $\mathcal{M}_c : \mathcal{H} \otimes T(A) \to T(A)$ sending
$T \otimes w \mapsto T w$ for single trees $T$ and $0$ on empty or multi-tree forests. -/
noncomputable def concatLin {ι : Type*} :
    ForestAlg ι ⊗[ℂ] WordAlg ι →ₗ[ℂ] WordAlg ι :=
  TensorProduct.lift <|
    liftForestLin fun F ↦ by
      classical
      exact if h : ∃ T : DecTree ι, F = {T} then prependWordAlg h.choose else 0

@[simp]
theorem concatLin_treeBasis {ι : Type*} (T : DecTree ι) (x : WordAlg ι) :
    concatLin (treeBasis T ⊗ₜ[ℂ] x) = prependWordAlg T x := by
  classical
  rw [concatLin, TensorProduct.lift.tmul, treeBasis_def, liftForestLin_forestBasis]
  have hex : ∃ T' : DecTree ι, ({T} : Forest ι) = {T'} := ⟨T, rfl⟩
  rw [dite_eq_left hex]
  have hEq : hex.choose = T := (Multiset.singleton_inj.mp hex.choose_spec).symm
  rw [hEq]

/-- Recursive shuffle product $u \shuffle v \in T(A)$ on words (`arXiv:2511.07838`, Section 3):
$\varepsilon \shuffle v = v$, $u \shuffle \varepsilon = u$,
$(au) \shuffle (bv) = a(u \shuffle bv) + b(au \shuffle v)$. -/
noncomputable def shuffleWord {ι : Type*} : Word ι → Word ι → WordAlg ι
  | [], v => wordBasis v
  | a :: u, [] => wordBasis (a :: u)
  | a :: u, b :: v =>
      prependWordAlg a (shuffleWord u (b :: v)) + prependWordAlg b (shuffleWord (a :: u) v)
termination_by u v => u.length + v.length

@[simp]
theorem shuffleWord_nil_left {ι : Type*} (v : Word ι) :
    shuffleWord [] v = wordBasis v := by
  simp [shuffleWord]

@[simp]
theorem shuffleWord_nil_right {ι : Type*} (u : Word ι) :
    shuffleWord u [] = wordBasis u := by
  cases u <;> simp [shuffleWord]

theorem shuffleWord_cons_cons {ι : Type*} (a b : DecTree ι) (u v : Word ι) :
    shuffleWord (a :: u) (b :: v) =
      prependWordAlg a (shuffleWord u (b :: v)) + prependWordAlg b (shuffleWord (a :: u) v) := by
  rw [shuffleWord]

/-- Bilinear shuffle product $\shuffle : T(A) \to T(A) \to T(A)$. -/
noncomputable def shuffleMul {ι : Type*} :
    WordAlg ι →ₗ[ℂ] WordAlg ι →ₗ[ℂ] WordAlg ι :=
  liftWordLin fun u ↦ liftWordLin fun v ↦ shuffleWord u v

@[simp]
theorem shuffleMul_wordBasis {ι : Type*} (u v : Word ι) :
    shuffleMul (wordBasis u) (wordBasis v) = shuffleWord u v := by
  simp [shuffleMul]

@[simp]
theorem shuffleMul_empty_left {ι : Type*} (x : WordAlg ι) :
    shuffleMul emptyWord x = x := by
  induction x using wordAlg_induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul w c => simp [emptyWord_def]

@[simp]
theorem shuffleMul_empty_right {ι : Type*} (x : WordAlg ι) :
    shuffleMul x emptyWord = x := by
  induction x using wordAlg_induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul w c => simp [emptyWord_def]

/-- Recursive shuffle identity lifted to all $x, y \in T(A)$:
$(a x) \shuffle (b y) = a(x \shuffle (b y)) + b((a x) \shuffle y)$. -/
theorem shuffleMul_prepend_prepend {ι : Type*} (a b : DecTree ι) (x y : WordAlg ι) :
    shuffleMul (prependWordAlg a x) (prependWordAlg b y) =
      prependWordAlg a (shuffleMul x (prependWordAlg b y)) +
        prependWordAlg b (shuffleMul (prependWordAlg a x) y) := by
  induction x using wordAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂]; abel
  | hsmul u c₁ =>
    induction y using wordAlg_induction_linear with
    | h0 => simp
    | hadd y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, hy₁, hy₂]; abel
    | hsmul v c₂ =>
      simp [shuffleWord_cons_cons, smul_add]

theorem shuffleWord_comm {ι : Type*} (u v : Word ι) :
    shuffleWord u v = shuffleWord v u := by
  have aux : ∀ n (u v : Word ι), u.length + v.length ≤ n → shuffleWord u v = shuffleWord v u := by
    intro n
    induction n with
    | zero =>
      intro u v h
      cases u <;> cases v <;> simp at h ⊢
    | succ n ih =>
      intro u v h
      cases u with
      | nil => simp
      | cons a u' =>
        cases v with
        | nil => simp
        | cons b v' =>
          rw [shuffleWord_cons_cons, shuffleWord_cons_cons, add_comm]
          congr 1
          · exact congrArg (prependWordAlg b) (ih (a :: u') v' (by simp at h ⊢; omega))
          · exact congrArg (prependWordAlg a) (ih u' (b :: v') (by simp at h ⊢; omega))
  exact aux (u.length + v.length) u v le_rfl

theorem shuffleMul_comm {ι : Type*} (x y : WordAlg ι) :
    shuffleMul x y = shuffleMul y x := by
  induction x using wordAlg_induction_linear with
  | h0 => simp
  | hadd x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]
  | hsmul u c₁ =>
    induction y using wordAlg_induction_linear with
    | h0 => simp
    | hadd y₁ y₂ hy₁ hy₂ =>
      rw [map_add, map_add, LinearMap.add_apply, hy₁, hy₂]
    | hsmul v c₂ =>
      rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply,
        shuffleMul_wordBasis, shuffleMul_wordBasis, shuffleWord_comm, smul_comm]

/-! ### 2. Graded arborification $\mathfrak{a}_n$, full arborification $\mathfrak{a}$,
and shuffle morphism -/

/-- Subspace of $\mathcal{H} \otimes \mathcal{H}$ spanned by homogeneous tensors
$F_1 \otimes F_2$ of total order $|F_1|_{\mathrm{ord}} + |F_2|_{\mathrm{ord}} = n$. -/
noncomputable def ordHomogSubmodule {ι : Type*} (n : ℕ) :
    Submodule ℂ (ForestAlg ι ⊗[ℂ] ForestAlg ι) :=
  Submodule.span ℂ
    {u | ∃ F₁ F₂ : Forest ι, forestOrd F₁ + forestOrd F₂ = n ∧
      u = forestBasis F₁ ⊗ₜ forestBasis F₂}

theorem ordHomogSubmodule_def {ι : Type*} (n : ℕ) :
    ordHomogSubmodule (ι := ι) n =
      Submodule.span ℂ
        {u | ∃ F₁ F₂ : Forest ι, forestOrd F₁ + forestOrd F₂ = n ∧
          u = forestBasis F₁ ⊗ₜ forestBasis F₂} := by rfl

/-- Subspace $\mathcal{H} \otimes \mathcal{H}_2 \subseteq \mathcal{H} \otimes \mathcal{H}$. -/
noncomputable def rightH2Submodule (ι : Type*) : Submodule ℂ (ForestAlg ι ⊗[ℂ] ForestAlg ι) :=
  Submodule.span ℂ
    {u | ∃ (x : ForestAlg ι) (F : Forest ι), IsForestH2 F ∧ u = x ⊗ₜ forestBasis F}

theorem rightH2Submodule_def (ι : Type*) :
    rightH2Submodule ι =
      Submodule.span ℂ
        {u | ∃ (x : ForestAlg ι) (F : Forest ι), IsForestH2 F ∧ u = x ⊗ₜ forestBasis F} := by rfl

private lemma ordHomog_mul_mem {ι : Type*} {n₁ n₂ : ℕ} {u v : ForestAlg ι ⊗[ℂ] ForestAlg ι}
    (hu : u ∈ ordHomogSubmodule n₁) (hv : v ∈ ordHomogSubmodule n₂) :
    u * v ∈ ordHomogSubmodule (n₁ + n₂) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨F₁, G₁, h₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨F₂, G₂, h₂, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← forestBasis_add, ← forestBasis_add]
      refine Submodule.subset_span ⟨F₁ + F₂, G₁ + G₂, ?_, rfl⟩
      rw [forestOrd_add, forestOrd_add]; omega
    · simp
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  · simp
  · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

private lemma ordHomog_lTensor_plantLin {ι : Type*} (o : EdgeLabel) (k : SymFreq ι) {n : ℕ}
    {u : ForestAlg ι ⊗[ℂ] ForestAlg ι} (hu : u ∈ ordHomogSubmodule n) :
    LinearMap.lTensor (ForestAlg ι) (plantLin o k) u ∈
      ordHomogSubmodule ((if o.1 = .t2 then 1 else 0) + n) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨F₁, F₂, hord, rfl⟩
    rw [LinearMap.lTensor_tmul, plantLin_forestBasis, treeBasis_def]
    refine Submodule.subset_span ⟨F₁, {DecTree.plant o k F₂}, ?_, rfl⟩
    rw [forestOrd_singleton, treeOrd_plant]; omega
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- $\Delta_{\mathrm{BCK}}$ preserves total $\mathfrak{t}_2$-edge order on every forest. -/
theorem deltaBCK_mem_ordHomog {ι : Type*} (F : Forest ι) :
    deltaBCK (forestBasis F) ∈ ordHomogSubmodule (forestOrd F) := by
  have htree : ∀ T : DecTree ι, deltaBCK (treeBasis T) ∈ ordHomogSubmodule (treeOrd T) := by
    intro T
    induction T using DecTree.induction with
    | hplant o k F' ih =>
      have hF' : deltaBCK (forestBasis F') ∈ ordHomogSubmodule (forestOrd F') := by
        induction F' using Multiset.induction_on with
        | empty =>
          rw [forestBasis_zero, deltaBCK_one, forestOrd_zero]
          exact Submodule.subset_span ⟨0, 0, by simp, by simp⟩
        | cons c G ihG =>
          rw [← Multiset.singleton_add, forestBasis_add, deltaBCK_mul, forestOrd_add,
            forestOrd_singleton, ← treeBasis_def]
          exact ordHomog_mul_mem (ih c (Multiset.mem_cons_self c G))
            (ihG fun x hx ↦ ih x (Multiset.mem_cons_of_mem hx))
      rcases o with ⟨ty, p⟩
      cases ty with
      | t1 =>
        rw [← plantT1_def, deltaBCK_plantT1, plantT1_def, treeOrd_plant]
        simpa using ordHomog_lTensor_plantLin (.t1, p) k hF'
      | t2 =>
        rw [← plantT2_def, deltaBCK_plantT2, plantT2_def, treeOrd_plant]
        refine Submodule.add_mem _ (by simpa using ordHomog_lTensor_plantLin (.t2, p) k hF') ?_
        refine Submodule.subset_span
          ⟨{plantT2 p k F'}, 0, by simp [plantT2_def], by simp [treeBasis_def, plantT2_def]⟩
  induction F using Multiset.induction_on with
  | empty =>
    rw [forestBasis_zero, deltaBCK_one, forestOrd_zero]
    exact Submodule.subset_span ⟨0, 0, by simp, by simp⟩
  | cons T F' ih =>
    rw [← Multiset.singleton_add, forestBasis_add, deltaBCK_mul, forestOrd_add,
      forestOrd_singleton, ← treeBasis_def]
    exact ordHomog_mul_mem (htree T) ih

/-- $\curvearrowright^*$ preserves total $\mathfrak{t}_2$-edge order on every forest. -/
theorem graftAdj_mem_ordHomog {ι : Type*} (F : Forest ι) :
    graftAdj (forestBasis F) ∈ ordHomogSubmodule (forestOrd F) := by
  have htree : ∀ T : DecTree ι, graftAdj (treeBasis T) ∈ ordHomogSubmodule (treeOrd T) := by
    intro T
    induction T using DecTree.induction with
    | hplant o k F' ih =>
      have hF' : graftAdj (forestBasis F') ∈ ordHomogSubmodule (forestOrd F') := by
        induction F' using Multiset.induction_on with
        | empty => simp
        | cons c G ihG =>
          rw [← Multiset.singleton_add, forestBasis_add, graftAdj_mul, forestOrd_add,
            forestOrd_singleton, ← treeBasis_def]
          refine Submodule.add_mem _ ?_ ?_
          · exact ordHomog_mul_mem (ih c (Multiset.mem_cons_self c G))
              (Submodule.subset_span ⟨0, G, by simp, by simp⟩)
          · exact ordHomog_mul_mem
              (Submodule.subset_span ⟨0, {c}, by simp, by simp [treeBasis_def]⟩)
              (ihG fun x hx ↦ ih x (Multiset.mem_cons_of_mem hx))
      rcases o with ⟨ty, p⟩
      cases ty with
      | t1 =>
        rw [← plantT1_def, graftAdj_plantT1, plantT1_def, treeOrd_plant]
        simpa using ordHomog_lTensor_plantLin (.t1, p) k hF'
      | t2 =>
        rw [← plantT2_def, graftAdj_plantT2, plantT2_def, treeOrd_plant]
        refine Submodule.add_mem _ (by simpa using ordHomog_lTensor_plantLin (.t2, p) k hF') ?_
        refine Submodule.subset_span
          ⟨{plantT2 p k F'}, 0, by simp [plantT2_def], by simp [treeBasis_def, plantT2_def]⟩
  induction F using Multiset.induction_on with
  | empty => simp
  | cons T F' ih =>
    rw [← Multiset.singleton_add, forestBasis_add, graftAdj_mul, forestOrd_add,
      forestOrd_singleton, ← treeBasis_def]
    refine Submodule.add_mem _ ?_ ?_
    · exact ordHomog_mul_mem (htree T) (Submodule.subset_span ⟨0, F', by simp, by simp⟩)
    · exact ordHomog_mul_mem (Submodule.subset_span ⟨0, {T}, by simp, by simp [treeBasis_def]⟩) ih

private lemma graftAdj_mem_ordHomog_rightH2 {ι : Type*} (F : Forest ι) (hF : IsForestH2 F) :
    graftAdj (forestBasis F) ∈ Submodule.span ℂ
      {u | ∃ (G₁ G₂ : Forest ι), forestOrd G₁ + forestOrd G₂ = forestOrd F ∧
        IsForestH2 G₂ ∧ u = forestBasis G₁ ⊗ₜ forestBasis G₂} := by
  induction F using Multiset.induction_on with
  | empty => simp
  | cons T F' ihF =>
    rw [← Multiset.singleton_add] at hF ⊢
    rcases isForestH2_add.mp hF with ⟨hT, hF'⟩
    have ht2 : T.rootLabel.1 = .t2 := (isForestH2_iff _).mp hT T (Multiset.mem_singleton_self T)
    have hT_eq : T = plantT2 T.rootLabel.2 T.rootFreq T.children := by
      rw [plantT2_def]
      have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext ht2 rfl
      conv_lhs => rw [← DecTree.plant_eta T, hlab]
    have hT_graft : graftAdj (treeBasis T) =
        LinearMap.lTensor (ForestAlg ι) (plantLin (.t2, T.rootLabel.2) T.rootFreq)
          (graftAdj (forestBasis T.children)) + treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg ι) := by
      conv_lhs => rw [hT_eq, graftAdj_plantT2, ← hT_eq]
    have hTm : graftAdj (treeBasis T) ∈ Submodule.span ℂ
        {u | ∃ (G₁ G₂ : Forest ι), forestOrd G₁ + forestOrd G₂ = treeOrd T ∧
          IsForestH2 G₂ ∧ u = forestBasis G₁ ⊗ₜ forestBasis G₂} := by
      rw [hT_graft]
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.span_induction ?_ ?_ ?_ ?_ (graftAdj_mem_ordHomog T.children)
        · rintro _ ⟨G₁, G₂, hord, rfl⟩
          rw [LinearMap.lTensor_tmul, plantLin_forestBasis, treeBasis_def]
          refine Submodule.subset_span
            ⟨G₁, {plantT2 T.rootLabel.2 T.rootFreq G₂}, ?_, ?_, by rw [plantT2_def]⟩
          · rw [forestOrd_singleton]
            conv_rhs => rw [hT_eq]
            simp [plantT2_def]; omega
          · rw [isForestH2_iff]; intro u hu
            rw [Multiset.mem_singleton.mp hu, plantT2_def, DecTree.rootLabel_plant]
        · simp
        · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
      · exact Submodule.subset_span ⟨{T}, 0, by simp, isForestH2_zero, by simp [treeBasis_def]⟩
    rw [forestBasis_add, graftAdj_mul, forestOrd_add, forestOrd_singleton, ← treeBasis_def]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ hTm
      · rintro _ ⟨G₁, G₂, hord, hG₂, rfl⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← forestBasis_add]
        exact Submodule.subset_span ⟨G₁, G₂ + F', by rw [forestOrd_add]; omega,
          isForestH2_add.mpr ⟨hG₂, hF'⟩, rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
    · refine Submodule.span_induction ?_ ?_ ?_ ?_ (ihF hF')
      · rintro _ ⟨G₁, G₂, hord, hG₂, rfl⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, treeBasis_def, ← forestBasis_add]
        exact Submodule.subset_span ⟨G₁, {T} + G₂,
          by rw [forestOrd_add, forestOrd_singleton]; omega,
          isForestH2_add.mpr ⟨hT, hG₂⟩, rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

/-- On every forest $F \in \mathcal{H}_2$, $\curvearrowright^* F \in \mathcal{H} \otimes
\mathcal{H}_2$. -/
theorem graftAdj_mem_rightH2 {ι : Type*} {F : Forest ι} (hF : IsForestH2 F) :
    graftAdj (forestBasis F) ∈ rightH2Submodule ι := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (graftAdj_mem_ordHomog_rightH2 F hF)
  · rintro _ ⟨G₁, G₂, _, hG₂, rfl⟩
    exact Submodule.subset_span ⟨forestBasis G₁, G₂, hG₂, rfl⟩
  · exact Submodule.zero_mem _
  · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; exact Submodule.smul_mem _ c ha

/-- Graded arborification $\mathfrak{a}_n : \mathcal{H} \to T(A)$ (`arXiv:2511.07838`,
Section 3): $\mathfrak{a}_0(\mathbf{1}) = \varepsilon$, $\mathfrak{a}_0(F) = 0$ for $F \ne 0$,
and $\mathfrak{a}_{n+1} = \mathcal{M}_c (P_A \otimes \mathfrak{a}_n) \curvearrowright^*$. -/
noncomputable def arboOrd {ι : Type*} : ℕ → ForestAlg ι →ₗ[ℂ] WordAlg ι
  | 0 => liftForestLin fun F ↦ by classical exact if F = 0 then emptyWord else 0
  | n + 1 => concatLin ∘ₗ TensorProduct.map projA (arboOrd n) ∘ₗ graftAdj

theorem arboOrd_zero_forestBasis {ι : Type*} (F : Forest ι) :
    arboOrd 0 (forestBasis F) = by classical exact if F = 0 then emptyWord else 0 := by
  simp [arboOrd]

@[simp]
theorem arboOrd_zero_one {ι : Type*} : arboOrd 0 (1 : ForestAlg ι) = emptyWord := by
  classical
  rw [← forestBasis_zero, arboOrd_zero_forestBasis]
  simp

theorem arboOrd_zero_eq_epsZero_smul {ι : Type*} (x : ForestAlg ι) :
    arboOrd 0 x = epsZero x • emptyWord := by
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb, add_smul]
  | hsmul F c =>
    classical
    rw [map_smul, map_smul, arboOrd_zero_forestBasis, epsZero_forestBasis, smul_eq_mul,
      mul_smul]
    split_ifs <;> simp

theorem arboOrd_succ {ι : Type*} (n : ℕ) (x : ForestAlg ι) :
    arboOrd (n + 1) x = concatLin (TensorProduct.map projA (arboOrd n) (graftAdj x)) := by
  rfl

private lemma projA_rightEpsZero_graftAdj {ι : Type*} (x : ForestAlg ι) :
    projA (rightEpsZero (graftAdj x)) = projA x := by
  induction x using forestAlg_induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul F c =>
    rw [map_smul, map_smul, map_smul, map_smul]
    congr 1
    induction F using Multiset.induction_on with
    | empty => simp
    | cons T F' ih =>
      rw [← Multiset.singleton_add, forestBasis_add, graftAdj_mul, map_add,
        rightEpsZero_mul, rightEpsZero_mul, rightEpsZero_tmul, rightEpsZero_tmul,
        map_add, ← treeBasis_def]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_smul]
      rw [projA_mul, ih]
      congr 2
      have htree : projA (rightEpsZero (graftAdj (treeBasis T))) = projA (treeBasis T) := by
        cases hty : T.rootLabel.1 with
        | t1 =>
          have hT_eq : T = plantT1 T.rootLabel.2 T.rootFreq T.children := by
            rw [plantT1_def]
            have hlab : T.rootLabel = (.t1, T.rootLabel.2) := Prod.ext hty rfl
            conv_lhs => rw [← DecTree.plant_eta T, hlab]
          have hkill : rightEpsZero (graftAdj (treeBasis T)) = 0 := by
            conv_lhs => rw [hT_eq, graftAdj_plantT1]
            refine TensorProduct.inductionOn (graftAdj (forestBasis T.children))
              (fun a b ↦ by simp) (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy, add_zero])
          have hnot : ¬ IsLetter T := fun h ↦ by
            have := ((isLetter_iff T).mp h).1; rw [hty] at this; cases this
          classical
          rw [hkill, map_zero, projA_treeBasis, ite_eq_right hnot]
        | t2 =>
          have hT_eq : T = plantT2 T.rootLabel.2 T.rootFreq T.children := by
            rw [plantT2_def]
            have hlab : T.rootLabel = (.t2, T.rootLabel.2) := Prod.ext hty rfl
            conv_lhs => rw [← DecTree.plant_eta T, hlab]
          have hval : rightEpsZero (graftAdj (treeBasis T)) = treeBasis T := by
            conv_lhs => rw [hT_eq, graftAdj_plantT2]
            rw [map_add, rightEpsZero_tmul, epsZero_one, one_smul]
            have hkill : rightEpsZero
                (LinearMap.lTensor (ForestAlg ι) (plantLin (.t2, T.rootLabel.2) T.rootFreq)
                  (graftAdj (forestBasis T.children))) = 0 := by
              refine TensorProduct.inductionOn (graftAdj (forestBasis T.children))
                (fun a b ↦ by simp) (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy, add_zero])
            rw [hkill, zero_add, ← hT_eq]
          rw [hval]
      rw [htree]

/-- Order-1 arborification factors directly through the corolla-letter projection $P_A$:
$\mathfrak{a}_1(x) = \mathcal{M}_c(P_A(x) \otimes \varepsilon)$. -/
theorem arboOrd_one_eq_concat_projA {ι : Type*} (x : ForestAlg ι) :
    arboOrd 1 x = concatLin (projA x ⊗ₜ[ℂ] emptyWord) := by
  rw [arboOrd_succ]
  have haux : ∀ u : ForestAlg ι ⊗[ℂ] ForestAlg ι,
      concatLin (TensorProduct.map projA (arboOrd 0) u) =
        concatLin (projA (rightEpsZero u) ⊗ₜ[ℂ] emptyWord) := by
    intro u
    refine TensorProduct.inductionOn u (fun a b ↦ ?_)
      (fun u₁ u₂ hu₁ hu₂ ↦ by simp only [map_add, TensorProduct.add_tmul, hu₁, hu₂])
    rw [TensorProduct.map_tmul, arboOrd_zero_eq_epsZero_smul, TensorProduct.tmul_smul,
      rightEpsZero_tmul, map_smul, map_smul, ← TensorProduct.smul_tmul', map_smul]
  rw [haux, projA_rightEpsZero_graftAdj]

/-- $\mathfrak{a}_n(F) = 0$ whenever $|F|_{\mathrm{ord}} \ne n$ (`arXiv:2511.07838`, Section 3). -/
theorem arboOrd_eq_zero_of_ne {ι : Type*} :
    ∀ {n : ℕ} {F : Forest ι}, forestOrd F ≠ n → arboOrd n (forestBasis F) = 0
  | 0, F, hne => by
    classical
    have hF : F ≠ 0 := fun h0 ↦ hne (by simp [h0])
    rw [arboOrd_zero_forestBasis, ite_eq_right hF]
  | n + 1, F, hne => by
    rw [arboOrd_succ]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ (graftAdj_mem_ordHomog F)
    · rintro _ ⟨F₁, F₂, hord, rfl⟩
      rw [TensorProduct.map_tmul]
      by_cases h1 : ∃ T : DecTree ι, F₁ = {T} ∧ IsLetter T
      · rcases h1 with ⟨T, rfl, hT⟩
        have hord1 : forestOrd ({T} : Forest ι) = 1 := by
          rw [forestOrd_singleton, hT.treeOrd_eq_one]
        have hne2 : forestOrd F₂ ≠ n := by omega
        rw [arboOrd_eq_zero_of_ne hne2, TensorProduct.tmul_zero, map_zero]
      · classical
        have hp : projA (forestBasis F₁) = 0 := by
          rw [projA_forestBasis, ite_eq_right h1]
        rw [hp, TensorProduct.zero_tmul, map_zero]
    · simp
    · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb, add_zero]
    · intro c a _ ha; rw [map_smul, map_smul, ha, smul_zero]

/-- Full arborification map $\mathfrak{a} : \mathcal{H} \to T(A)$ (`\eqref{arbo_new}`), agreeing
with $\mathfrak{a}_{|F|_{\mathrm{ord}}}$ on each basis forest $F$. -/
noncomputable def arbo {ι : Type*} : ForestAlg ι →ₗ[ℂ] WordAlg ι :=
  liftForestLin fun F ↦ arboOrd (forestOrd F) (forestBasis F)

theorem arbo_forestBasis {ι : Type*} (F : Forest ι) :
    arbo (forestBasis F) = arboOrd (forestOrd F) (forestBasis F) := by
  simp [arbo]

@[simp]
theorem arbo_one {ι : Type*} : arbo (1 : ForestAlg ι) = emptyWord := by
  rw [← forestBasis_zero, arbo_forestBasis, forestOrd_zero, forestBasis_zero, arboOrd_zero_one]

/-- Graded arborification $\mathfrak{a}_n$ is the order-$n$ homogeneous restriction of
$\mathfrak{a}$ (`arXiv:2511.07838`, Section 3). -/
theorem arboOrd_eq_ite {ι : Type*} (n : ℕ) (F : Forest ι) :
    arboOrd n (forestBasis F) = by
      classical exact if forestOrd F = n then arbo (forestBasis F) else 0 := by
  classical
  by_cases h : forestOrd F = n
  · rw [ite_eq_left h, arbo_forestBasis, h]
  · rw [ite_eq_right h, arboOrd_eq_zero_of_ne h]

/-- Recursive identity `\eqref{arbo_new}`: for every forest $F$ with $|F|_{\mathrm{ord}} > 0$,
$\mathfrak{a}(F) = \mathcal{M}_c (P_A \otimes \mathfrak{a}) \curvearrowright^* F$. -/
theorem arbo_eq_concat_graftAdj {ι : Type*} {F : Forest ι} (hpos : 0 < forestOrd F) :
    arbo (forestBasis F) =
      concatLin (TensorProduct.map projA arbo (graftAdj (forestBasis F))) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [arbo_forestBasis, hn, arboOrd_succ]
  have hmem : graftAdj (forestBasis F) ∈ ordHomogSubmodule (n + 1) := by
    simpa [hn] using graftAdj_mem_ordHomog F
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨F₁, F₂, hord, rfl⟩
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
    by_cases h1 : ∃ T : DecTree ι, F₁ = {T} ∧ IsLetter T
    · rcases h1 with ⟨T, rfl, hT⟩
      have hord1 : forestOrd ({T} : Forest ι) = 1 := by
        rw [forestOrd_singleton, hT.treeOrd_eq_one]
      have hord2 : forestOrd F₂ = n := by omega
      rw [arbo_forestBasis, hord2]
    · classical
      have hp : projA (forestBasis F₁) = 0 := by
        rw [projA_forestBasis, ite_eq_right h1]
      rw [hp, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
  · simp
  · intro a b _ _ ha hb; rw [map_add, map_add, map_add, map_add, ha, hb]
  · intro c a _ ha; rw [map_smul, map_smul, map_smul, map_smul, ha]

/-- On every corolla letter $T \in A$, $\mathfrak{a}(T) = [T]$. -/
theorem arbo_of_isLetter {ι : Type*} {T : DecTree ι} (hT : IsLetter T) :
    arbo (treeBasis T) = wordBasis [T] := by
  classical
  have hpos : 0 < forestOrd ({T} : Forest ι) := by
    rw [forestOrd_singleton, hT.treeOrd_eq_one]; omega
  rw [treeBasis_def, arbo_eq_concat_graftAdj hpos, ← treeBasis_def, graftAdj_of_isLetter hT,
    TensorProduct.map_tmul, projA_treeBasis, ite_eq_left hT, arbo_one, concatLin_treeBasis,
    emptyWord_def, prependWordAlg_wordBasis]

/-- Every word in the support of $\mathfrak{a}_n(x)$ has length $n$ and consists solely of
corolla letters $T \in A$. -/
theorem arboOrd_mem_length_letters {ι : Type*} :
    ∀ (n : ℕ) (x : ForestAlg ι) {w : Word ι},
      w ∈ (arboOrd n x).support → w.length = n ∧ ∀ T ∈ w, IsLetter T
  | 0, x, w, hw => by
    rw [arboOrd_zero_eq_epsZero_smul, emptyWord_def, wordBasis_def, Finsupp.smul_single,
      smul_eq_mul, mul_one] at hw
    have hweq : w = [] := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst hweq
    exact ⟨rfl, fun _ h ↦ by simp at h⟩
  | n + 1, x, w, hw => by
    classical
    rw [arboOrd_succ] at hw
    have haux : ∀ (u : ForestAlg ι ⊗[ℂ] ForestAlg ι),
        ∀ w : Word ι, w ∈ (concatLin (TensorProduct.map projA (arboOrd n) u)).support →
          w.length = n + 1 ∧ ∀ T ∈ w, IsLetter T := by
      intro u
      refine TensorProduct.inductionOn (motive := fun u ↦
          ∀ w : Word ι, w ∈ (concatLin (TensorProduct.map projA (arboOrd n) u)).support →
            w.length = n + 1 ∧ ∀ T ∈ w, IsLetter T) u (fun a b ↦ ?_)
        (fun u₁ u₂ hu₁ hu₂ w hw ↦ ?_)
      · intro w hw
        rw [TensorProduct.map_tmul] at hw
        induction a using forestAlg_induction_linear with
        | h0 => simp at hw
        | hadd a₁ a₂ ha₁ ha₂ =>
          rw [map_add, TensorProduct.add_tmul, map_add] at hw
          rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
          · exact ha₁ h
          · exact ha₂ h
        | hsmul F c =>
          rw [map_smul, ← TensorProduct.smul_tmul', map_smul] at hw
          have hw' := Finsupp.support_smul hw
          by_cases hF : ∃ T : DecTree ι, F = {T} ∧ IsLetter T
          · rcases hF with ⟨T, rfl, hT⟩
            rw [← treeBasis_def, projA_treeBasis, ite_eq_left hT,
              concatLin_treeBasis, prependWordAlg_eq_mapDomain] at hw'
            rcases Finset.mem_image.mp (Finsupp.mapDomain_support hw') with ⟨w', hw_mem, rfl⟩
            obtain ⟨hlen, hlet⟩ := arboOrd_mem_length_letters n b hw_mem
            refine ⟨by simp [hlen], fun S hS ↦ ?_⟩
            rcases List.mem_cons.mp hS with rfl | hmem
            · exact hT
            · exact hlet S hmem
          · have hp : projA (forestBasis F) = 0 := by
              rw [projA_forestBasis, ite_eq_right hF]
            rw [hp, TensorProduct.zero_tmul, map_zero] at hw'
            simp at hw'
      · rw [map_add, map_add] at hw
        rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
        · exact hu₁ w h
        · exact hu₂ w h
    exact haux (graftAdj x) w hw

/-- Every word in the support of $\mathfrak{a}(F)$ has length $|F|_{\mathrm{ord}}$ and consists
solely of corolla letters $T \in A$. -/
theorem arbo_forestBasis_mem_length_letters {ι : Type*} (F : Forest ι) {w : Word ι}
    (hw : w ∈ (arbo (forestBasis F)).support) :
    w.length = forestOrd F ∧ ∀ T ∈ w, IsLetter T := by
  rw [arbo_forestBasis] at hw
  exact arboOrd_mem_length_letters (forestOrd F) (forestBasis F) hw

private noncomputable def concatWith {ι : Type*} (f : WordAlg ι →ₗ[ℂ] WordAlg ι) :
    ForestAlg ι ⊗[ℂ] WordAlg ι →ₗ[ℂ] WordAlg ι :=
  concatLin ∘ₗ LinearMap.lTensor (ForestAlg ι) f

private lemma concatWith_treeBasis {ι : Type*} (f : WordAlg ι →ₗ[ℂ] WordAlg ι)
    (T : DecTree ι) (w : WordAlg ι) :
    concatWith f (treeBasis T ⊗ₜ[ℂ] w) = prependWordAlg T (f w) := by
  simp [concatWith]

private lemma concatWith_zero {ι : Type*} (u : ForestAlg ι ⊗[ℂ] WordAlg ι) :
    concatWith (0 : WordAlg ι →ₗ[ℂ] WordAlg ι) u = 0 := by
  refine TensorProduct.inductionOn u (fun a b ↦ by simp [concatWith])
    (fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero])

private lemma concatWith_add {ι : Type*} (f g : WordAlg ι →ₗ[ℂ] WordAlg ι)
    (u : ForestAlg ι ⊗[ℂ] WordAlg ι) :
    concatWith (f + g) u = concatWith f u + concatWith g u := by
  refine TensorProduct.inductionOn u (fun a b ↦ by simp [concatWith])
    (fun x y hx hy ↦ by rw [map_add, map_add, map_add, hx, hy]; abel)

private lemma concatWith_smul {ι : Type*} (c : ℂ) (f : WordAlg ι →ₗ[ℂ] WordAlg ι)
    (u : ForestAlg ι ⊗[ℂ] WordAlg ι) :
    concatWith (c • f) u = c • concatWith f u := by
  refine TensorProduct.inductionOn u (fun a b ↦ by simp [concatWith])
    (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy, smul_add])

private lemma shuffleMul_concatLin_projA {ι : Type*}
    (u v : ForestAlg ι ⊗[ℂ] WordAlg ι)
    (hu : u ∈ Submodule.span ℂ {z | ∃ (T : DecTree ι) (w : WordAlg ι), z = treeBasis T ⊗ₜ w})
    (hv : v ∈ Submodule.span ℂ {z | ∃ (T : DecTree ι) (w : WordAlg ι), z = treeBasis T ⊗ₜ w}) :
    shuffleMul (concatLin u) (concatLin v) =
      concatWith (LinearMap.flip shuffleMul (concatLin v)) u +
        concatWith (shuffleMul (concatLin u)) v := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨T₁, w₁, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨T₂, w₂, rfl⟩
      rw [concatLin_treeBasis, concatLin_treeBasis, shuffleMul_prepend_prepend,
        concatWith_treeBasis, concatWith_treeBasis]
      rfl
    · simp [concatWith_zero]
    · intro a b _ _ ha hb
      simp only [map_add, ha, hb, concatWith_add]
      abel
    · intro c a _ ha
      simp only [map_smul, ha, concatWith_smul, smul_add]
  · simp [concatWith_zero]
  · intro a b _ _ ha hb
    simp only [map_add, LinearMap.add_apply, ha, hb, concatWith_add]
    abel
  · intro c a _ ha
    simp only [map_smul, LinearMap.smul_apply, ha, concatWith_smul, smul_add]

private lemma map_projA_mem_singleTreeSpan {ι : Type*} (g : ForestAlg ι →ₗ[ℂ] WordAlg ι)
    (u : ForestAlg ι ⊗[ℂ] ForestAlg ι) :
    TensorProduct.map projA g u ∈
      Submodule.span ℂ {z | ∃ (T : DecTree ι) (w : WordAlg ι), z = treeBasis T ⊗ₜ w} := by
  refine TensorProduct.inductionOn u (fun a b ↦ ?_)
    (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
  rw [TensorProduct.map_tmul]
  induction a using forestAlg_induction_linear with
  | h0 => simp
  | hadd a₁ a₂ ha₁ ha₂ =>
    rw [map_add, TensorProduct.add_tmul]; exact Submodule.add_mem _ ha₁ ha₂
  | hsmul F c =>
    classical
    rw [map_smul, ← TensorProduct.smul_tmul']
    refine Submodule.smul_mem _ c ?_
    by_cases hF : ∃ T : DecTree ι, F = {T} ∧ IsLetter T
    · rcases hF with ⟨T, rfl, hT⟩
      rw [← treeBasis_def, projA_treeBasis, ite_eq_left hT]
      exact Submodule.subset_span ⟨T, g b, rfl⟩
    · have hp : projA (forestBasis F) = 0 := by
        rw [projA_forestBasis, ite_eq_right hF]
      rw [hp, TensorProduct.zero_tmul]; exact Submodule.zero_mem _

/-- Shuffle-morphism property of arborification (`arXiv:2511.07838`, Section 3):
for all forests $F_1, F_2 \in \mathcal{H}_2$,
$\mathfrak{a}(F_1 \cdot F_2) = \mathfrak{a}(F_1) \shuffle \mathfrak{a}(F_2)$. -/
theorem arbo_mul_of_isForestH2 {ι : Type*} {F₁ F₂ : Forest ι}
    (h₁ : IsForestH2 F₁) (h₂ : IsForestH2 F₂) :
    arbo (forestBasis (F₁ + F₂)) =
      shuffleMul (arbo (forestBasis F₁)) (arbo (forestBasis F₂)) := by
  have hord_pos : ∀ {F : Forest ι}, IsForestH2 F → F ≠ 0 → 0 < forestOrd F := by
    intro F hF hne
    obtain ⟨T, hT⟩ := Multiset.exists_mem_of_ne_zero hne
    have ht2 : T.rootLabel.1 = .t2 := (isForestH2_iff F).mp hF T hT
    have hTpos : 0 < treeOrd T := by
      rw [← DecTree.plant_eta T, treeOrd_plant, ht2, ite_eq_left rfl]; omega
    have hle : treeOrd T ≤ forestOrd F := by
      rw [forestOrd_def]; exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem treeOrd hT)
    omega
  have aux : ∀ n (F₁ F₂ : Forest ι), forestOrd F₁ + forestOrd F₂ ≤ n →
      IsForestH2 F₁ → IsForestH2 F₂ →
      arbo (forestBasis (F₁ + F₂)) =
        shuffleMul (arbo (forestBasis F₁)) (arbo (forestBasis F₂)) := by
    intro n
    induction n with
    | zero =>
      intro F₁ F₂ hle hF₁ hF₂
      have h1 : F₁ = 0 := by
        by_contra hne; have := hord_pos hF₁ hne; omega
      have h2 : F₂ = 0 := by
        by_contra hne; have := hord_pos hF₂ hne; omega
      subst h1; subst h2; simp
    | succ n ih =>
      intro F₁ F₂ hle hF₁ hF₂
      by_cases h1 : F₁ = 0
      · subst h1; simp
      · by_cases h2 : F₂ = 0
        · subst h2; simp
        · have hp1 : 0 < forestOrd F₁ := hord_pos hF₁ h1
          have hp2 : 0 < forestOrd F₂ := hord_pos hF₂ h2
          have hp12 : 0 < forestOrd (F₁ + F₂) := by rw [forestOrd_add]; omega
          rw [arbo_eq_concat_graftAdj hp12, forestBasis_add, graftAdj_mul, map_add, map_add]
          have hleft :
              concatLin (TensorProduct.map projA arbo
                (graftAdj (forestBasis F₁) * ((1 : ForestAlg ι) ⊗ₜ[ℂ] forestBasis F₂))) =
              concatWith (LinearMap.flip shuffleMul (arbo (forestBasis F₂)))
                (TensorProduct.map projA arbo (graftAdj (forestBasis F₁))) := by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ (graftAdj_mem_ordHomog_rightH2 F₁ hF₁)
            · rintro _ ⟨G₁, G₂, hord, hG₂, rfl⟩
              classical
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← forestBasis_add,
                TensorProduct.map_tmul, TensorProduct.map_tmul]
              by_cases hG₁ : ∃ T : DecTree ι, G₁ = {T} ∧ IsLetter T
              · rcases hG₁ with ⟨T, rfl, hT⟩
                have hord1 : forestOrd ({T} : Forest ι) = 1 := by
                  rw [forestOrd_singleton, hT.treeOrd_eq_one]
                rw [ih G₂ F₂ (by omega) hG₂ hF₂, ← treeBasis_def, projA_treeBasis,
                  ite_eq_left hT, concatLin_treeBasis, concatWith_treeBasis]
                rfl
              · have hp : projA (forestBasis G₁) = 0 := by
                  rw [projA_forestBasis, ite_eq_right hG₁]
                rw [hp, TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero, map_zero]
            · simp
            · intro a b _ _ ha hb; rw [add_mul, map_add, map_add, map_add, map_add, ha, hb]
            · intro c a _ ha; rw [smul_mul_assoc, map_smul, map_smul, map_smul, map_smul, ha]
          have hright :
              concatLin (TensorProduct.map projA arbo
                (((1 : ForestAlg ι) ⊗ₜ[ℂ] forestBasis F₁) * graftAdj (forestBasis F₂))) =
              concatWith (shuffleMul (arbo (forestBasis F₁)))
                (TensorProduct.map projA arbo (graftAdj (forestBasis F₂))) := by
            refine Submodule.span_induction ?_ ?_ ?_ ?_ (graftAdj_mem_ordHomog_rightH2 F₂ hF₂)
            · rintro _ ⟨G₁, G₂, hord, hG₂, rfl⟩
              classical
              rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← forestBasis_add,
                TensorProduct.map_tmul, TensorProduct.map_tmul]
              by_cases hG₁ : ∃ T : DecTree ι, G₁ = {T} ∧ IsLetter T
              · rcases hG₁ with ⟨T, rfl, hT⟩
                have hord1 : forestOrd ({T} : Forest ι) = 1 := by
                  rw [forestOrd_singleton, hT.treeOrd_eq_one]
                rw [ih F₁ G₂ (by omega) hF₁ hG₂, ← treeBasis_def, projA_treeBasis,
                  ite_eq_left hT, concatLin_treeBasis, concatWith_treeBasis]
              · have hp : projA (forestBasis G₁) = 0 := by
                  rw [projA_forestBasis, ite_eq_right hG₁]
                rw [hp, TensorProduct.zero_tmul, TensorProduct.zero_tmul, map_zero, map_zero]
            · simp
            · intro a b _ _ ha hb; rw [mul_add, map_add, map_add, map_add, map_add, ha, hb]
            · intro c a _ ha; rw [mul_smul_comm, map_smul, map_smul, map_smul, map_smul, ha]
          rw [hleft, hright, arbo_eq_concat_graftAdj hp1, arbo_eq_concat_graftAdj hp2]
          exact (shuffleMul_concatLin_projA
            (TensorProduct.map projA arbo (graftAdj (forestBasis F₁)))
            (TensorProduct.map projA arbo (graftAdj (forestBasis F₂)))
            (map_projA_mem_singleTreeSpan _ _) (map_projA_mem_singleTreeSpan _ _)).symm
  exact aux (forestOrd F₁ + forestOrd F₂) F₁ F₂ le_rfl h₁ h₂

/-! ### 3. Concrete cubic NLS arborification computations -/

/-- Every cubic NLS corolla `nlsCorolla k₁ k₂ k₃` is a letter in the alphabet $A$. -/
theorem isLetter_nlsCorolla {ι : Type*} (k₁ k₂ k₃ : SymFreq ι) :
    IsLetter (nlsCorolla k₁ k₂ k₃) := by
  rw [isLetter_iff, nlsCorolla_def, plantT2_def, DecTree.rootLabel_plant, DecTree.children_plant]
  refine ⟨rfl, fun c hc ↦ ?_⟩
  rcases Multiset.mem_cons.mp hc with rfl | hc
  · simp [leaf_def]
  · rcases Multiset.mem_cons.mp hc with rfl | hc
    · simp [leaf_def]
    · rw [Multiset.mem_singleton.mp hc]
      simp [leaf_def]

/-- Arborification of a cubic NLS corolla letter: $\mathfrak{a}(T_1) = [T_1]$. -/
theorem arbo_nlsCorolla {ι : Type*} (k₁ k₂ k₃ : SymFreq ι) :
    arbo (treeBasis (nlsCorolla k₁ k₂ k₃)) = wordBasis [nlsCorolla k₁ k₂ k₃] :=
  arbo_of_isLetter (isLetter_nlsCorolla k₁ k₂ k₃)

/-- Arborification of the depth-2 cubic NLS tree from Section 3 and Section 5, Example
`discretisation_int`: $\mathfrak{a}(T_3) = T_2 T_1$. -/
theorem arbo_nlsT2Inner {ι : Type*} (k₁ k₂ k₃ k₄ k₅ : SymFreq ι) :
    let ℓ₁ := -k₁ + k₂ + k₃
    let S := nlsCorolla k₁ k₂ k₃
    let Tr := nlsCorolla k₄ ℓ₁ k₅
    let T := plantT2 .pos (-k₄ + ℓ₁ + k₅) {leaf .conj k₄, plantT1 .pos ℓ₁ {S}, leaf .pos k₅}
    arbo (treeBasis T) = wordBasis [S, Tr] := by
  classical
  intro ℓ₁ S Tr T
  have hS_let : IsLetter S := isLetter_nlsCorolla k₁ k₂ k₃
  have hTr_let : IsLetter Tr := isLetter_nlsCorolla k₄ ℓ₁ k₅
  have hT_not_let : ¬ IsLetter T := by
    intro h
    have hmem : plantT1 .pos ℓ₁ {S} ∈ T.children := by
      dsimp only [T]
      rw [plantT2_def, DecTree.children_plant]
      exact Multiset.mem_cons.mpr (Or.inr (Multiset.mem_cons_self _ _))
    have hc0 := (((isLetter_iff T).mp h).2 _ hmem).2
    rw [plantT1_def, DecTree.children_plant] at hc0
    exact Multiset.singleton_ne_zero S hc0
  have hordT : 0 < forestOrd ({T} : Forest ι) := by
    dsimp only [T]
    rw [forestOrd_singleton, plantT2_def, treeOrd_plant]
    simp
  have hg_mid : graftAdj (treeBasis (plantT1 .pos ℓ₁ {S})) =
      treeBasis S ⊗ₜ[ℂ] treeBasis (leaf .pos ℓ₁) := by
    rw [graftAdj_plantT1, ← treeBasis_def, graftAdj_of_isLetter hS_let, LinearMap.lTensor_tmul,
      ← forestBasis_zero, plantLin_forestBasis, ← leaf_def]
  have hg_ch : graftAdj (forestBasis ({leaf .conj k₄, plantT1 .pos ℓ₁ {S}, leaf .pos k₅} :
      Forest ι)) =
      treeBasis S ⊗ₜ[ℂ] forestBasis ({leaf .conj k₄, leaf .pos ℓ₁, leaf .pos k₅} : Forest ι) := by
    have hsplit : ({leaf .conj k₄, plantT1 .pos ℓ₁ {S}, leaf .pos k₅} : Forest ι) =
        {leaf .conj k₄} + ({plantT1 .pos ℓ₁ {S}} + {leaf .pos k₅}) := rfl
    have hsplit' : ({leaf .conj k₄, leaf .pos ℓ₁, leaf .pos k₅} : Forest ι) =
        {leaf .conj k₄} + ({leaf .pos ℓ₁} + {leaf .pos k₅}) := rfl
    rw [hsplit, hsplit', forestBasis_add, forestBasis_add, forestBasis_add, forestBasis_add,
      graftAdj_mul, graftAdj_mul, ← treeBasis_def, ← treeBasis_def, ← treeBasis_def,
      graftAdj_leaf, graftAdj_leaf, hg_mid]
    simp only [zero_mul, mul_zero, zero_add, add_zero, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, treeBasis_def]
  have hgT : graftAdj (treeBasis T) =
      treeBasis S ⊗ₜ[ℂ] treeBasis Tr + treeBasis T ⊗ₜ[ℂ] (1 : ForestAlg ι) := by
    dsimp only [T]
    rw [graftAdj_plantT2, hg_ch, LinearMap.lTensor_tmul, plantLin_forestBasis, ← plantT2_def,
      ← nlsCorolla_def]
  rw [treeBasis_def, arbo_eq_concat_graftAdj hordT, ← treeBasis_def, hgT, map_add, map_add,
    TensorProduct.map_tmul, TensorProduct.map_tmul, projA_treeBasis, projA_treeBasis,
    ite_eq_left hS_let, ite_eq_right hT_not_let, TensorProduct.zero_tmul, map_zero, add_zero,
    arbo_of_isLetter hTr_let, concatLin_treeBasis, prependWordAlg_wordBasis]

end Papers.arxiv_2511_07838
