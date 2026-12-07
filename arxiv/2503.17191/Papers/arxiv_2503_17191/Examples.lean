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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Ext
public import Papers.arxiv_2503_17191.Containers

/-!
# Canonical Examples of Monadic Containers and Sigma-Universes

Formalization of the monadic container and `Σ`-universe examples from
`mainmatter/monadic-cont.tex` — together with the reader
monadic container used in `mainmatter/distr-laws.tex`, `mainmatter/composite-monad-cont.tex`, and
`mainmatter/mixed-distr-laws.tex` — of Chris Purdy and Stefania Damato, *"Distributive Laws of
Monadic Containers"* (`arXiv:2503.17191v2`).

## Main declarations

- `Papers.arxiv_2503_17191.listMonadicContainer`,
  `Papers.arxiv_2503_17191.listSigmaUniverse`: the list monadic container and `Σ`-universe on
  `ℕ ◁ Fin`.
- `Papers.arxiv_2503_17191.listMonadicContainer_pr_prefix_spec`: verification that
  `listMonadicContainer.pr` satisfies the strict-prefix-sum `max` specification.
- `Papers.arxiv_2503_17191.stateMonadicContainer`: the state monadic container on
  `(S → S) ◁ (λ_. S)`.
- `Papers.arxiv_2503_17191.coprodMonadicContainer`,
  `Papers.arxiv_2503_17191.coprodSigmaUniverse`: the coproduct/exception monadic container and
  `Σ`-universe on `(⊤ + E) ◁ Tr`.
- `Papers.arxiv_2503_17191.writerMonadicContainer`,
  `Papers.arxiv_2503_17191.monadicContainerConstPUnitEquivMonoid`: the writer monadic container
  for a monoid `A` and the bijection between monadic containers on `A ◁ (λ_. ⊤)` and monoids on
  `A`.
- `Papers.arxiv_2503_17191.readerMonadicContainer`: the reader monadic container on
  `⊤ ◁ (λ_. A)`.

## Source correspondence

- `mainmatter/monadic-cont.tex`:
  - List monadic container (Example 3.11, `mainmatter/monadic-cont.tex:138`):
    `listMonadicContainer`, `listSigmaUniverse`, `listMonadicContainer_pr_prefix_spec`.
  - State monadic container (`mainmatter/monadic-cont.tex:151`): `stateMonadicContainer`.
  - Coproduct monadic container (Example 3.13, `mainmatter/monadic-cont.tex:163`):
    `coprodMonadicContainer`, `coprodSigmaUniverse`.
  - Writer monadic container and bijection with monoids (`mainmatter/monadic-cont.tex:181`):
    `writerMonadicContainer`, `monadicContainerConstPUnitEquivMonoid`.
- `mainmatter/distr-laws.tex:93`, `mainmatter/composite-monad-cont.tex:51`,
  `mainmatter/mixed-distr-laws.tex:72`: `readerMonadicContainer`.
-/

public section

namespace Papers.arxiv_2503_17191

universe u

/-! ### 1. List monadic container and Sigma-universe -/

section ListContainer

private lemma fin_heq_of_val_eq {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {a₁ : Fin n₁} {a₂ : Fin n₂} (hv : (a₁ : ℕ) = (a₂ : ℕ)) :
    a₁ ≍ a₂ := by
  subst hn
  exact heq_of_eq (Fin.ext hv)

private lemma val_eq_of_fin_heq {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {a₁ : Fin n₁} {a₂ : Fin n₂} (h : a₁ ≍ a₂) :
    (a₁ : ℕ) = (a₂ : ℕ) := by
  subst hn
  exact congrArg Fin.val (eq_of_heq h)

lemma list_assoc_shape (s : ℕ) (f : Fin s → ℕ) (g : (Σ p : Fin s, Fin (f p)) → ℕ) :
    ∑ p : Fin s, ∑ p' : Fin (f p), g ⟨p, p'⟩ =
      ∑ q : Fin (∑ p : Fin s, f p), g (finSigmaFinEquiv.symm q) := by
  rw [← Fintype.sum_sigma]
  exact (Equiv.sum_comp finSigmaFinEquiv.symm g).symm

private lemma fin_sum_lt_total {m : ℕ} (w : Fin m → ℕ) (i : Fin m) :
    (∑ a : Fin i, w (Fin.castLE i.2.le a)) + w i ≤ ∑ a : Fin m, w a := by
  have hi_le : (i : ℕ) + 1 ≤ m := i.2
  have hm_eq : m = ((i : ℕ) + 1) + (m - ((i : ℕ) + 1)) := (Nat.add_sub_of_le hi_le).symm
  have hsplit : ∑ a : Fin m, w a =
      (∑ a : Fin ((i : ℕ) + 1), w (Fin.castLE hi_le a)) +
        ∑ b : Fin (m - ((i : ℕ) + 1)), w (Fin.cast hm_eq.symm (Fin.natAdd ((i : ℕ) + 1) b)) := by
    rw [← Equiv.sum_comp (finCongr hm_eq).symm w, Fin.sum_univ_add]
    rfl
  rw [hsplit, Fin.sum_univ_castSucc]
  exact Nat.le_add_right _ _

private lemma fin_sum_lt_of_lt {m : ℕ} (w : Fin m → ℕ) {i₁ i₂ : Fin m} (h : (i₁ : ℕ) < (i₂ : ℕ)) :
    (∑ a : Fin i₁, w (Fin.castLE i₁.2.le a)) + w i₁ ≤ ∑ a : Fin i₂, w (Fin.castLE i₂.2.le a) :=
  fin_sum_lt_total (fun a : Fin i₂ ↦ w (Fin.castLE i₂.2.le a)) ⟨(i₁ : ℕ), h⟩

private lemma prefix_sum_injective {m : ℕ} (w : Fin m → ℕ)
    {i₁ i₂ : Fin m} {r₁ r₂ : ℕ} (hr₁ : r₁ < w i₁) (hr₂ : r₂ < w i₂)
    (heq : (∑ a : Fin i₁, w (Fin.castLE i₁.2.le a)) + r₁ =
           (∑ a : Fin i₂, w (Fin.castLE i₂.2.le a)) + r₂) :
    i₁ = i₂ ∧ r₁ = r₂ := by
  rcases Nat.lt_trichotomy (i₁ : ℕ) (i₂ : ℕ) with hlt | heq_i | hgt
  · have hbound := fin_sum_lt_of_lt w hlt
    omega
  · have hi : i₁ = i₂ := Fin.ext heq_i
    subst hi
    exact ⟨rfl, Nat.add_left_cancel heq⟩
  · have hbound := fin_sum_lt_of_lt w hgt
    omega

private lemma fin_sum_prefix_sigma {s : ℕ} {f : Fin s → ℕ} {g : (Σ p : Fin s, Fin (f p)) → ℕ}
    (i : Fin s) (j : Fin (f i)) :
    ∑ u : Fin (finSigmaFinEquiv (⟨i, j⟩ : Σ p : Fin s, Fin (f p))),
      g (finSigmaFinEquiv.symm (Fin.castLE (finSigmaFinEquiv ⟨i, j⟩).2.le u)) =
    (∑ a : Fin i, ∑ b : Fin (f (Fin.castLE i.2.le a)), g ⟨Fin.castLE i.2.le a, b⟩) +
      ∑ b : Fin j, g ⟨i, Fin.castLE j.2.le b⟩ := by
  have hval : (finSigmaFinEquiv (⟨i, j⟩ : Σ p : Fin s, Fin (f p)) : ℕ) =
      (∑ a : Fin i, f (Fin.castLE i.2.le a)) + j :=
    finSigmaFinEquiv_apply ⟨i, j⟩
  let m₁ := ∑ a : Fin i, f (Fin.castLE i.2.le a)
  let m₂ := (j : ℕ)
  have hm_lt : m₁ + m₂ < ∑ p : Fin s, f p := hval ▸ (finSigmaFinEquiv ⟨i, j⟩).2
  have hij_eq : (finSigmaFinEquiv (⟨i, j⟩ : Σ p : Fin s, Fin (f p))) = ⟨m₁ + m₂, hm_lt⟩ :=
    Fin.ext hval
  have hLHS :
      (∑ u : Fin (finSigmaFinEquiv (⟨i, j⟩ : Σ p : Fin s, Fin (f p))),
        g (finSigmaFinEquiv.symm (Fin.castLE (finSigmaFinEquiv ⟨i, j⟩).2.le u))) =
      ∑ u : Fin (m₁ + m₂), g (finSigmaFinEquiv.symm (Fin.castLE hm_lt.le u)) := by
    rw [hij_eq]
  rw [hLHS, Fin.sum_univ_add]
  congr 1
  · let e : (Σ a : Fin i, Fin (f (Fin.castLE i.2.le a))) ≃ Fin m₁ := finSigmaFinEquiv
    rw [← Equiv.sum_comp e, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    apply finSigmaFinEquiv.injective
    apply Fin.ext
    rw [Equiv.apply_symm_apply]
    dsimp only [e, Fin.val_castLE, Fin.val_castAdd]
    rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    rfl
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    apply finSigmaFinEquiv.injective
    apply Fin.ext
    rw [Equiv.apply_symm_apply]
    simp only [Fin.val_castLE, finSigmaFinEquiv_apply, Fin.val_natAdd]
    rfl

private lemma list_assoc_snd_heq {s : ℕ} {f : Fin s → ℕ} {g : (Σ p : Fin s, Fin (f p)) → ℕ}
    {i₁ i₂ : Fin s} (hi : i₁ = i₂) {j₁ : Fin (f i₁)} {j₂ : Fin (f i₂)}
    {k₁ : Fin (g ⟨i₁, j₁⟩)} {k₂ : Fin (g ⟨i₂, j₂⟩)}
    (hr_eq : (∑ b : Fin j₁, g ⟨i₁, Fin.castLE j₁.2.le b⟩) + (k₁ : ℕ) =
            (∑ b : Fin j₂, g ⟨i₂, Fin.castLE j₂.2.le b⟩) + (k₂ : ℕ)) :
    j₁ ≍ j₂ ∧ k₁ ≍ k₂ := by
  subst hi
  obtain ⟨hj, hk⟩ := prefix_sum_injective (fun b : Fin (f i₁) ↦ g ⟨i₁, b⟩) k₁.2 k₂.2 hr_eq
  subst hj
  exact ⟨HEq.rfl, heq_of_eq (Fin.ext hk)⟩

lemma list_assoc_decompose {s : ℕ} {f : Fin s → ℕ} {g : (Σ p : Fin s, Fin (f p)) → ℕ}
    (p : Fin (∑ p : Fin s, ∑ p' : Fin (f p), g ⟨p, p'⟩)) :
    let p' : Fin (∑ q : Fin (∑ i : Fin s, f i), g (finSigmaFinEquiv.symm q)) :=
      list_assoc_shape s f g ▸ p
    let ij₂ := (finSigmaFinEquiv.symm p').1
    ∃ (_ : (finSigmaFinEquiv.symm p).1 = (finSigmaFinEquiv.symm ij₂).1)
      (_ : (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).2).1 ≍
        (finSigmaFinEquiv.symm ij₂).2),
      (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).2).2 ≍ (finSigmaFinEquiv.symm p').2 := by
  intro p' ij₂
  let i₁ := (finSigmaFinEquiv.symm p).1
  let j₁ := (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).2).1
  let k₁ := (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).2).2
  let i₂ := (finSigmaFinEquiv.symm ij₂).1
  let j₂ := (finSigmaFinEquiv.symm ij₂).2
  let k₂ := (finSigmaFinEquiv.symm p').2
  have hp_eq : (p : ℕ) = (p' : ℕ) :=
    val_eq_of_fin_heq (list_assoc_shape s f g)
      (MonadicContainer.eqRec_heq (C := listContainer) (list_assoc_shape s f g) p).symm
  have h1 := finSigmaFinEquiv_apply (finSigmaFinEquiv.symm p)
  rw [Equiv.apply_symm_apply] at h1
  have h2 := finSigmaFinEquiv_apply (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).2)
  rw [Equiv.apply_symm_apply] at h2
  have h3 := finSigmaFinEquiv_apply (finSigmaFinEquiv.symm p')
  rw [Equiv.apply_symm_apply] at h3
  have hpref := fin_sum_prefix_sigma (g := g) i₂ j₂
  have hij₂ : finSigmaFinEquiv (⟨i₂, j₂⟩ : Σ a : Fin s, Fin (f a)) = ij₂ :=
    finSigmaFinEquiv.apply_symm_apply ij₂
  have hsum_eq :
      (∑ a : Fin i₁, ∑ b : Fin (f (Fin.castLE i₁.2.le a)), g ⟨Fin.castLE i₁.2.le a, b⟩) +
        ((∑ b : Fin j₁, g ⟨i₁, Fin.castLE j₁.2.le b⟩) + (k₁ : ℕ)) =
      (∑ a : Fin i₂, ∑ b : Fin (f (Fin.castLE i₂.2.le a)), g ⟨Fin.castLE i₂.2.le a, b⟩) +
        ((∑ b : Fin j₂, g ⟨i₂, Fin.castLE j₂.2.le b⟩) + (k₂ : ℕ)) := by
    have hL :
        (∑ a : Fin i₁, ∑ b : Fin (f (Fin.castLE i₁.2.le a)), g ⟨Fin.castLE i₁.2.le a, b⟩) +
          ((∑ b : Fin j₁, g ⟨i₁, Fin.castLE j₁.2.le b⟩) + (k₁ : ℕ)) = (p : ℕ) := by
      dsimp only [i₁, j₁, k₁]
      rw [← h2, ← h1]
    have hR :
        (∑ a : Fin i₂, ∑ b : Fin (f (Fin.castLE i₂.2.le a)), g ⟨Fin.castLE i₂.2.le a, b⟩) +
          ((∑ b : Fin j₂, g ⟨i₂, Fin.castLE j₂.2.le b⟩) + (k₂ : ℕ)) = (p' : ℕ) := by
      have h3' :
          (∑ u : Fin ij₂, g (finSigmaFinEquiv.symm (Fin.castLE ij₂.2.le u))) + (k₂ : ℕ) =
            (p' : ℕ) := h3.symm
      rw [← hij₂, hpref, Nat.add_assoc] at h3'
      exact h3'
    exact hL.trans (hp_eq.trans hR.symm)
  dsimp only [i₁, j₁, k₁, i₂, j₂, k₂] at hsum_eq ⊢
  have hr₁ : (∑ b : Fin (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).2).1,
        g ⟨(finSigmaFinEquiv.symm p).1,
          Fin.castLE (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).2).1.2.le b⟩) +
      ((finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).2).2 : ℕ) <
      ∑ b : Fin (f (finSigmaFinEquiv.symm p).1), g ⟨(finSigmaFinEquiv.symm p).1, b⟩ := by
    have hbound := fin_sum_lt_total
      (fun b : Fin (f (finSigmaFinEquiv.symm p).1) ↦ g ⟨(finSigmaFinEquiv.symm p).1, b⟩)
      (finSigmaFinEquiv.symm (finSigmaFinEquiv.symm p).2).1
    omega
  have hr₂ : (∑ b : Fin (finSigmaFinEquiv.symm ij₂).2,
        g ⟨(finSigmaFinEquiv.symm ij₂).1,
          Fin.castLE (finSigmaFinEquiv.symm ij₂).2.2.le b⟩) +
      ((finSigmaFinEquiv.symm p').2 : ℕ) <
      ∑ b : Fin (f (finSigmaFinEquiv.symm ij₂).1), g ⟨(finSigmaFinEquiv.symm ij₂).1, b⟩ := by
    have hbound := fin_sum_lt_total
      (fun b : Fin (f (finSigmaFinEquiv.symm ij₂).1) ↦ g ⟨(finSigmaFinEquiv.symm ij₂).1, b⟩)
      (finSigmaFinEquiv.symm ij₂).2
    have hk2 : ((finSigmaFinEquiv.symm p').2 : ℕ) <
        g ⟨(finSigmaFinEquiv.symm ij₂).1, (finSigmaFinEquiv.symm ij₂).2⟩ :=
      (finSigmaFinEquiv.symm p').2.2
    omega
  obtain ⟨hi, hr_eq⟩ :=
    prefix_sum_injective (fun a : Fin s ↦ ∑ b : Fin (f a), g ⟨a, b⟩) hr₁ hr₂ hsum_eq
  obtain ⟨hj, hk⟩ := list_assoc_snd_heq hi hr_eq
  exact ⟨hi, hj, hk⟩

/-- The list monadic container on `ℕ ◁ Fin`, with `ι = 1`, `σ n f = ∑ i : Fin n, f i`, and
`pr = finSigmaFinEquiv.symm`. -/
@[expose]
def listMonadicContainer : MonadicContainer listContainer where
  ι := 1
  σ n f := ∑ i : Fin n, f i
  pr p := finSigmaFinEquiv.symm p
  left_unit_shape s := Fin.sum_univ_one fun _ ↦ s
  left_unit_pos {s} p := by
    refine fin_heq_of_val_eq (Fin.sum_univ_one fun _ ↦ s) ?_
    have h1 := finSigmaFinEquiv_one (finSigmaFinEquiv.symm p)
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  right_unit_shape s := by simp
  right_unit_pos p := by
    refine fin_heq_of_val_eq (by simp) ?_
    have h1 := finSigmaFinEquiv_apply (finSigmaFinEquiv.symm p)
    rw [Equiv.apply_symm_apply] at h1
    have hzero : ((finSigmaFinEquiv.symm p).2 : ℕ) = 0 :=
      Nat.lt_one_iff.mp (finSigmaFinEquiv.symm p).2.2
    have hsum : ∑ _ : Fin (finSigmaFinEquiv.symm p).1, (1 : ℕ) =
        ((finSigmaFinEquiv.symm p).1 : ℕ) := by simp
    omega
  assoc_shape := list_assoc_shape
  assoc_pos_1 p := (list_assoc_decompose p).choose
  assoc_pos_21 p := (list_assoc_decompose p).choose_spec.choose
  assoc_pos_22 p := (list_assoc_decompose p).choose_spec.choose_spec

@[simp]
lemma listMonadicContainer_σ (n : ℕ) (f : Fin n → ℕ) :
    listMonadicContainer.σ n f = ∑ i : Fin n, f i :=
  rfl

/-- The list `Σ`-universe on `ℕ ◁ Fin`, with `Fin 1 ≃ PUnit` and `finSigmaFinEquiv.symm`. -/
def listSigmaUniverse : SigmaUniverse listContainer where
  toMonadicContainer := listMonadicContainer
  un :=
    { toFun _ := .unit
      invFun _ := ⟨0, Nat.zero_lt_one⟩
      left_inv x := Fin.ext (Nat.lt_one_iff.mp x.2).symm
      right_inv _ := rfl }
  prEquiv _ _ := finSigmaFinEquiv.symm
  prEquiv_apply _ := rfl

/-- `listMonadicContainer.pr` satisfies the strict-prefix-sum `max` specification:
its first component `i` is the greatest index `k : Fin n` with strict prefix sum
`∑ a : Fin k, f (Fin.castLE k.2.le a) ≤ p`, and its second component `r` is the remainder
`p - ∑ a : Fin i, f (Fin.castLE i.2.le a)`. -/
theorem listMonadicContainer_pr_prefix_spec (n : ℕ) (f : Fin n → ℕ)
    (p : Fin (listMonadicContainer.σ n f)) :
    let i := (listMonadicContainer.pr p).1
    let r := (listMonadicContainer.pr p).2
    (∑ a : Fin i, f (Fin.castLE i.2.le a)) ≤ (p : ℕ) ∧
      (∀ k : Fin n, (∑ a : Fin k, f (Fin.castLE k.2.le a)) ≤ (p : ℕ) → k ≤ i) ∧
      (r : ℕ) = (p : ℕ) - ∑ a : Fin i, f (Fin.castLE i.2.le a) := by
  intro i r
  have hp : (∑ a : Fin i, f (Fin.castLE i.2.le a)) + (r : ℕ) = (p : ℕ) := by
    have h1 := finSigmaFinEquiv_apply (listMonadicContainer.pr p)
    have h2 : finSigmaFinEquiv (listMonadicContainer.pr p) = p :=
      (@finSigmaFinEquiv n f).apply_symm_apply p
    rw [h2] at h1
    exact h1.symm
  refine ⟨by omega, ?_, by omega⟩
  intro k hk
  by_contra hnot
  have hlt : (i : ℕ) < (k : ℕ) := Fin.not_le.mp hnot
  have hbound := fin_sum_lt_of_lt f hlt
  have hr : (r : ℕ) < f i := r.2
  omega

end ListContainer

/-! ### 2. State monadic container -/

/-- The state monadic container on `(S → S) ◁ (λ_. S)`, with `ι = id`, `σ f g x = g x (f x)`,
and `pr x = ⟨x, f x⟩`. -/
@[expose]
def stateMonadicContainer (S : Type u) : MonadicContainer (stateContainer S) where
  ι := _root_.id
  σ f g x := g x (f x)
  pr {f _} x := ⟨x, f x⟩
  left_unit_shape _ := rfl
  left_unit_pos _ := HEq.rfl
  right_unit_shape _ := rfl
  right_unit_pos _ := HEq.rfl
  assoc_shape _ _ _ := rfl
  assoc_pos_1 _ := rfl
  assoc_pos_21 _ := HEq.rfl
  assoc_pos_22 _ := HEq.rfl

@[simp]
lemma stateMonadicContainer_σ (S : Type u) (f : S → S) (g : S → S → S) (x : S) :
    (stateMonadicContainer S).σ f g x = g x (f x) :=
  rfl

/-! ### 3. Coproduct (exception) monadic container and Sigma-universe -/

/-- The coproduct/exception monadic container on `(⊤ + E) ◁ Tr` (Example `coprod-mcont`). -/
@[expose]
def coprodMonadicContainer (E : Type u) : MonadicContainer (coprodContainer E) where
  ι := .inl .unit
  σ
    | .inl _, f => f .unit
    | .inr e, _ => .inr e
  pr {s _} p :=
    match s with
    | .inl _ => ⟨.unit, p⟩
    | .inr _ => PEmpty.elim p
  left_unit_shape _ := rfl
  left_unit_pos _ := HEq.rfl
  right_unit_shape
    | .inl _ => rfl
    | .inr _ => rfl
  right_unit_pos {s} p :=
    match s with
    | .inl _ => HEq.rfl
    | .inr _ => PEmpty.elim p
  assoc_shape
    | .inl _, _, _ => rfl
    | .inr _, _, _ => rfl
  assoc_pos_1 {s _ _} p :=
    match s with
    | .inl _ => rfl
    | .inr _ => PEmpty.elim p
  assoc_pos_21 {s _ _} p :=
    match s with
    | .inl _ => HEq.rfl
    | .inr _ => PEmpty.elim p
  assoc_pos_22 {s _ _} p :=
    match s with
    | .inl _ => HEq.rfl
    | .inr _ => PEmpty.elim p

@[simp]
lemma coprodMonadicContainer_ι (E : Type u) :
    (coprodMonadicContainer E).ι = .inl .unit :=
  rfl

@[simp]
lemma coprodMonadicContainer_σ_inl (E : Type u) (u : PUnit.{u + 1})
    (f : PUnit.{u + 1} → PUnit.{u + 1} ⊕ E) :
    (coprodMonadicContainer E).σ (.inl u) f = f .unit :=
  rfl

@[simp]
lemma coprodMonadicContainer_σ_inr (E : Type u) (e : E)
    (f : PEmpty.{u + 1} → PUnit.{u + 1} ⊕ E) :
    (coprodMonadicContainer E).σ (.inr e) f = .inr e :=
  rfl

/-- The coproduct/exception `Σ`-universe on `(⊤ + E) ◁ Tr`. -/
def coprodSigmaUniverse (E : Type u) : SigmaUniverse (coprodContainer E) where
  toMonadicContainer := coprodMonadicContainer E
  un := Equiv.refl PUnit.{u + 1}
  prEquiv s _ :=
    match s with
    | .inl _ =>
      { toFun p := ⟨.unit, p⟩
        invFun pq := pq.2
        left_inv _ := rfl
        right_inv | ⟨.unit, _⟩ => rfl }
    | .inr _ =>
      { toFun p := PEmpty.elim p
        invFun pq := PEmpty.elim pq.1
        left_inv p := PEmpty.elim p
        right_inv pq := PEmpty.elim pq.1 }
  prEquiv_apply {s _} p :=
    match s with
    | .inl _ => rfl
    | .inr _ => PEmpty.elim p

/-! ### 4. Writer monadic container and bijection with monoids -/

/-- The writer monadic container on `A ◁ (λ_. ⊤)` induced by a monoid `(A, *, 1)`. -/
@[expose]
def writerMonadicContainer (A : Type u) [Monoid A] : MonadicContainer (constPUnitContainer A) where
  ι := 1
  σ a f := a * f .unit
  pr _ := ⟨.unit, .unit⟩
  left_unit_shape a := one_mul a
  left_unit_pos _ := HEq.rfl
  right_unit_shape a := mul_one a
  right_unit_pos _ := HEq.rfl
  assoc_shape a f g := (mul_assoc a (f .unit) (g ⟨.unit, .unit⟩)).symm
  assoc_pos_1 _ := rfl
  assoc_pos_21 _ := HEq.rfl
  assoc_pos_22 _ := HEq.rfl

/-- Bijection between monadic containers on `A ◁ (λ_. ⊤)` and `Monoid A` structures. -/
@[expose]
def monadicContainerConstPUnitEquivMonoid (A : Type u) :
    MonadicContainer (constPUnitContainer A) ≃ Monoid A where
  toFun M :=
    { mul a b := M.σ a (fun _ ↦ b)
      mul_assoc a b c := (M.assoc_shape a (fun _ ↦ b) (fun _ ↦ c)).symm
      one := M.ι
      one_mul a := M.left_unit_shape a
      mul_one a := M.right_unit_shape a }
  invFun inst := @writerMonadicContainer A inst
  left_inv M := by
    ext s f p
    · rfl
    · congr 1
    · rfl
  right_inv inst := by
    ext a b
    rfl

@[simp]
lemma monadicContainerConstPUnitEquivMonoid_apply (A : Type u)
    (M : MonadicContainer (constPUnitContainer A)) :
    monadicContainerConstPUnitEquivMonoid A M =
      { mul a b := M.σ a (fun _ ↦ b)
        mul_assoc a b c := (M.assoc_shape a (fun _ ↦ b) (fun _ ↦ c)).symm
        one := M.ι
        one_mul a := M.left_unit_shape a
        mul_one a := M.right_unit_shape a } :=
  rfl

@[simp]
lemma monadicContainerConstPUnitEquivMonoid_symm_apply (A : Type u) (inst : Monoid A) :
    (monadicContainerConstPUnitEquivMonoid A).symm inst = @writerMonadicContainer A inst :=
  rfl

/-! ### 5. Reader monadic container -/

/-- The reader monadic container on `⊤ ◁ (λ_. A)` for any type `A`. -/
@[expose]
def readerMonadicContainer (A : Type u) : MonadicContainer (readerContainer A) where
  ι := .unit
  σ _ _ := .unit
  pr a := ⟨a, a⟩
  left_unit_shape _ := rfl
  left_unit_pos _ := HEq.rfl
  right_unit_shape _ := rfl
  right_unit_pos _ := HEq.rfl
  assoc_shape _ _ _ := rfl
  assoc_pos_1 _ := rfl
  assoc_pos_21 _ := HEq.rfl
  assoc_pos_22 _ := HEq.rfl

@[simp]
lemma readerMonadicContainer_ι (A : Type u) :
    (readerMonadicContainer A).ι = .unit :=
  rfl

@[simp]
lemma readerMonadicContainer_σ (A : Type u) (u : PUnit.{u + 1})
    (f : A → PUnit.{u + 1}) :
    (readerMonadicContainer A).σ u f = .unit :=
  rfl

end Papers.arxiv_2503_17191
