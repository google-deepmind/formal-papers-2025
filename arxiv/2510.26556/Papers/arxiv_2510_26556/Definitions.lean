module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claus Kadelka, "On the number of
   non-degenerate canalizing Boolean functions", arXiv:2510.26556 (v1),
   https://arxiv.org/abs/2510.26556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.EssentialVariables
public import PaperLib.Combinatorics.BooleanFunction.Canalizing
public import PaperLib.Combinatorics.BooleanFunction.CanalizingLayers
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Definitions for Kadelka (arXiv:2510.26556v1)

This module formalizes all definitions from Section 2 (`sec:background`) and Section 3 of
Claus Kadelka, *"On the number of non-degenerate canalizing Boolean functions"*
(`arXiv:2510.26556v1`), directly on canonical `PaperLib.Combinatorics.BooleanFunction` carriers:

- **Definition 2.1 (`def:essential`)**: `IsEssentialInput`, proved equivalent to
  `BooleanFunction.IsEssential`.
- **Definition 2.2 (`def:degenerate`)**: `IsNonDegenerate` and `IsDegenerate`, proved equivalent
  to `BooleanFunction.IsNonDegenerate` and `¬ BooleanFunction.IsNonDegenerate`.
- **Definition 2.3 (`def:canalizing`)**: `IsCanalizing` via the piecewise subfunction
  representation $f(x) = b$ if $x_i = a$ and $g(x_{-i}) \not\equiv b$ if $x_i \ne a$, proved
  equivalent to `BooleanFunction.IsCanalizing` (and hence satisfied only by non-constant functions
  and only in essential variables).
- **Definition 2.4 (`def:k_canalizing`, Eq. 2.1 `eq:kcanalizing`)**: `IsKCanalizingWithPerm` and
  `IsKCanalizing` via a variable permutation $\sigma \in \mathcal{S}_n$, canalizing inputs
  $a_1, \dots, a_k$, canalized outputs $b_1, \dots, b_k$, and core subfunction $g$, proved
  equivalent to `BooleanFunction.IsKCanalizing`, together with `canalizingDepth`,
  `numCanalizingLayers`, and `IsNestedCanalizing`.
- **Definitions 3.1 & 3.9 (`def:n`)**: exact cardinalities $N(n)$ (`numBooleanFuns`), $N(n, m)$
  (`numEssentialBooleanFuns`), $N(n, m, k)$ (`numEssentialDepthBooleanFuns`), $C(n, k)$
  (`numDepthBooleanFuns`), $C(n, k, r)$ (`numDepthLayersBooleanFuns`), and $N(n, m, k, r)$
  (`numEssentialDepthLayersBooleanFuns`).
- **Remark 3.8 prevalence and $\log_2$-fold-change ratios**: $P_{\text{canalizing}}(n)$,
  $P_{\text{NCF}}(n)$, $\tilde{P}_{\text{canalizing}}(n)$, $\tilde{P}_{\text{NCF}}(n)$,
  $\Delta_{\text{canalizing}}(n)$, and $\Delta_{\text{NCF}}(n)$.
-/

public section

namespace Papers.arxiv_2510_26556

open BooleanFunction

/-! ### Section 2: Essential Variables, Degeneracy, and Canalization -/

section BackgroundDefinitions

/-- **Definition 2.1 (`def:essential`)**: A Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ is
*essential* in variable $x_i$ ($i \in \mathrm{Fin}\ n$) if there exists $\mathbf{x} \in \{0, 1\}^n$
such that $f(\mathbf{x}) \ne f(\mathbf{x} \oplus e_i)$. -/
@[expose, nolint defsWithUnderscore]
def IsEssentialInput {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) : Prop :=
  ∃ x : Fin n → Bool, f x ≠ f (flipCoord i x)

/-- `IsEssentialInput` coincides definitionally with `BooleanFunction.IsEssential`. -/
@[simp]
lemma isEssentialInput_iff_isEssential {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :
    IsEssentialInput f i ↔ BooleanFunction.IsEssential f i :=
  Iff.rfl

/-- **Definition 2.2 (`def:degenerate`)**: A Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ is
*non-degenerate* if it is essential in all its input variables. -/
@[expose, nolint defsWithUnderscore]
def IsNonDegenerate {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ i : Fin n, IsEssentialInput f i

/-- **Definition 2.2 (`def:degenerate`)**: A Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ is
*degenerate* if it is not non-degenerate (i.e., some variable is non-essential). -/
@[expose, nolint defsWithUnderscore]
def IsDegenerate {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ¬ IsNonDegenerate f

/-- `IsNonDegenerate` coincides definitionally with `BooleanFunction.IsNonDegenerate`. -/
@[simp]
lemma isNonDegenerate_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsNonDegenerate f ↔ BooleanFunction.IsNonDegenerate f :=
  Iff.rfl

/-- **Definition 2.3 (`def:canalizing`)**: A Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ is
*canalizing* if there exist a variable $x_i$, a subfunction $g(x_{-i}) \not\equiv b$, and
$a, b \in \{0, 1\}$ such that $f(x) = b$ when $x_i = a$ and $f(x) = g(x_{-i})$ when $x_i \ne a$. -/
@[expose, nolint defsWithUnderscore]
def IsCanalizing {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ (i : Fin n) (g : ({j : Fin n // j ≠ i} → Bool) → Bool) (a b : Bool),
    g ≠ (fun _ ↦ b) ∧ ∀ x : Fin n → Bool, f x = if x i = a then b else g (fun j ↦ x j.1)

/-- Equivalence between the piecewise subfunction definition `IsCanalizing` (Definition 2.3) and
`BooleanFunction.IsCanalizing`. -/
@[simp]
theorem isCanalizing_iff {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsCanalizing f ↔ BooleanFunction.IsCanalizing f :=
  (isCanalizing_iff_exists_subfun f).symm

/-- Constant Boolean functions are not canalizing (Section 2, paragraph after Definition 2.3). -/
theorem not_isCanalizing_const {n : ℕ} (c : Bool) :
    ¬ IsCanalizing (fun _ : Fin n → Bool ↦ c) := by
  rw [isCanalizing_iff]
  exact BooleanFunction.not_isCanalizing_const c

/-- Every canalizing variable is essential (Section 2, paragraph after Definition 2.3). -/
theorem isEssentialInput_of_isCanalizingVar {n : ℕ} {f : (Fin n → Bool) → Bool} {i : Fin n}
    {a b : Bool} (h : IsCanalizingVar f i a b) :
    IsEssentialInput f i :=
  h.isEssential

/-- **Definition 2.4 (`def:k_canalizing`, Equation 2.1 `eq:kcanalizing`)**: $f : \{0, 1\}^n \to
\{0, 1\}$ is $k$-canalizing with respect to permutation $\sigma \in \mathcal{S}_n$, canalizing
inputs $a_1, \dots, a_k$, canalized outputs $b_1, \dots, b_k$, and core subfunction $g$ on
$n - k$ variables if $k \le n$, $g \not\equiv b_k$ (when $k \ge 1$), $f(x) = b_j$ whenever
$x_{\sigma(m)} \ne a_m$ for all $m < j$ and $x_{\sigma(j)} = a_j$, and $f(x) = g(x_{\sigma(k+1)},
\dots, x_{\sigma(n)})$ whenever $x_{\sigma(j)} \ne a_j$ for all $j \le k$. -/
@[expose, nolint defsWithUnderscore]
def IsKCanalizingWithPerm {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → Bool)
    (σ : Equiv.Perm (Fin n)) (a b : Fin k → Bool) (g : (Fin (n - k) → Bool) → Bool) : Prop :=
  ∃ hk : k ≤ n,
    (∀ hk1 : 1 ≤ k, g ≠ fun _ ↦ b ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩) ∧
    (∀ (x : Fin n → Bool) (j : Fin k),
      (∀ (m : ℕ) (hm : m < j.1),
        x (σ ⟨m, lt_of_lt_of_le hm (le_of_lt (lt_of_lt_of_le j.2 hk))⟩) ≠
          a ⟨m, lt_of_lt_of_le hm (le_of_lt j.2)⟩) →
      x (σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) = a j → f x = b j) ∧
    (∀ x : Fin n → Bool,
      (∀ j : Fin k, x (σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ≠ a j) →
      f x = g (fun m : Fin (n - k) ↦ x (σ ⟨k + m.1, by have := m.2; omega⟩)))

/-- **Definition 2.4 (`def:k_canalizing`)**: $f : \{0, 1\}^n \to \{0, 1\}$ is *$k$-canalizing* if
it is $k$-canalizing with respect to some permutation $\sigma \in \mathcal{S}_n$, canalizing
inputs $a_1, \dots, a_k$, canalized outputs $b_1, \dots, b_k$, and core subfunction $g$. -/
@[expose, nolint defsWithUnderscore]
def IsKCanalizing {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (a b : Fin k → Bool) (g : (Fin (n - k) → Bool) → Bool),
    IsKCanalizingWithPerm k f σ a b g

private def permTailEquiv {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    Fin m ≃ {u : Fin (m + 1) // u ≠ σ 0} where
  toFun j :=
    ⟨σ j.succ, fun h ↦ Fin.succ_ne_zero j (σ.injective h)⟩
  invFun u :=
    (σ.symm u.1).pred fun h0 ↦ u.2 ((Equiv.symm_apply_eq σ).mp h0)
  left_inv j := by
    ext
    simp
  right_inv u := by
    ext
    simp

private def prependCoordEquiv {m : ℕ} (i : Fin (m + 1)) :
    Fin m ≃ {u : Fin (m + 1) // u ≠ i} where
  toFun j := ⟨i.succAbove j, Fin.succAbove_ne i j⟩
  invFun u :=
    if hlt : u.1.1 < i.1 then ⟨u.1.1, by omega⟩
    else ⟨u.1.1 - 1, by
      have := u.1.2
      have : u.1.1 ≠ i.1 := Fin.val_ne_of_ne u.2
      omega⟩
  left_inv j := by
    ext
    dsimp only [Fin.succAbove]
    split_ifs with h1 h2 h2
    · rfl
    · simp only [Fin.lt_def, Fin.val_castSucc] at h1
      omega
    · simp only [Fin.lt_def, Fin.val_castSucc] at h1
      simp only [Fin.val_succ] at h2
      omega
    · simp
  right_inv u := by
    ext
    dsimp only [Fin.succAbove]
    split_ifs with h1 h2 h2
    · rfl
    · simp only [Fin.lt_def, Fin.val_castSucc] at h2
      omega
    · simp only [Fin.lt_def, Fin.val_castSucc] at h2
      omega
    · simp only [Fin.val_succ]
      have hne : u.1.1 ≠ i.1 := Fin.val_ne_of_ne u.2
      omega

private def prependCoordPerm {m : ℕ} (i : Fin (m + 1)) (σ' : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  let e := prependCoordEquiv i
  { toFun := Fin.cases i (fun j ↦ (e (σ' j)).1)
    invFun := fun u ↦ if h : u = i then 0 else (σ'.symm (e.symm ⟨u, h⟩)).succ
    left_inv := fun j ↦ by
      cases j using Fin.cases with
      | zero => simp
      | succ j' =>
        have hne : (e (σ' j')).1 ≠ i := (e (σ' j')).2
        simp only [Fin.cases_succ, hne, ↓reduceDIte]
        congr 1
        have hsymm : e.symm ⟨(e (σ' j')).1, hne⟩ = σ' j' := e.symm_apply_apply (σ' j')
        rw [hsymm, Equiv.symm_apply_apply]
    right_inv := fun u ↦ by
      by_cases hui : u = i
      · simp [hui]
      · simp only [hui, ↓reduceDIte, Fin.cases_succ]
        change (e (σ' (σ'.symm (e.symm ⟨u, hui⟩)))).1 = u
        simp }

/-- Equivalence between the permutation-based $k$-canalizing definition `IsKCanalizing`
(Definition 2.4 / Equation 2.1) and `BooleanFunction.IsKCanalizing`. -/
theorem isKCanalizing_iff :
    ∀ {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → Bool),
      IsKCanalizing k f ↔ BooleanFunction.IsKCanalizing k f
  | n, 0, f => by
    rw [isKCanalizing_zero]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    refine ⟨Equiv.refl (Fin n), Fin.elim0, Fin.elim0, f, Nat.zero_le n, ?_, ?_, ?_⟩
    · intro hk1
      omega
    · intro _ j
      exact Fin.elim0 j
    · intro x _
      congr 1
      ext m
      simp
  | 0, k + 1, f => by
    rw [isKCanalizing_succ]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, _, _, hk, _⟩
      omega
    · rintro ⟨i, _⟩
      exact Fin.elim0 i
  | m + 1, k + 1, f => by
    rw [isKCanalizing_succ]
    constructor
    · rintro ⟨σ, a, b, g, hk, hg, hrows, hcore⟩
      let i : Fin (m + 1) := σ 0
      let a₀ : Bool := a 0
      let b₀ : Bool := b 0
      let e := permTailEquiv σ
      let f' : (Fin m → Bool) → Bool := relabelVars e (restrictVar i (!a₀) f)
      have hsub : IsKCanalizing k f' := by
        refine ⟨Equiv.refl (Fin m), fun j ↦ a j.succ, fun j ↦ b j.succ,
          fun z ↦ g (fun r ↦ z (Fin.cast (Nat.succ_sub_succ_eq_sub m k) r)), by omega, ?_, ?_, ?_⟩
        · intro hk1 hconst
          apply hg (by omega)
          ext z
          have hz := congrFun hconst (fun r ↦ z (Fin.cast (Nat.succ_sub_succ_eq_sub m k).symm r))
          have hidx : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := by
            ext
            simp only
            omega
          simpa [hidx] using hz
        · intro y j hprev hyj
          dsimp only [f']
          rw [relabelVars_def]
          simp only [restrictVar_apply, e]
          refine hrows (extendVar i (!a₀) (fun u ↦ y ((permTailEquiv σ).symm u)))
            j.succ ?_ ?_
          · intro r hr
            cases r with
            | zero =>
              have h0 : (⟨0, lt_of_lt_of_le (Nat.zero_lt_succ j.1)
                  (le_of_lt (lt_of_lt_of_le j.succ.2 hk))⟩ : Fin (m + 1)) = 0 := rfl
              rw [h0]
              change extendVar i (!a₀) _ i ≠ a₀
              rw [extendVar_apply_self]
              cases a₀ <;> decide
            | succ r' =>
              have hr_lt : r' < m := by omega
              have hfin_eq : (⟨r' + 1, lt_of_lt_of_le hr
                  (le_of_lt (lt_of_lt_of_le j.succ.2 hk))⟩ : Fin (m + 1)) =
                  (⟨r', hr_lt⟩ : Fin m).succ := rfl
              have hne : σ (⟨r', hr_lt⟩ : Fin m).succ ≠ i := (permTailEquiv σ ⟨r', hr_lt⟩).2
              rw [hfin_eq, extendVar_apply_ne i (!a₀) _ ⟨_, hne⟩]
              have hsymm : (permTailEquiv σ).symm ⟨_, hne⟩ = ⟨r', hr_lt⟩ :=
                (permTailEquiv σ).symm_apply_apply ⟨r', hr_lt⟩
              rw [hsymm]
              exact hprev r' (Nat.lt_of_succ_lt_succ hr)
          · have hfin_eq : (⟨j.succ.1, lt_of_lt_of_le j.succ.2 hk⟩ : Fin (m + 1)) =
                (⟨j.1, by omega⟩ : Fin m).succ := rfl
            have hne : σ (⟨j.1, by omega⟩ : Fin m).succ ≠ i :=
              (permTailEquiv σ ⟨j.1, by omega⟩).2
            rw [hfin_eq, extendVar_apply_ne i (!a₀) _ ⟨_, hne⟩]
            have hsymm : (permTailEquiv σ).symm ⟨_, hne⟩ = ⟨j.1, by omega⟩ :=
              (permTailEquiv σ).symm_apply_apply ⟨j.1, by omega⟩
            rw [hsymm]
            exact hyj
        · intro y hprev
          dsimp only [f']
          rw [relabelVars_def]
          simp only [restrictVar_apply, e]
          have hcore_y := hcore (extendVar i (!a₀) (fun u ↦ y ((permTailEquiv σ).symm u))) ?_
          · rw [hcore_y]
            congr 1
            funext r
            have hfin_eq : (⟨k + 1 + r.1, by have := r.2; omega⟩ : Fin (m + 1)) =
                (⟨k + r.1, by have := r.2; omega⟩ : Fin m).succ := by
              ext
              simp [Nat.add_right_comm]
            have hne : σ (⟨k + r.1, by have := r.2; omega⟩ : Fin m).succ ≠ i :=
              (permTailEquiv σ ⟨k + r.1, by have := r.2; omega⟩).2
            rw [hfin_eq, extendVar_apply_ne i (!a₀) _ ⟨_, hne⟩]
            have hsymm : (permTailEquiv σ).symm ⟨_, hne⟩ = ⟨k + r.1, by have := r.2; omega⟩ :=
              (permTailEquiv σ).symm_apply_apply ⟨k + r.1, by have := r.2; omega⟩
            rw [hsymm]
            rfl
          · intro j
            cases j using Fin.cases with
            | zero =>
              change extendVar i (!a₀) _ i ≠ a₀
              rw [extendVar_apply_self]
              cases a₀ <;> decide
            | succ j' =>
              have hfin_eq : (⟨j'.succ.1, lt_of_lt_of_le j'.succ.2 hk⟩ : Fin (m + 1)) =
                  (⟨j'.1, by omega⟩ : Fin m).succ := rfl
              have hne : σ (⟨j'.1, by omega⟩ : Fin m).succ ≠ i :=
                (permTailEquiv σ ⟨j'.1, by omega⟩).2
              rw [hfin_eq, extendVar_apply_ne i (!a₀) _ ⟨_, hne⟩]
              have hsymm : (permTailEquiv σ).symm ⟨_, hne⟩ = ⟨j'.1, by omega⟩ :=
                (permTailEquiv σ).symm_apply_apply ⟨j'.1, by omega⟩
              rw [hsymm]
              exact hprev j'
      have hih : BooleanFunction.IsKCanalizing k f' := (isKCanalizing_iff k f').mp hsub
      have hih_res : BooleanFunction.IsKCanalizing k (restrictVar i (!a₀) f) :=
        (isKCanalizing_relabelVars_iff e (restrictVar i (!a₀) f)).mp hih
      refine ⟨i, a₀, b₀, ⟨fun x hxi ↦ ?_, ?_⟩, hih_res⟩
      · exact hrows x 0 (fun _ hm ↦ False.elim (Nat.not_lt_zero _ hm)) hxi
      · cases k with
        | zero =>
          have hne_g : ∃ z : Fin m → Bool, g z ≠ b₀ := by
            by_contra hall
            push Not at hall
            exact hg (le_refl 1) (funext hall)
          obtain ⟨z, hz⟩ := hne_g
          let y : {u : Fin (m + 1) // u ≠ i} → Bool := fun u ↦ z (e.symm u)
          refine ⟨extendVar i (!a₀) y, ?_, ?_⟩
          · rw [extendVar_apply_self]
            cases a₀ <;> decide
          · have hprev : ∀ j : Fin 1,
                extendVar i (!a₀) y (σ ⟨j.1, lt_of_lt_of_le j.2 hk⟩) ≠ a j := by
              intro j
              fin_cases j
              change extendVar i (!a₀) y i ≠ a₀
              rw [extendVar_apply_self]
              cases a₀ <;> decide
            rw [hcore _ hprev]
            convert hz using 2
            ext r
            have hfin_eq : (⟨1 + r.1, by have := r.2; omega⟩ : Fin (m + 1)) = r.succ :=
              Fin.ext (Nat.add_comm 1 r.1)
            have hne : σ ⟨1 + r.1, by have := r.2; omega⟩ ≠ i := by
              rw [hfin_eq]
              exact (e r).2
            rw [extendVar_apply_ne i (!a₀) y ⟨_, hne⟩]
            dsimp only [y]
            have hne' : σ r.succ ≠ i := (e r).2
            have hsymm : e.symm ⟨σ r.succ, hne'⟩ = r := e.symm_apply_apply r
            simp only [hfin_eq, hsymm]
        | succ k' =>
          have hcan_res : BooleanFunction.IsCanalizing (restrictVar i (!a₀) f) :=
            (one_le_canalizingDepth_iff _).mp
              (le_trans (Nat.succ_le_succ (Nat.zero_le _))
                ((isKCanalizing_iff_le_canalizingDepth (k' + 1) _).mp hih_res))
          have hnot_const : restrictVar i (!a₀) f ≠ fun _ ↦ b₀ := fun hconst ↦
            BooleanFunction.not_isCanalizing_const b₀ (hconst ▸ hcan_res)
          have hex_y : ∃ y, restrictVar i (!a₀) f y ≠ b₀ := by
            by_contra hall
            push Not at hall
            exact hnot_const (funext hall)
          obtain ⟨y, hy⟩ := hex_y
          refine ⟨extendVar i (!a₀) y, ?_, hy⟩
          rw [extendVar_apply_self]
          cases a₀ <;> decide
    · rintro ⟨i, a₀, b₀, hiab, hrest⟩
      let e := prependCoordEquiv i
      have hrest' : BooleanFunction.IsKCanalizing k (relabelVars e (restrictVar i (!a₀) f)) :=
        (isKCanalizing_relabelVars_iff e (restrictVar i (!a₀) f)).mpr hrest
      obtain ⟨σ', a', b', g, hk', hg', hrows', hcore'⟩ := (isKCanalizing_iff k _).mpr hrest'
      let σ : Equiv.Perm (Fin (m + 1)) := prependCoordPerm i σ'
      have hσ0 : σ 0 = i := by simp [σ, prependCoordPerm]
      have hσ_succ : ∀ j : Fin m, σ j.succ = (e (σ' j)).1 := fun j ↦ by
        simp [σ, prependCoordPerm, e]
      let a : Fin (k + 1) → Bool := Fin.cases a₀ a'
      let b : Fin (k + 1) → Bool := Fin.cases b₀ b'
      refine ⟨σ, a, b, fun z ↦ g (fun r ↦ z (Fin.cast (Nat.succ_sub_succ_eq_sub m k).symm r)),
        by omega, ?_, ?_, ?_⟩
      · intro _
        cases k with
        | zero =>
          obtain ⟨w, hwi, hw⟩ := hiab.2
          intro hg_eq
          have hwia : w i = !a₀ := by
            cases ha₀ : a₀ <;> cases hwi' : w i <;> simp_all
          have hweq : extendVar i (!a₀) (fun u : {u : Fin (m + 1) // u ≠ i} ↦ w u.1) = w := by
            rw [← hwia, extendVar_restrict]
          have hcore0 := hcore' (fun r : Fin m ↦ w (e r).1) (fun j ↦ Fin.elim0 j)
          rw [relabelVars_def] at hcore0
          simp only [restrictVar_apply] at hcore0
          have hgy : g (fun r : Fin m ↦ w (e (σ' ⟨0 + r.1, by simp⟩)).1) = b₀ := by
            have hz := congrFun hg_eq
              (fun r : Fin (m + 1 - 1) ↦
                w (e (σ' ⟨0 + r.1, by have := r.2; omega⟩)).1)
            simpa [b] using hz
          have hw_sub : extendVar i (!a₀) (fun u : {u : Fin (m + 1) // u ≠ i} ↦
              w (e (e.symm u)).1) = w := by
            convert hweq using 2
            ext u
            simp
          rw [hw_sub] at hcore0
          exact hw (hcore0.trans hgy)
        | succ k' =>
          intro hconst
          apply hg' (Nat.succ_le_succ (Nat.zero_le _))
          ext z
          have hz := congrFun hconst
            (fun r ↦ z (Fin.cast (Nat.succ_sub_succ_eq_sub m (k' + 1)) r))
          simpa [b] using hz
      · intro x j hprev hxj
        cases j using Fin.cases with
        | zero =>
          have h0 : (⟨(0 : Fin (k + 1)).1,
              lt_of_lt_of_le (0 : Fin (k + 1)).2 (by omega)⟩ : Fin (m + 1)) = 0 := rfl
          rw [h0, hσ0] at hxj
          exact hiab.1 x hxj
        | succ j' =>
          have hxi_ne : x i ≠ a₀ := by
            have h0 := hprev 0 (Nat.zero_lt_succ j'.1)
            have hfin0 : (⟨0, lt_of_lt_of_le (Nat.zero_lt_succ j'.1)
                (le_of_lt (lt_of_lt_of_le j'.succ.2 (by omega)))⟩ : Fin (m + 1)) = 0 := rfl
            rw [hfin0, hσ0] at h0
            simpa [a] using h0
          have hxia : x i = !a₀ := by
            cases ha₀ : a₀ <;> cases hxi' : x i <;> simp_all
          have hxeq : extendVar i (!a₀) (fun u : {u : Fin (m + 1) // u ≠ i} ↦ x u.1) = x := by
            rw [← hxia, extendVar_restrict]
          have hrow := hrows' (fun r : Fin m ↦ x (e r).1) j' ?_ ?_
          · rw [relabelVars_def] at hrow
            simp only [restrictVar_apply] at hrow
            have hsub_eq : extendVar i (!a₀) (fun u : {u : Fin (m + 1) // u ≠ i} ↦
                x (e (e.symm u)).1) = x := by
              convert hxeq using 2
              ext u
              simp
            rwa [hsub_eq] at hrow
          · intro r hr
            have hr_lt : r + 1 < j'.1 + 1 := Nat.succ_lt_succ hr
            have hp := hprev (r + 1) hr_lt
            have hfin_eq : (⟨r + 1, lt_of_lt_of_le hr_lt
                (le_of_lt (lt_of_lt_of_le j'.succ.2 (by omega)))⟩ : Fin (m + 1)) =
                (⟨r, by omega⟩ : Fin m).succ := rfl
            rw [hfin_eq, hσ_succ] at hp
            simpa [a] using hp
          · have hfin_eq : (⟨j'.succ.1, lt_of_lt_of_le j'.succ.2 (by omega)⟩ : Fin (m + 1)) =
                (⟨j'.1, by omega⟩ : Fin m).succ := rfl
            rw [hfin_eq, hσ_succ] at hxj
            simpa [a] using hxj
      · intro x hprev
        have hxi_ne : x i ≠ a₀ := by
          have h0 := hprev 0
          have hfin0 : (⟨(0 : Fin (k + 1)).1,
              lt_of_lt_of_le (0 : Fin (k + 1)).2 (by omega)⟩ : Fin (m + 1)) = 0 := rfl
          rw [hfin0, hσ0] at h0
          simpa [a] using h0
        have hxia : x i = !a₀ := by
          cases ha₀ : a₀ <;> cases hxi' : x i <;> simp_all
        have hxeq : extendVar i (!a₀) (fun u : {u : Fin (m + 1) // u ≠ i} ↦ x u.1) = x := by
          rw [← hxia, extendVar_restrict]
        have hc := hcore' (fun r : Fin m ↦ x (e r).1) ?_
        · rw [relabelVars_def] at hc
          simp only [restrictVar_apply] at hc
          have hsub_eq : extendVar i (!a₀) (fun u : {u : Fin (m + 1) // u ≠ i} ↦
              x (e (e.symm u)).1) = x := by
            convert hxeq using 2
            ext u
            simp
          rw [hsub_eq] at hc
          rw [hc]
          congr 1
          funext r
          dsimp only
          have hfin_eq : (⟨k + 1 + (Fin.cast (Nat.succ_sub_succ_eq_sub m k).symm r).1,
              by have := r.2; omega⟩ : Fin (m + 1)) =
              (⟨k + r.1, by have := r.2; omega⟩ : Fin m).succ := by
            ext
            simp [Nat.add_right_comm]
          rw [hfin_eq, hσ_succ]
        · intro j'
          have hp := hprev j'.succ
          have hfin_eq : (⟨j'.succ.1, lt_of_lt_of_le j'.succ.2 (by omega)⟩ : Fin (m + 1)) =
              (⟨j'.1, by omega⟩ : Fin m).succ := rfl
          rw [hfin_eq, hσ_succ] at hp
          simpa [a] using hp

/-- **Definition 2.4 (`def:k_canalizing`)**: The *canalizing depth* of $f : \{0, 1\}^n \to \{0, 1\}$
is the largest $k \le n$ such that $f$ is $k$-canalizing ($0$ when $f$ is not canalizing). -/
@[expose, nolint defsWithUnderscore]
noncomputable def canalizingDepth {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  BooleanFunction.canalizingDepth f

/-- Definitional unfolding of `canalizingDepth`. -/
lemma canalizingDepth_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    canalizingDepth f = BooleanFunction.canalizingDepth f :=
  rfl

/-- A Boolean function $f : \{0, 1\}^n \to \{0, 1\}$ is a *nested canalizing function (NCF)* if
its canalizing depth equals $n$ (Section 1 & Remark 3.8). -/
@[expose, nolint defsWithUnderscore]
def IsNestedCanalizing {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  canalizingDepth f = n

/-- Definitional unfolding of `IsNestedCanalizing`. -/
lemma isNestedCanalizing_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    IsNestedCanalizing f = (canalizingDepth f = n) :=
  rfl

/-- **Remark 2.6 (`rem:layer_output`)**: The number of canalizing layers $r$ of
$f : \{0, 1\}^n \to \{0, 1\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def numCanalizingLayers {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  BooleanFunction.numCanalizingLayers f

/-- Definitional unfolding of `numCanalizingLayers`. -/
lemma numCanalizingLayers_def {n : ℕ} (f : (Fin n → Bool) → Bool) :
    numCanalizingLayers f = BooleanFunction.numCanalizingLayers f :=
  rfl

end BackgroundDefinitions

/-! ### Section 3: Stratification Counts and Prevalence Ratios -/

section EnumerationDefinitions

/-- **Definition 3.1 (`def:n`)**: $N(n)$, the total number of Boolean functions in $n$ inputs. -/
@[expose, nolint defsWithUnderscore] noncomputable def numBooleanFuns (n : ℕ) : ℕ :=
  (Finset.univ : Finset ((Fin n → Bool) → Bool)).card

/-- Definitional unfolding of `numBooleanFuns`. -/
lemma numBooleanFuns_def (n : ℕ) :
    numBooleanFuns n = (Finset.univ : Finset ((Fin n → Bool) → Bool)).card :=
  rfl

/-- **Definition 3.1 (`def:n`)**: $N(n, m)$, the number of Boolean functions in $n$ inputs with
$m$ essential inputs. -/
@[expose, nolint defsWithUnderscore]
noncomputable def numEssentialBooleanFuns (n m : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦ numEssentialVars f = m).card

/-- Definitional unfolding of `numEssentialBooleanFuns`. -/
lemma numEssentialBooleanFuns_def (n m : ℕ) :
    numEssentialBooleanFuns n m =
      (by
        classical
        exact (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦ numEssentialVars f = m).card) :=
  rfl

/-- **Definition 3.1 (`def:n`)**: $N(n, m, k)$, the number of Boolean functions in $n$ inputs with
$m$ essential inputs and canalizing depth $k$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def numEssentialDepthBooleanFuns (n m k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
    numEssentialVars f = m ∧ BooleanFunction.canalizingDepth f = k).card

/-- Definitional unfolding of `numEssentialDepthBooleanFuns`. -/
lemma numEssentialDepthBooleanFuns_def (n m k : ℕ) :
    numEssentialDepthBooleanFuns n m k =
      (by
        classical
        exact (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
          numEssentialVars f = m ∧ BooleanFunction.canalizingDepth f = k).card) :=
  rfl

/-- **Definition 3.1 (`def:n`)**: $C(n, k)$, the number of Boolean functions in $n$ inputs with
canalizing depth $k$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def numDepthBooleanFuns (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
    BooleanFunction.canalizingDepth f = k).card

/-- Definitional unfolding of `numDepthBooleanFuns`. -/
lemma numDepthBooleanFuns_def (n k : ℕ) :
    numDepthBooleanFuns n k =
      (by
        classical
        exact (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
          BooleanFunction.canalizingDepth f = k).card) :=
  rfl

/-- **Definition 3.9**: $C(n, k, r)$, the number of Boolean functions in $n$ inputs with
canalizing depth $k$ and $r$ canalizing layers. -/
@[expose, nolint defsWithUnderscore]
noncomputable def numDepthLayersBooleanFuns (n k r : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
    BooleanFunction.canalizingDepth f = k ∧ BooleanFunction.numCanalizingLayers f = r).card

/-- Definitional unfolding of `numDepthLayersBooleanFuns`. -/
lemma numDepthLayersBooleanFuns_def (n k r : ℕ) :
    numDepthLayersBooleanFuns n k r =
      (by
        classical
        exact (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
          BooleanFunction.canalizingDepth f = k ∧
            BooleanFunction.numCanalizingLayers f = r).card) :=
  rfl

/-- **Definition 3.9**: $N(n, m, k, r)$, the number of Boolean functions in $n$ inputs with $m$
essential inputs, canalizing depth $k$, and $r$ canalizing layers. -/
@[expose, nolint defsWithUnderscore]
noncomputable def numEssentialDepthLayersBooleanFuns (n m k r : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
    numEssentialVars f = m ∧ BooleanFunction.canalizingDepth f = k ∧
      BooleanFunction.numCanalizingLayers f = r).card

/-- Definitional unfolding of `numEssentialDepthLayersBooleanFuns`. -/
lemma numEssentialDepthLayersBooleanFuns_def (n m k r : ℕ) :
    numEssentialDepthLayersBooleanFuns n m k r =
      (by
        classical
        exact (Finset.univ.filter fun f : (Fin n → Bool) → Bool ↦
          numEssentialVars f = m ∧ BooleanFunction.canalizingDepth f = k ∧
            BooleanFunction.numCanalizingLayers f = r).card) :=
  rfl

/-- **Remark 3.8**: $P_{\text{canalizing}}(n) := \frac{\sum_{k=1}^n N(n, n, k)}{N(n, n)}$, the
prevalence of canalizing functions among non-degenerate $n$-input Boolean functions. -/
@[expose, nolint defsWithUnderscore] noncomputable def prevalenceCanalizing (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, (numEssentialDepthBooleanFuns n n k : ℝ)) /
    (numEssentialBooleanFuns n n : ℝ)

/-- Definitional unfolding of `prevalenceCanalizing`. -/
lemma prevalenceCanalizing_def (n : ℕ) :
    prevalenceCanalizing n =
      (∑ k ∈ Finset.Icc 1 n, (numEssentialDepthBooleanFuns n n k : ℝ)) /
        (numEssentialBooleanFuns n n : ℝ) :=
  rfl

/-- **Remark 3.8**: $P_{\text{NCF}}(n) := \frac{N(n, n, n)}{N(n, n)}$, the prevalence of nested
canalizing functions among non-degenerate $n$-input Boolean functions. -/
@[expose, nolint defsWithUnderscore] noncomputable def prevalenceNCF (n : ℕ) : ℝ :=
  (numEssentialDepthBooleanFuns n n n : ℝ) / (numEssentialBooleanFuns n n : ℝ)

/-- Definitional unfolding of `prevalenceNCF`. -/
lemma prevalenceNCF_def (n : ℕ) :
    prevalenceNCF n =
      (numEssentialDepthBooleanFuns n n n : ℝ) / (numEssentialBooleanFuns n n : ℝ) :=
  rfl

/-- **Remark 3.8**: $\tilde{P}_{\text{canalizing}}(n) := \frac{\sum_{k=1}^n C(n, k)}{N(n)}$, the
prevalence of canalizing functions among all $n$-input Boolean functions. -/
@[expose, nolint defsWithUnderscore] noncomputable def naivePrevalenceCanalizing (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, (numDepthBooleanFuns n k : ℝ)) / (numBooleanFuns n : ℝ)

/-- Definitional unfolding of `naivePrevalenceCanalizing`. -/
lemma naivePrevalenceCanalizing_def (n : ℕ) :
    naivePrevalenceCanalizing n =
      (∑ k ∈ Finset.Icc 1 n, (numDepthBooleanFuns n k : ℝ)) / (numBooleanFuns n : ℝ) :=
  rfl

/-- **Remark 3.8**: $\tilde{P}_{\text{NCF}}(n) := \frac{C(n, n)}{N(n)}$, the prevalence of nested
canalizing functions among all $n$-input Boolean functions. -/
@[expose, nolint defsWithUnderscore] noncomputable def naivePrevalenceNCF (n : ℕ) : ℝ :=
  (numDepthBooleanFuns n n : ℝ) / (numBooleanFuns n : ℝ)

/-- Definitional unfolding of `naivePrevalenceNCF`. -/
lemma naivePrevalenceNCF_def (n : ℕ) :
    naivePrevalenceNCF n = (numDepthBooleanFuns n n : ℝ) / (numBooleanFuns n : ℝ) :=
  rfl

/-- **Remark 3.8**: $\Delta_{\text{canalizing}}(n) :=
\log_2(\tilde{P}_{\text{canalizing}}(n) / P_{\text{canalizing}}(n))$, the $\log_2$-fold change
quantifying the bias when degeneracy is ignored. -/
@[expose, nolint defsWithUnderscore] noncomputable def log2FoldChangeCanalizing (n : ℕ) : ℝ :=
  Real.logb 2 (naivePrevalenceCanalizing n / prevalenceCanalizing n)

/-- Definitional unfolding of `log2FoldChangeCanalizing`. -/
lemma log2FoldChangeCanalizing_def (n : ℕ) :
    log2FoldChangeCanalizing n =
      Real.logb 2 (naivePrevalenceCanalizing n / prevalenceCanalizing n) :=
  rfl

/-- **Remark 3.8**: $\Delta_{\text{NCF}}(n) :=
\log_2(\tilde{P}_{\text{NCF}}(n) / P_{\text{NCF}}(n))$, the $\log_2$-fold change quantifying the
bias for nested canalizing functions when degeneracy is ignored. -/
@[expose, nolint defsWithUnderscore] noncomputable def log2FoldChangeNCF (n : ℕ) : ℝ :=
  Real.logb 2 (naivePrevalenceNCF n / prevalenceNCF n)

/-- Definitional unfolding of `log2FoldChangeNCF`. -/
lemma log2FoldChangeNCF_def (n : ℕ) :
    log2FoldChangeNCF n = Real.logb 2 (naivePrevalenceNCF n / prevalenceNCF n) :=
  rfl

end EnumerationDefinitions

end Papers.arxiv_2510_26556
