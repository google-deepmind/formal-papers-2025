module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka, "A non-sequential
   arithmetical theory with pairing", arXiv:2509.15191 (v1), https://arxiv.org/abs/2509.15191v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15191.ExtensionLemma
public import Papers.arxiv_2509_15191.TreeTheoryInterp
public import PaperLib.ModelTheory.BackAndForth.RelationalBridge

/-!
# Proof of Theorem 2 and Non-Sequentiality Corollaries

This module formalizes Section 5 (`cantor_robinson.tex`, lines 3630–3896) and the main results
of Section 2 (`cantor_robinson.tex`, lines 420–598) of Juvenal Murwanashyaka,
*"A non-sequential arithmetical theory with pairing"* (`arXiv:2509.15191v1`):

1. **Growth function $\rho_n$ and Counting Lemma** (`cantor_robinson.tex`, lines 3637–3670,
   Lemma 15): `rho` and `counting_lemma`.
2. **Row-swap automorphism $\tau$ on $\mathcal{M}$** (`cantor_robinson.tex`, lines 3732–3760):
   `swapRowTSet`, `swapRowEquiv`, handling the standard case $w \in \mathbb{N}$.
3. **Finite-round Ehrenfeucht–Fraïssé strategy on `robinsonLang.GraphExpanded MModel`**
   (`cantor_robinson.tex`, lines 3768–3895): bridges `partialEmbedding_of_good_ltEmbedding` to
   `TauCeti.SameAtomicType` on `robinsonLang.graphLanguage`, constructs the $n$-round
   `TauCeti.EFStrategy` via `firstExtensionLemma_of_isLTIsoOn`, and deduces
   `robinsonLang.UnnestedBoundedRankEquiv n ![w, a] ![w, b]` via
   `FirstOrder.Language.nonempty_efStrategy_graphExpanded_iff_unnestedBoundedRankEquiv`.
4. **Theorem 2** (`cantor_robinson.tex`, lines 420–428):
   `qThetaTheory_has_model_unnestedBoundedRankEquiv` and `mModel_unnestedBoundedRankEquiv`.
5. **Corollary 3** (`cantor_robinson.tex`, lines 434–521):
   `not_isVaughtTheory_qThetaTheory` and `not_isSequentialDirect_qThetaTheory`.
6. **Tree-theory Corollary (Corollary 4)** (`cantor_robinson.tex`, lines 572–598):
   `not_isVaughtTheory_treeTheory` and `not_isSequentialDirect_treeTheory`.

All proofs in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_15191

open FirstOrder FirstOrder.Language
open scoped FirstOrder

/-! ### Growth function $\rho_n$ and Counting Lemma (`cantor_robinson.tex`, lines 3637–3670) -/

/-- Recursive growth function $\rho_n : \mathbb{N} \to \mathbb{N}$ (`cantor_robinson.tex`,
lines 3638–3641): $\rho_n(0) = 0$ and $\rho_n(k+1) = 2(n+2)(\rho_n(k)+1) 2^{\rho_n(k)+2}$. -/
def rho (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * (n + 2) * (rho n k + 1) * 2 ^ (rho n k + 2)

@[simp]
theorem rho_zero (n : ℕ) : rho n 0 = 0 := by rfl

theorem rho_succ (n k : ℕ) :
    rho n (k + 1) = 2 * (n + 2) * (rho n k + 1) * 2 ^ (rho n k + 2) := by rfl

private theorem rho_step_bound (n k : ℕ) :
    2 * (n + 2) * (2 ^ (rho n k + 2) - 1) + (rho n k + 1) ≤ rho n (k + 1) := by
  rw [rho_succ]
  set r := rho n k
  have hpow : 1 ≤ 2 ^ (r + 2) := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ 2 ^ (r + 2) := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsub : 2 * (n + 2) * (2 ^ (r + 2) - 1) = 2 * (n + 2) * 2 ^ (r + 2) - 2 * (n + 2) := by
    simpa [Nat.mul_one] using Nat.mul_sub_left_distrib (2 * (n + 2)) (2 ^ (r + 2)) 1
  have hge : 2 * (n + 2) ≤ 2 * (n + 2) * 2 ^ (r + 2) := Nat.le_mul_of_pos_right _ (by omega)
  zify [hpow, hge] at hsub ⊢
  nlinarith

/-- Counting Lemma (`cantor_robinson.tex`, lines 3646–3670): for any finite $X \subseteq \mathbb{T}$
with $|X| \le n + 2$ and every $k \in \mathbb{N}$,
$2 |\mathcal{V}_{\rho_n(k)+1}(X)| \le \rho_n(k+1) - \rho_n(k) - 1$. -/
theorem counting_lemma {n : ℕ} (k : ℕ) {X : Set ↥TSet} (hX : X.Finite)
    (hcard : X.ncard ≤ n + 2) :
    2 * (vSet (rho n k + 1) X).ncard ≤ rho n (k + 1) - rho n k - 1 := by
  have h1 : (vSet (rho n k + 1) X).ncard ≤ X.ncard * (2 ^ (rho n k + 2) - 1) := by
    rw [Nat.mul_comm]
    simpa [Nat.add_assoc] using ncard_vSet_le (rho n k + 1) hX
  have h2 : 2 * (vSet (rho n k + 1) X).ncard ≤ 2 * (n + 2) * (2 ^ (rho n k + 2) - 1) := by
    calc
      2 * (vSet (rho n k + 1) X).ncard ≤ 2 * (X.ncard * (2 ^ (rho n k + 2) - 1)) :=
        Nat.mul_le_mul_left 2 h1
      _ = 2 * X.ncard * (2 ^ (rho n k + 2) - 1) := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2 * (n + 2) * (2 ^ (rho n k + 2) - 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hcard)
  have h3 := rho_step_bound n k
  omega

theorem rho_lt_succ (n k : ℕ) : rho n k + 1 < rho n (k + 1) := by
  have h := rho_step_bound n k
  have h4 : 4 ≤ 2 ^ (rho n k + 2) := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (rho n k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 0 < 2 * (n + 2) * (2 ^ (rho n k + 2) - 1) := Nat.mul_pos (by omega) (by omega)
  omega

theorem rho_le_succ (n k : ℕ) : rho n k ≤ rho n (k + 1) :=
  le_of_lt (Nat.lt_of_succ_lt (rho_lt_succ n k))

theorem one_le_rho_succ (n k : ℕ) : 1 ≤ rho n (k + 1) := by
  have := rho_lt_succ n k; omega

/-- Cardinality bound used in Case 2 of Theorem 2 (`cantor_robinson.tex`, line 3772):
$|\mathcal{V}_{\rho_n(n)+1}(\{w\})| + 1 < \rho_n(n+1)$. -/
theorem ncard_vSet_singleton_lt_rho_succ (n : ℕ) (w : ↥TSet) :
    (vSet (rho n n + 1) ({w} : Set ↥TSet)).ncard + 1 < rho n (n + 1) := by
  have hc := counting_lemma (n := n) n (Set.finite_singleton w) (by simp)
  have hpos : 0 < (vSet (rho n n + 1) ({w} : Set ↥TSet)).ncard :=
    (Set.ncard_pos (vSet_finite _ (Set.finite_singleton w))).mpr ⟨w, subset_vSet _ _ rfl⟩
  omega

/-! ### Row-swap automorphism $\tau$ on $\mathcal{M}$ (`cantor_robinson.tex`, lines 3732–3760) -/

/-- Index transposition swapping `1` and `p` and fixing all other natural numbers. -/
def swapIdx (p : ℕ) (n : ℕ) : ℕ :=
  if n = 1 then p else if n = p then 1 else n

theorem swapIdx_involutive (p : ℕ) (n : ℕ) : swapIdx p (swapIdx p n) = n := by
  unfold swapIdx
  by_cases h1 : n = 1
  · subst h1; by_cases hp : p = 1 <;> simp [hp]
  · by_cases hp : n = p
    · subst hp; simp [h1]
    · simp [h1, hp]

theorem swapIdx_zero {p : ℕ} (hp : 1 < p) : swapIdx p 0 = 0 := by
  unfold swapIdx; simp [show (0 : ℕ) ≠ p by omega]

theorem swapIdx_one (p : ℕ) : swapIdx p 1 = p := by
  unfold swapIdx; simp

private theorem exists_swapRow_on_TStage (p : ℕ) :
    ∀ k : ℕ, ∃ f : ↥TSet → ↥TSet,
      (∀ (n : ℕ) (m : ℤ), f ⟨dConst n m, dConst_mem_TSet n m⟩ =
        ⟨dConst (swapIdx p n) m, dConst_mem_TSet _ m⟩) ∧
      (∀ g₀ g₁ : ↥TSet, bPair g₀.1 g₁.1 ∈ TStage k →
        (f ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩).1 = bPair (f g₀).1 (f g₁).1) ∧
      (∀ (m : ℤ) (v : ↥TSet), rMap m v.1 ∈ TStage k →
        (f ⟨rMap m v.1, rMap_mem_TSet m v.2⟩).1 = rMap m (f v).1) := by
  classical
  intro k
  induction k with
  | zero =>
    let f₀ : ↥TSet → ↥TSet := fun w ↦
      if h : ∃ (n : ℕ) (m : ℤ), w.1 = dConst n m then
        ⟨dConst (swapIdx p h.choose) h.choose_spec.choose, dConst_mem_TSet _ _⟩
      else w
    refine ⟨f₀, fun n m ↦ ?_, fun g₀ g₁ hmem ↦ ?_, fun m v hmem ↦ ?_⟩
    · have hex : ∃ (n' : ℕ) (m' : ℤ),
          (⟨dConst n m, dConst_mem_TSet n m⟩ : ↥TSet).1 = dConst n' m' := ⟨n, m, rfl⟩
      simp only [f₀, hex, ↓reduceDIte]
      have hspec := hex.choose_spec.choose_spec
      rw [dConst_inj] at hspec
      apply Subtype.ext
      change dConst (swapIdx p hex.choose) hex.choose_spec.choose = dConst (swapIdx p n) m
      rw [← hspec.2, ← hspec.1]
    · rcases mem_TStage_zero.mp hmem with ⟨n, m, heq⟩
      exact absurd heq (bPair_ne_dConst _ _ _ _)
    · rcases mem_TStage_zero.mp hmem with ⟨n, r, heq⟩
      exact absurd heq (rMap_ne_dConst _ _ _ _)
  | succ k ih =>
    rcases ih with ⟨f, hf_d, hf_bp, hf_rm⟩
    let f' : ↥TSet → ↥TSet := fun w ↦
      if w.1 ∈ TStage k then f w
      else if hrm : ∃ (m : ℤ) (v : ↥TSet), v.1 ∈ TStage k ∧ w.1 = rMap m v.1 then
        ⟨rMap hrm.choose (f hrm.choose_spec.choose).1,
          rMap_mem_TSet hrm.choose (f hrm.choose_spec.choose).2⟩
      else if hbp : ∃ (g₀ g₁ : ↥TSet), g₀.1 ∈ TStage k ∧ g₁.1 ∈ TStage k ∧
          w.1 = bPair g₀.1 g₁.1 then
        ⟨bPair (f hbp.choose).1 (f hbp.choose_spec.choose).1,
          bPair_mem_TSet (f hbp.choose).2 (f hbp.choose_spec.choose).2⟩
      else w
    have hf'_old : ∀ {w : ↥TSet}, w.1 ∈ TStage k → f' w = f w := fun hw ↦ by
      simp only [f', hw, ↓reduceIte]
    have hf'_d : ∀ (n : ℕ) (m : ℤ), f' ⟨dConst n m, dConst_mem_TSet n m⟩ =
        ⟨dConst (swapIdx p n) m, dConst_mem_TSet _ m⟩ := fun n m ↦ by
      rw [hf'_old (TStage_mono (Nat.zero_le k) (mem_TStage_zero.mpr ⟨n, m, rfl⟩)), hf_d]
    have hf'_rm_step : ∀ (m : ℤ) (v : ↥TSet), v.1 ∈ TStage k →
        (f' ⟨rMap m v.1, rMap_mem_TSet m v.2⟩).1 = rMap m (f' v).1 := by
      intro m v hv
      rw [hf'_old hv]
      by_cases hold : rMap m v.1 ∈ TStage k
      · rw [hf'_old hold, hf_rm m v hold]
      · have hex : ∃ (m' : ℤ) (v' : ↥TSet), v'.1 ∈ TStage k ∧
            (⟨rMap m v.1, rMap_mem_TSet m v.2⟩ : ↥TSet).1 = rMap m' v'.1 := ⟨m, v, hv, rfl⟩
        simp only [f', hold, ↓reduceIte, hex, ↓reduceDIte]
        have hspec : rMap m v.1 = rMap hex.choose hex.choose_spec.choose.1 :=
          hex.choose_spec.choose_spec.2
        by_cases hm : m = hex.choose
        · have hspec' : rMap m v.1 = rMap m hex.choose_spec.choose.1 :=
            hspec.trans (congrArg (fun r ↦ rMap r hex.choose_spec.choose.1) hm.symm)
          have hv_eq : v = hex.choose_spec.choose := Subtype.ext (rMap_inj.mp hspec')
          exact congrArg₂ rMap hm.symm (congrArg (fun x : ↥TSet ↦ (f x).1) hv_eq.symm)
        · exact absurd hspec (rMap_ne_rMap hm _ _)
    have hf'_bp_step : ∀ (g₀ g₁ : ↥TSet), bPair g₀.1 g₁.1 ∈ TStage (k + 1) →
        (f' ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩).1 = bPair (f' g₀).1 (f' g₁).1 := by
      intro g₀ g₁ hmem
      rcases mem_TStage_succ.mp hmem with hold | ⟨w, hw, v, hv, hpair⟩ | ⟨m, v, hv, hrm⟩
      · have hch := bPair_mem_TStage_elim hold
        rw [hf'_old hold, hf'_old hch.2.1, hf'_old (TStage_mono (Nat.sub_le k 1) hch.2.2),
          hf_bp g₀ g₁ hold]
      · rw [bPair_inj] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        rw [hf'_old hw, hf'_old hv]
        by_cases hold : bPair g₀.1 g₁.1 ∈ TStage k
        · rw [hf'_old hold, hf_bp g₀ g₁ hold]
        · by_cases hrm : ∃ (m : ℤ) (u : ↥TSet), u.1 ∈ TStage k ∧
              (⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ : ↥TSet).1 = rMap m u.1
          · rcases hrm with ⟨m, u, hu, hru⟩
            have hru' : bPair g₀.1 g₁.1 = bPair (rMap (m - 1) u.1) u.1 :=
              hru.trans (rMap_eq_bPair m u.1)
            rw [bPair_inj] at hru'
            have hg₁u : g₁ = u := Subtype.ext hru'.2
            subst hg₁u
            have hg₀_rm : rMap (m - 1) g₁.1 ∈ TStage k := hru'.1 ▸ hw
            have hfg₀ : (f g₀).1 = rMap (m - 1) (f g₁).1 := by
              have : g₀ = ⟨rMap (m - 1) g₁.1, rMap_mem_TSet (m - 1) g₁.2⟩ := Subtype.ext hru'.1
              rw [this, hf_rm (m - 1) g₁ hg₀_rm]
            have hf'_eq : (f' ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩).1 =
                rMap m (f' g₁).1 := by
              have : (⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ : ↥TSet) =
                  ⟨rMap m g₁.1, rMap_mem_TSet m g₁.2⟩ := Subtype.ext hru
              rw [this, hf'_rm_step m g₁ hu]
            rw [hf'_eq, hf'_old hu, rMap_eq_bPair, ← hfg₀]
          · have hex : ∃ (u₀ u₁ : ↥TSet), u₀.1 ∈ TStage k ∧ u₁.1 ∈ TStage k ∧
                (⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ : ↥TSet).1 = bPair u₀.1 u₁.1 :=
              ⟨g₀, g₁, hw, hv, rfl⟩
            simp only [f', hold, ↓reduceIte, hrm, ↓reduceDIte, hex]
            have hspec := hex.choose_spec.choose_spec.2.2
            rw [bPair_inj] at hspec
            have h0 : hex.choose = g₀ := Subtype.ext hspec.1.symm
            have h1 : hex.choose_spec.choose = g₁ := Subtype.ext hspec.2.symm
            exact congrArg₂ bPair (congrArg (fun x : ↥TSet ↦ (f x).1) h0)
              (congrArg (fun x : ↥TSet ↦ (f x).1) h1)
      · rw [rMap_eq_bPair, bPair_inj] at hrm
        have hg₁v : g₁.1 ∈ TStage k := hrm.2 ▸ hv
        have hg₀_val : g₀.1 = rMap (m - 1) g₁.1 := hrm.1.trans (congrArg (rMap (m - 1)) hrm.2.symm)
        have hg₀_eq : g₀ = ⟨rMap (m - 1) g₁.1, rMap_mem_TSet (m - 1) g₁.2⟩ := Subtype.ext hg₀_val
        have hrm1 : (f' g₀).1 = rMap (m - 1) (f' g₁).1 := by
          rw [hg₀_eq]; exact hf'_rm_step (m - 1) g₁ hg₁v
        have hrm0 : (f' ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩).1 = rMap m (f' g₁).1 := by
          have : (⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ : ↥TSet) =
              ⟨rMap m g₁.1, rMap_mem_TSet m g₁.2⟩ :=
            Subtype.ext ((congrArg (fun x ↦ bPair x g₁.1) hg₀_val).trans
              (rMap_eq_bPair m g₁.1).symm)
          rw [this]; exact hf'_rm_step m g₁ hg₁v
        rw [hrm0, rMap_eq_bPair, ← hrm1]
    have hf'_rm_all : ∀ (m : ℤ) (v : ↥TSet), rMap m v.1 ∈ TStage (k + 1) →
        (f' ⟨rMap m v.1, rMap_mem_TSet m v.2⟩).1 = rMap m (f' v).1 := by
      intro m v hmem
      rcases mem_TStage_succ.mp hmem with hold | ⟨w, hw, u, hu, hpair⟩ | ⟨m', u, hu, hrm⟩
      · have hch := bPair_mem_TStage_elim (rMap_eq_bPair m v.1 ▸ hold)
        rw [hf'_old hold, hf'_old (TStage_mono (Nat.sub_le k 1) hch.2.2), hf_rm m v hold]
      · rw [rMap_eq_bPair, bPair_inj] at hpair
        exact hf'_rm_step m v (hpair.2 ▸ hu)
      · by_cases hm : m = m'
        · rw [hm, rMap_inj] at hrm
          exact hf'_rm_step m v (hrm ▸ hu)
        · exact absurd hrm (rMap_ne_rMap hm _ _)
    exact ⟨f', hf'_d, hf'_bp_step, hf'_rm_all⟩

private theorem swapRow_on_TStage_unique (p : ℕ) {k : ℕ} {f g : ↥TSet → ↥TSet}
    (hf_d : ∀ (n : ℕ) (m : ℤ), f ⟨dConst n m, dConst_mem_TSet n m⟩ =
      ⟨dConst (swapIdx p n) m, dConst_mem_TSet _ m⟩)
    (hf_bp : ∀ g₀ g₁ : ↥TSet, bPair g₀.1 g₁.1 ∈ TStage k →
      (f ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩).1 = bPair (f g₀).1 (f g₁).1)
    (hf_rm : ∀ (m : ℤ) (v : ↥TSet), rMap m v.1 ∈ TStage k →
      (f ⟨rMap m v.1, rMap_mem_TSet m v.2⟩).1 = rMap m (f v).1)
    (hg_d : ∀ (n : ℕ) (m : ℤ), g ⟨dConst n m, dConst_mem_TSet n m⟩ =
      ⟨dConst (swapIdx p n) m, dConst_mem_TSet _ m⟩)
    (hg_bp : ∀ g₀ g₁ : ↥TSet, bPair g₀.1 g₁.1 ∈ TStage k →
      (g ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩).1 = bPair (g g₀).1 (g g₁).1)
    (hg_rm : ∀ (m : ℤ) (v : ↥TSet), rMap m v.1 ∈ TStage k →
      (g ⟨rMap m v.1, rMap_mem_TSet m v.2⟩).1 = rMap m (g v).1) :
    ∀ {j : ℕ}, j ≤ k → ∀ w : ↥TSet, w.1 ∈ TStage j → f w = g w := by
  intro j
  induction j with
  | zero =>
    intro _ w hw
    rcases mem_TStage_zero.mp hw with ⟨n, m, heq⟩
    have hw_eq : w = ⟨dConst n m, dConst_mem_TSet n m⟩ := Subtype.ext heq
    rw [hw_eq, hf_d, hg_d]
  | succ j ih =>
    intro hjk w hw
    rcases mem_TStage_succ.mp hw with hj | ⟨u, hu, v, hv, heq⟩ | ⟨m, v, hv, heq⟩
    · exact ih (Nat.le_of_succ_le hjk) w hj
    · have hw_eq : w = ⟨bPair u v, bPair_mem_TSet (TStage_subset_TSet j hu)
          (TStage_subset_TSet j hv)⟩ := Subtype.ext heq
      rw [hw_eq]
      apply Subtype.ext
      have hmemk : bPair u v ∈ TStage k := TStage_mono hjk (heq ▸ hw)
      rw [hf_bp ⟨u, TStage_subset_TSet j hu⟩ ⟨v, TStage_subset_TSet j hv⟩ hmemk,
        hg_bp ⟨u, TStage_subset_TSet j hu⟩ ⟨v, TStage_subset_TSet j hv⟩ hmemk,
        ih (Nat.le_of_succ_le hjk) ⟨u, _⟩ hu, ih (Nat.le_of_succ_le hjk) ⟨v, _⟩ hv]
    · have hw_eq : w = ⟨rMap m v, rMap_mem_TSet m (TStage_subset_TSet j hv)⟩ := Subtype.ext heq
      rw [hw_eq]
      apply Subtype.ext
      have hmemk : rMap m v ∈ TStage k := TStage_mono hjk (heq ▸ hw)
      rw [hf_rm m ⟨v, TStage_subset_TSet j hv⟩ hmemk,
        hg_rm m ⟨v, TStage_subset_TSet j hv⟩ hmemk,
        ih (Nat.le_of_succ_le hjk) ⟨v, _⟩ hv]

/-- The row-swap involution $\tau_p : \mathbb{T} \to \mathbb{T}$ (`cantor_robinson.tex`,
lines 3739–3753) fixing $\mathsf{d}^m_n$ for $n \notin \{1, p\}$, swapping
$\mathsf{d}^m_1 \leftrightarrow \mathsf{d}^m_p$, and commuting with `bPair` and `rMap`. -/
noncomputable def swapRowTSet (p : ℕ) (w : ↥TSet) : ↥TSet :=
  (exists_swapRow_on_TStage p (tRank w)).choose w

private theorem swapRowTSet_eq_stage (p : ℕ) {k : ℕ} {f : ↥TSet → ↥TSet}
    (hf_d : ∀ (n : ℕ) (m : ℤ), f ⟨dConst n m, dConst_mem_TSet n m⟩ =
      ⟨dConst (swapIdx p n) m, dConst_mem_TSet _ m⟩)
    (hf_bp : ∀ g₀ g₁ : ↥TSet, bPair g₀.1 g₁.1 ∈ TStage k →
      (f ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩).1 = bPair (f g₀).1 (f g₁).1)
    (hf_rm : ∀ (m : ℤ) (v : ↥TSet), rMap m v.1 ∈ TStage k →
      (f ⟨rMap m v.1, rMap_mem_TSet m v.2⟩).1 = rMap m (f v).1)
    {w : ↥TSet} (hw : w.1 ∈ TStage k) :
    swapRowTSet p w = f w := by
  let hspec := (exists_swapRow_on_TStage p (tRank w)).choose_spec
  have hrk : tRank w ≤ k := tRank_le_of_mem_TStage hw
  exact swapRow_on_TStage_unique p hspec.1 hspec.2.1 hspec.2.2
    hf_d (fun g₀ g₁ hm ↦ hf_bp g₀ g₁ (TStage_mono hrk hm))
    (fun m v hm ↦ hf_rm m v (TStage_mono hrk hm)) le_rfl w (mem_TStage_tRank w)

theorem swapRowTSet_dConst (p n : ℕ) (m : ℤ) :
    swapRowTSet p ⟨dConst n m, dConst_mem_TSet n m⟩ =
      ⟨dConst (swapIdx p n) m, dConst_mem_TSet _ m⟩ := by
  obtain ⟨f, hfd, hfb, hfr⟩ := exists_swapRow_on_TStage p 0
  rw [swapRowTSet_eq_stage p hfd hfb hfr (mem_TStage_zero.mpr ⟨n, m, rfl⟩), hfd]

theorem swapRowTSet_bPair (p : ℕ) (g₀ g₁ : ↥TSet) :
    swapRowTSet p ⟨bPair g₀.1 g₁.1, bPair_mem_TSet g₀.2 g₁.2⟩ =
      ⟨bPair (swapRowTSet p g₀).1 (swapRowTSet p g₁).1,
        bPair_mem_TSet (swapRowTSet p g₀).2 (swapRowTSet p g₁).2⟩ := by
  let k := max (tRank g₀) (tRank g₁) + 1
  obtain ⟨f, hfd, hfb, hfr⟩ := exists_swapRow_on_TStage p k
  have hg₀ : g₀.1 ∈ TStage k :=
    TStage_mono (Nat.le_succ_of_le (le_max_left _ _)) (mem_TStage_tRank g₀)
  have hg₁ : g₁.1 ∈ TStage k :=
    TStage_mono (Nat.le_succ_of_le (le_max_right _ _)) (mem_TStage_tRank g₁)
  have hbp : bPair g₀.1 g₁.1 ∈ TStage k :=
    mem_TStage_succ.mpr (Or.inr (Or.inl ⟨g₀.1, TStage_mono (le_max_left _ _) (mem_TStage_tRank g₀),
      g₁.1, TStage_mono (le_max_right _ _) (mem_TStage_tRank g₁), rfl⟩))
  apply Subtype.ext
  rw [swapRowTSet_eq_stage p hfd hfb hfr hbp, hfb g₀ g₁ hbp,
    swapRowTSet_eq_stage p hfd hfb hfr hg₀, swapRowTSet_eq_stage p hfd hfb hfr hg₁]

theorem swapRowTSet_rMap (p : ℕ) (m : ℤ) (v : ↥TSet) :
    swapRowTSet p ⟨rMap m v.1, rMap_mem_TSet m v.2⟩ =
      ⟨rMap m (swapRowTSet p v).1, rMap_mem_TSet m (swapRowTSet p v).2⟩ := by
  let k := tRank v + 1
  obtain ⟨f, hfd, hfb, hfr⟩ := exists_swapRow_on_TStage p k
  have hv : v.1 ∈ TStage k := TStage_mono (Nat.le_succ _) (mem_TStage_tRank v)
  have hrm : rMap m v.1 ∈ TStage k :=
    mem_TStage_succ.mpr (Or.inr (Or.inr ⟨m, v.1, mem_TStage_tRank v, rfl⟩))
  apply Subtype.ext
  rw [swapRowTSet_eq_stage p hfd hfb hfr hrm, hfr m v hrm, swapRowTSet_eq_stage p hfd hfb hfr hv]

theorem swapRowTSet_aMap (p n : ℕ) (v : ↥TSet) :
    swapRowTSet p ⟨aMap n v.1, aMap_mem_TSet n v.2⟩ =
      ⟨aMap n (swapRowTSet p v).1, aMap_mem_TSet n (swapRowTSet p v).2⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      let a' : ↥TSet := ⟨aMap (k + 1) v.1, aMap_mem_TSet (k + 1) v.2⟩
      have heq : (⟨aMap (k + 2) v.1, aMap_mem_TSet (k + 2) v.2⟩ : ↥TSet) =
          ⟨bPair a'.1 v.1, bPair_mem_TSet a'.2 v.2⟩ :=
        Subtype.ext (aMap_add_two k v.1)
      rw [heq, swapRowTSet_bPair]
      apply Subtype.ext
      change bPair (swapRowTSet p ⟨aMap (k + 1) v.1, aMap_mem_TSet (k + 1) v.2⟩).1
          (swapRowTSet p v).1 = aMap (k + 2) (swapRowTSet p v).1
      rw [ih, aMap_add_two]

theorem swapRowTSet_involutive (p : ℕ) (w : ↥TSet) :
    swapRowTSet p (swapRowTSet p w) = w := by
  refine TSet_induction (P := fun x ↦ swapRowTSet p (swapRowTSet p x) = x)
    (fun n m ↦ ?_) (fun u v ihu ihv ↦ ?_) (fun m v ihv ↦ ?_) w
  · rw [swapRowTSet_dConst, swapRowTSet_dConst, swapIdx_involutive]
  · rw [swapRowTSet_bPair, swapRowTSet_bPair, ihu, ihv]
  · rw [swapRowTSet_rMap, swapRowTSet_rMap, ihv]

theorem swapRowTSet_tSucc (p : ℕ) (w : ↥TSet) :
    swapRowTSet p (tSucc w) = tSucc (swapRowTSet p w) := by
  refine TSet_induction (P := fun x ↦ swapRowTSet p (tSucc x) = tSucc (swapRowTSet p x))
    (fun n m ↦ ?_) (fun u v _ ihv ↦ ?_) (fun m v ihv ↦ ?_) w
  · rw [tSucc_dConst, swapRowTSet_dConst, swapRowTSet_dConst, tSucc_dConst]
  · rw [tSucc_bPair, swapRowTSet_bPair, swapRowTSet_bPair, tSucc_bPair, ihv]
  · rw [tSucc_rMap]
    let r' : ↥TSet := ⟨rMap (m - 1) v.1, rMap_mem_TSet (m - 1) v.2⟩
    change swapRowTSet p ⟨bPair r'.1 (tSucc v).1, bPair_mem_TSet r'.2 (tSucc v).2⟩ =
      tSucc (swapRowTSet p ⟨rMap m v.1, rMap_mem_TSet m v.2⟩)
    rw [swapRowTSet_bPair, swapRowTSet_rMap (p := p) (m := m) (v := v), tSucc_rMap, ihv]
    apply Subtype.ext
    change bPair (swapRowTSet p ⟨rMap (m - 1) v.1, rMap_mem_TSet (m - 1) v.2⟩).1
        (tSucc (swapRowTSet p v)).1 =
      bPair (rMap (m - 1) (swapRowTSet p v).1) (tSucc (swapRowTSet p v)).1
    rw [swapRowTSet_rMap]

theorem swapRowTSet_tChi (p : ℕ) (w : ↥TSet) :
    tChi (swapRowTSet p w) = tChi w := by
  refine TSet_induction (P := fun x ↦ tChi (swapRowTSet p x) = tChi x)
    (fun n m ↦ ?_) (fun u v _ ihv ↦ ?_) (fun m v ihv ↦ ?_) w
  · rw [swapRowTSet_dConst, tChi_dConst, tChi_dConst]
  · rw [swapRowTSet_bPair, tChi_bPair, tChi_bPair, ihv]
  · rw [swapRowTSet_rMap, tChi_rMap, tChi_rMap, ihv]

/-- Automorphism $\tau_p : \mathcal{M} \simeq \mathcal{M}$ (`cantor_robinson.tex`,
lines 3736–3759) fixing $\mathbb{N}$ pointwise and swapping $\mathsf{d}^m_1 \leftrightarrow
\mathsf{d}^m_p$ for $1 < p$. -/
noncomputable def swapRowEquiv {p : ℕ} (hp : 1 < p) : MModel ≃[robinsonLang] MModel where
  toFun := extendToMModel (swapRowTSet p)
  invFun := extendToMModel (swapRowTSet p)
  left_inv x := by rcases x with n | g <;> simp [swapRowTSet_involutive]
  right_inv x := by rcases x with n | g <;> simp [swapRowTSet_involutive]
  map_fun' {k} f xs := by
    cases f with
    | zero =>
      simp only [mkRobinsonStructure_funMap_zero, extendToMModel_inl]
    | succ =>
      simp only [mkRobinsonStructure_funMap_succ, Function.comp_apply]
      rcases xs 0 with n | g
      · simp
      · simp [swapRowTSet_tSucc]
    | add =>
      simp only [mkRobinsonStructure_funMap_add, Function.comp_apply]
      have hit : ∀ (m : ℕ) (g : ↥TSet),
          swapRowTSet p (tSucc^[m] g) = tSucc^[m] (swapRowTSet p g) := fun m ↦ by
        induction m with
        | zero => intro g; rfl
        | succ m ih =>
          intro g
          rw [Function.iterate_succ_apply', swapRowTSet_tSucc, ih, Function.iterate_succ_apply']
      rcases xs 0 with m | g <;> rcases xs 1 with n | h
      · simp
      · simp [hit]
      · simp [hit]
      · simp [swapRowTSet_bPair]
    | mul =>
      simp only [mkRobinsonStructure_funMap_mul, Function.comp_apply]
      rcases xs 0 with m | g <;> rcases xs 1 with (_ | n) | h
      · simp
      · simp
      · simp [swapRowTSet_dConst, swapIdx_zero hp, swapRowTSet_tChi]
      · simp
      · simp [swapRowTSet_aMap]
      · simp [swapRowTSet_rMap, swapRowTSet_tChi]
  map_rel' {l} r := isEmptyElim r

@[simp]
theorem swapRowEquiv_apply {p : ℕ} (hp : 1 < p) (x : MModel) :
    swapRowEquiv hp x = extendToMModel (swapRowTSet p) x := by rfl

/-! ### Ehrenfeucht–Fraïssé strategy bridge (`cantor_robinson.tex`, lines 3768–3895) -/

private theorem sameAtomicType_of_partialRobEmbedding {S : Set MModel} {G : MModel → MModel}
    (hG : IsPartialRobEmbeddingOn S G) (h0 : qZero MModel ∈ S)
    (hS_succ : ∀ x ∈ S, qSucc MModel x ∈ S) {m : ℕ}
    {a b : Fin m → MModel} (ha : ∀ i, a i ∈ S) (hb : ∀ i, b i = G (a i)) :
    TauCeti.SameAtomicType (L := robinsonLang.graphLanguage)
      (robinsonLang.toGraphExpanded ∘ a) (robinsonLang.toGraphExpanded ∘ b) := by
  rw [sameAtomicType_graphExpanded_iff]
  rcases isPartialRobEmbeddingOn_iff.mp hG with ⟨hinj, hzero, hsucc, hadd, hmul⟩
  refine ⟨fun i j ↦ ?_, fun {k} f g r ↦ ?_, fun {l} R ↦ isEmptyElim R⟩
  · rw [hb i, hb j]; exact (hinj.eq_iff (ha i) (ha j)).symm
  · cases f with
    | zero =>
      have hLHS :
          Structure.funMap (L := robinsonLang) RobinsonFunc.zero (a ∘ g) = qZero MModel := by
        simp only [mkRobinsonStructure_funMap_zero, qZero_mModel]
      have hRHS :
          Structure.funMap (L := robinsonLang) RobinsonFunc.zero (b ∘ g) = qZero MModel := by
        simp only [mkRobinsonStructure_funMap_zero, qZero_mModel]
      rw [hLHS, hRHS, hb r]
      exact (hinj.eq_iff h0 (ha r)).symm.trans (by rw [hzero h0])
    | succ =>
      have hLHS : Structure.funMap (L := robinsonLang) RobinsonFunc.succ (a ∘ g) =
          qSucc MModel (a (g 0)) := by
        simp only [mkRobinsonStructure_funMap_succ, qSucc_mModel, Function.comp_apply]
      have hRHS : Structure.funMap (L := robinsonLang) RobinsonFunc.succ (b ∘ g) =
          qSucc MModel (b (g 0)) := by
        simp only [mkRobinsonStructure_funMap_succ, qSucc_mModel, Function.comp_apply]
      rw [hLHS, hRHS, hb (g 0), hb r, ← hsucc _ (ha (g 0))]
      exact (hinj.eq_iff (hS_succ _ (ha (g 0))) (ha r)).symm
    | add =>
      have hLHS : Structure.funMap (L := robinsonLang) RobinsonFunc.add (a ∘ g) =
          qAdd MModel (a (g 0)) (a (g 1)) := by
        simp only [mkRobinsonStructure_funMap_add, qAdd_mModel, Function.comp_apply]
      have hRHS : Structure.funMap (L := robinsonLang) RobinsonFunc.add (b ∘ g) =
          qAdd MModel (b (g 0)) (b (g 1)) := by
        simp only [mkRobinsonStructure_funMap_add, qAdd_mModel, Function.comp_apply]
      rw [hLHS, hRHS, hb (g 0), hb (g 1), hb r, eq_comm, eq_comm (a := qAdd MModel _ _)]
      exact hadd (a (g 0)) (a (g 1)) (a r) (ha (g 0)) (ha (g 1)) (ha r)
    | mul =>
      have hLHS : Structure.funMap (L := robinsonLang) RobinsonFunc.mul (a ∘ g) =
          qMul MModel (a (g 0)) (a (g 1)) := by
        simp only [mkRobinsonStructure_funMap_mul, qMul_mModel, Function.comp_apply]
      have hRHS : Structure.funMap (L := robinsonLang) RobinsonFunc.mul (b ∘ g) =
          qMul MModel (b (g 0)) (b (g 1)) := by
        simp only [mkRobinsonStructure_funMap_mul, qMul_mModel, Function.comp_apply]
      rw [hLHS, hRHS, hb (g 0), hb (g 1), hb r, eq_comm, eq_comm (a := qMul MModel _ _)]
      exact hmul (a (g 0)) (a (g 1)) (a r) (ha (g 0)) (ha (g 1)) (ha r)

private def tSetElems {m : ℕ} (xs : Fin m → MModel) : Set ↥TSet :=
  {g : ↥TSet | ∃ i : Fin m, xs i = Sum.inr g}

private theorem tSetElems_finite {m : ℕ} (xs : Fin m → MModel) : (tSetElems xs).Finite := by
  classical
  have hsub : tSetElems xs ⊆ (Finset.univ.biUnion fun i : Fin m ↦
      match xs i with | Sum.inl _ => ∅ | Sum.inr g => {g} : Set ↥TSet) := by
    rintro g ⟨i, hi⟩
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion, Set.mem_univ]
    exact ⟨i, by simp [hi]⟩
  exact (Finset.finite_toSet _).subset hsub

private theorem ncard_tSetElems_le {m : ℕ} (xs : Fin m → MModel) :
    (tSetElems xs).ncard ≤ m := by
  classical
  let s : Finset ↥TSet := Finset.univ.biUnion fun i : Fin m ↦
    match xs i with | Sum.inl _ => ∅ | Sum.inr g => {g}
  have hsub : tSetElems xs ⊆ (s : Set ↥TSet) := by
    rintro g ⟨i, hi⟩
    simp only [s, Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion, Set.mem_univ]
    exact ⟨i, by simp [hi]⟩
  calc
    (tSetElems xs).ncard ≤ (s : Set ↥TSet).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet s)
    _ = s.card := Set.ncard_coe_finset s
    _ ≤ ∑ i : Fin m,
        (match xs i with | Sum.inl _ => (∅ : Finset ↥TSet) | Sum.inr g => {g}).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin m, 1 :=
      Finset.sum_le_sum (f := fun i : Fin m ↦
        (match xs i with | Sum.inl _ => (∅ : Finset ↥TSet) | Sum.inr g => {g}).card)
        (g := fun _ : Fin m ↦ 1) fun i _ ↦ by cases xs i <;> simp
    _ = m := by simp

private theorem tSetElems_snoc_inl {m : ℕ} (xs : Fin m → MModel) (n : ℕ) :
    tSetElems (Fin.snoc (α := fun _ ↦ MModel) xs (Sum.inl n)) = tSetElems xs := by
  ext g
  simp only [tSetElems, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.lastCases (fun h ↦ by simp at h) (fun j h ↦ ⟨j, by simpa using h⟩) i hi
  · rintro ⟨j, hj⟩
    exact ⟨j.castSucc, by simpa using hj⟩

private theorem tSetElems_snoc_inr {m : ℕ} (xs : Fin m → MModel) (g : ↥TSet) :
    tSetElems (Fin.snoc (α := fun _ ↦ MModel) xs (Sum.inr g)) = insert g (tSetElems xs) := by
  ext h
  simp only [tSetElems, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.lastCases (fun h' ↦ Or.inl (by simpa using h'.symm))
      (fun j h' ↦ Or.inr ⟨j, by simpa using h'⟩) i hi
  · rintro (rfl | ⟨j, hj⟩)
    · exact ⟨Fin.last m, by simp⟩
    · exact ⟨j.castSucc, by simpa using hj⟩

private theorem invFun_of_isLTIsoOn {X Y : Set ↥TSet} {F : ↥TSet → ↥TSet}
    (hclosed : ∀ w ∈ X, tSucc w ∈ X) (hgood : IsGoodOn X F) (hiso : IsLTIsoOn X Y F) :
    ∃ F' : ↥TSet → ↥TSet,
      IsGoodOn Y F' ∧ IsLTIsoOn Y X F' ∧
      (∀ y ∈ Y, F' y ∈ X) ∧ (∀ y ∈ Y, F (F' y) = y) ∧ (∀ x ∈ X, F' (F x) = x) := by
  classical
  let F' : ↥TSet → ↥TSet := fun y ↦
    if h : ∃ x ∈ X, F x = y then h.choose else y
  have hmem : ∀ y ∈ Y, F' y ∈ X := fun y hy ↦ by
    have hex : ∃ x ∈ X, F x = y := by
      rw [← hiso.image_eq] at hy
      exact hy
    simp only [F', hex, ↓reduceDIte]
    exact hex.choose_spec.1
  have hFG : ∀ y ∈ Y, F (F' y) = y := fun y hy ↦ by
    have hex : ∃ x ∈ X, F x = y := by
      rw [← hiso.image_eq] at hy
      exact hy
    simp only [F', hex, ↓reduceDIte]
    exact hex.choose_spec.2
  have hGF : ∀ x ∈ X, F' (F x) = x := fun x hx ↦ by
    have hy : F x ∈ Y := hiso.image_eq ▸ ⟨x, hx, rfl⟩
    exact hiso.isLTEmbeddingOn.isLTMinusEmbeddingOn.injOn (hmem _ hy) hx (hFG _ hy)
  exact ⟨F', hgood.symm_of_invOn hmem hFG, hiso.symm hclosed hmem hFG hGF, hmem, hFG, hGF⟩

/-- Recursive construction of a winning `r`-round Duplicator strategy on
`robinsonLang.GraphExpanded MModel` from a `Good` $L_{\mathbb{T}}$-isomorphism at depth
$\rho_n(r)$ (`cantor_robinson.tex`, lines 3853–3890). -/
private noncomputable def efStrategy_of_good_ltIso {n : ℕ} :
    ∀ (r : ℕ) {m : ℕ}, m + r ≤ n + 2 →
      (a b : Fin m → MModel) → (F : ↥TSet → ↥TSet) →
      IsGoodOn (wSet (rho n r) (tSetElems a)) F →
      IsLTIsoOn (wSet (rho n r) (tSetElems a)) (wSet (rho n r) (tSetElems b)) F →
      (∀ i : Fin m, b i = extendToMModel F (a i)) →
      TauCeti.EFStrategy robinsonLang.graphLanguage r
        (robinsonLang.toGraphExpanded ∘ a) (robinsonLang.toGraphExpanded ∘ b) := by
  intro r
  induction r with
  | zero =>
    intro m _ a b F hgood hiso hab
    have hpe := partialEmbedding_of_good_ltEmbedding (wSet_closed_tSucc (rho n 0) (tSetElems a))
      hgood hiso.isLTEmbeddingOn
    have hS0 : qZero MModel ∈ stdPart MModel ∪ Sum.inr '' wSet (rho n 0) (tSetElems a) :=
      Or.inl (qZero_mem_stdPart MModel)
    have hSsucc : ∀ x ∈ stdPart MModel ∪ Sum.inr '' wSet (rho n 0) (tSetElems a),
        qSucc MModel x ∈ stdPart MModel ∪ Sum.inr '' wSet (rho n 0) (tSetElems a) := by
      rintro x (hx | ⟨g, hg, rfl⟩)
      · exact Or.inl (qSucc_mem_stdPart hx)
      · exact Or.inr ⟨tSucc g, wSet_closed_tSucc _ _ g hg, by simp⟩
    have ha_mem : ∀ i : Fin m,
        a i ∈ stdPart MModel ∪ Sum.inr '' wSet (rho n 0) (tSetElems a) := fun i ↦ by
      cases h : a i with
      | inl k => exact Or.inl (mem_stdPart_mModel_iff.mpr ⟨k, rfl⟩)
      | inr g => exact Or.inr ⟨g, subset_wSet _ _ ⟨i, h⟩, rfl⟩
    exact .zero (sameAtomicType_of_partialRobEmbedding hpe hS0 hSsucc ha_mem hab)
  | succ r ih =>
    intro m hm a b F hgood hiso hab
    have hpe := partialEmbedding_of_good_ltEmbedding
      (wSet_closed_tSucc (rho n (r + 1)) (tSetElems a)) hgood hiso.isLTEmbeddingOn
    have hS0 : qZero MModel ∈ stdPart MModel ∪ Sum.inr '' wSet (rho n (r + 1)) (tSetElems a) :=
      Or.inl (qZero_mem_stdPart MModel)
    have hSsucc : ∀ x ∈ stdPart MModel ∪ Sum.inr '' wSet (rho n (r + 1)) (tSetElems a),
        qSucc MModel x ∈ stdPart MModel ∪ Sum.inr '' wSet (rho n (r + 1)) (tSetElems a) := by
      rintro x (hx | ⟨g, hg, rfl⟩)
      · exact Or.inl (qSucc_mem_stdPart hx)
      · exact Or.inr ⟨tSucc g, wSet_closed_tSucc _ _ g hg, by simp⟩
    have ha_mem : ∀ i : Fin m,
        a i ∈ stdPart MModel ∪ Sum.inr '' wSet (rho n (r + 1)) (tSetElems a) := fun i ↦ by
      cases h : a i with
      | inl k => exact Or.inl (mem_stdPart_mModel_iff.mpr ⟨k, rfl⟩)
      | inr g => exact Or.inr ⟨g, subset_wSet _ _ ⟨i, h⟩, rfl⟩
    have hatom := sameAtomicType_of_partialRobEmbedding hpe hS0 hSsucc ha_mem hab
    have hXY : F '' tSetElems a = tSetElems b := by
      ext y
      simp only [Set.mem_image, tSetElems, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨g, ⟨i, hi⟩, rfl⟩
        exact ⟨i, by rw [hab i, hi]; simp⟩
      · rintro ⟨i, hi⟩
        have hai := hab i
        rw [hi] at hai
        cases h : a i with
        | inl k => rw [h] at hai; simp at hai
        | inr g =>
          rw [h] at hai; simp only [extendToMModel_inr, Sum.inr.injEq] at hai
          exact ⟨g, ⟨i, h⟩, hai.symm⟩
    have hN_eq : rho n r + (rho n (r + 1) - rho n r) = rho n (r + 1) :=
      Nat.add_sub_of_le (rho_le_succ n r)
    -- Forth choice for each x : MModel.
    have hforth_ex : ∀ x : MModel, ∃ (y : MModel) (G : ↥TSet → ↥TSet),
        IsGoodOn (wSet (rho n r) (tSetElems (Fin.snoc (α := fun _ ↦ MModel) a x))) G ∧
        IsLTIsoOn (wSet (rho n r) (tSetElems (Fin.snoc (α := fun _ ↦ MModel) a x)))
          (wSet (rho n r) (tSetElems (Fin.snoc (α := fun _ ↦ MModel) b y))) G ∧
        ∀ i : Fin (m + 1),
          Fin.snoc (α := fun _ ↦ MModel) b y i =
            extendToMModel G (Fin.snoc (α := fun _ ↦ MModel) a x i) := by
      intro x
      cases x with
      | inl k =>
        refine ⟨Sum.inl k, F,
          by rw [tSetElems_snoc_inl]; exact hgood.mono (wSet_mono_left (rho_le_succ n r) _),
          ?_, fun i ↦ ?_⟩
        · rw [tSetElems_snoc_inl, tSetElems_snoc_inl]
          exact isLTIsoOn_iff.mpr ⟨hiso.isLTEmbeddingOn.mono (wSet_mono_left (rho_le_succ n r) _),
            wSet_image_eq_of_isLTIsoOn hiso hXY (rho n r) (rho_le_succ n r)⟩
        · refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp
          · simpa using hab j
      | inr g =>
        have hcard : (insert g (tSetElems a)).ncard ≤ n + 2 :=
          (Set.ncard_insert_le g (tSetElems a)).trans (by have := ncard_tSetElems_le a; omega)
        have hc := counting_lemma (n := n) r ((tSetElems_finite a).insert g) hcard
        have hv_mono : (vSet (rho n r) (insert g (tSetElems a))).ncard ≤
            (vSet (rho n r + 1) (insert g (tSetElems a))).ncard :=
          Set.ncard_le_ncard (vSet_mono_left (Nat.le_succ _) _)
            (vSet_finite _ ((tSetElems_finite a).insert g))
        have hlt_rho := rho_lt_succ n r
        have hN : 2 * (vSet (rho n r) (insert g (tSetElems a))).ncard + 1 ≤
            rho n (r + 1) - rho n r := by omega
        obtain ⟨G, hgoodG, hisoG, _, hagreeG⟩ := firstExtensionLemma_of_isLTIsoOn
          (k := rho n r) (N := rho n (r + 1) - rho n r) (tSetElems_finite a) g hN
          (hN_eq.symm ▸ hgood) (hN_eq.symm ▸ hiso) hXY
        refine ⟨Sum.inr (G g), G,
          by rw [tSetElems_snoc_inr]; exact hgoodG,
          by rw [tSetElems_snoc_inr, tSetElems_snoc_inr]; exact hisoG,
          fun i ↦ ?_⟩
        refine Fin.lastCases (by simp) (fun j ↦ ?_) i
        simp only [Fin.snoc_castSucc]
        cases h : a j with
        | inl k => rw [hab j, h]; simp
        | inr u =>
          rw [hab j, h, extendToMModel_inr, extendToMModel_inr,
            hagreeG u (subset_wSet (rho n r) _ ⟨j, h⟩)]
    -- Back choice for each y : MModel using F⁻¹.
    have hback_ex : ∀ y : MModel, ∃ (x : MModel) (G : ↥TSet → ↥TSet),
        IsGoodOn (wSet (rho n r) (tSetElems (Fin.snoc (α := fun _ ↦ MModel) a x))) G ∧
        IsLTIsoOn (wSet (rho n r) (tSetElems (Fin.snoc (α := fun _ ↦ MModel) a x)))
          (wSet (rho n r) (tSetElems (Fin.snoc (α := fun _ ↦ MModel) b y))) G ∧
        ∀ i : Fin (m + 1),
          Fin.snoc (α := fun _ ↦ MModel) b y i =
            extendToMModel G (Fin.snoc (α := fun _ ↦ MModel) a x i) := by
      intro y
      cases y with
      | inl k =>
        refine ⟨Sum.inl k, F,
          by rw [tSetElems_snoc_inl]; exact hgood.mono (wSet_mono_left (rho_le_succ n r) _),
          ?_, fun i ↦ ?_⟩
        · rw [tSetElems_snoc_inl, tSetElems_snoc_inl]
          exact isLTIsoOn_iff.mpr ⟨hiso.isLTEmbeddingOn.mono (wSet_mono_left (rho_le_succ n r) _),
            wSet_image_eq_of_isLTIsoOn hiso hXY (rho n r) (rho_le_succ n r)⟩
        · refine Fin.lastCases (by simp) (fun j ↦ by simpa using hab j) i
      | inr h =>
        obtain ⟨F', hgoodF', hisoF', _, _, hGF'⟩ := invFun_of_isLTIsoOn
          (wSet_closed_tSucc (rho n (r + 1)) (tSetElems a)) hgood hiso
        have hYX : F' '' tSetElems b = tSetElems a := by
          ext u
          simp only [Set.mem_image]
          constructor
          · rintro ⟨v, hv, rfl⟩
            rcases hXY.symm ▸ hv with ⟨u', hu', rfl⟩
            rwa [hGF' u' (subset_wSet _ _ hu')]
          · intro hu
            exact ⟨F u, hXY ▸ ⟨u, hu, rfl⟩, hGF' u (subset_wSet _ _ hu)⟩
        have hcard : (insert h (tSetElems b)).ncard ≤ n + 2 :=
          (Set.ncard_insert_le h (tSetElems b)).trans (by have := ncard_tSetElems_le b; omega)
        have hc := counting_lemma (n := n) r ((tSetElems_finite b).insert h) hcard
        have hv_mono : (vSet (rho n r) (insert h (tSetElems b))).ncard ≤
            (vSet (rho n r + 1) (insert h (tSetElems b))).ncard :=
          Set.ncard_le_ncard (vSet_mono_left (Nat.le_succ _) _)
            (vSet_finite _ ((tSetElems_finite b).insert h))
        have hlt_rho := rho_lt_succ n r
        have hN : 2 * (vSet (rho n r) (insert h (tSetElems b))).ncard + 1 ≤
            rho n (r + 1) - rho n r := by omega
        obtain ⟨G', hgoodG', hisoG', _, hagreeG'⟩ := firstExtensionLemma_of_isLTIsoOn
          (k := rho n r) (N := rho n (r + 1) - rho n r) (tSetElems_finite b) h hN
          (hN_eq.symm ▸ hgoodF') (hN_eq.symm ▸ hisoF') hYX
        obtain ⟨G, hgoodG, hisoG, _, hG'G, hGG'⟩ := invFun_of_isLTIsoOn
          (wSet_closed_tSucc (rho n r) (insert h (tSetElems b))) hgoodG' hisoG'
        refine ⟨Sum.inr (G' h), G,
          by rw [tSetElems_snoc_inr]; exact hgoodG,
          by rw [tSetElems_snoc_inr, tSetElems_snoc_inr]; exact hisoG,
          fun i ↦ ?_⟩
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp only [Fin.snoc_last, extendToMModel_inr, Sum.inr.injEq]
          exact (hGG' h (subset_wSet (rho n r) _ (Set.mem_insert h _))).symm
        · simp only [Fin.snoc_castSucc]
          cases haj : a j with
          | inl k => rw [hab j, haj]; simp
          | inr u =>
            have hbj : b j = Sum.inr (F u) := by rw [hab j, haj]; simp
            have hFu_mem : F u ∈ tSetElems b := ⟨j, hbj⟩
            have hG'Fu : G' (F u) = u := by
              rw [hagreeG' (F u) (subset_wSet (rho n r) _ hFu_mem),
                hGF' u (subset_wSet (rho n (r + 1)) _ ⟨j, haj⟩)]
            have hGu : G u = F u := by
              calc
                G u = G (G' (F u)) := congrArg G hG'Fu.symm
                _ = F u := hGG' (F u) (subset_wSet (rho n r) _ (Set.mem_insert_of_mem h hFu_mem))
            rw [hbj, extendToMModel_inr, hGu]
    let forth : robinsonLang.GraphExpanded MModel → robinsonLang.GraphExpanded MModel :=
      fun x ↦ robinsonLang.toGraphExpanded (hforth_ex (robinsonLang.ofGraphExpanded x)).choose
    let back : robinsonLang.GraphExpanded MModel → robinsonLang.GraphExpanded MModel :=
      fun y ↦ robinsonLang.toGraphExpanded (hback_ex (robinsonLang.ofGraphExpanded y)).choose
    refine .succ hatom forth back (fun x ↦ ?_) (fun y ↦ ?_)
    · let x' := robinsonLang.ofGraphExpanded x
      have hx_snoc : Fin.snoc (robinsonLang.toGraphExpanded ∘ a) x =
          robinsonLang.toGraphExpanded ∘ Fin.snoc (α := fun _ ↦ MModel) a x' := by
        funext i; refine Fin.lastCases (by simp [x']) (fun j ↦ by simp) i
      have hy_snoc : Fin.snoc (robinsonLang.toGraphExpanded ∘ b) (forth x) =
          robinsonLang.toGraphExpanded ∘
            Fin.snoc (α := fun _ ↦ MModel) b (hforth_ex x').choose := by
        funext i; refine Fin.lastCases (by simp [forth, x']) (fun j ↦ by simp) i
      rw [hx_snoc, hy_snoc]
      exact ih (by omega) _ _ (hforth_ex x').choose_spec.choose
        (hforth_ex x').choose_spec.choose_spec.1
        (hforth_ex x').choose_spec.choose_spec.2.1
        (hforth_ex x').choose_spec.choose_spec.2.2
    · let y' := robinsonLang.ofGraphExpanded y
      have hx_snoc : Fin.snoc (robinsonLang.toGraphExpanded ∘ a) (back y) =
          robinsonLang.toGraphExpanded ∘
            Fin.snoc (α := fun _ ↦ MModel) a (hback_ex y').choose := by
        funext i; refine Fin.lastCases (by simp [back, y']) (fun j ↦ by simp) i
      have hy_snoc : Fin.snoc (robinsonLang.toGraphExpanded ∘ b) y =
          robinsonLang.toGraphExpanded ∘ Fin.snoc (α := fun _ ↦ MModel) b y' := by
        funext i; refine Fin.lastCases (by simp [y']) (fun j ↦ by simp) i
      rw [hx_snoc, hy_snoc]
      exact ih (by omega) _ _ (hback_ex y').choose_spec.choose
        (hback_ex y').choose_spec.choose_spec.1
        (hback_ex y').choose_spec.choose_spec.2.1
        (hback_ex y').choose_spec.choose_spec.2.2

/-! ### Initial isomorphism for Case 2 (`cantor_robinson.tex`, lines 3768–3841) -/

private theorem exists_fresh_in_range {n : ℕ} (w : ↥TSet) :
    ∃ qStar ∈ Finset.Icc 1 (rho n (n + 1)),
      ∀ m : ℤ, ⟨dConst qStar m, dConst_mem_TSet qStar m⟩ ∉
        wSet (rho n n + 1) ({w} : Set ↥TSet) := by
  classical
  have hfin : (vSet (rho n n + 1) ({w} : Set ↥TSet)).Finite :=
    vSet_finite _ (Set.finite_singleton w)
  let V : Finset ↥TSet := hfin.toFinset
  let used : Finset ℕ := V.biUnion fun u ↦
    if h : ∃ (k : ℕ) (m : ℤ), u.1 = dConst k m then {h.choose} else ∅
  have hcard_used : used.card ≤ V.card := by
    calc
      used.card ≤ ∑ u ∈ V,
          (if h : ∃ (k : ℕ) (m : ℤ), u.1 = dConst k m then ({h.choose} : Finset ℕ) else ∅).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ V, 1 := Finset.sum_le_sum fun u _ ↦ by split_ifs <;> simp
      _ = V.card := by simp
  have hV_card : V.card = (vSet (rho n n + 1) ({w} : Set ↥TSet)).ncard :=
    (Set.ncard_eq_toFinset_card _ hfin).symm
  have hlt : used.card < (Finset.Icc 1 (rho n (n + 1))).card := by
    rw [Nat.card_Icc]
    have := ncard_vSet_singleton_lt_rho_succ n w
    omega
  have hnot_sub : ¬ Finset.Icc 1 (rho n (n + 1)) ⊆ used := fun hsub ↦
    absurd (Finset.card_le_card hsub) (not_le_of_gt hlt)
  rcases Finset.not_subset.mp hnot_sub with ⟨qStar, hqIcc, hqNot⟩
  refine ⟨qStar, hqIcc, fun m hm ↦ ?_⟩
  rcases mem_wSet_iff.mp hm with ⟨s, u, huV, hu_eq⟩
  have hu_d : u.1 = dConst qStar (m - s) := by
    have h1 := congrArg (tSuccZ (-s)) hu_eq
    rw [← tSuccZ_add, neg_add_cancel, tSuccZ_zero, tSuccZ_dConst] at h1
    simpa [sub_eq_add_neg] using (congrArg Subtype.val h1).symm
  have hex : ∃ (k : ℕ) (r : ℤ), u.1 = dConst k r := ⟨qStar, m - s, hu_d⟩
  have hch : hex.choose = qStar := (dConst_inj.mp (hex.choose_spec.choose_spec.symm.trans hu_d)).1
  have hmem_used : qStar ∈ used := by
    refine Finset.mem_biUnion.mpr ⟨u, hfin.mem_toFinset.mpr huV, ?_⟩
    simp only [hex, ↓reduceDIte, Finset.mem_singleton, hch]
  exact hqNot hmem_used

private theorem exists_fresh_above {n : ℕ} (w : ↥TSet) :
    ∃ pStar : ℕ, rho n (n + 1) < pStar ∧
      ∀ m : ℤ, ⟨dConst pStar m, dConst_mem_TSet pStar m⟩ ∉
        wSet (rho n n + 1) ({w} : Set ↥TSet) := by
  obtain ⟨p0, _, hp0⟩ := exists_fresh_dConst_row_notMem_vUnion (Set.finite_singleton w)
  let pStar := max p0 (rho n (n + 1) + 1)
  refine ⟨pStar, by omega, fun m hm ↦ ?_⟩
  rcases mem_wSet_iff.mp hm with ⟨s, u, huV, hu_eq⟩
  have hu_d : u = ⟨dConst pStar (m - s), dConst_mem_TSet pStar (m - s)⟩ := by
    have h1 := congrArg (tSuccZ (-s)) hu_eq
    rw [← tSuccZ_add, neg_add_cancel, tSuccZ_zero, tSuccZ_dConst] at h1
    simpa [sub_eq_add_neg] using h1.symm
  exact hp0 pStar (le_max_left _ _) (m - s)
    (vSet_subset_vUnion (rho n n + 1) {w} (hu_d ▸ huV))

/-- Initial `Good` $L_{\mathbb{T}}$-isomorphism $H : \mathcal{W}_K(\{w, \mathsf{d}^0_{q^*}\})
\cong \mathcal{W}_K(\{w, \mathsf{d}^0_{p^*}\})$ fixing $\mathcal{W}_K(\{w\})$ and sending
$\mathsf{d}^m_{q^*} \mapsto \mathsf{d}^m_{p^*}$ (`cantor_robinson.tex`, lines 3804–3841). -/
private theorem initial_good_ltIso {K : ℕ} {w : ↥TSet} {qStar pStar : ℕ}
    (hq_pos : 0 < qStar) (hp_pos : 0 < pStar)
    (hq_fresh : ∀ m : ℤ,
      ⟨dConst qStar m, dConst_mem_TSet qStar m⟩ ∉ wSet (K + 1) ({w} : Set ↥TSet))
    (hp_fresh : ∀ m : ℤ,
      ⟨dConst pStar m, dConst_mem_TSet pStar m⟩ ∉ wSet (K + 1) ({w} : Set ↥TSet)) :
    let a₀ : ↥TSet := ⟨dConst qStar 0, dConst_mem_TSet qStar 0⟩
    let b₀ : ↥TSet := ⟨dConst pStar 0, dConst_mem_TSet pStar 0⟩
    ∃ H : ↥TSet → ↥TSet,
      IsGoodOn (wSet K ({w, a₀} : Set ↥TSet)) H ∧
      IsLTIsoOn (wSet K ({w, a₀} : Set ↥TSet)) (wSet K ({w, b₀} : Set ↥TSet)) H ∧
      H w = w ∧ H a₀ = b₀ := by
  classical
  intro a₀ b₀
  let rowQ : Set ↥TSet := {x : ↥TSet | ∃ m : ℤ, x.1 = dConst qStar m}
  let rowP : Set ↥TSet := {x : ↥TSet | ∃ m : ℤ, x.1 = dConst pStar m}
  have hwQ_eq : wSet K ({w, a₀} : Set ↥TSet) = wSet K ({w} : Set ↥TSet) ∪ rowQ := by
    rw [show ({w, a₀} : Set ↥TSet) = {w} ∪ {a₀} from rfl, wSet_union]
    congr 1
    ext x
    rw [wSet_dConst_singleton K qStar 0]
    simp [rowQ, Subtype.ext_iff]
  have hwP_eq : wSet K ({w, b₀} : Set ↥TSet) = wSet K ({w} : Set ↥TSet) ∪ rowP := by
    rw [show ({w, b₀} : Set ↥TSet) = {w} ∪ {b₀} from rfl, wSet_union]
    congr 1
    ext x
    rw [wSet_dConst_singleton K pStar 0]
    simp [rowP, Subtype.ext_iff]
  have hdisjQ : ∀ x ∈ rowQ, x ∉ wSet (K + 1) ({w} : Set ↥TSet) := by
    rintro x ⟨m, hm⟩ hmem
    have hx : x = ⟨dConst qStar m, dConst_mem_TSet qStar m⟩ := Subtype.ext hm
    exact hq_fresh m (hx ▸ hmem)
  have hdisjP : ∀ x ∈ rowP, x ∉ wSet (K + 1) ({w} : Set ↥TSet) := by
    rintro x ⟨m, hm⟩ hmem
    have hx : x = ⟨dConst pStar m, dConst_mem_TSet pStar m⟩ := Subtype.ext hm
    exact hp_fresh m (hx ▸ hmem)
  let H : ↥TSet → ↥TSet := fun x ↦
    if x ∈ rowQ then ⟨dConst pStar (tChi x), dConst_mem_TSet pStar (tChi x)⟩ else x
  have hH_w : ∀ x ∈ wSet K ({w} : Set ↥TSet), H x = x := fun x hx ↦ by
    have hnot : x ∉ rowQ := fun hQ ↦ hdisjQ x hQ (wSet_mono_left (Nat.le_succ K) _ hx)
    simp only [H, hnot, ↓reduceIte]
  have hH_q : ∀ m : ℤ, H ⟨dConst qStar m, dConst_mem_TSet qStar m⟩ =
      ⟨dConst pStar m, dConst_mem_TSet pStar m⟩ := fun m ↦ by
    have hmem : (⟨dConst qStar m, dConst_mem_TSet qStar m⟩ : ↥TSet) ∈ rowQ := ⟨m, rfl⟩
    simp only [H, hmem, ↓reduceIte, tChi_dConst]
  have hH_rowQ : ∀ x ∈ rowQ, H x ∈ rowP := by
    rintro x ⟨m, hm⟩
    have hx : x = ⟨dConst qStar m, dConst_mem_TSet qStar m⟩ := Subtype.ext hm
    rw [hx, hH_q m]; exact ⟨m, rfl⟩
  have hgoodH : IsGoodOn (wSet K ({w, a₀} : Set ↥TSet)) H := by
    rw [hwQ_eq, isGoodOn_iff]
    refine ⟨?_, ?_⟩
    · rintro x (hxW | ⟨m, hm⟩) hne
      · exact absurd (hH_w x hxW) hne
      · have hx : x = ⟨dConst qStar m, dConst_mem_TSet qStar m⟩ := Subtype.ext hm
        rw [hx, hH_q m, isDZero_def, isDZero_def]
        refine ⟨?_, ?_⟩
        · rintro ⟨r, hr⟩; have := (dConst_inj.mp hr).1; omega
        · rintro ⟨r, hr⟩; have := (dConst_inj.mp hr).1; omega
    · rintro x (hxW | ⟨m, hm⟩)
      · rw [hH_w x hxW]
      · have hx : x = ⟨dConst qStar m, dConst_mem_TSet qStar m⟩ := Subtype.ext hm
        rw [hx, hH_q m, tChi_dConst, tChi_dConst]
  have hembH : IsLTEmbeddingOn (wSet K ({w, a₀} : Set ↥TSet)) H := by
    rw [hwQ_eq, isLTEmbeddingOn_iff, isLTMinusEmbeddingOn_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro x (hxW | ⟨m, hm⟩)
      · rw [hH_w x hxW, hH_w (tSucc x) (wSet_closed_tSucc K _ x hxW)]
      · have hx : x = ⟨dConst qStar m, dConst_mem_TSet qStar m⟩ := Subtype.ext hm
        rw [hx, tSucc_dConst, hH_q (m + 1), hH_q m, tSucc_dConst]
    · rintro u (huW | ⟨m₁, hm₁⟩) v (hvW | ⟨m₂, hm₂⟩) heq
      · rwa [hH_w u huW, hH_w v hvW] at heq
      · rw [hH_w u huW] at heq
        have hv : v = ⟨dConst qStar m₂, dConst_mem_TSet qStar m₂⟩ := Subtype.ext hm₂
        rw [hv, hH_q m₂] at heq
        exact absurd (heq ▸ wSet_mono_left (Nat.le_succ K) _ huW) (hp_fresh m₂)
      · rw [hH_w v hvW] at heq
        have hu : u = ⟨dConst qStar m₁, dConst_mem_TSet qStar m₁⟩ := Subtype.ext hm₁
        rw [hu, hH_q m₁] at heq
        exact absurd (heq.symm ▸ wSet_mono_left (Nat.le_succ K) _ hvW) (hp_fresh m₁)
      · have hu : u = ⟨dConst qStar m₁, dConst_mem_TSet qStar m₁⟩ := Subtype.ext hm₁
        have hv : v = ⟨dConst qStar m₂, dConst_mem_TSet qStar m₂⟩ := Subtype.ext hm₂
        rw [hu, hv, hH_q m₁, hH_q m₂, Subtype.ext_iff] at heq
        have hm : m₁ = m₂ := (dConst_inj.mp heq).2
        rw [hu, hv, hm]
    · intro u v z hu hv hz
      rcases hz with hzW | ⟨m, hm⟩
      · rw [hH_w z hzW]
        constructor
        · intro hbp
          have hch := bPair_mem_wSet_elim hzW hbp
          have huW : u ∈ wSet K ({w} : Set ↥TSet) :=
            hu.resolve_right fun hQ ↦ hdisjQ u hQ hch.1
          have hvW : v ∈ wSet K ({w} : Set ↥TSet) :=
            hv.resolve_right fun hQ ↦ hdisjQ v hQ hch.2
          rw [hH_w u huW, hH_w v hvW]; exact hbp
        · intro hbp
          have hch := bPair_mem_wSet_elim hzW hbp
          have huW : u ∈ wSet K ({w} : Set ↥TSet) :=
            hu.resolve_right fun hQ ↦ hdisjP (H u) (hH_rowQ u hQ) hch.1
          have hvW : v ∈ wSet K ({w} : Set ↥TSet) :=
            hv.resolve_right fun hQ ↦ hdisjP (H v) (hH_rowQ v hQ) hch.2
          rwa [hH_w u huW, hH_w v hvW] at hbp
      · have hz_eq : z = ⟨dConst qStar m, dConst_mem_TSet qStar m⟩ := Subtype.ext hm
        rw [hz_eq, hH_q m]
        exact ⟨fun h ↦ absurd h (dConst_ne_bPair qStar m _ _),
          fun h ↦ absurd h (dConst_ne_bPair pStar m _ _)⟩
    · intro r hr u z hu hz
      rcases hz with hzW | ⟨m, hm⟩
      · rw [hH_w z hzW]
        constructor
        · intro ham
          have huW : u ∈ wSet K ({w} : Set ↥TSet) :=
            hu.resolve_right fun hQ ↦ hdisjQ u hQ (aMap_mem_wSet_elim hzW hr ham)
          rw [hH_w u huW]; exact ham
        · intro ham
          have huW : u ∈ wSet K ({w} : Set ↥TSet) :=
            hu.resolve_right fun hQ ↦ hdisjP (H u) (hH_rowQ u hQ) (aMap_mem_wSet_elim hzW hr ham)
          rwa [hH_w u huW] at ham
      · have hz_eq : z = ⟨dConst qStar m, dConst_mem_TSet qStar m⟩ := Subtype.ext hm
        rw [hz_eq, hH_q m]
        exact ⟨fun h ↦ absurd h (dConst_ne_aMap qStar m hr _),
          fun h ↦ absurd h (dConst_ne_aMap pStar m hr _)⟩
    · intro r u z hu hz
      rcases hz with hzW | ⟨m, hm⟩
      · rw [hH_w z hzW]
        constructor
        · intro hrm
          have huW : u ∈ wSet K ({w} : Set ↥TSet) :=
            hu.resolve_right fun hQ ↦ hdisjQ u hQ (rMap_mem_wSet_elim hzW r hrm)
          rw [hH_w u huW]; exact hrm
        · intro hrm
          have huW : u ∈ wSet K ({w} : Set ↥TSet) :=
            hu.resolve_right fun hQ ↦ hdisjP (H u) (hH_rowQ u hQ) (rMap_mem_wSet_elim hzW r hrm)
          rwa [hH_w u huW] at hrm
      · have hz_eq : z = ⟨dConst qStar m, dConst_mem_TSet qStar m⟩ := Subtype.ext hm
        rw [hz_eq, hH_q m]
        exact ⟨fun h ↦ absurd h (dConst_ne_rMap qStar m r _),
          fun h ↦ absurd h (dConst_ne_rMap pStar m r _)⟩
  have himageH : H '' wSet K ({w, a₀} : Set ↥TSet) = wSet K ({w, b₀} : Set ↥TSet) := by
    rw [hwQ_eq, hwP_eq]
    ext y
    simp only [Set.mem_image, Set.mem_union]
    constructor
    · rintro ⟨x, hxW | hxQ, rfl⟩
      · exact Or.inl (by rwa [hH_w x hxW])
      · exact Or.inr (hH_rowQ x hxQ)
    · rintro (hyW | ⟨m, hm⟩)
      · exact ⟨y, Or.inl hyW, hH_w y hyW⟩
      · exact ⟨⟨dConst qStar m, dConst_mem_TSet qStar m⟩, Or.inr ⟨m, rfl⟩,
          by rw [hH_q m]; exact Subtype.ext hm.symm⟩
  exact ⟨H, hgoodH, isLTIsoOn_iff.mpr ⟨hembH, himageH⟩,
    hH_w w (subset_wSet K _ rfl), hH_q 0⟩

/-! ### Theorem 2 (`cantor_robinson.tex`, lines 420–428, 3697–3896) -/

/-- The finite set $A_n = \{\mathsf{d}^0_k \mid 1 \le k \le \rho_n(n+1)\}$ in `MModel`
(`cantor_robinson.tex`, line 3704). -/
noncomputable def witnessFinset (n : ℕ) : Finset MModel := by
  classical
  exact (Finset.Icc 1 (rho n (n + 1))).image fun k ↦ Sum.inr ⟨dConst k 0, dConst_mem_TSet k 0⟩

theorem mem_witnessFinset_iff {n : ℕ} {x : MModel} :
    x ∈ witnessFinset n ↔
      ∃ k ∈ Finset.Icc 1 (rho n (n + 1)),
        x = Sum.inr ⟨dConst k 0, dConst_mem_TSet k 0⟩ := by
  classical
  simp [witnessFinset, eq_comm]

/-- Theorem 2 on the concrete tree model `MModel` (`cantor_robinson.tex`, lines 420–428,
3697–3896): for every $n \in \mathbb{N}$ and every $w \in \mathcal{M}$, there exist $a \in A_n$
and $b \notin A_n$ such that $(\mathcal{M}, w, a) \equiv_n (\mathcal{M}, w, b)$ on all unnested
first-order formulas of quantifier rank at most $n$. -/
theorem mModel_unnestedBoundedRankEquiv (n : ℕ) :
    ∀ w : MModel, ∃ a ∈ witnessFinset n, ∃ b ∉ witnessFinset n,
      robinsonLang.UnnestedBoundedRankEquiv n ![w, a] ![w, b] := by
  intro w
  rcases w with k | g
  · -- Case 1: w = Sum.inl k ∈ ℕ (`cantor_robinson.tex`, lines 3732–3760).
    let p := rho n (n + 1) + 1
    have hp1 : 1 < p := by have := one_le_rho_succ n n; omega
    let a₀ : MModel := Sum.inr ⟨dConst 1 0, dConst_mem_TSet 1 0⟩
    let b₀ : MModel := Sum.inr ⟨dConst p 0, dConst_mem_TSet p 0⟩
    have ha₀_mem : a₀ ∈ witnessFinset n :=
      mem_witnessFinset_iff.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le_rho_succ n n⟩, rfl⟩
    have hb₀_notMem : b₀ ∉ witnessFinset n := by
      rw [mem_witnessFinset_iff]
      rintro ⟨j, hj, heq⟩
      simp only [b₀, Sum.inr.injEq, Subtype.ext_iff, dConst_inj] at heq
      rw [Finset.mem_Icc] at hj
      omega
    refine ⟨a₀, ha₀_mem, b₀, hb₀_notMem, ?_⟩
    rw [unnestedBoundedRankEquiv_iff]
    intro φ _ _
    have hmap : swapRowEquiv hp1 ∘ ![Sum.inl k, a₀] = ![Sum.inl k, b₀] := by
      funext i
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun r ↦ r.elim0) j) i
      · simp
      · simp [a₀, b₀, swapRowTSet_dConst, swapIdx_one]
    have hrel := StrongHomClass.realize_boundedFormula (swapRowEquiv hp1) φ
      (v := Empty.elim) (xs := ![Sum.inl k, a₀])
    have hempty : swapRowEquiv hp1 ∘ (Empty.elim : Empty → MModel) = Empty.elim :=
      funext fun e ↦ e.elim
    rw [hempty, hmap] at hrel
    exact hrel.symm
  · -- Case 2: w = Sum.inr g ∈ 𝕋 (`cantor_robinson.tex`, lines 3768–3895).
    obtain ⟨qStar, hqIcc, hqFresh⟩ := exists_fresh_in_range (n := n) g
    obtain ⟨pStar, hpGt, hpFresh⟩ := exists_fresh_above (n := n) g
    have hq_pos : 0 < qStar := by rw [Finset.mem_Icc] at hqIcc; omega
    have hp_pos : 0 < pStar := by omega
    let a₀ : ↥TSet := ⟨dConst qStar 0, dConst_mem_TSet qStar 0⟩
    let b₀ : ↥TSet := ⟨dConst pStar 0, dConst_mem_TSet pStar 0⟩
    have ha₀_mem : (Sum.inr a₀ : MModel) ∈ witnessFinset n :=
      mem_witnessFinset_iff.mpr ⟨qStar, hqIcc, rfl⟩
    have hb₀_notMem : (Sum.inr b₀ : MModel) ∉ witnessFinset n := by
      rw [mem_witnessFinset_iff]
      rintro ⟨j, hj, heq⟩
      simp only [b₀, Sum.inr.injEq, Subtype.ext_iff, dConst_inj] at heq
      rw [Finset.mem_Icc] at hj
      omega
    obtain ⟨H, hgoodH, hisoH, hHw, hHa⟩ :=
      initial_good_ltIso (K := rho n n) hq_pos hp_pos hqFresh hpFresh
    have htA : tSetElems ![Sum.inr g, Sum.inr a₀] = ({g, a₀} : Set ↥TSet) := by
      ext u
      simp only [tSetElems, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.cases (fun h ↦ Or.inl (by simpa using h.symm))
          (fun j ↦ Fin.cases (fun h ↦ Or.inr (by simpa using h.symm)) (fun r ↦ r.elim0) j) i hi
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have htB : tSetElems ![Sum.inr g, Sum.inr b₀] = ({g, b₀} : Set ↥TSet) := by
      ext u
      simp only [tSetElems, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.cases (fun h ↦ Or.inl (by simpa using h.symm))
          (fun j ↦ Fin.cases (fun h ↦ Or.inr (by simpa using h.symm)) (fun r ↦ r.elim0) j) i hi
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    have hab : ∀ i : Fin 2,
        (![Sum.inr g, Sum.inr b₀] : Fin 2 → MModel) i =
          extendToMModel H (![Sum.inr g, Sum.inr a₀] i) := fun i ↦ by
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun r ↦ r.elim0) j) i
      · simp [hHw]
      · change Sum.inr b₀ = extendToMModel H (Sum.inr a₀)
        rw [extendToMModel_inr, hHa]
    have hstrat : TauCeti.EFStrategy robinsonLang.graphLanguage n
        (robinsonLang.toGraphExpanded ∘ ![Sum.inr g, Sum.inr a₀])
        (robinsonLang.toGraphExpanded ∘ ![Sum.inr g, Sum.inr b₀]) :=
      efStrategy_of_good_ltIso (n := n) n (by omega) ![Sum.inr g, Sum.inr a₀]
        ![Sum.inr g, Sum.inr b₀] H (htA.symm ▸ hgoodH)
        (htA.symm ▸ htB.symm ▸ hisoH) hab
    refine ⟨Sum.inr a₀, ha₀_mem, Sum.inr b₀, hb₀_notMem, ?_⟩
    exact (nonempty_efStrategy_graphExpanded_iff_unnestedBoundedRankEquiv (L := robinsonLang)
      (k := n) (a := ![Sum.inr g, Sum.inr a₀]) (b := ![Sum.inr g, Sum.inr b₀])).mp ⟨hstrat⟩

/-- Theorem 2 (`cantor_robinson.tex`, lines 420–428):
$\mathsf{Q} + \Theta$ has a model $\mathcal{M}$ such that for every $n \in \mathbb{N}$ there
exists a finite set $A_n \subseteq M$ such that for every $w \in M$ there exist $a \in A_n$ and
$b \notin A_n$ satisfying $(\mathcal{M}, w, a) \equiv_n (\mathcal{M}, w, b)$ on all unnested
first-order formulas of quantifier rank at most $n$. -/
theorem qThetaTheory_has_model_unnestedBoundedRankEquiv :
    ∃ (M : Type) (_ : Nonempty M) (_ : robinsonLang.Structure M),
      M ⊨ qThetaTheory ∧
      ∀ n : ℕ, ∃ A : Finset M, ∀ w : M, ∃ a ∈ A, ∃ b ∉ A,
        robinsonLang.UnnestedBoundedRankEquiv n ![w, a] ![w, b] :=
  ⟨MModel, ⟨Sum.inl 0⟩, instStructureMModel, instModelQThetaTheoryMModel,
    fun n ↦ ⟨witnessFinset n, mModel_unnestedBoundedRankEquiv n⟩⟩

/-! ### Corollary 3 (`cantor_robinson.tex`, lines 434–521) -/

/-- Iterated pairing term $\pi_k(t_0, \ldots, t_{k+1})$ (`cantor_robinson.tex`, lines 460–465):
$\pi_0(t_0, t_1) = \pi(t_0, t_1)$ and
$\pi_{k+1}(t_0, \ldots, t_{k+2}) = \pi(\pi_k(t_0, \ldots, t_{k+1}), t_{k+2})$. -/
def iterPairTerm {α : Type*} : ∀ k : ℕ, (Fin (k + 2) → robinsonLang.Term α) → robinsonLang.Term α
  | 0, ts => rPairTerm (ts 0) (ts 1)
  | k + 1, ts => rPairTerm (iterPairTerm k (Fin.init ts)) (ts (Fin.last (k + 2)))

/-- Evaluation of $\pi_k$ in any `robinsonLang`-structure `M`. -/
def iterPairEval (M : Type*) [robinsonLang.Structure M] : ∀ k : ℕ, (Fin (k + 2) → M) → M
  | 0, xs => qPair M (xs 0) (xs 1)
  | k + 1, xs => qPair M (iterPairEval M k (Fin.init xs)) (xs (Fin.last (k + 2)))

theorem realize_iterPairTerm {M : Type*} [robinsonLang.Structure M] {α : Type*} (val : α → M) :
    ∀ (k : ℕ) (ts : Fin (k + 2) → robinsonLang.Term α),
      (iterPairTerm k ts).realize val = iterPairEval M k (fun i ↦ (ts i).realize val)
  | 0, ts => by simp [iterPairTerm, iterPairEval]
  | k + 1, ts => by
    simp only [iterPairTerm, iterPairEval, realize_rPairTerm, realize_iterPairTerm val k]
    rfl

/-- In any model of $\Theta$, the iterated pairing function $\pi_k$ is injective
(`cantor_robinson.tex`, line 466). -/
theorem iterPairEval_injective {M : Type*} [robinsonLang.Structure M] (hθ : M ⊨ thetaSentence) :
    ∀ k : ℕ, Function.Injective (iterPairEval M k)
  | 0 => fun x y hxy ↦ by
    have hp := realize_thetaSentence.mp hθ (x 0) (x 1) (y 0) (y 1) hxy
    funext i
    exact Fin.cases hp.1 (fun j ↦ Fin.cases hp.2 (fun r ↦ r.elim0) j) i
  | k + 1 => fun x y hxy ↦ by
    have hp := realize_thetaSentence.mp hθ _ _ _ _ hxy
    have hinit := iterPairEval_injective hθ k hp.1
    funext i
    refine Fin.lastCases hp.2 (fun j ↦ ?_) i
    exact congr_fun hinit j

private def exsLast {L : Language} {α : Type*} {n : ℕ} :
    ∀ {k : ℕ}, L.BoundedFormula α (n + k) → L.BoundedFormula α n
  | 0, φ => φ
  | _ + 1, φ => exsLast φ.ex

private theorem realize_exsLast {L : Language} {M : Type*} [L.Structure M] {α : Type*}
    {n : ℕ} : ∀ {k : ℕ} (φ : L.BoundedFormula α (n + k)) (v : α → M) (xs : Fin n → M),
      (exsLast φ).Realize v xs ↔ ∃ ys : Fin k → M, φ.Realize v (Fin.append xs ys)
  | 0, φ, v, xs => by
    simp only [exsLast]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      convert h using 1
      funext i; exact Fin.append_left xs Fin.elim0 i
    · rintro ⟨ys, h⟩
      convert h using 1
      funext i; exact (Fin.append_left xs ys i).symm
  | k + 1, φ, v, xs => by
    simp only [exsLast, realize_exsLast φ.ex v xs, BoundedFormula.realize_ex]
    constructor
    · rintro ⟨ys, y, h⟩
      refine ⟨Fin.snoc ys y, ?_⟩
      convert h using 1
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hlast : Fin.last (n + k) = Fin.natAdd n (Fin.last k) := by ext; rfl
        have h1 : Fin.append xs (Fin.snoc ys y) (Fin.last (n + k)) = y := by
          rw [hlast, Fin.append_right, Fin.snoc_last]
        have h2 : Fin.snoc (α := fun _ ↦ M) (Fin.append xs ys) y (Fin.last (n + k)) = y := by
          simp
        exact h1.trans h2.symm
      · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
        · rw [Fin.snoc_castSucc, Fin.append_left]
          have : (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a := by ext; rfl
          rw [this, Fin.append_left]
        · rw [Fin.snoc_castSucc, Fin.append_right]
          have : (Fin.natAdd n b).castSucc = Fin.natAdd n b.castSucc := by ext; rfl
          rw [this, Fin.append_right, Fin.snoc_castSucc]
    · rintro ⟨ys, h⟩
      refine ⟨Fin.init ys, ys (Fin.last k), ?_⟩
      convert h using 1
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hlast : Fin.last (n + k) = Fin.natAdd n (Fin.last k) := by ext; rfl
        have h1 : Fin.snoc (α := fun _ ↦ M) (Fin.append xs (Fin.init ys))
            (ys (Fin.last k)) (Fin.last (n + k)) = ys (Fin.last k) :=
          Fin.snoc_last _ _
        have h2 : Fin.append xs ys (Fin.last (n + k)) = ys (Fin.last k) := by
          rw [hlast, Fin.append_right]
        exact h1.trans h2.symm
      · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
        · rw [Fin.snoc_castSucc, Fin.append_left]
          have : (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a := by ext; rfl
          rw [this, Fin.append_left]
        · rw [Fin.snoc_castSucc, Fin.append_right]
          have : (Fin.natAdd n b).castSucc = Fin.natAdd n b.castSucc := by ext; rfl
          rw [this, Fin.append_right, Fin.init]

private def liftSnoc {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  fun i ↦ Fin.lastCases (Fin.last n) (fun j ↦ (f j).castSucc) i

private theorem liftSnoc_snoc {M : Type*} {m n : ℕ} (f : Fin m → Fin n)
    (xs : Fin n → M) (a : M) :
    Fin.snoc xs a ∘ liftSnoc f = Fin.snoc (xs ∘ f) a := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [liftSnoc]
  · simp [liftSnoc]

private def relabelBound {L : Language} {α : Type*} :
    ∀ {m n : ℕ}, (Fin m → Fin n) → L.BoundedFormula α m → L.BoundedFormula α n
  | _, _, _, .falsum => .falsum
  | _, _, f, .equal t₁ t₂ =>
      .equal (t₁.relabel (Sum.map id f)) (t₂.relabel (Sum.map id f))
  | _, _, f, .rel R ts =>
      .rel R (fun i ↦ (ts i).relabel (Sum.map id f))
  | _, _, f, .imp φ₁ φ₂ =>
      .imp (relabelBound f φ₁) (relabelBound f φ₂)
  | _, _, f, .all φ =>
      .all (relabelBound (liftSnoc f) φ)

private theorem realize_relabelBound {L : Language} {M : Type*} [L.Structure M] {α : Type*} :
    ∀ {m n : ℕ} (f : Fin m → Fin n) (φ : L.BoundedFormula α m) (v : α → M) (xs : Fin n → M),
      (relabelBound f φ).Realize v xs ↔ φ.Realize v (xs ∘ f)
  | _, _, _, .falsum, _, _ => Iff.rfl
  | _, _, f, .equal t₁ t₂, v, xs => by
    simp only [relabelBound, BoundedFormula.Realize, Term.realize_relabel]
    have hcomp : Sum.elim v xs ∘ Sum.map id f = Sum.elim v (xs ∘ f) := by
      funext x; cases x <;> rfl
    rw [hcomp]
  | _, _, f, .rel R ts, v, xs => by
    simp only [relabelBound, BoundedFormula.Realize, Term.realize_relabel]
    have hcomp : Sum.elim v xs ∘ Sum.map id f = Sum.elim v (xs ∘ f) := by
      funext x; cases x <;> rfl
    simp only [hcomp]
  | _, _, f, .imp φ₁ φ₂, v, xs => by
    simp only [relabelBound, BoundedFormula.Realize,
      realize_relabelBound f φ₁ v xs, realize_relabelBound f φ₂ v xs]
  | _, _, f, .all φ, v, xs => by
    simp only [relabelBound, BoundedFormula.Realize]
    refine forall_congr' fun a ↦ ?_
    rw [realize_relabelBound (liftSnoc f) φ v (Fin.snoc xs a), liftSnoc_snoc]

/-- Parameter-free membership formula $z \in^\star y$ eliminating the parameters
$u_0, \ldots, u_k$ via $\pi_k$ (`cantor_robinson.tex`, lines 467–471), with free bound-variable
slots `(0 ↦ y, 1 ↦ z)` matching `![w, a]` in `UnnestedBoundedRankEquiv`. -/
private def starMemFormula {k : ℕ} (φ : robinsonLang.BoundedFormula Empty (2 + (k + 1))) :
    robinsonLang.BoundedFormula Empty 2 :=
  let eqPart : robinsonLang.BoundedFormula Empty (2 + (k + 2)) :=
    (&0 =' iterPairTerm k (fun j : Fin (k + 2) ↦ &(Fin.natAdd 2 j)))
  let φPart : robinsonLang.BoundedFormula Empty (2 + (k + 2)) :=
    relabelBound (fun i : Fin (2 + (k + 1)) ↦
      if i.1 = 0 then (1 : Fin (2 + (k + 2)))
      else if i.1 = 1 then Fin.natAdd 2 0
      else Fin.natAdd 2 ⟨i.1 - 1, by omega⟩) φ
  exsLast (k := k + 2) (eqPart ⊓ φPart)

private theorem fin_append2_0 {M : Type*} {n : ℕ} (w z : M) (ys : Fin n → M) :
    Fin.append ![w, z] ys (0 : Fin (2 + n)) = w :=
  Fin.append_left ![w, z] ys (0 : Fin 2)

private theorem fin_append2_1 {M : Type*} {n : ℕ} (w z : M) (ys : Fin n → M) :
    Fin.append ![w, z] ys (⟨1, by omega⟩ : Fin (2 + n)) = z := by
  have h1 : (⟨1, by omega⟩ : Fin (2 + n)) = Fin.castAdd n (1 : Fin 2) := by ext; rfl
  rw [h1, Fin.append_left]
  rfl

private theorem realize_starMemFormula {M : Type*} [robinsonLang.Structure M] {k : ℕ}
    (φ : robinsonLang.BoundedFormula Empty (2 + (k + 1))) (w z : M) :
    (starMemFormula φ).Realize Empty.elim ![w, z] ↔
      ∃ (y₀ : M) (u : Fin (k + 1) → M),
        w = iterPairEval M k (Fin.cons y₀ u) ∧
        φ.Realize Empty.elim (Fin.append ![z, y₀] u) := by
  simp only [starMemFormula, realize_exsLast, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_iterPairTerm, realize_relabelBound,
    Function.comp_apply, Term.realize_var, Sum.elim_inr]
  constructor
  · rintro ⟨ys, heq, hφ⟩
    refine ⟨ys 0, Fin.tail ys, ?_, ?_⟩
    · rw [Fin.cons_self_tail ys]
      have h0 : Fin.append ![w, z] ys (0 : Fin (2 + (k + 2))) = w := fin_append2_0 w z ys
      have harg : (fun j : Fin (k + 2) ↦ Fin.append ![w, z] ys (Fin.natAdd 2 j)) = ys := by
        funext j; exact Fin.append_right ![w, z] ys j
      simpa only [h0, harg] using heq
    · convert hφ using 1
      funext i
      rcases i with ⟨i, hi⟩
      by_cases hi0 : i = 0
      · subst hi0
        have h1 : (1 : Fin (2 + (k + 2))) = ⟨1, by omega⟩ := by
          ext; change (1 : ℕ) % (2 + (k + 2)) = 1; exact Nat.mod_eq_of_lt (by omega)
        change Fin.append ![z, ys 0] (Fin.tail ys) 0 = Fin.append ![w, z] ys 1
        rw [h1, fin_append2_0, fin_append2_1]
      · by_cases hi1 : i = 1
        · subst hi1
          have hL : Fin.append ![z, ys 0] (Fin.tail ys) ⟨1, hi⟩ = ys 0 :=
            fin_append2_1 z (ys 0) (Fin.tail ys)
          have hR : Fin.append ![w, z] ys (Fin.natAdd 2 (0 : Fin (k + 2))) = ys 0 :=
            Fin.append_right ![w, z] ys 0
          dsimp only [Function.comp_apply]
          simp only [hi0, ↓reduceIte]
          rw [hL, hR]
        · have hsub : i - 2 < k + 1 := by omega
          have heq_l : Fin.append ![z, ys 0] (Fin.tail ys) ⟨i, hi⟩ = ys ⟨i - 1, by omega⟩ := by
            have : (⟨i, hi⟩ : Fin (2 + (k + 1))) = Fin.natAdd 2 ⟨i - 2, hsub⟩ := by
              ext; simp; omega
            rw [this, Fin.append_right, Fin.tail]
            congr 1; ext; simp; omega
          have heq_r : Fin.append ![w, z] ys (Fin.natAdd 2 ⟨i - 1, by omega⟩) =
              ys ⟨i - 1, by omega⟩ := Fin.append_right ![w, z] ys ⟨i - 1, by omega⟩
          dsimp only [Function.comp_apply]
          simp only [hi0, hi1, ↓reduceIte]
          rw [heq_l, heq_r]
  · rintro ⟨y₀, u, hw, hφ⟩
    refine ⟨Fin.cons y₀ u, ?_, ?_⟩
    · have h0 : Fin.append ![w, z] (Fin.cons y₀ u) (0 : Fin (2 + (k + 2))) = w :=
        fin_append2_0 w z (Fin.cons y₀ u)
      have harg : (fun j : Fin (k + 2) ↦
          Fin.append ![w, z] (Fin.cons y₀ u) (Fin.natAdd 2 j)) = Fin.cons y₀ u := by
        funext j; exact Fin.append_right ![w, z] (Fin.cons y₀ u) j
      simpa only [h0, harg] using hw
    · convert hφ using 1
      funext i
      rcases i with ⟨i, hi⟩
      by_cases hi0 : i = 0
      · subst hi0
        have h1 : (1 : Fin (2 + (k + 2))) = ⟨1, by omega⟩ := by
          ext; change (1 : ℕ) % (2 + (k + 2)) = 1; exact Nat.mod_eq_of_lt (by omega)
        change Fin.append ![w, z] (Fin.cons y₀ u) 1 = Fin.append ![z, y₀] u 0
        rw [h1, fin_append2_1, fin_append2_0]
      · by_cases hi1 : i = 1
        · subst hi1
          have hL : Fin.append ![w, z] (Fin.cons y₀ u) (Fin.natAdd 2 (0 : Fin (k + 2))) = y₀ := by
            rw [Fin.append_right]; rfl
          have hR : Fin.append ![z, y₀] u ⟨1, hi⟩ = y₀ := fin_append2_1 z y₀ u
          dsimp only [Function.comp_apply]
          simp only [hi0, ↓reduceIte]
          rw [hL, hR]
        · have hsub : i - 2 < k + 1 := by omega
          have heq_l : Fin.append ![z, y₀] u ⟨i, hi⟩ = u ⟨i - 2, hsub⟩ := by
            have : (⟨i, hi⟩ : Fin (2 + (k + 1))) = Fin.natAdd 2 ⟨i - 2, hsub⟩ := by
              ext; simp; omega
            rw [this, Fin.append_right]
          have heq_r : Fin.append ![w, z] (Fin.cons y₀ u) (Fin.natAdd 2 ⟨i - 1, by omega⟩) =
              u ⟨i - 2, hsub⟩ := by
            rw [Fin.append_right]
            have : (⟨i - 1, by omega⟩ : Fin (k + 2)) = Fin.succ ⟨i - 2, hsub⟩ := by
              ext; simp; omega
            rw [this, Fin.cons_succ]
          dsimp only [Function.comp_apply]
          simp only [hi0, hi1, ↓reduceIte]
          rw [heq_l, heq_r]

/-- Corollary 3 (`cantor_robinson.tex`, lines 434–521):
$\mathsf{Q} + \Theta$ is not a Vaught theory (does not directly interpret $\mathsf{VS}$). -/
theorem not_isVaughtTheory_qThetaTheory : ¬ IsVaughtTheory qThetaTheory := by
  intro hvaught
  rw [isVaughtTheory_iff] at hvaught
  have : Nonempty MModel := ⟨Sum.inl 0⟩
  obtain ⟨k, φ, p, hmod⟩ := hvaught.exists_rel_of_model MModel
  rw [modelsSetTheoryWithRel_vaughtSetTheory_iff] at hmod
  have hθ : MModel ⊨ thetaSentence :=
    realize_thetaSentence.mpr (models_qThetaTheory_iff.mp instModelQThetaTheoryMModel).2
  let ψ : robinsonLang.BoundedFormula Empty 2 := starMemFormula φ
  let N : ℕ := ψ.unnest.quantifierRank
  let A : Finset MModel := witnessFinset N
  -- By `(*)` applied to `A`, pick a code `w ∈ MModel` whose `∈⋆`-extension is exactly `A`.
  have hcode : ∃ w : MModel, ∀ z : MModel, ψ.Realize Empty.elim ![w, z] ↔ z ∈ A := by
    by_cases hAemp : A = ∅
    · obtain ⟨y₀, hy₀⟩ := hmod.1
      refine ⟨iterPairEval MModel k (Fin.cons y₀ p), fun z ↦ ?_⟩
      rw [realize_starMemFormula, hAemp]
      simp only [Finset.notMem_empty, iff_false]
      rintro ⟨y₀', u', heq, hφ⟩
      have hcons := iterPairEval_injective hθ k heq
      have hy : y₀ = y₀' := by simpa using congr_fun hcons 0
      have hu : p = u' := by funext j; simpa using congr_fun hcons j.succ
      subst hy; subst hu
      exact hy₀ z hφ
    · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAemp
      have hpos : 0 < A.card := Finset.card_pos.mpr hne
      let e : Fin A.card ≃ ↥(A : Set MModel) :=
        (Fintype.equivFinOfCardEq (by simp)).symm
      let m : ℕ := A.card - 1
      have hm : m + 1 = A.card := Nat.sub_add_cancel hpos
      let xs : Fin (m + 1) → MModel := fun i ↦ (e (i.cast hm)).1
      obtain ⟨y₀, hy₀⟩ := hmod.2 m xs
      refine ⟨iterPairEval MModel k (Fin.cons y₀ p), fun z ↦ ?_⟩
      rw [realize_starMemFormula]
      constructor
      · rintro ⟨y₀', u', heq, hφ⟩
        have hcons := iterPairEval_injective hθ k heq
        have hy : y₀ = y₀' := by simpa using congr_fun hcons 0
        have hu : p = u' := by funext j; simpa using congr_fun hcons j.succ
        subst hy; subst hu
        rcases (hy₀ z).mp hφ with ⟨i, rfl⟩
        exact (e (i.cast hm)).2
      · intro hzA
        refine ⟨y₀, p, rfl, (hy₀ z).mpr ?_⟩
        let i₀ : Fin A.card := e.symm ⟨z, hzA⟩
        refine ⟨i₀.cast hm.symm, ?_⟩
        simp [xs, i₀]
  obtain ⟨w, hw⟩ := hcode
  obtain ⟨a, haA, b, hbA, hequiv⟩ := mModel_unnestedBoundedRankEquiv N w
  have hunnest := (unnestedBoundedRankEquiv_iff.mp hequiv) ψ.unnest ψ.unnest_isUnnested le_rfl
  rw [BoundedFormula.realize_unnest, BoundedFormula.realize_unnest, hw a, hw b] at hunnest
  exact hbA (hunnest.mp haA)

/-- Consequence of Corollary 3: $\mathsf{Q} + \Theta$ is not sequential (since every sequential
theory is a Vaught theory). -/
theorem not_isSequentialDirect_qThetaTheory : ¬ IsSequentialDirect qThetaTheory :=
  fun h ↦ not_isVaughtTheory_qThetaTheory h.isVaughtTheory

/-! ### Corollary 4: Tree-theory Corollary (`cantor_robinson.tex`, lines 572–598) -/

/-- Corollary 4 (`cantor_robinson.tex`, lines 572–598): the tree theory $\mathsf{T}$ of
Kristiansen and Murwanashyaka is not a Vaught theory. -/
theorem not_isVaughtTheory_treeTheory : ¬ IsVaughtTheory treeTheory :=
  not_isVaughtTheory_treeTheory_of_qThetaTheory not_isVaughtTheory_qThetaTheory

/-- Consequence of Corollary 4: $\mathsf{T}$ is not sequential. -/
theorem not_isSequentialDirect_treeTheory : ¬ IsSequentialDirect treeTheory :=
  not_isSequentialDirect_treeTheory_of_qThetaTheory not_isSequentialDirect_qThetaTheory

end Papers.arxiv_2509_15191
