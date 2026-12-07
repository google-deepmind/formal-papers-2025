module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fisac, "Markov's conjecture on
   integral necklaces", arXiv:2501.15550, https://arxiv.org/abs/2501.15550v3, DOI:
   https://doi.org/10.1112/blms.70178. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15550.WordNonLinking
public import Papers.arxiv_2501_15550.NecklaceReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive Small-Variation Words and the Converse Non-Linking Classification

This module formalizes the converse direction of the combinatorial planar-boundary non-linking
characterization of primitive closed curves on the once-punctured torus: it defines positive
small-variation words `posSmallVarWord`, the lexicographic ray orders `fwdLexLt` and `bwdLexLt`,
the linking criterion `raysLink_pos_iff` for positive words, and proves that `[a]`, the
commutator `[a, b, a⁻¹, b⁻¹]`, every primitive lower Christoffel word, and every positive
small-variation word arising from a necklace in `NecklaceN` with entries `≥ 1` are primitive,
cyclically reduced, and non-linking.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2501_15550

public section

/-! ## Positive Small-Variation Words and the Converse Direction -/

/-- The Type-3 positive word `a b^{n_1} ··· a b^{n_r}` associated to a list of positive
exponents. -/
def posSmallVarWord (ns : List ℕ) : List Letter :=
  ns.flatMap fun n ↦ letA :: List.replicate n letB

/-- Defining equation for `posSmallVarWord`. -/
theorem posSmallVarWord_def (ns : List ℕ) :
    posSmallVarWord ns = ns.flatMap fun n ↦ letA :: List.replicate n letB := by
  rw [posSmallVarWord]

/-- `posSmallVarWord` is `balancedWordOfList` mapped via `false ↦ letA, true ↦ letB`. -/
theorem posSmallVarWord_eq_map_balancedWordOfList (ns : List ℕ) :
    posSmallVarWord ns = (balancedWordOfList ns).map (fun b ↦ if b then letB else letA) := by
  rw [posSmallVarWord_def, balancedWordOfList_def, List.map_flatMap]
  congr 1; funext n; simp

/-- Concatenation compatibility of `posSmallVarWord`. -/
@[simp]
theorem posSmallVarWord_append (xs ys : List ℕ) :
    posSmallVarWord (xs ++ ys) = posSmallVarWord xs ++ posSmallVarWord ys := by
  simp [posSmallVarWord_def]

/-- `posSmallVarWord` preserves cyclic rotation equivalence. -/
theorem posSmallVarWord_isRotated {xs ys : List ℕ} (h : xs ~r ys) :
    posSmallVarWord xs ~r posSmallVarWord ys := by
  rw [posSmallVarWord_eq_map_balancedWordOfList, posSmallVarWord_eq_map_balancedWordOfList]
  exact (balancedWordOfList_isRotated h).map _

/-- Lexicographic order on positive rays over `{a, b}` with `b < a`. -/
def fwdLexLt (α β : ℕ → Letter) : Prop :=
  ∃ n : ℕ, (∀ k < n, α k = β k) ∧ α n = letB ∧ β n = letA

/-- Defining equation for `fwdLexLt`. -/
theorem fwdLexLt_def (α β : ℕ → Letter) :
    fwdLexLt α β = (∃ n : ℕ, (∀ k < n, α k = β k) ∧ α n = letB ∧ β n = letA) := by
  rw [fwdLexLt]

/-- Lexicographic order on negative rays over `{a⁻¹, b⁻¹}` with `b⁻¹ < a⁻¹`. -/
def bwdLexLt (α β : ℕ → Letter) : Prop :=
  ∃ n : ℕ, (∀ k < n, α k = β k) ∧ α n = letBInv ∧ β n = letAInv

/-- Defining equation for `bwdLexLt`. -/
theorem bwdLexLt_def (α β : ℕ → Letter) :
    bwdLexLt α β = (∃ n : ℕ, (∀ k < n, α k = β k) ∧ α n = letBInv ∧ β n = letAInv) := by
  rw [bwdLexLt]

private theorem rayLt_iff_fwdLexLt {α β : ℕ → Letter}
    (hα : ∀ n, α n = letA ∨ α n = letB) (hβ : ∀ n, β n = letA ∨ β n = letB) :
    rayLt α β ↔ fwdLexLt α β := by
  rw [rayLt_def, fwdLexLt_def]
  constructor
  · rintro ⟨n, hpre, hlt⟩
    refine ⟨n, hpre, ?_⟩
    by_cases hn : n = 0
    · subst hn; simp only [↓reduceIte] at hlt
      rcases hα 0 with ha | ha <;> rcases hβ 0 with hb | hb <;>
        rw [ha, hb] at hlt
      · exact absurd hlt (lt_irrefl _)
      · simp only [letterRank_letA, letterRank_letB] at hlt
        exact absurd hlt (by decide)
      · exact ⟨ha, hb⟩
      · exact absurd hlt (lt_irrefl _)
    · simp only [hn, ↓reduceIte] at hlt
      have hp : α (n - 1) = β (n - 1) := hpre (n - 1) (by omega)
      rw [hp] at hlt
      rcases hβ (n - 1) with hprev | hprev <;>
        rcases hα n with ha | ha <;> rcases hβ n with hb | hb <;>
        rw [hprev, ha, hb] at hlt
      all_goals
        first
        | exact ⟨ha, hb⟩
        | exact absurd hlt (lt_irrefl _)
        | (simp only [stepRank_def, letterRank_letA, letterRank_letB] at hlt
           exact absurd hlt (by decide))
  · rintro ⟨n, hpre, ha, hb⟩
    refine ⟨n, hpre, ?_⟩
    by_cases hn : n = 0
    · subst hn; simp only [↓reduceIte, ha, hb, letterRank_letA, letterRank_letB]; decide
    · simp only [hn, ↓reduceIte]
      have hp : α (n - 1) = β (n - 1) := hpre (n - 1) (by omega)
      rw [hp, ha, hb]
      rcases hβ (n - 1) with hprev | hprev <;>
        simp only [hprev, stepRank_def, letterRank_letA, letterRank_letB] <;> decide

private theorem rayLt_iff_bwdLexLt_of_eq_zero {α β : ℕ → Letter}
    (hα : ∀ n, α n = letAInv ∨ α n = letBInv) (hβ : ∀ n, β n = letAInv ∨ β n = letBInv)
    (h0 : α 0 = β 0) :
    rayLt α β ↔ bwdLexLt α β := by
  rw [rayLt_def, bwdLexLt_def]
  constructor
  · rintro ⟨n, hpre, hlt⟩
    refine ⟨n, hpre, ?_⟩
    by_cases hn : n = 0
    · subst hn; simp [h0] at hlt
    · simp only [hn, ↓reduceIte] at hlt
      have hp : α (n - 1) = β (n - 1) := hpre (n - 1) (by omega)
      rw [hp] at hlt
      rcases hβ (n - 1) with hprev | hprev <;>
        rcases hα n with ha | ha <;> rcases hβ n with hb | hb <;>
        rw [hprev, ha, hb] at hlt
      all_goals
        first
        | exact ⟨ha, hb⟩
        | exact absurd hlt (lt_irrefl _)
        | (simp only [stepRank_def, letterRank_letAInv, letterRank_letBInv] at hlt
           exact absurd hlt (by decide))
  · rintro ⟨n, hpre, ha, hb⟩
    refine ⟨n, hpre, ?_⟩
    by_cases hn : n = 0
    · subst hn; rw [ha, hb] at h0; exact absurd h0 letBInv_ne_letAInv
    · simp only [hn, ↓reduceIte]
      have hp : α (n - 1) = β (n - 1) := hpre (n - 1) (by omega)
      rw [hp, ha, hb]
      rcases hβ (n - 1) with hprev | hprev <;>
        simp only [hprev, stepRank_def, letterRank_letAInv, letterRank_letBInv] <;> decide

/-- Exact linking characterization for chords with negative backward rays (`{a⁻¹, b⁻¹}`) and
positive forward rays (`{a, b}`). -/
theorem raysLink_pos_iff {u₁ v₁ u₂ v₂ : ℕ → Letter}
    (hu₁ : ∀ n, u₁ n = letAInv ∨ u₁ n = letBInv) (hv₁ : ∀ n, v₁ n = letA ∨ v₁ n = letB)
    (hu₂ : ∀ n, u₂ n = letAInv ∨ u₂ n = letBInv) (hv₂ : ∀ n, v₂ n = letA ∨ v₂ n = letB) :
    RaysLink u₁ v₁ u₂ v₂ ↔
      (fwdLexLt v₁ v₂ ∧ bwdLexLt u₁ u₂) ∨ (fwdLexLt v₂ v₁ ∧ bwdLexLt u₂ u₁) := by
  have hlt_aInv_v : ∀ u v : ℕ → Letter, u 0 = letAInv → (v 0 = letA ∨ v 0 = letB) → rayLt u v := by
    intro u v hu hv; apply rayLt_of_letterRank_lt
    rcases hv with hv | hv <;>
      simp only [hu, hv, letterRank_letAInv, letterRank_letA, letterRank_letB] <;> decide
  have hlt_v_bInv : ∀ u v : ℕ → Letter, u 0 = letBInv → (v 0 = letA ∨ v 0 = letB) → rayLt v u := by
    intro u v hu hv; apply rayLt_of_letterRank_lt
    rcases hv with hv | hv <;>
      simp only [hu, hv, letterRank_letBInv, letterRank_letA, letterRank_letB] <;> decide
  have hne_fwd : ∀ a b : ℕ → Letter, (∀ n, a n = letA ∨ a n = letB) →
      (∀ n, b n = letA ∨ b n = letB) → (rayLt a b ↔ fwdLexLt a b) :=
    fun _ _ ha hb ↦ rayLt_iff_fwdLexLt ha hb
  rcases hu₁ 0 with h1 | h1 <;> rcases hu₂ 0 with h2 | h2
  · have h1lt : rayLt u₁ v₁ := hlt_aInv_v u₁ v₁ h1 (hv₁ 0)
    have h2lt : rayLt u₂ v₂ := hlt_aInv_v u₂ v₂ h2 (hv₂ 0)
    have h12 : rayLt u₁ v₂ := hlt_aInv_v u₁ v₂ h1 (hv₂ 0)
    have h21 : rayLt u₂ v₁ := hlt_aInv_v u₂ v₁ h2 (hv₁ 0)
    rw [raysLink_iff_of_lt h1lt h2lt, rayLt_iff_bwdLexLt_of_eq_zero hu₁ hu₂ (h1.trans h2.symm),
      rayLt_iff_bwdLexLt_of_eq_zero hu₂ hu₁ (h2.trans h1.symm), hne_fwd v₁ v₂ hv₁ hv₂,
      hne_fwd v₂ v₁ hv₂ hv₁]
    tauto
  · have h1lt : rayLt u₁ v₁ := hlt_aInv_v u₁ v₁ h1 (hv₁ 0)
    have h2lt : rayLt v₂ u₂ := hlt_v_bInv u₂ v₂ h2 (hv₂ 0)
    have h1v2 : rayLt u₁ v₂ := hlt_aInv_v u₁ v₂ h1 (hv₂ 0)
    have hv12 : rayLt v₁ u₂ := hlt_v_bInv u₂ v₁ h2 (hv₁ 0)
    have hnb : ¬ bwdLexLt u₁ u₂ := by
      rw [bwdLexLt_def]
      rintro ⟨n, hpre, ha, _⟩
      by_cases hn : n = 0
      · subst hn; rw [h1] at ha; exact absurd ha letAInv_ne_letBInv
      · have := hpre 0 (Nat.pos_of_ne_zero hn); rw [h1, h2] at this
        exact absurd this letAInv_ne_letBInv
    have hb21 : bwdLexLt u₂ u₁ :=
      bwdLexLt_def u₂ u₁ ▸ ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), h2, h1⟩
    rw [raysLink_comm_right, raysLink_iff_of_lt h1lt h2lt, hne_fwd v₂ v₁ hv₂ hv₁]
    constructor
    · rintro (⟨_, hv21, _⟩ | ⟨h21, _, _⟩)
      · exact Or.inr ⟨hv21, hb21⟩
      · exact absurd h1v2 (rayLt_asymm h21)
    · rintro (⟨_, h⟩ | ⟨hv21, _⟩)
      · exact absurd h hnb
      · exact Or.inl ⟨h1v2, hv21, hv12⟩
  · have h1lt : rayLt v₁ u₁ := hlt_v_bInv u₁ v₁ h1 (hv₁ 0)
    have h2lt : rayLt u₂ v₂ := hlt_aInv_v u₂ v₂ h2 (hv₂ 0)
    have h2v1 : rayLt u₂ v₁ := hlt_aInv_v u₂ v₁ h2 (hv₁ 0)
    have hv21 : rayLt v₂ u₁ := hlt_v_bInv u₁ v₂ h1 (hv₂ 0)
    have hnb : ¬ bwdLexLt u₂ u₁ := by
      rw [bwdLexLt_def]
      rintro ⟨n, hpre, ha, _⟩
      by_cases hn : n = 0
      · subst hn; rw [h2] at ha; exact absurd ha letAInv_ne_letBInv
      · have := hpre 0 (Nat.pos_of_ne_zero hn); rw [h2, h1] at this
        exact absurd this letAInv_ne_letBInv
    have hb12 : bwdLexLt u₁ u₂ :=
      bwdLexLt_def u₁ u₂ ▸ ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), h1, h2⟩
    rw [raysLink_comm_left, raysLink_iff_of_lt h1lt h2lt, hne_fwd v₁ v₂ hv₁ hv₂]
    constructor
    · rintro (⟨h12, _, _⟩ | ⟨_, hv12, _⟩)
      · exact absurd h2v1 (rayLt_asymm h12)
      · exact Or.inl ⟨hv12, hb12⟩
    · rintro (⟨hv12, _⟩ | ⟨_, h⟩)
      · exact Or.inr ⟨h2v1, hv12, hv21⟩
      · exact absurd h hnb
  · have h1lt : rayLt v₁ u₁ := hlt_v_bInv u₁ v₁ h1 (hv₁ 0)
    have h2lt : rayLt v₂ u₂ := hlt_v_bInv u₂ v₂ h2 (hv₂ 0)
    have h12 : rayLt v₁ u₂ := hlt_v_bInv u₂ v₁ h2 (hv₁ 0)
    have h21 : rayLt v₂ u₁ := hlt_v_bInv u₁ v₂ h1 (hv₂ 0)
    rw [raysLink_comm_left, raysLink_comm_right, raysLink_iff_of_lt h1lt h2lt,
      rayLt_iff_bwdLexLt_of_eq_zero hu₁ hu₂ (h1.trans h2.symm),
      rayLt_iff_bwdLexLt_of_eq_zero hu₂ hu₁ (h2.trans h1.symm),
      hne_fwd v₁ v₂ hv₁ hv₂, hne_fwd v₂ v₁ hv₂ hv₁]
    tauto

/-- Type 1 (`[a]`) is primitive, cyclically reduced, and non-linking. -/
theorem isNonLinkingWord_singleton_letA :
    [letA].IsPrimitive ∧ IsCycReduced [letA] ∧ IsNonLinkingWord [letA] := by
  have hcyc : IsCycReduced [letA] :=
    isCycReduced_iff.mpr ⟨by simp, fun _ ↦ by simp [forwardRay_apply]⟩
  refine ⟨isPrimitive_singleton letA, hcyc, isNonLinkingWord_def _ ▸ ⟨hcyc, fun i j hlink ↦ ?_⟩⟩
  have h1 : ∀ k, forwardRay ([letA].rotate k) (by simp) = fun _ ↦ letA := fun _ ↦ by
    funext _; simp [forwardRay_apply]
  have h2 : ∀ k, backwardRay ([letA].rotate k) (by simp) = fun _ ↦ letAInv := fun _ ↦ by
    funext _; simp [backwardRay_apply]
  rw [h1, h1, h2, h2, raysLink_def] at hlink
  rcases hlink with ⟨h, _⟩ | ⟨h, _⟩
  · rw [rayCycLt_def] at h
    rcases h with ⟨h', _⟩ | ⟨h1', h2'⟩ | ⟨_, h'⟩
    · exact rayLt_irrefl _ h'
    · exact rayLt_asymm h1' h2'
    · exact rayLt_irrefl _ h'
  · rw [rayCycLt_def] at h
    rcases h with ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h1', h2'⟩
    · exact rayLt_irrefl _ h'
    · exact rayLt_irrefl _ h'
    · exact rayLt_asymm h1' h2'

/-- Type 2 (`[a, b, a⁻¹, b⁻¹]`) is primitive, cyclically reduced, and non-linking. -/
theorem isNonLinkingWord_commutator :
    [letA, letB, letAInv, letBInv].IsPrimitive ∧
    IsCycReduced [letA, letB, letAInv, letBInv] ∧
    IsNonLinkingWord [letA, letB, letAInv, letBInv] := by
  set w := [letA, letB, letAInv, letBInv]
  have hprim : w.IsPrimitive := by
    rw [List.isPrimitive_iff]
    refine ⟨by simp [w], fun d hd0 hd4 ↦ ?_⟩
    have : d = 1 ∨ d = 2 ∨ d = 3 := by simp [w] at hd4; omega
    rcases this with rfl | rfl | rfl <;> simp [w, List.rotate]
  have hcyc : IsCycReduced w := by
    rw [isCycReduced_def]; refine ⟨by simp [w], fun i ↦ ?_⟩
    fin_cases i <;> simp [w]
  refine ⟨hprim, hcyc, isNonLinkingWord_def _ ▸ ⟨hcyc, fun i j hlink ↦ ?_⟩⟩
  have hmod : ∀ k, w.rotate k = w.rotate (k % 4) := fun k ↦ (List.rotate_mod w k).symm
  have hfw_mod : ∀ k, forwardRay (w.rotate k) (by simp [w]) =
      forwardRay (w.rotate (k % 4)) (by simp [w]) := fun k ↦ by
    funext n; simp only [forwardRay_apply, hmod k]
  have hbw_mod : ∀ k, backwardRay (w.rotate k) (by simp [w]) =
      backwardRay (w.rotate (k % 4)) (by simp [w]) := fun k ↦ by
    funext n; rw [backwardRay_def, backwardRay_def, forwardRay_apply, forwardRay_apply]
    simp only [hmod k]
  have hlink' : RaysLink
      (backwardRay (w.rotate (i % 4)) (by simp [w]))
      (forwardRay (w.rotate (i % 4)) (by simp [w]))
      (backwardRay (w.rotate (j % 4)) (by simp [w]))
      (forwardRay (w.rotate (j % 4)) (by simp [w])) := by
    rwa [hbw_mod i, hfw_mod i, hbw_mod j, hfw_mod j] at hlink
  -- Explicit order of the 8 endpoints:
  -- fwd 2 < bwd 1 < fwd 1 < bwd 0 < fwd 0 < bwd 3 < fwd 3 < bwd 2
  set f : Fin 4 → ℕ → Letter := fun r ↦ forwardRay (w.rotate r.val) (by simp [w])
  set b : Fin 4 → ℕ → Letter := fun r ↦ backwardRay (w.rotate r.val) (by simp [w])
  have hf_val : ∀ r n, f r n = w[(n + r.val) % 4]'(Nat.mod_lt _ (by decide)) := fun r n ↦ by
    simp only [f, forwardRay_rotate w (by simp [w]), forwardRay_apply]; rfl
  have hb_val : ∀ r n,
      b r n = letterInv (w[(r.val + 4 - 1 - n % 4) % 4]'(Nat.mod_lt _ (by decide))) :=
    fun r n ↦ by simpa [b, w] using backwardRay_rotate w (by simp [w]) r.val n
  have hstep_lt : ∀ (α β : ℕ → Letter) (p q r : Letter),
      α 0 = p → β 0 = p → α 1 = q → β 1 = r →
      stepRank p q < stepRank p r → rayLt α β := by
    intro α β p q r hα0 hβ0 hα1 hβ1 hlt
    rw [rayLt_def]
    exact ⟨1, fun k hk ↦ by rw [Nat.lt_one_iff.mp hk, hα0, hβ0], by
      simpa [hα0, hβ0, hα1, hβ1] using hlt⟩
  have h01 : rayLt (f 2) (b 1) :=
    hstep_lt (f 2) (b 1) letAInv letBInv letB (by simp [hf_val, w]) (by simp [hb_val, w])
      (by simp [hf_val, w]) (by simp [hb_val, w])
      (by simp only [stepRank_def, letterRank_letAInv, letterRank_letBInv, letterRank_letB]; decide)
  have h12 : rayLt (b 1) (f 1) := rayLt_of_letterRank_lt (by
    rw [show b 1 0 = letAInv by simp [hb_val, w], show f 1 0 = letB by simp [hf_val, w]]
    simp only [letterRank_letAInv, letterRank_letB]; decide)
  have h23 : rayLt (f 1) (b 0) :=
    hstep_lt (f 1) (b 0) letB letAInv letA (by simp [hf_val, w]) (by simp [hb_val, w])
      (by simp [hf_val, w]) (by simp [hb_val, w])
      (by simp only [stepRank_def, letterRank_letB, letterRank_letAInv, letterRank_letA]; decide)
  have h34 : rayLt (b 0) (f 0) := rayLt_of_letterRank_lt (by
    rw [show b 0 0 = letB by simp [hb_val, w], show f 0 0 = letA by simp [hf_val, w]]
    simp only [letterRank_letB, letterRank_letA]; decide)
  have h45 : rayLt (f 0) (b 3) :=
    hstep_lt (f 0) (b 3) letA letB letBInv (by simp [hf_val, w]) (by simp [hb_val, w])
      (by simp [hf_val, w]) (by simp [hb_val, w])
      (by simp only [stepRank_def, letterRank_letA, letterRank_letB, letterRank_letBInv]; decide)
  have h56 : rayLt (b 3) (f 3) := rayLt_of_letterRank_lt (by
    rw [show b 3 0 = letA by simp [hb_val, w], show f 3 0 = letBInv by simp [hf_val, w]]
    simp only [letterRank_letA, letterRank_letBInv]; decide)
  have h67 : rayLt (f 3) (b 2) :=
    hstep_lt (f 3) (b 2) letBInv letA letAInv (by simp [hf_val, w]) (by simp [hb_val, w])
      (by simp [hf_val, w]) (by simp [hb_val, w])
      (by simp only [stepRank_def, letterRank_letBInv, letterRank_letA, letterRank_letAInv]; decide)
  -- Map each endpoint to its rank in `Fin 8` (order-embedding into `ℕ`)
  have hord : ∀ (p q : Fin 8), p < q →
      rayLt (![f 2, b 1, f 1, b 0, f 0, b 3, f 3, b 2] p)
            (![f 2, b 1, f 1, b 0, f 0, b 3, f 3, b 2] q) := by
    intro p q hpq
    have hstep : ∀ (k : ℕ) (hk : k + 1 < 8),
        rayLt (![f 2, b 1, f 1, b 0, f 0, b 3, f 3, b 2] ⟨k, by omega⟩)
              (![f 2, b 1, f 1, b 0, f 0, b 3, f 3, b 2] ⟨k + 1, hk⟩) := by
      intro k hk
      match k with
      | 0 => exact h01
      | 1 => exact h12
      | 2 => exact h23
      | 3 => exact h34
      | 4 => exact h45
      | 5 => exact h56
      | 6 => exact h67
    suffices ∀ d (a : ℕ) (ha : a + d + 1 < 8),
        rayLt (![f 2, b 1, f 1, b 0, f 0, b 3, f 3, b 2] ⟨a, by omega⟩)
              (![f 2, b 1, f 1, b 0, f 0, b 3, f 3, b 2] ⟨a + d + 1, ha⟩) by
      have := this (q.val - p.val - 1) p.val (by omega)
      have hq : (⟨p.val + (q.val - p.val - 1) + 1, by omega⟩ : Fin 8) = q := by
        ext; dsimp; omega
      simpa [hq] using this
    intro d; induction d with
    | zero => intro a ha; exact hstep a ha
    | succ d ih =>
      intro a ha
      exact rayLt_trans (ih a (by omega)) (hstep (a + d + 1) ha)
  have hnolink8 : ∀ (a₁ b₁ a₂ b₂ : Fin 8), a₁ < b₁ → a₂ < b₂ →
      ¬ ((a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∨ (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁)) →
      ¬ RaysLink (![f 2, b 1, f 1, b 0, f 0, b 3, f 3, b 2] a₁)
                 (![f 2, b 1, f 1, b 0, f 0, b 3, f 3, b 2] b₁)
                 (![f 2, b 1, f 1, b 0, f 0, b 3, f 3, b 2] a₂)
                 (![f 2, b 1, f 1, b 0, f 0, b 3, f 3, b 2] b₂) := by
    intro a₁ b₁ a₂ b₂ h1 h2 hno hl
    rw [raysLink_iff_of_lt (hord a₁ b₁ h1) (hord a₂ b₂ h2)] at hl
    have hlt_of : ∀ x y : Fin 8,
        rayLt (![f 2, b 1, f 1, b 0, f 0, b 3, f 3, b 2] x)
              (![f 2, b 1, f 1, b 0, f 0, b 3, f 3, b 2] y) → x < y := by
      intro x y hxy; by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · exact rayLt_irrefl _ hxy
      · exact rayLt_asymm (hord y x hgt) hxy
    rcases hl with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · exact hno (Or.inl ⟨hlt_of _ _ ha, hlt_of _ _ hb, hlt_of _ _ hc⟩)
    · exact hno (Or.inr ⟨hlt_of _ _ ha, hlt_of _ _ hb, hlt_of _ _ hc⟩)
  have hmain : ∀ r s : Fin 4, ¬ RaysLink (b r) (f r) (b s) (f s) := by
    intro r s hl
    fin_cases r <;> fin_cases s
    all_goals
      first
      | exact hnolink8 3 4 3 4 (by decide) (by decide) (by decide) hl
      | exact hnolink8 3 4 1 2 (by decide) (by decide) (by decide) hl
      | exact hnolink8 3 4 0 7 (by decide) (by decide) (by decide)
          ((raysLink_comm_right _ _ _ _).mp hl)
      | exact hnolink8 3 4 5 6 (by decide) (by decide) (by decide) hl
      | exact hnolink8 1 2 3 4 (by decide) (by decide) (by decide) hl
      | exact hnolink8 1 2 1 2 (by decide) (by decide) (by decide) hl
      | exact hnolink8 1 2 0 7 (by decide) (by decide) (by decide)
          ((raysLink_comm_right _ _ _ _).mp hl)
      | exact hnolink8 1 2 5 6 (by decide) (by decide) (by decide) hl
      | exact hnolink8 0 7 3 4 (by decide) (by decide) (by decide)
          ((raysLink_comm_left _ _ _ _).mp hl)
      | exact hnolink8 0 7 1 2 (by decide) (by decide) (by decide)
          ((raysLink_comm_left _ _ _ _).mp hl)
      | exact hnolink8 0 7 0 7 (by decide) (by decide) (by decide)
          ((raysLink_comm_left _ _ _ _).mp ((raysLink_comm_right _ _ _ _).mp hl))
      | exact hnolink8 0 7 5 6 (by decide) (by decide) (by decide)
          ((raysLink_comm_left _ _ _ _).mp hl)
      | exact hnolink8 5 6 3 4 (by decide) (by decide) (by decide) hl
      | exact hnolink8 5 6 1 2 (by decide) (by decide) (by decide) hl
      | exact hnolink8 5 6 0 7 (by decide) (by decide) (by decide)
          ((raysLink_comm_right _ _ _ _).mp hl)
      | exact hnolink8 5 6 5 6 (by decide) (by decide) (by decide) hl
  exact hmain ⟨i % 4, Nat.mod_lt i (by decide)⟩ ⟨j % 4, Nat.mod_lt j (by decide)⟩ hlink'

/-- Every primitive lower Christoffel word mapped via `false ↦ letA, true ↦ letB` is
non-linking. -/
theorem isNonLinkingWord_lowerChristoffel {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) :
    IsNonLinkingWord ((List.lowerChristoffel p q).map (fun b ↦ if b then letB else letA)) := by
  set w := (List.lowerChristoffel p q).map (fun b ↦ if b then letB else letA)
  set N := p + q
  have hlen : w.length = N := by simp [w, List.length_lowerChristoffel, N]
  have hN : 0 < N := by omega
  have hw : w ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hpos_mem : ∀ x ∈ w, x = letA ∨ x = letB := by
    intro x hx; simp only [w, List.mem_map] at hx
    rcases hx with ⟨b, _, rfl⟩; cases b <;> simp
  have hcyc : IsCycReduced w := by
    rw [isCycReduced_iff]; refine ⟨hw, fun n ↦ ?_⟩
    simp only [forwardRay_apply]
    rcases hpos_mem _ (List.getElem_mem _) with h1 | h1 <;>
      rcases hpos_mem _ (List.getElem_mem _) with h2 | h2 <;>
      rw [h1, h2] <;> simp
  have hstep : ∀ k : ℕ,
      w[k % w.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hw)) =
        if p ≤ (k * q) % N then letB else letA := by
    intro k
    have hk : k % N < N := Nat.mod_lt k hN
    have hget : w[k % w.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hw)) =
        if (List.lowerChristoffel p q)[k % N]'(by simpa [List.length_lowerChristoffel])
        then letB else letA := by
      simp only [w, List.getElem_map, hlen]
    rw [hget, List.getElem_lowerChristoffel p q hk]
    have hmod_eq : ((k % N) * q) % N = (k * q) % N := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hdiv_iff : ((k % N + 1) * q) / N > ((k % N) * q) / N ↔ p ≤ (k * q) % N := by
      rw [← hmod_eq]
      set r := ((k % N) * q) % N; set d := ((k % N) * q) / N
      have hr : r < N := Nat.mod_lt _ hN
      have hdiv : (k % N) * q = N * d + r := (Nat.div_add_mod _ _).symm
      have hadd : (k % N + 1) * q = N * d + (r + q) := by
        have : (k % N + 1) * q = (k % N) * q + q := by ring
        omega
      rw [hadd, Nat.mul_add_div hN]
      by_cases hp_le : p ≤ r
      · have hq1 : (r + q) / N = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        simp [hp_le, hq1]
      · have hq0 : (r + q) / N = 0 := Nat.div_eq_of_lt (by omega)
        simp [hp_le, hq0]
    change (if decide (((k % N + 1) * q) / N > ((k % N) * q) / N) = true then letB else letA) =
      if p ≤ (k * q) % N then letB else letA
    by_cases h : p ≤ (k * q) % N
    · simp only [h, ↓reduceIte, decide_eq_true_eq, hdiv_iff.mpr h]
    · simp only [h, ↓reduceIte, decide_eq_true_eq, mt hdiv_iff.mp h]
  have hcop_qN : Nat.Coprime q N := by
    have : N = p + q := rfl
    rw [this, Nat.coprime_add_self_right]; exact hcop.symm
  -- Order comparison for `r i < r j`
  have hfwd_of_lt : ∀ i j : ℕ, (i * q) % N < (j * q) % N →
      fwdLexLt (forwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw))
               (forwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw)) := by
    intro i j hij
    have hne : forwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw) ≠
        forwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw) := by
      intro heq
      have hprim_lc : (List.lowerChristoffel p q).IsPrimitive :=
        List.isPrimitive_lowerChristoffel hp hq hcop
      have hprim_w : w.IsPrimitive := by
        refine (isPrimitive_map_of_injective ?_).mpr hprim_lc
        intro a b hab; cases a <;> cases b <;> first | rfl | exact absurd hab (by simp)
      have hmod := (forwardRay_rotate_eq_iff hprim_w i j).mp heq
      rw [hlen] at hmod
      have : (i * q) % N = (j * q) % N := by rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
      omega
    classical
    have hex : ∃ n, forwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw) n ≠
        forwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw) n := by
      by_contra h; push Not at h; exact hne (funext h)
    let n := Nat.find hex
    have hn_ne : forwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw) n ≠
        forwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw) n := Nat.find_spec hex
    have hpre : ∀ k < n, forwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw) k =
        forwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw) k :=
      fun k hk ↦ by_contra (Nat.find_min hex hk)
    have hlt_inv : ∀ k ≤ n, ((k + i) * q) % N < ((k + j) * q) % N := by
      intro k; induction k with
      | zero => intro _; simpa using hij
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have heq_k := hpre k (by omega)
        rw [forwardRay_rotate w hw, forwardRay_rotate w hw, forwardRay_apply, forwardRay_apply,
          hstep, hstep] at heq_k
        set a := ((k + i) * q) % N; set b := ((k + j) * q) % N
        have ha : a < N := Nat.mod_lt _ hN; have hb : b < N := Nat.mod_lt _ hN
        have h1 : ((k + 1 + i) * q) % N = (a + q) % N := by
          rw [show (k + 1 + i) * q = (k + i) * q + q by ring]; simp [a, Nat.add_mod]
        have h2 : ((k + 1 + j) * q) % N = (b + q) % N := by
          rw [show (k + 1 + j) * q = (k + j) * q + q by ring]; simp [b, Nat.add_mod]
        rw [h1, h2]
        by_cases hap : p ≤ a <;> by_cases hbp : p ≤ b
        · have h1' : (a + q) % N = a + q - N := by
            conv_lhs => rw [show a + q = (a + q - N) + N by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2' : (b + q) % N = b + q - N := by
            conv_lhs => rw [show b + q = (b + q - N) + N by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1', h2']; omega
        · omega
        · simp only [hap, hbp, ↓reduceIte] at heq_k; exact absurd heq_k letA_ne_letB
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hlt_n := hlt_inv n le_rfl
    rw [forwardRay_rotate w hw, forwardRay_rotate w hw, forwardRay_apply, forwardRay_apply,
      hstep, hstep] at hn_ne
    rw [fwdLexLt_def]
    refine ⟨n, fun k hk ↦ (hpre k hk).symm, ?_⟩
    rw [forwardRay_rotate w hw, forwardRay_rotate w hw, forwardRay_apply, forwardRay_apply,
      hstep, hstep]
    by_cases ha : p ≤ ((n + i) * q) % N <;> by_cases hb : p ≤ ((n + j) * q) % N
    · simp only [ha, hb, ↓reduceIte] at hn_ne; exact absurd rfl hn_ne
    · omega
    · simp only [ha, hb, ↓reduceIte, and_self]
    · simp only [ha, hb, ↓reduceIte] at hn_ne; exact absurd rfl hn_ne
  have hbwd_of_lt : ∀ i j : ℕ, (i * q) % N < (j * q) % N →
      bwdLexLt (backwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw))
               (backwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw)) := by
    intro i j hij
    have hbwd_eq : ∀ k n : ℕ,
        backwardRay (w.rotate k) (by simpa [List.rotate_eq_nil_iff] using hw) n =
          if ((k * q) % N + n * p) % N < q then letBInv else letAInv := by
      intro k n
      rw [backwardRay_rotate w hw k n, hstep]
      have hkey : p ≤ ((k + w.length - 1 - n % w.length) * q) % N ↔
          ((k * q) % N + n * p) % N < q := by
        rw [hlen]
        set u := ((k * q) % N + n * p) % N
        set r := ((k + N - 1 - n % N) * q) % N
        have hu : u < N := Nat.mod_lt _ hN; have hr : r < N := Nat.mod_lt _ hN
        have hrel : (r + q) % N = u := by
          have h1 : (r + q) % N = ((k + N - 1 - n % N + 1) * q) % N := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; ring
          rw [h1]
          have hnm : n % N < N := Nat.mod_lt n hN
          have h2 : k + N - 1 - n % N + 1 = k + (N - n % N) := by omega
          rw [h2]
          have hmul : (k + (N - n % N)) * q + n % N * q = k * q + N * q := by
            have : (N - n % N) + n % N = N := by omega
            calc (k + (N - n % N)) * q + n % N * q = (k + ((N - n % N) + n % N)) * q := by ring
              _ = (k + N) * q := by rw [this]
              _ = k * q + N * q := by ring
          have h3 : (k * q + n * p) % N = ((k * q) % N + n * p) % N := by
            simp [Nat.add_mod]
          rw [show u = (k * q + n * p) % N from h3.symm]
          have h4 : (k + (N - n % N)) * q + (n / N) * N * p + (n % N) * N =
              (k * q + n * p) + N * q := by
            have hdiv : N * (n / N) + n % N = n := Nat.div_add_mod n N
            have hnp : n * p = (n / N) * N * p + (n % N) * p := by
              calc n * p = (N * (n / N) + n % N) * p := by rw [hdiv]
                _ = (n / N) * N * p + (n % N) * p := by ring
            have hnN : (n % N) * N = (n % N) * p + (n % N) * q := by
              rw [show N = p + q from rfl]; ring
            calc (k + (N - n % N)) * q + (n / N) * N * p + (n % N) * N
                = ((k + (N - n % N)) * q + (n % N) * q) +
                  ((n / N) * N * p + (n % N) * p) := by rw [hnN]; ring
              _ = (k * q + N * q) + n * p := by rw [hmul, ← hnp]
              _ = (k * q + n * p) + N * q := by ring
          have hmod_l : ((k + (N - n % N)) * q + (n / N) * N * p + (n % N) * N) % N =
              ((k + (N - n % N)) * q) % N := by
            rw [show (k + (N - n % N)) * q + (n / N) * N * p + (n % N) * N =
                (k + (N - n % N)) * q + ((n / N) * p + n % N) * N by ring,
              Nat.add_mul_mod_self_right]
          have hmod_r : ((k * q + n * p) + N * q) % N = (k * q + n * p) % N := by
            rw [show (k * q + n * p) + N * q = (k * q + n * p) + q * N by ring,
              Nat.add_mul_mod_self_right]
          rw [← hmod_l, h4, hmod_r]
        by_cases hpr : p ≤ r
        · have : (r + q) % N = r + q - N := by
            conv_lhs => rw [show r + q = (r + q - N) + N by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [← hrel, this]; simp only [hpr, true_iff]; omega
        · have : (r + q) % N = r + q := Nat.mod_eq_of_lt (by omega)
          rw [← hrel, this]; simp only [hpr, false_iff]; omega
      by_cases h : ((k * q) % N + n * p) % N < q
      · simp only [h, hkey.mpr h, ↓reduceIte, letterInv_letB]
      · simp only [h, mt hkey.mp h, ↓reduceIte, letterInv_letA]
    have hne : backwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw) ≠
        backwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw) := by
      intro heq
      have hprim_lc : (List.lowerChristoffel p q).IsPrimitive :=
        List.isPrimitive_lowerChristoffel hp hq hcop
      have hprim_w : w.IsPrimitive := by
        refine (isPrimitive_map_of_injective ?_).mpr hprim_lc
        intro a b hab; cases a <;> cases b <;> first | rfl | exact absurd hab (by simp)
      have hmod := (backwardRay_rotate_eq_iff hprim_w i j).mp heq
      rw [hlen] at hmod
      have : (i * q) % N = (j * q) % N := by rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
      omega
    classical
    have hex : ∃ n, backwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw) n ≠
        backwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw) n := by
      by_contra h; push Not at h; exact hne (funext h)
    let n := Nat.find hex
    have hn_ne : backwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw) n ≠
        backwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw) n := Nat.find_spec hex
    have hpre : ∀ k < n, backwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw) k =
        backwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw) k :=
      fun k hk ↦ by_contra (Nat.find_min hex hk)
    have hlt_inv : ∀ k ≤ n, ((i * q) % N + k * p) % N < ((j * q) % N + k * p) % N := by
      intro k; induction k with
      | zero =>
        intro _
        simp only [Nat.zero_mul, Nat.add_zero, Nat.mod_mod]
        exact hij
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have heq_k := hpre k (by omega)
        rw [hbwd_eq i k, hbwd_eq j k] at heq_k
        set a := ((i * q) % N + k * p) % N; set b := ((j * q) % N + k * p) % N
        have ha : a < N := Nat.mod_lt _ hN; have hb : b < N := Nat.mod_lt _ hN
        have h1 : ((i * q) % N + (k + 1) * p) % N = (a + p) % N := by
          rw [show (i * q) % N + (k + 1) * p = ((i * q) % N + k * p) + p by ring]
          simp [a, Nat.add_mod]
        have h2 : ((j * q) % N + (k + 1) * p) % N = (b + p) % N := by
          rw [show (j * q) % N + (k + 1) * p = ((j * q) % N + k * p) + p by ring]
          simp [b, Nat.add_mod]
        rw [h1, h2]
        by_cases haq : a < q <;> by_cases hbq : b < q
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        · simp only [haq, hbq, ↓reduceIte] at heq_k; exact absurd heq_k letBInv_ne_letAInv
        · omega
        · have h1' : (a + p) % N = a + p - N := by
            conv_lhs => rw [show a + p = (a + p - N) + N by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2' : (b + p) % N = b + p - N := by
            conv_lhs => rw [show b + p = (b + p - N) + N by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1', h2']; omega
    have hlt_n := hlt_inv n le_rfl
    rw [hbwd_eq i n, hbwd_eq j n] at hn_ne
    rw [bwdLexLt_def]
    refine ⟨n, hpre, ?_⟩
    rw [hbwd_eq i n, hbwd_eq j n]
    by_cases ha : ((i * q) % N + n * p) % N < q <;> by_cases hb : ((j * q) % N + n * p) % N < q
    · simp only [ha, hb, ↓reduceIte] at hn_ne; exact absurd rfl hn_ne
    · simp only [ha, hb, ↓reduceIte, and_self]
    · omega
    · simp only [ha, hb, ↓reduceIte] at hn_ne; exact absurd rfl hn_ne
  rw [isNonLinkingWord_def]
  refine ⟨hcyc, fun i j hlink ↦ ?_⟩
  have hfw_mem : ∀ k n, forwardRay (w.rotate k) (by simpa [List.rotate_eq_nil_iff] using hw) n =
      letA ∨ forwardRay (w.rotate k) (by simpa [List.rotate_eq_nil_iff] using hw) n = letB :=
    fun k n ↦ by
      rw [forwardRay_rotate w hw, forwardRay_apply]; exact hpos_mem _ (List.getElem_mem _)
  have hbw_mem : ∀ k n, backwardRay (w.rotate k) (by simpa [List.rotate_eq_nil_iff] using hw) n =
      letAInv ∨ backwardRay (w.rotate k) (by simpa [List.rotate_eq_nil_iff] using hw) n =
      letBInv := fun k n ↦ by
    rw [backwardRay_rotate w hw k n]
    rcases hpos_mem _ (List.getElem_mem _) with h | h <;> rw [h] <;> simp
  rw [raysLink_pos_iff (hbw_mem i) (hfw_mem i) (hbw_mem j) (hfw_mem j)] at hlink
  have hfwd_asymm : ∀ α β, fwdLexLt α β → ¬ fwdLexLt β α := by
    intro α β h1 h2
    rw [fwdLexLt_def] at h1 h2
    rcases h1 with ⟨n₁, hp₁, ha₁, hb₁⟩; rcases h2 with ⟨n₂, hp₂, ha₂, hb₂⟩
    rcases lt_trichotomy n₁ n₂ with h | rfl | h
    · have := hp₂ n₁ h; rw [ha₁, hb₁] at this; exact absurd this letA_ne_letB
    · rw [ha₁] at hb₂; exact absurd hb₂ letB_ne_letA
    · have := hp₁ n₂ h; rw [ha₂, hb₂] at this; exact absurd this letA_ne_letB
  have hbwd_asymm : ∀ α β, bwdLexLt α β → ¬ bwdLexLt β α := by
    intro α β h1 h2
    rw [bwdLexLt_def] at h1 h2
    rcases h1 with ⟨n₁, hp₁, ha₁, hb₁⟩; rcases h2 with ⟨n₂, hp₂, ha₂, hb₂⟩
    rcases lt_trichotomy n₁ n₂ with h | rfl | h
    · have := hp₂ n₁ h; rw [ha₁, hb₁] at this; exact absurd this letAInv_ne_letBInv
    · rw [ha₁] at hb₂; exact absurd hb₂ letBInv_ne_letAInv
    · have := hp₁ n₂ h; rw [ha₂, hb₂] at this; exact absurd this letAInv_ne_letBInv
  rcases lt_trichotomy ((i * q) % N) ((j * q) % N) with hlt | heq | hgt
  · rcases hlink with ⟨hf, _⟩ | ⟨_, hb⟩
    · exact hfwd_asymm _ _ (hfwd_of_lt i j hlt) hf
    · exact hbwd_asymm _ _ (hbwd_of_lt i j hlt) hb
  · have hmod : i % N = j % N := by
      have h1 : (i * q) % N = (j * q) % N := heq
      have h2 : i % N * q % N = j % N * q % N := by
        simpa [Nat.mul_mod] using h1
      have hdvd : N ∣ (max (i % N) (j % N) - min (i % N) (j % N)) * q := by
        have : ∀ a b, a ≤ b → a * q % N = b * q % N → N ∣ (b - a) * q := by
          intro a b hab hEq
          have hsub : (b - a) * q + a * q = b * q := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hab]
          exact (Nat.dvd_iff_mod_eq_zero).mpr (by
            have hda := Nat.div_add_mod (a * q) N
            have hdb := Nat.div_add_mod (b * q) N
            have : (b - a) * q = N * ((b * q) / N - (a * q) / N) := by
              have : (a * q) / N ≤ (b * q) / N :=
                Nat.div_le_div_right (Nat.mul_le_mul_right q hab)
              rw [Nat.mul_sub]; omega
            rw [this, Nat.mul_mod_right])
        rcases le_total (i % N) (j % N) with h | h
        · rw [max_eq_right h, min_eq_left h]; exact this _ _ h h2
        · rw [max_eq_left h, min_eq_right h]; exact this _ _ h h2.symm
      have hdvd' : N ∣ max (i % N) (j % N) - min (i % N) (j % N) :=
        hcop_qN.symm.dvd_of_dvd_mul_right hdvd
      have hlt_diff : max (i % N) (j % N) - min (i % N) (j % N) < N := by
        have := Nat.mod_lt i hN; have := Nat.mod_lt j hN; omega
      have hzero : max (i % N) (j % N) - min (i % N) (j % N) = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd' hlt_diff
      omega
    have hfw_eq : forwardRay (w.rotate i) (by simpa [List.rotate_eq_nil_iff] using hw) =
        forwardRay (w.rotate j) (by simpa [List.rotate_eq_nil_iff] using hw) := by
      funext n
      rw [forwardRay_rotate w hw, forwardRay_rotate w hw, forwardRay_apply, forwardRay_apply]
      congr 1; rw [hlen, Nat.add_mod, hmod, ← Nat.add_mod]
    rcases hlink with ⟨hf, _⟩ | ⟨hf, _⟩
    · rw [hfw_eq] at hf; exact hfwd_asymm _ _ hf hf
    · rw [hfw_eq] at hf; exact hfwd_asymm _ _ hf hf
  · rcases hlink with ⟨_, hb⟩ | ⟨hf, _⟩
    · exact hbwd_asymm _ _ (hbwd_of_lt j i hgt) hb
    · exact hfwd_asymm _ _ (hfwd_of_lt j i hgt) hf

/-- Type 3 (converse): every primitive small-variation necklace of positive integers produces a
primitive, cyclically reduced, non-linking positive word. -/
theorem isNonLinkingWord_posSmallVarWord {ns : List ℕ}
    (hpos : ∀ n ∈ ns, 1 ≤ n)
    (hmem : ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) ∈ NecklaceN) :
    (posSmallVarWord ns).IsPrimitive ∧
    IsCycReduced (posSmallVarWord ns) ∧
    IsNonLinkingWord (posSmallVarWord ns) := by
  have hns_ne : ns ≠ [] := by
    intro h; subst h; exact ne_nil_of_mem_necklaceN hmem rfl
  obtain ⟨⟨⟨x, y, m⟩, hp⟩, hEq⟩ := necklaceNEquivParamN.symm.surjective ⟨_, hmem⟩
  have hcyc : christoffelNecklace x y (m : ℤ) = ((ns.map Int.ofNat : List ℤ) : Cycle ℤ) := by
    have := congrArg Subtype.val hEq
    simpa [necklaceNEquivParamN_symm_apply] using this
  rw [mem_paramN_iff] at hp
  have hxy : 0 < x + y := by rcases hp with ⟨hx, _, _, _⟩ | ⟨rfl, rfl⟩ <;> omega
  have hrot_bool := balancedWordOfList_isRotated_of_eq_christoffel hxy hcyc.symm
  have hrot : posSmallVarWord ns ~r
      (List.lowerChristoffel (x + y) (m * x + (m + 1) * y)).map
        (fun b ↦ if b then letB else letA) := by
    rw [posSmallVarWord_eq_map_balancedWordOfList]
    exact hrot_bool.map _
  have hm_ge : 1 ≤ m := by
    by_contra hm0; push Not at hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    rw [Nat.cast_zero] at hcyc
    have h0mem : (0 : ℤ) ∈ christoffelNecklace x y 0 := by
      rw [christoffelNecklace_def, Cycle.mem_coe_iff, mem_christoffelList_iff]
      left; exact ⟨by rcases hp with ⟨hx, _, _, _⟩ | ⟨rfl, rfl⟩ <;> omega, rfl⟩
    rw [hcyc, Cycle.mem_coe_iff, List.mem_map] at h0mem
    rcases h0mem with ⟨n, hn, hn0⟩
    have hn_eq : n = 0 := Int.ofNat.inj hn0
    have := hpos n hn; omega
  have hcop : Nat.Coprime (x + y) (m * x + (m + 1) * y) := by
    have h1 : m * x + (m + 1) * y = (x + y) * m + y := by ring
    rw [h1, Nat.coprime_mul_left_add_right]
    rcases hp with ⟨_, _, _, hxy_cop⟩ | ⟨rfl, rfl⟩
    · exact (Nat.coprime_add_self_right.mpr hxy_cop.symm).symm
    · simp
  have hq_pos : 1 ≤ m * x + (m + 1) * y := by
    rcases hp with ⟨hx, _, _, _⟩ | ⟨rfl, rfl⟩ <;> nlinarith
  have hnl := (isNonLinkingWord_of_isRotated hrot).mpr
    (isNonLinkingWord_lowerChristoffel hxy hq_pos hcop)
  have hprim : (posSmallVarWord ns).IsPrimitive := by
    rw [isPrimitive_of_isRotated hrot]
    refine (isPrimitive_map_of_injective ?_).mpr
      (List.isPrimitive_lowerChristoffel hxy hq_pos hcop)
    intro a b hab; cases a <;> cases b <;> first | rfl | exact absurd hab (by simp)
  exact ⟨hprim, hnl.isCycReduced, hnl⟩

end

end Papers.arxiv_2501_15550
