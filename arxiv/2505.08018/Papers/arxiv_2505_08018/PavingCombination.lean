module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Sebastian Degen, "The
   polytope of all $q$-rank functions", arXiv:2505.08018, https://arxiv.org/abs/2505.08018v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.Paving
public import PaperLib.Combinatorics.QMatroid.Polymatroid
public import Papers.arxiv_2505_08018.ConvexCombination

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Combinations of Paving $q$-Matroids

Section 5 (`\label{sec: paving_conx_comb}`, lines 734–939) of Gianira N. Alfarano and Sebastian
Degen, *The polytope of all $q$-rank functions* (`arXiv:2505.08018`): Prop. 5.1, Ex. 5.3, Def. 5.4,
Rem. 5.5, Thm. 5.6, Rem. 5.7, Cor. 5.8, Rem. 5.9, Lem. 5.10, Thms. 5.11–5.12, Cor. 5.13, boundary
counterexamples on `Fin 3 → ZMod 2`, and a joint witness on `Fin 4 → ZMod 2`.

## Formalization Notes

1. **Lemma 5.10(3) (L858–861)**: claims $\mathcal{Z}_{\mathcal{M}_{\mathcal{S}}} = \mathcal{S} \cup
   \{E, \langle 0 \rangle\}$ for $1 \le k \le n - 1$. For $\mathcal{S} \ne \emptyset$, $E \in J$ is
   not cyclic at $k = n - 1$ (`lem510_counterexample_k_eq_n_sub_one`) and $\langle 0 \rangle \in I$
   is not a flat at $k = 1$ (`lem510_counterexample_k_eq_one`). `paving_isCyclicFlat_iff_exact` is
   exact for $1 \le k \le n - 1$; `paving_isCyclicFlat_iff_of_two_le` recovers the stated form
   when $(2 \le k \land k + 2 \le n) \lor \mathcal{S} = \emptyset$.
2. **Theorem 5.12 (L898–919) & Corollary 5.13 (L923–931)**: assume no loops for $1 \le k \le n - 1$,
   but at $k = 1$ each $S \in \mathcal{S}_i$ is a loop of $\mathcal{M}_i$ and not cyclic in
   $\mathcal{M}$ (`thm512_counterexample_k_eq_one`). Both stated formulas hold for
   $2 \le k \le n - 1$ (`pavingConvComb_isCyclic_iff`, `pavingConvComb_isCyclicFlat_iff`); at
   $k = 1$, exact sets are $\{\langle 0 \rangle\} \cup \mathcal{L}(E)_{\ge 2}$ and
   $\{\langle 0 \rangle, E\}$ (`pavingConvComb_k_one_isCyclic_iff`,
   `pavingConvComb_k_one_isCyclicFlat_iff`).
-/

public section

namespace Papers.arxiv_2505_08018

open Combinatorics Submodule

section Subsets
variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E]

/-- The set `I` from Lemma 5.10(1): `(k - 1)`-subspaces contained in some member of `𝒮`. -/
def pavingSubHypers (k : ℕ) (𝒮 : Set (Submodule F E)) : Set (Submodule F E) :=
  {H : Submodule F E | Module.finrank F H = k - 1 ∧ ∃ S ∈ 𝒮, H ≤ S}
theorem pavingSubHypers_def (k : ℕ) (𝒮 : Set (Submodule F E)) : pavingSubHypers k 𝒮 =
    {H : Submodule F E | Module.finrank F H = k - 1 ∧ ∃ S ∈ 𝒮, H ≤ S} := by rfl
@[simp] theorem mem_pavingSubHypers_iff (k : ℕ) (𝒮 : Set (Submodule F E)) (H : Submodule F E) :
    H ∈ pavingSubHypers k 𝒮 ↔ Module.finrank F H = k - 1 ∧ ∃ S ∈ 𝒮, H ≤ S := by rfl

/-- The set `J` from Lemma 5.10(2): `(k + 1)`-subspaces containing some member of `𝒮`. -/
def pavingSupOvers (k : ℕ) (𝒮 : Set (Submodule F E)) : Set (Submodule F E) :=
  {Y : Submodule F E | Module.finrank F Y = k + 1 ∧ ∃ S ∈ 𝒮, S ≤ Y}
theorem pavingSupOvers_def (k : ℕ) (𝒮 : Set (Submodule F E)) : pavingSupOvers k 𝒮 =
    {Y : Submodule F E | Module.finrank F Y = k + 1 ∧ ∃ S ∈ 𝒮, S ≤ Y} := by rfl
@[simp] theorem mem_pavingSupOvers_iff (k : ℕ) (𝒮 : Set (Submodule F E)) (Y : Submodule F E) :
    Y ∈ pavingSupOvers k 𝒮 ↔ Module.finrank F Y = k + 1 ∧ ∃ S ∈ 𝒮, S ≤ Y := by rfl
end Subsets

section Main
variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-! ### 1. Paving Construction & Uniform Special Case (Prop. 5.1, Ex. 5.3) -/

/-- Proposition 5.1: `QMatroid.ofPavingCollection` is a rank-`k` paving $q$-matroid whose
circuits of rank `k - 1` are precisely `𝒮`. -/
theorem pavingConstruction_isPaving_and_circuits {k : ℕ} {𝒮 : Set (Submodule F E)}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E) (h𝒮 : QMatroid.IsPavingCollection k 𝒮) :
    let M := QMatroid.ofPavingCollection hk1 hkn h𝒮
    M.rank = k ∧ M.IsPaving ∧ ∀ C : Submodule F E, (M.IsCircuit C ∧ M.rk C = k - 1) ↔ C ∈ 𝒮 :=
  ⟨QMatroid.ofPavingCollection_rank hk1 hkn h𝒮, QMatroid.ofPavingCollection_isPaving hk1 hkn h𝒮,
    QMatroid.ofPavingCollection_isCircuit_and_rk_eq_sub_one_iff hk1 hkn h𝒮⟩

/-- Example 5.3: `𝒮 = ∅` gives `QMatroid.uniform F E k` with `(k + 1)`-subspaces as circuits. -/
theorem pavingConstruction_empty_eq_uniform {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k + 1 ≤ Module.finrank F E) :
    let M := QMatroid.ofPavingCollection hk1 hkn
      (QMatroid.isPavingCollection_empty (F := F) (E := E) k)
    M = QMatroid.uniform F E k ∧ ∀ C : Submodule F E, M.IsCircuit C ↔ Module.finrank F C = k + 1 :=
  ⟨QMatroid.ofPavingCollection_empty hk1 hkn _, fun C ↦ by
    rw [QMatroid.ofPavingCollection_empty, QMatroid.uniform_isCircuit_iff]⟩

/-! ### 2. $\mu$-Paving $q$-Polymatroids (Def. 5.4 & Rem. 5.5) -/

/-- Maximum dimension among `μ`-independent subspaces of `M` (nonempty via `⊥`, bounded above). -/
noncomputable def maxMuIndepDim (M : QPolymatroid F E) (μ : ℚ) : ℕ :=
  sSup ((fun V : Submodule F E ↦ Module.finrank F V) '' {V : Submodule F E | M.IsMuIndep μ V})
theorem maxMuIndepDim_def (M : QPolymatroid F E) (μ : ℚ) : maxMuIndepDim M μ =
    sSup ((fun V : Submodule F E ↦ Module.finrank F V) ''
      {V : Submodule F E | M.IsMuIndep μ V}) := by rfl
private lemma muIndepDimSet_ne (M : QPolymatroid F E) (μ : ℚ) : ((fun V : Submodule F E ↦
    Module.finrank F V) '' {V : Submodule F E | M.IsMuIndep μ V}).Nonempty :=
  ⟨0, ⊥, M.isMuIndep_bot μ, finrank_bot F E⟩
private lemma muIndepDimSet_bdd (M : QPolymatroid F E) (μ : ℚ) : BddAbove ((fun V : Submodule F E ↦
    Module.finrank F V) '' {V : Submodule F E | M.IsMuIndep μ V}) :=
  ⟨Module.finrank F E, by rintro _ ⟨V, _, rfl⟩; exact Submodule.finrank_le V⟩

/-- Every `μ`-independent subspace has dimension at most `maxMuIndepDim M μ`. -/
theorem finrank_le_maxMuIndepDim_of_isMuIndep {M : QPolymatroid F E} {μ : ℚ} {V : Submodule F E}
    (hV : M.IsMuIndep μ V) : Module.finrank F V ≤ maxMuIndepDim M μ :=
  le_csSup (muIndepDimSet_bdd M μ) ⟨V, hV, rfl⟩
/-- Lower-bound introduction for `maxMuIndepDim M μ` from a `μ`-independent witness. -/
theorem le_maxMuIndepDim {M : QPolymatroid F E} {μ : ℚ} {V : Submodule F E} {d : ℕ}
    (hV : M.IsMuIndep μ V) (hd : d ≤ Module.finrank F V) : d ≤ maxMuIndepDim M μ :=
  hd.trans (finrank_le_maxMuIndepDim_of_isMuIndep hV)
/-- `maxMuIndepDim M μ` is attained by some `μ`-independent subspace. -/
theorem exists_isMuIndep_finrank_eq_maxMuIndepDim (M : QPolymatroid F E) (μ : ℚ) :
    ∃ V : Submodule F E, M.IsMuIndep μ V ∧ Module.finrank F V = maxMuIndepDim M μ :=
  Nat.sSup_mem (muIndepDimSet_ne M μ) (muIndepDimSet_bdd M μ)
/-- `maxMuIndepDim M μ` is at most `Module.finrank F E`. -/
theorem maxMuIndepDim_le_finrank (M : QPolymatroid F E) (μ : ℚ) :
    maxMuIndepDim M μ ≤ Module.finrank F E :=
  csSup_le (muIndepDimSet_ne M μ) (by rintro _ ⟨V, _, rfl⟩; exact Submodule.finrank_le V)

/-- Definition 5.4: `M` is `μ`-paving if every `μ`-circuit has dimension `≥ maxMuIndepDim M μ`. -/
def IsMuPaving (M : QPolymatroid F E) (μ : ℚ) : Prop :=
  ∀ C : Submodule F E, M.IsMuCircuit μ C → maxMuIndepDim M μ ≤ Module.finrank F C
theorem isMuPaving_def (M : QPolymatroid F E) (μ : ℚ) : IsMuPaving M μ ↔
    ∀ C : Submodule F E, M.IsMuCircuit μ C → maxMuIndepDim M μ ≤ Module.finrank F C := by rfl
/-- Elementwise characterization of `IsMuPaving M μ`. -/
theorem isMuPaving_iff_forall_isMuIndep_le (M : QPolymatroid F E) (μ : ℚ) :
    IsMuPaving M μ ↔ ∀ C : Submodule F E, M.IsMuCircuit μ C →
      ∀ V : Submodule F E, M.IsMuIndep μ V → Module.finrank F V ≤ Module.finrank F C :=
  ⟨fun h C hC V hV ↦ (finrank_le_maxMuIndepDim_of_isMuIndep hV).trans (h C hC), fun h C hC ↦ by
    obtain ⟨V, hV, hdim⟩ := exists_isMuIndep_finrank_eq_maxMuIndepDim M μ; exact hdim ▸ h C hC V hV⟩

/-- Every rational $q$-polymatroid `M` with denominator `μ` admits a `μ`-independent subspace
`V` achieving `M.rk V = M.rank`. -/
theorem exists_isMuIndep_rk_eq_rank_of_isDenominator {M : QPolymatroid F E} {μ : ℚ}
    (hμ : M.IsDenominator μ) :
    ∃ V : Submodule F E, M.IsMuIndep μ V ∧ M.rk V = M.rank := by
  classical
  let S : Set ℕ :=
    (fun V : Submodule F E ↦ Module.finrank F V) '' {V : Submodule F E | M.IsMuIndep μ V}
  have hS_ne : S.Nonempty := muIndepDimSet_ne M μ
  have hS_bdd : BddAbove S := muIndepDimSet_bdd M μ
  let s : ℕ := maxMuIndepDim M μ
  obtain ⟨V, hV, hVdim⟩ := Nat.sSup_mem hS_ne hS_bdd
  change Module.finrank F V = s at hVdim
  refine ⟨V, hV, le_antisymm (M.rk_le_rank V) ?_⟩
  by_contra hlt; push Not at hlt
  have hnot : ¬ ∀ x : E, M.rk (V ⊔ F ∙ x) = M.rk V := fun hall ↦ by
    have htop := M.rk_sup_eq_of_forall_mem (V := V) (W := ⊤) fun x _ ↦ hall x
    rw [sup_top_eq, M.rk_top] at htop; linarith
  push Not at hnot; obtain ⟨x, hx⟩ := hnot
  have hVx_lt : M.rk V < M.rk (V ⊔ F ∙ x) := lt_of_le_of_ne (M.rk_mono le_sup_left) (Ne.symm hx)
  have hxV : x ∉ V := fun hxV ↦ hVx_lt.ne
    (congrArg M.rk (sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hxV)))).symm
  have hstep : (1 : ℝ) / (μ : ℝ) ≤ M.rk (V ⊔ F ∙ x) - M.rk V := by
    obtain ⟨hμposQ, hμint⟩ := (QPolymatroid.isDenominator_def M μ).mp hμ
    obtain ⟨k₁, hk₁⟩ := hμint V
    obtain ⟨k₂, hk₂⟩ := hμint (V ⊔ F ∙ x)
    have hμpos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast hμposQ
    have hlt_k : k₁ < k₂ := by
      have : (k₁ : ℝ) < (k₂ : ℝ) := by
        rw [← hk₁, ← hk₂]; exact mul_lt_mul_of_pos_left hVx_lt hμpos
      exact_mod_cast this
    have hk_diff : (1 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
      have hle : (1 : ℝ) + (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast (by omega : 1 + k₁ ≤ k₂)
      linarith
    rw [div_le_iff₀ hμpos, sub_mul, mul_comm _ (μ : ℝ), mul_comm _ (μ : ℝ), hk₁, hk₂]
    exact hk_diff
  have hVx_ind : M.IsMuIndep μ (V ⊔ F ∙ x) := (QPolymatroid.isMuIndep_def M μ _).mpr fun J hJ ↦ by
    have hV_ind : ∀ K ≤ V, (Module.finrank F K : ℝ) / (μ : ℝ) ≤ M.rk K :=
      (QPolymatroid.isMuIndep_def M μ V).mp hV
    by_cases hJV : J ≤ V
    · exact hV_ind J hJV
    · obtain ⟨y, hyJ, hyV⟩ := IsConcreteLE.not_le_iff_exists.mp hJV
      have hJVx_eq : V ⊔ J = V ⊔ F ∙ x := by
        refine le_antisymm (sup_le le_sup_left hJ) (sup_le le_sup_left ?_)
        obtain ⟨v, hvV, a, ha, hvy⟩ := mem_sup.mp (hJ hyJ)
        rcases mem_span_singleton.mp ha with ⟨c, rfl⟩
        have hc0 : c ≠ 0 := fun hc0 ↦ by
          rw [hc0, zero_smul, add_zero] at hvy; exact hyV (hvy ▸ hvV)
        have hxc : x = c⁻¹ • (y - v) := by
          rw [← hvy, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [span_le, Set.singleton_subset_iff, hxc]
        exact smul_mem _ _ (sub_mem (mem_sup_right hyJ) (mem_sup_left hvV))
      have hinf_lt : Module.finrank F ↥(V ⊓ J) < Module.finrank F J :=
        Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge inf_le_right fun h ↦ hJV (h.trans inf_le_left))
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq V J
      rw [hJVx_eq, Submodule.finrank_sup_span_singleton hxV] at hmod
      have hinf_eq : Module.finrank F ↥(V ⊓ J) + 1 = Module.finrank F J := by omega
      have hVinf : (Module.finrank F ↥(V ⊓ J) : ℝ) / (μ : ℝ) ≤ M.rk (V ⊓ J) :=
        hV_ind _ inf_le_left
      have hsub := M.rk_submodular V J; rw [hJVx_eq] at hsub
      have hdim_cast : (Module.finrank F J : ℝ) = (Module.finrank F ↥(V ⊓ J) : ℝ) + 1 := by
        exact_mod_cast hinf_eq.symm
      rw [hdim_cast, add_div]; linarith
  have hdim_le : Module.finrank F ↥(V ⊔ F ∙ x) ≤ s := finrank_le_maxMuIndepDim_of_isMuIndep hVx_ind
  rw [Submodule.finrank_sup_span_singleton hxV, hVdim] at hdim_le; omega

/-- Remark 5.5: for any denominator `μ` of `M`, `M.rank ≤ maxMuIndepDim M μ`. -/
theorem rank_le_maxMuIndepDim_of_isDenominator {M : QPolymatroid F E} {μ : ℚ}
    (hμ : M.IsDenominator μ) : M.rank ≤ (maxMuIndepDim M μ : ℝ) := by
  obtain ⟨V, hV, hrk⟩ := exists_isMuIndep_rk_eq_rank_of_isDenominator hμ
  exact (hrk ▸ M.rk_le_finrank V).trans (by exact_mod_cast finrank_le_maxMuIndepDim_of_isMuIndep hV)

/-- Remark 5.5: if `M` is `μ`-paving with denominator `μ`, every `μ`-circuit has dimension
at least `M.rank`. -/
theorem IsMuPaving.rank_le_finrank_of_isMuCircuit {M : QPolymatroid F E} {μ : ℚ}
    (hpav : IsMuPaving M μ) (hμ : M.IsDenominator μ) {C : Submodule F E}
    (hC : M.IsMuCircuit μ C) : M.rank ≤ (Module.finrank F C : ℝ) :=
  (rank_le_maxMuIndepDim_of_isDenominator hμ).trans (by exact_mod_cast hpav C hC)

/-! ### 3. $\mu$-Pavingness of Convex Combinations (Thm. 5.6, Rem. 5.7, Cor. 5.8, Rem. 5.9) -/

/-- Remark 5.7: four-branch piecewise rank formula for `q • M_{𝒮₁} + (1 - q) • M_{𝒮₂}`. -/
theorem pavingConvComb_rk_cases {k : ℕ} {𝒮₁ 𝒮₂ : Set (Submodule F E)}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮₁ : QMatroid.IsPavingCollection k 𝒮₁) (h𝒮₂ : QMatroid.IsPavingCollection k 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) (X : Submodule F E) :
    let M₁ := QMatroid.ofPavingCollection hk1 hkn h𝒮₁
    let M₂ := QMatroid.ofPavingCollection hk1 hkn h𝒮₂
    let M := qMatroidRatConvComb M₁ M₂ q hq0.le hq1.le
    (Module.finrank F X ≤ k ∧ X ∉ 𝒮₁ ∧ X ∉ 𝒮₂ → M.rk X = (Module.finrank F X : ℝ)) ∧
    (X ∈ 𝒮₁ → M.rk X = (q : ℝ) * ((k : ℝ) - 1) + (1 - (q : ℝ)) * (k : ℝ)) ∧
    (X ∈ 𝒮₂ → M.rk X = (q : ℝ) * (k : ℝ) + (1 - (q : ℝ)) * ((k : ℝ) - 1)) ∧
    (k + 1 ≤ Module.finrank F X → M.rk X = (k : ℝ)) := by
  intro M₁ M₂ M; have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [hk1]
  refine ⟨fun ⟨hle, h1, h2⟩ ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_, fun hge ↦ ?_⟩
  · simp only [M, M₁, M₂, qMatroidRatConvComb_rk_apply, Nat.min_eq_left hle,
      QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮₁ h1,
      QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮₂ h2]; ring
  · simp only [M, M₁, M₂, qMatroidRatConvComb_rk_apply, h𝒮₁.finrank_eq h1, min_self, hk_sub,
      QMatroid.ofPavingCollection_rk_of_mem hk1 hkn h𝒮₁ h1,
      QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮₂ (Set.disjoint_left.mp hdisj h1)]
  · simp only [M, M₁, M₂, qMatroidRatConvComb_rk_apply, h𝒮₂.finrank_eq h2, min_self, hk_sub,
      QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮₁ (Set.disjoint_right.mp hdisj h2),
      QMatroid.ofPavingCollection_rk_of_mem hk1 hkn h𝒮₂ h2]
  · simp only [M, M₁, M₂, qMatroidRatConvComb_rk_apply,
      QMatroid.ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮₁ (V := X) (by omega),
      QMatroid.ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮₂ (V := X) (by omega)]; ring

private lemma isMuIndep_iff_div_le_of_const_above {M : QPolymatroid F E} {μ : ℚ} (hμ1 : 1 ≤ μ)
    {k : ℕ} (hM_le : ∀ X : Submodule F E, Module.finrank F X ≤ k → M.IsMuIndep μ X)
    (hM_ge : ∀ X : Submodule F E, k + 1 ≤ Module.finrank F X → M.rk X = k) (X : Submodule F E) :
    M.IsMuIndep μ X ↔ (Module.finrank F X : ℝ) / (μ : ℝ) ≤ (k : ℝ) := by
  refine ⟨fun hX ↦ ?_, fun hle ↦ (QPolymatroid.isMuIndep_def M μ X).mpr fun J hJX ↦ ?_⟩
  · by_cases hdim : Module.finrank F X ≤ k
    · exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hμ1)).trans (by exact_mod_cast hdim)
    · linarith [hM_ge X (by omega), (QPolymatroid.isMuIndep_def M μ X).mp hX X le_rfl]
  · by_cases hdimJ : Module.finrank F J ≤ k
    · exact (QPolymatroid.isMuIndep_def M μ J).mp (hM_le J hdimJ) J le_rfl
    · rw [hM_ge J (by omega)]
      have hJle : (Module.finrank F J : ℝ) ≤ (Module.finrank F X : ℝ) := by
        exact_mod_cast Submodule.finrank_mono hJX
      exact (div_le_div_of_nonneg_right hJle
        (by exact_mod_cast (by linarith : (0 : ℚ) ≤ μ))).trans hle

private lemma isMuPaving_of_const_above {M : QPolymatroid F E} {μ : ℚ} (hμ1 : 1 ≤ μ) {k : ℕ}
    (hM_le : ∀ X : Submodule F E, Module.finrank F X ≤ k → M.IsMuIndep μ X)
    (hM_ge : ∀ X : Submodule F E, k + 1 ≤ Module.finrank F X → M.rk X = k) : IsMuPaving M μ := by
  rw [isMuPaving_iff_forall_isMuIndep_le]; intro C hC V hV
  have hdep := ((QPolymatroid.isMuCircuit_def M μ C).mp hC).1
  rw [QPolymatroid.isMuDep_def, isMuIndep_iff_div_le_of_const_above hμ1 hM_le hM_ge] at hdep
  rw [isMuIndep_iff_div_le_of_const_above hμ1 hM_le hM_ge] at hV
  exact le_of_lt (by exact_mod_cast (div_lt_div_iff_of_pos_right (by exact_mod_cast
    (by linarith : (0 : ℚ) < μ))).mp (lt_of_le_of_lt hV (lt_of_not_ge hdep)))

private lemma pavingConvComb_all_le_indep_of_disjoint {k : ℕ} {𝒮₁ 𝒮₂ : Set (Submodule F E)}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E) (h𝒮₁ : QMatroid.IsPavingCollection k 𝒮₁)
    (h𝒮₂ : QMatroid.IsPavingCollection k 𝒮₂) (hdisj : Disjoint 𝒮₁ 𝒮₂) {q : ℚ} (hq0 : 0 < q)
    (hq1 : q < 1) (X : Submodule F E) (hle : Module.finrank F X ≤ k) :
    (qMatroidRatConvComb (QMatroid.ofPavingCollection hk1 hkn h𝒮₁)
      (QMatroid.ofPavingCollection hk1 hkn h𝒮₂) q hq0.le hq1.le).IsMuIndep (q.den : ℚ) X := by
  refine qMatroidRatConvComb_isMuIndep_den hq0 hq1 ?_
  by_cases h1 : X ∈ 𝒮₁
  · exact .inr ((QMatroid.ofPavingCollection_isIndep_iff hk1 hkn h𝒮₂ X).mpr
      ⟨hle, Set.disjoint_left.mp hdisj h1⟩)
  · exact .inl ((QMatroid.ofPavingCollection_isIndep_iff hk1 hkn h𝒮₁ X).mpr ⟨hle, h1⟩)

/-- Theorem 5.6: for disjoint `𝒮₁, 𝒮₂` (`1 ≤ k`, `k + 1 ≤ finrank F E`) and rational `0 < q < 1`,
`q • M_{𝒮₁} + (1 - q) • M_{𝒮₂}` is `q.den`-paving. -/
theorem pavingConvComb_isMuPaving {k : ℕ} {𝒮₁ 𝒮₂ : Set (Submodule F E)}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮₁ : QMatroid.IsPavingCollection k 𝒮₁) (h𝒮₂ : QMatroid.IsPavingCollection k 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsMuPaving (qMatroidRatConvComb (QMatroid.ofPavingCollection hk1 hkn h𝒮₁)
      (QMatroid.ofPavingCollection hk1 hkn h𝒮₂) q hq0.le hq1.le) (q.den : ℚ) :=
  isMuPaving_of_const_above (by exact_mod_cast q.den_pos)
    (pavingConvComb_all_le_indep_of_disjoint hk1 hkn h𝒮₁ h𝒮₂ hdisj hq0 hq1)
    fun X hge ↦ by simp only [qMatroidRatConvComb_rk_apply,
      QMatroid.ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮₁ (V := X) (by omega),
      QMatroid.ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮₂ (V := X) (by omega)]; ring

/-- Corollary 5.8: for least `s₀ ≥ k + 1` with some `s₀`-space having `rk X < s₀ / μ`,
`M.IsMuIndep μ X ↔ finrank F X ≤ s₀ - 1` and `M.IsMuCircuit μ C ↔ finrank F C = s₀`. -/
theorem pavingConvComb_isMuIndep_and_isMuCircuit_iff {k : ℕ} {𝒮₁ 𝒮₂ : Set (Submodule F E)}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮₁ : QMatroid.IsPavingCollection k 𝒮₁) (h𝒮₂ : QMatroid.IsPavingCollection k 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) {s₀ : ℕ}
    (hs₀ : IsLeast {s : ℕ | k + 1 ≤ s ∧ s ≤ Module.finrank F E ∧
      ∃ X : Submodule F E, Module.finrank F X = s ∧
        (qMatroidRatConvComb (QMatroid.ofPavingCollection hk1 hkn h𝒮₁)
          (QMatroid.ofPavingCollection hk1 hkn h𝒮₂) q hq0.le hq1.le).rk X <
            (s : ℝ) / ((q.den : ℚ) : ℝ)} s₀) :
    let M := qMatroidRatConvComb (QMatroid.ofPavingCollection hk1 hkn h𝒮₁)
      (QMatroid.ofPavingCollection hk1 hkn h𝒮₂) q hq0.le hq1.le
    (∀ X : Submodule F E, M.IsMuIndep (q.den : ℚ) X ↔ Module.finrank F X ≤ s₀ - 1) ∧
    (∀ C : Submodule F E, M.IsMuCircuit (q.den : ℚ) C ↔ Module.finrank F C = s₀) := by
  intro M; have hle_ind := pavingConvComb_all_le_indep_of_disjoint hk1 hkn h𝒮₁ h𝒮₂ hdisj hq0 hq1
  have hge : ∀ X : Submodule F E, k + 1 ≤ Module.finrank F X → M.rk X = k := fun X hX ↦ by
    simp only [M, qMatroidRatConvComb_rk_apply,
      QMatroid.ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮₁ (V := X) (by omega),
      QMatroid.ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮₂ (V := X) (by omega)]; ring
  obtain ⟨hs₀_ge, _, X₀, _, hX₀lt⟩ := hs₀.1
  have hlt0 : (k : ℝ) < (s₀ : ℝ) / ((q.den : ℚ) : ℝ) := by rwa [hge X₀ (by omega)] at hX₀lt
  have hind : ∀ X : Submodule F E, M.IsMuIndep (q.den : ℚ) X ↔ Module.finrank F X ≤ s₀ - 1 := by
    intro X; rw [isMuIndep_iff_div_le_of_const_above (by exact_mod_cast q.den_pos) hle_ind hge]
    refine ⟨fun hle ↦ by_contra fun hnot ↦ ?_, fun hle ↦ ?_⟩
    · have : (s₀ : ℝ) ≤ (Module.finrank F X : ℝ) := by exact_mod_cast (by omega : s₀ ≤ _)
      linarith [div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ ((q.den : ℚ) : ℝ))]
    · by_cases hdim : Module.finrank F X ≤ k
      · exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos)).trans
          (by exact_mod_cast hdim)
      · by_contra hnot
        have := hs₀.2 ⟨by omega, Submodule.finrank_le X, X, rfl,
          by rw [hge X (by omega)]; exact lt_of_not_ge hnot⟩; omega
  refine ⟨hind, fun C ↦ ?_⟩
  rw [QPolymatroid.isMuCircuit_def, QPolymatroid.isMuDep_def, hind]
  refine ⟨fun ⟨_, hmin⟩ ↦ by_contra fun hne ↦ ?_, fun hdim ↦ ⟨by omega, fun J hJC ↦ ?_⟩⟩
  · obtain ⟨D, hDC, hdimD⟩ := Submodule.exists_le_and_finrank_eq C (by omega : s₀ ≤ _)
    have := (hind D).mp (hmin D (lt_of_le_of_ne hDC fun heq ↦ hne (heq ▸ hdimD))); omega
  · rw [hind]; have := Submodule.finrank_lt_finrank_of_lt hJC; omega

/-- Remark 5.9 (`2 ≤ k`): `IsMuPaving M μ` holds without `Disjoint 𝒮₁ 𝒮₂` whenever `2 ≤ k`. -/
theorem pavingConvComb_isMuPaving_of_two_le {k : ℕ} {𝒮₁ 𝒮₂ : Set (Submodule F E)}
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮₁ : QMatroid.IsPavingCollection k 𝒮₁) (h𝒮₂ : QMatroid.IsPavingCollection k 𝒮₂)
    {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsMuPaving (qMatroidRatConvComb (QMatroid.ofPavingCollection (by omega) hkn h𝒮₁)
      (QMatroid.ofPavingCollection (by omega) hkn h𝒮₂) q hq0.le hq1.le) (q.den : ℚ) := by
  have hk1 : 1 ≤ k := by omega
  refine isMuPaving_of_const_above (k := k) (by exact_mod_cast q.den_pos)
    (fun X hX ↦ ?_) fun Y hY ↦ by
    simp only [qMatroidRatConvComb_rk_apply,
      QMatroid.ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮₁ (V := Y) (by omega),
      QMatroid.ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮₂ (V := Y) (by omega)]; ring
  have hden2 : 2 ≤ q.den := by
    have hmul := mul_lt_mul_of_pos_right hq1 (by exact_mod_cast q.den_pos : (0 : ℚ) < q.den)
    rw [Rat.mul_den_eq_num, one_mul] at hmul
    have : q.num < (q.den : ℤ) := by exact_mod_cast hmul
    have := Rat.num_pos.mpr hq0; omega
  rw [QPolymatroid.isMuIndep_def]; intro J hJX
  have hJle : Module.finrank F J ≤ k := (Submodule.finrank_mono hJX).trans hX
  by_cases h1 : J ∈ 𝒮₁
  · by_cases h2 : J ∈ 𝒮₂
    · have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [hk1]
      simp only [qMatroidRatConvComb_rk_apply, QMatroid.ofPavingCollection_rk_of_mem hk1 hkn h𝒮₁ h1,
        QMatroid.ofPavingCollection_rk_of_mem hk1 hkn h𝒮₂ h2, hk_sub]
      rw [show (q : ℝ) * ((k : ℝ) - 1) + (1 - (q : ℝ)) * ((k : ℝ) - 1) = (k - 1 : ℕ) by
        rw [hk_sub]; ring, h𝒮₁.finrank_eq h1, div_le_iff₀ (by exact_mod_cast q.den_pos)]
      exact_mod_cast (by omega : k ≤ (k - 1) * 2).trans (Nat.mul_le_mul_left (k - 1) hden2)
    · exact (QPolymatroid.isMuIndep_def _ _ J).mp (qMatroidRatConvComb_isMuIndep_den hq0 hq1
        (.inr ((QMatroid.ofPavingCollection_isIndep_iff hk1 hkn h𝒮₂ J).mpr ⟨hJle, h2⟩))) J le_rfl
  · exact (QPolymatroid.isMuIndep_def _ _ J).mp (qMatroidRatConvComb_isMuIndep_den hq0 hq1
      (.inl ((QMatroid.ofPavingCollection_isIndep_iff hk1 hkn h𝒮₁ J).mpr ⟨hJle, h1⟩))) J le_rfl

/-- Remark 5.9 (`𝒮₁ ≠ 𝒮₂` for all `1 ≤ k`): for `k = 1`, `𝒮₁ ≠ 𝒮₂` forces `Disjoint 𝒮₁ 𝒮₂`. -/
theorem pavingConvComb_isMuPaving_of_ne {k : ℕ} {𝒮₁ 𝒮₂ : Set (Submodule F E)}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮₁ : QMatroid.IsPavingCollection k 𝒮₁) (h𝒮₂ : QMatroid.IsPavingCollection k 𝒮₂)
    (hne : 𝒮₁ ≠ 𝒮₂) {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsMuPaving (qMatroidRatConvComb (QMatroid.ofPavingCollection hk1 hkn h𝒮₁)
      (QMatroid.ofPavingCollection hk1 hkn h𝒮₂) q hq0.le hq1.le) (q.den : ℚ) := by
  by_cases hk2 : 2 ≤ k
  · exact pavingConvComb_isMuPaving_of_two_le hk2 hkn h𝒮₁ h𝒮₂ hq0 hq1
  · obtain rfl : k = 1 := by omega
    exact pavingConvComb_isMuPaving hk1 hkn h𝒮₁ h𝒮₂ (Set.disjoint_left.mpr fun X h1 h2 ↦ hne <| by
      ext Y; exact ⟨fun hY ↦ (h𝒮₁.subsingleton_one hY h1).symm ▸ h2,
        fun hY ↦ (h𝒮₂.subsingleton_one hY h2).symm ▸ h1⟩) hq0 hq1

/-! ### 4. Flats, Cyclic Spaces, and Cyclic Flats of Paving $q$-Matroids (Lem. 5.10) -/

/-- Lemma 5.10(1): flats of `ofPavingCollection` are `(ℒ(E)_{≤ k-1} \ I) ∪ 𝒮 ∪ {⊤}`. -/
theorem paving_isFlat_iff {k : ℕ} {𝒮 : Set (Submodule F E)}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : QMatroid.IsPavingCollection k 𝒮) (X : Submodule F E) :
    (QMatroid.ofPavingCollection hk1 hkn h𝒮).IsFlat X ↔
      (Module.finrank F X ≤ k - 1 ∧ X ∉ pavingSubHypers k 𝒮) ∨ X ∈ 𝒮 ∨ X = ⊤ := by
  rw [QMatroid.ofPavingCollection_isFlat_iff, mem_pavingSubHypers_iff]
  exact ⟨by rintro (h | h | h) <;> [exact .inr (.inr h); exact .inr (.inl h); exact .inl h],
    by rintro (h | h | h) <;> [exact .inr (.inr h); exact .inr (.inl h); exact .inl h]⟩

/-- Lemma 5.10(2): cyclic spaces of `ofPavingCollection` are `(ℒ(E)_{≥ k+1} \ J) ∪ 𝒮 ∪ {⊥}`. -/
theorem paving_isCyclic_iff {k : ℕ} {𝒮 : Set (Submodule F E)}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : QMatroid.IsPavingCollection k 𝒮) (X : Submodule F E) :
    (QMatroid.ofPavingCollection hk1 hkn h𝒮).IsCyclic X ↔
      (k + 1 ≤ Module.finrank F X ∧ X ∉ pavingSupOvers k 𝒮) ∨ X ∈ 𝒮 ∨ X = ⊥ := by
  rw [QMatroid.ofPavingCollection_isCyclic_iff, mem_pavingSupOvers_iff]
  exact ⟨by rintro (h | h | h) <;> [exact .inr (.inr h); exact .inr (.inl h); exact .inl h],
    by rintro (h | h | h) <;> [exact .inr (.inr h); exact .inr (.inl h); exact .inl h]⟩

/-- Lemma 5.10(3) (exact for all `1 ≤ k`, `k + 1 ≤ finrank F E`). -/
theorem paving_isCyclicFlat_iff_exact {k : ℕ} {𝒮 : Set (Submodule F E)}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮 : QMatroid.IsPavingCollection k 𝒮) (X : Submodule F E) :
    (QMatroid.ofPavingCollection hk1 hkn h𝒮).IsCyclicFlat X ↔ X ∈ 𝒮 ∨
      (X = ⊤ ∧ (k + 2 ≤ Module.finrank F E ∨ 𝒮 = ∅)) ∨ (X = ⊥ ∧ (2 ≤ k ∨ 𝒮 = ∅)) :=
  QMatroid.ofPavingCollection_isCyclicFlat_iff hk1 hkn h𝒮 X

/-- Lemma 5.10(3) (verbatim formula under `(2 ≤ k ∧ k + 2 ≤ finrank F E) ∨ 𝒮 = ∅`). -/
theorem paving_isCyclicFlat_iff_of_two_le {k : ℕ} {𝒮 : Set (Submodule F E)}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E) (h𝒮 : QMatroid.IsPavingCollection k 𝒮)
    (hcond : (2 ≤ k ∧ k + 2 ≤ Module.finrank F E) ∨ 𝒮 = ∅) (X : Submodule F E) :
    (QMatroid.ofPavingCollection hk1 hkn h𝒮).IsCyclicFlat X ↔ X ∈ 𝒮 ∨ X = ⊤ ∨ X = ⊥ :=
  QMatroid.ofPavingCollection_isCyclicFlat_iff_of_two_le hk1 hkn h𝒮 hcond X

/-- Boundary counterexample to Lemma 5.10(3) at `k = n - 1` on `Fin 3 → ZMod 2` (`n = 3, k = 2`):
for the singleton coordinate plane `{P}`, `⊤` is not cyclic and not a cyclic flat. -/
theorem lem510_counterexample_k_eq_n_sub_one :
    let hkn : 2 + 1 ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2) := by rw [Module.finrank_fin_fun]
    let M := QMatroid.ofPavingCollection (by decide : 1 ≤ 2) hkn
      QMatroid.zmod_two_singleton_plane_isPavingCollection
    ¬ M.IsCyclic ⊤ ∧ ¬ M.IsCyclicFlat ⊤ := by
  intro hkn M
  have hnotCyc : ¬ M.IsCyclic ⊤ := by
    rw [paving_isCyclic_iff, mem_pavingSupOvers_iff]; rintro (⟨_, hno⟩ | hmem | hbot)
    · exact hno ⟨by rw [finrank_top, Module.finrank_fin_fun], _, Set.mem_singleton _, le_top⟩
    · have := QMatroid.zmod_two_singleton_plane_isPavingCollection.finrank_eq hmem
      rw [finrank_top, Module.finrank_fin_fun] at this; omega
    · have h := congrArg (fun V : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦ Module.finrank (ZMod 2) V)
        hbot; rw [finrank_top, finrank_bot, Module.finrank_fin_fun] at h; omega
  exact ⟨hnotCyc, fun hcf ↦ hnotCyc ((QMatroid.isCyclicFlat_iff_isFlat_and_isCyclic M ⊤).mp hcf).2⟩

/-- Boundary counterexample to Lemma 5.10(3) at `k = 1` on `Fin 3 → ZMod 2` (`n = 3, k = 1`): for a
singleton line `{ℓ}`, `⊥` is not a flat and not a cyclic flat. -/
theorem lem510_counterexample_k_eq_one :
    let ℓ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := (ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)
    let h𝒮 : QMatroid.IsPavingCollection 1 ({ℓ} : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) :=
      (QMatroid.isPavingCollection_singleton 1 ℓ).mpr
        (finrank_span_singleton fun h ↦ by have h0 := congrFun h 0; simp at h0)
    let hkn : 1 + 1 ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2) := by
      rw [Module.finrank_fin_fun]; decide
    let M := QMatroid.ofPavingCollection le_rfl hkn h𝒮
    ¬ M.IsFlat ⊥ ∧ ¬ M.IsCyclicFlat ⊥ := by
  intro ℓ h𝒮 hkn M
  have hnotFlat : ¬ M.IsFlat ⊥ := by
    rw [paving_isFlat_iff, mem_pavingSubHypers_iff]; rintro (⟨_, hno⟩ | hmem | htop)
    · exact hno ⟨by rw [finrank_bot], ℓ, Set.mem_singleton ℓ, bot_le⟩
    · have := h𝒮.finrank_eq hmem; rw [finrank_bot] at this; omega
    · have h := congrArg (fun V : Submodule (ZMod 2) (Fin 3 → ZMod 2) ↦ Module.finrank (ZMod 2) V)
        htop; rw [finrank_bot, finrank_top, Module.finrank_fin_fun] at h; omega
  exact ⟨hnotFlat, fun hcf ↦ hnotFlat hcf.isFlat⟩

/-! ### 5. Flats, Cyclic Spaces & Cyclic Flats of Convex Combinations (5.11–5.13) -/

private lemma finrank_sup_line_eq_add_one {X x : Submodule F E} (hx1 : Module.finrank F x = 1)
    (hxX : ¬ x ≤ X) : Module.finrank F ↥(X ⊔ x) = Module.finrank F X + 1 := by
  have hinf : X ⊓ x = ⊥ := by_contra fun hne ↦ by
    have : 0 < Module.finrank F ↥(X ⊓ x) := Nat.pos_of_ne_zero fun h ↦ hne (finrank_eq_zero.mp h)
    have hle : Module.finrank F ↥(X ⊓ x) ≤ Module.finrank F ↥x :=
      Submodule.finrank_mono inf_le_right
    have hge : Module.finrank F ↥x ≤ Module.finrank F ↥(X ⊓ x) := by omega
    exact hxX ((Submodule.eq_of_le_of_finrank_eq inf_le_right (le_antisymm hle hge)) ▸ inf_le_left)
  have h := Submodule.finrank_sup_add_finrank_inf_eq X x
  rwa [hinf, finrank_bot, add_zero, hx1] at h

private lemma paving_sup_line_mem_of_rk_eq {k : ℕ} {𝒮 : Set (Submodule F E)}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E) (h𝒮 : QMatroid.IsPavingCollection k 𝒮)
    {X x : Submodule F E} (hx1 : Module.finrank F x = 1) (hxX : ¬ x ≤ X)
    (hdimX : Module.finrank F X = k - 1)
    (hr : (QMatroid.ofPavingCollection hk1 hkn h𝒮).toQPolymatroid.rk (X ⊔ x) =
      (QMatroid.ofPavingCollection hk1 hkn h𝒮).toQPolymatroid.rk X) : X ⊔ x ∈ 𝒮 := by
  by_contra hnot
  rw [QMatroid.toQPolymatroid_rk, QMatroid.toQPolymatroid_rk,
    QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮 hnot, finrank_sup_line_eq_add_one hx1 hxX,
    hdimX, show k - 1 + 1 = k by omega, min_self,
    QMatroid.ofPavingCollection_rk_of_finrank_lt hk1 hkn h𝒮 (by omega), hdimX] at hr
  have : k = k - 1 := by exact_mod_cast hr
  omega

/-- Theorem 5.11: for `1 ≤ k`, `k + 1 ≤ finrank F E`, disjoint `𝒮₁, 𝒮₂`, and `0 < w < 1`, the
flats of `qMatroidConvComb M_{𝒮₁} M_{𝒮₂} w` are `𝒮₁ ∪ 𝒮₂ ∪ {⊤} ∪ ℒ(E)_{≤ k-1}`. -/
theorem pavingConvComb_isFlat_iff {k : ℕ} {𝒮₁ 𝒮₂ : Set (Submodule F E)}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮₁ : QMatroid.IsPavingCollection k 𝒮₁) (h𝒮₂ : QMatroid.IsPavingCollection k 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (X : Submodule F E) :
    (qMatroidConvComb (QMatroid.ofPavingCollection hk1 hkn h𝒮₁)
      (QMatroid.ofPavingCollection hk1 hkn h𝒮₂) w hw0.le hw1.le).IsFlat X ↔
      X ∈ 𝒮₁ ∨ X ∈ 𝒮₂ ∨ X = ⊤ ∨ Module.finrank F X ≤ k - 1 := by
  set M₁ := QMatroid.ofPavingCollection hk1 hkn h𝒮₁
  set M₂ := QMatroid.ofPavingCollection hk1 hkn h𝒮₂
  set M := qMatroidConvComb M₁ M₂ w hw0.le hw1.le
  have hstrict : IsStrictConvCombOf M M₁.toQPolymatroid M₂.toQPolymatroid :=
    isStrictConvCombOf_qMatroidConvComb M₁ M₂ hw0 hw1
  refine ⟨fun hflat ↦ by_contra fun hnot ↦ ?_, fun hor ↦ ?_⟩
  · push Not at hnot; obtain ⟨h1, h2, htop, hge⟩ := hnot
    obtain ⟨v, -, hvX⟩ := IsConcreteLE.not_le_iff_exists.mp fun hle : ⊤ ≤ X ↦ htop (top_unique hle)
    have hv1 : Module.finrank F ↥(F ∙ v) = 1 :=
      finrank_span_singleton fun h0 ↦ hvX (h0 ▸ X.zero_mem)
    have hv_notle : ¬ (F ∙ v) ≤ X := fun hle ↦ hvX (hle (mem_span_singleton_self v))
    have hsup_dim := finrank_sup_line_eq_add_one hv1 hv_notle
    have hlt := (QPolymatroid.isFlat_def M X).mp hflat (F ∙ v) hv1 hv_notle
    simp only [M, M₁, M₂, qMatroidConvComb_rk_apply,
      QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮₁ h1,
      QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮₂ h2,
      Nat.min_eq_right (by omega : k ≤ Module.finrank F X),
      QMatroid.ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮₁ (V := X ⊔ F ∙ v) (by omega),
      QMatroid.ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮₂ (V := X ⊔ F ∙ v) (by omega)] at hlt
    exact lt_irrefl _ hlt
  · rcases hor with h1 | h2 | rfl | hle
    · exact hstrict.isFlat_of_qMatroid_or
        (.inl ((paving_isFlat_iff hk1 hkn h𝒮₁ X).mpr (.inr (.inl h1))))
    · exact hstrict.isFlat_of_qMatroid_or
        (.inr ((paving_isFlat_iff hk1 hkn h𝒮₂ X).mpr (.inr (.inl h2))))
    · exact M.isFlat_top
    · by_cases hI₁ : X ∈ pavingSubHypers k 𝒮₁
      · by_cases hI₂ : X ∈ pavingSubHypers k 𝒮₂
        · rw [hstrict.isFlat_iff]
          refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.subset_inter
            (M₁.toQPolymatroid.lines_le_subset_clLines X)
            (M₂.toQPolymatroid.lines_le_subset_clLines X))
          obtain ⟨hx1, hr₁⟩ := (M₁.toQPolymatroid.mem_clLines_iff X x).mp hx.1
          obtain ⟨_, hr₂⟩ := (M₂.toQPolymatroid.mem_clLines_iff X x).mp hx.2
          exact ⟨hx1, by_contra fun hxX ↦ Set.disjoint_left.mp hdisj
            (paving_sup_line_mem_of_rk_eq hk1 hkn h𝒮₁ hx1 hxX hI₁.1 hr₁)
            (paving_sup_line_mem_of_rk_eq hk1 hkn h𝒮₂ hx1 hxX hI₁.1 hr₂)⟩
        · exact hstrict.isFlat_of_qMatroid_or
            (.inr ((paving_isFlat_iff hk1 hkn h𝒮₂ X).mpr (.inl ⟨hle, hI₂⟩)))
      · exact hstrict.isFlat_of_qMatroid_or
          (.inl ((paving_isFlat_iff hk1 hkn h𝒮₁ X).mpr (.inl ⟨hle, hI₁⟩)))

/-- Theorem 5.12 (`2 ≤ k`): for disjoint paving collections `𝒮₁, 𝒮₂` (`2 ≤ k`,
`k + 1 ≤ finrank F E`) and `0 < w < 1`, the cyclic spaces of `qMatroidConvComb M_{𝒮₁} M_{𝒮₂} w`
are `𝒮₁ ∪ 𝒮₂ ∪ {⊥} ∪ ℒ(E)_{≥ k+1}`. -/
theorem pavingConvComb_isCyclic_iff {k : ℕ} {𝒮₁ 𝒮₂ : Set (Submodule F E)}
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮₁ : QMatroid.IsPavingCollection k 𝒮₁) (h𝒮₂ : QMatroid.IsPavingCollection k 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (X : Submodule F E) :
    (qMatroidConvComb (QMatroid.ofPavingCollection (by omega) hkn h𝒮₁)
      (QMatroid.ofPavingCollection (by omega) hkn h𝒮₂) w hw0.le hw1.le).IsCyclic X ↔
      X ∈ 𝒮₁ ∨ X ∈ 𝒮₂ ∨ X = ⊥ ∨ k + 1 ≤ Module.finrank F X := by
  have hk1 : 1 ≤ k := by omega
  set M₁ := QMatroid.ofPavingCollection hk1 hkn h𝒮₁
  set M₂ := QMatroid.ofPavingCollection hk1 hkn h𝒮₂
  have hnl₁ : HasNoLoops M₁ := (hasNoLoops_def M₁).mpr <|
    (QMatroid.ofPavingCollection_isPaving hk1 hkn h𝒮₁).no_loops_of_two_le_rank
      (by rw [QMatroid.ofPavingCollection_rank]; exact hk2)
  have hnl₂ : HasNoLoops M₂ := (hasNoLoops_def M₂).mpr <|
    (QMatroid.ofPavingCollection_isPaving hk1 hkn h𝒮₂).no_loops_of_two_le_rank
      (by rw [QMatroid.ofPavingCollection_rank]; exact hk2)
  rw [qMatroidConvComb_isCyclic_iff hnl₁ hnl₂ hw0 hw1 X, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun hinter ↦ by_contra fun hnot ↦ ?_, fun hor H hH ↦ ?_⟩
  · push Not at hnot; obtain ⟨h1, h2, hbot, hlt⟩ := hnot
    have hpos : 1 ≤ Module.finrank F X := Nat.pos_of_ne_zero fun h0 ↦ hbot (finrank_eq_zero.mp h0)
    obtain ⟨H, hHX, hdimH⟩ :=
      Submodule.exists_le_and_finrank_eq X (by omega : Module.finrank F X - 1 ≤ _)
    refine hinter H ⟨(mem_strictHypers_iff M₁ X H).mpr ⟨hHX, by omega, ?_⟩,
      (mem_strictHypers_iff M₂ X H).mpr ⟨hHX, by omega, ?_⟩⟩
    · simp only [M₁, QMatroid.ofPavingCollection_rk_of_finrank_lt hk1 hkn h𝒮₁ (V := H) (by omega),
        QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮₁ h1]; omega
    · simp only [M₂, QMatroid.ofPavingCollection_rk_of_finrank_lt hk1 hkn h𝒮₂ (V := H) (by omega),
        QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮₂ h2]; omega
  · obtain ⟨hHX, hdim, hlt₁⟩ := (mem_strictHypers_iff M₁ X H).mp hH.1
    obtain ⟨_, _, hlt₂⟩ := (mem_strictHypers_iff M₂ X H).mp hH.2
    rcases hor with h1 | h2 | rfl | hge
    · have hX := h𝒮₁.finrank_eq h1; rw [QMatroid.ofPavingCollection_rk_of_mem hk1 hkn h𝒮₁ h1,
        QMatroid.ofPavingCollection_rk_of_finrank_lt hk1 hkn h𝒮₁ (V := H) (by omega)] at hlt₁; omega
    · have hX := h𝒮₂.finrank_eq h2
      rw [QMatroid.ofPavingCollection_rk_of_mem hk1 hkn h𝒮₂ h2,
        QMatroid.ofPavingCollection_rk_of_finrank_lt hk1 hkn h𝒮₂ (V := H) (by omega)] at hlt₂; omega
    · rw [finrank_bot] at hdim; omega
    · have hrkX₁ := QMatroid.ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮₁ (V := X) (by omega)
      have hrkX₂ := QMatroid.ofPavingCollection_rk_of_finrank_gt hk1 hkn h𝒮₂ (V := X) (by omega)
      exact Set.disjoint_left.mp hdisj
        (by_contra fun hn ↦ by
          rw [QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮₁ hn, hrkX₁] at hlt₁; omega)
        (by_contra fun hn ↦ by
          rw [QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮₂ hn, hrkX₂] at hlt₂; omega)

/-- Corollary 5.13 (`2 ≤ k`): cyclic flats of `qMatroidConvComb M_{𝒮₁} M_{𝒮₂} w` are
`𝒮₁ ∪ 𝒮₂ ∪ {⊥, ⊤}`. -/
theorem pavingConvComb_isCyclicFlat_iff {k : ℕ} {𝒮₁ 𝒮₂ : Set (Submodule F E)}
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ Module.finrank F E)
    (h𝒮₁ : QMatroid.IsPavingCollection k 𝒮₁) (h𝒮₂ : QMatroid.IsPavingCollection k 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (X : Submodule F E) :
    (qMatroidConvComb (QMatroid.ofPavingCollection (by omega) hkn h𝒮₁)
      (QMatroid.ofPavingCollection (by omega) hkn h𝒮₂) w hw0.le hw1.le).IsCyclicFlat X ↔
      X ∈ 𝒮₁ ∨ X ∈ 𝒮₂ ∨ X = ⊥ ∨ X = ⊤ := by
  rw [QPolymatroid.isCyclicFlat_def,
    pavingConvComb_isFlat_iff (by omega) hkn h𝒮₁ h𝒮₂ hdisj hw0 hw1 X,
    pavingConvComb_isCyclic_iff hk2 hkn h𝒮₁ h𝒮₂ hdisj hw0 hw1 X]
  refine ⟨?_, ?_⟩
  · rintro ⟨h1 | h2 | htop | hle, h1' | h2' | hbot | hge⟩
    all_goals first | exact .inl h1 | exact .inl h1' | exact .inr (.inl h2) |
      exact .inr (.inl h2') | exact .inr (.inr (.inl hbot)) | exact .inr (.inr (.inr htop)) | omega
  · rintro (h1 | h2 | rfl | rfl)
    · exact ⟨.inl h1, .inl h1⟩
    · exact ⟨.inr (.inl h2), .inr (.inl h2)⟩
    · exact ⟨.inr (.inr (.inr (by rw [finrank_bot]; omega))), .inr (.inr (.inl rfl))⟩
    · exact ⟨.inr (.inr (.inl rfl)), .inr (.inr (.inr (by rw [finrank_top]; exact hkn)))⟩

private lemma k_one_codim_mem_case {𝒮₁ 𝒮₂ : Set (Submodule F E)}
    (hkn : 1 + 1 ≤ Module.finrank F E)
    (h𝒮₁ : QMatroid.IsPavingCollection 1 𝒮₁) (h𝒮₂ : QMatroid.IsPavingCollection 1 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) {H X : Submodule F E}
    (hHX : H ≤ X) (hH1 : Module.finrank F H = 1) (hX2 : Module.finrank F X = 2) (h1 : H ∈ 𝒮₁) :
    let M := qMatroidConvComb (QMatroid.ofPavingCollection le_rfl hkn h𝒮₁)
      (QMatroid.ofPavingCollection le_rfl hkn h𝒮₂) w hw0.le hw1.le
    0 < M.rk X - M.rk H ∧ ∃ a : Submodule F E, Module.finrank F a = 1 ∧ a ≤ X ∧ ¬ a ≤ H ∧
      M.rk X - M.rk H < M.rk a := by
  intro M
  have hrkX : M.rk X = 1 := by simp only [M, qMatroidConvComb_rk_apply,
    QMatroid.ofPavingCollection_rk_of_finrank_gt le_rfl hkn h𝒮₁ (V := X) (by omega),
    QMatroid.ofPavingCollection_rk_of_finrank_gt le_rfl hkn h𝒮₂ (V := X) (by omega)]; norm_num
  have hrkH : M.rk H = 1 - w := by
    simp only [M, qMatroidConvComb_rk_apply,
      QMatroid.ofPavingCollection_rk_of_mem le_rfl hkn h𝒮₁ h1,
      QMatroid.ofPavingCollection_rk_of_notMem le_rfl hkn h𝒮₂ (Set.disjoint_left.mp hdisj h1),
      hH1, min_self]; norm_num
  obtain ⟨u, huH, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h : H = ⊥ ↦ by rw [h, finrank_bot] at hH1; omega)
  obtain ⟨v, hvX, hvH⟩ := IsConcreteLE.not_le_iff_exists.mp
    fun hle : X ≤ H ↦ by have := Submodule.finrank_mono hle; omega
  have huv_notH : ¬ (F ∙ (u + v)) ≤ H := fun hle ↦ hvH <| by
    rw [show v = (u + v) - u by abel]; exact H.sub_mem (hle (mem_span_singleton_self _)) huH
  have hne : (F ∙ v) ≠ (F ∙ (u + v)) := fun heq ↦ hvH <| by
    rcases mem_span_singleton.mp (heq ▸ mem_span_singleton_self (u + v)) with ⟨c, hc⟩
    have hu_eq : u = (c - 1) • v := by rw [sub_smul, one_smul]; exact eq_sub_of_add_eq hc.symm
    have hc1 : c - 1 ≠ 0 := fun h0 ↦ hu0 (by rw [hu_eq, h0, zero_smul])
    rw [show v = (c - 1)⁻¹ • u by rw [hu_eq, smul_smul, inv_mul_cancel₀ hc1, one_smul]]
    exact H.smul_mem _ huH
  obtain ⟨a, ha1, haX, haH, ha_not1, ha_not2⟩ :
      ∃ a : Submodule F E, Module.finrank F a = 1 ∧ a ≤ X ∧ ¬ a ≤ H ∧ a ∉ 𝒮₁ ∧ a ∉ 𝒮₂ := by
    by_cases h2 : (F ∙ v) ∈ 𝒮₂
    · exact ⟨F ∙ (u + v), finrank_span_singleton fun h0 ↦
        hvH ((eq_neg_of_add_eq_zero_right h0).symm ▸ H.neg_mem huH),
        span_le.mpr (Set.singleton_subset_iff.mpr (X.add_mem (hHX huH) hvX)), huv_notH,
        fun hm ↦ huv_notH (h𝒮₁.subsingleton_one hm h1).le,
        fun hm ↦ hne (h𝒮₂.subsingleton_one h2 hm)⟩
    · have hv_notH : ¬ (F ∙ v) ≤ H := fun hle ↦ hvH (hle (mem_span_singleton_self v))
      exact ⟨F ∙ v, finrank_span_singleton fun h0 ↦ hvH (h0 ▸ H.zero_mem),
        span_le.mpr (Set.singleton_subset_iff.mpr hvX), hv_notH,
        fun hm ↦ hv_notH (h𝒮₁.subsingleton_one hm h1).le, h2⟩
  have hrka : M.rk a = 1 := by simp only [M, qMatroidConvComb_rk_apply,
    QMatroid.ofPavingCollection_rk_of_notMem le_rfl hkn h𝒮₁ ha_not1,
    QMatroid.ofPavingCollection_rk_of_notMem le_rfl hkn h𝒮₂ ha_not2, ha1, min_self]; norm_num
  exact ⟨by linarith, a, ha1, haX, haH, by linarith⟩

/-- Exact cyclic-space characterization at `k = 1` (`2 ≤ finrank F E`, disjoint `𝒮₁, 𝒮₂`,
`0 < w < 1`): `M.IsCyclic X ↔ X = ⊥ ∨ 2 ≤ finrank F X`. -/
theorem pavingConvComb_k_one_isCyclic_iff {𝒮₁ 𝒮₂ : Set (Submodule F E)}
    (hkn : 1 + 1 ≤ Module.finrank F E)
    (h𝒮₁ : QMatroid.IsPavingCollection 1 𝒮₁) (h𝒮₂ : QMatroid.IsPavingCollection 1 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (X : Submodule F E) :
    (qMatroidConvComb (QMatroid.ofPavingCollection le_rfl hkn h𝒮₁)
      (QMatroid.ofPavingCollection le_rfl hkn h𝒮₂) w hw0.le hw1.le).IsCyclic X ↔
      X = ⊥ ∨ 2 ≤ Module.finrank F X := by
  set M₁ := QMatroid.ofPavingCollection le_rfl hkn h𝒮₁
  set M₂ := QMatroid.ofPavingCollection le_rfl hkn h𝒮₂
  set M := qMatroidConvComb M₁ M₂ w hw0.le hw1.le
  refine ⟨fun hcyc ↦ ?_, fun hor ↦ ?_⟩
  · by_cases hbot : X = ⊥
    · exact .inl hbot
    · right; by_contra hlt
      have hpos : 1 ≤ Module.finrank F X := Nat.pos_of_ne_zero fun h0 ↦ hbot (finrank_eq_zero.mp h0)
      have hX1 : Module.finrank F X = 1 := by omega
      have hrk_pos : 0 < M.rk X := by
        simp only [M, qMatroidConvComb_rk_apply]
        by_cases h1 : X ∈ 𝒮₁
        · rw [QMatroid.ofPavingCollection_rk_of_notMem le_rfl hkn h𝒮₂
            (Set.disjoint_left.mp hdisj h1), hX1, min_self, Nat.cast_one]
          nlinarith [mul_nonneg hw0.le (Nat.cast_nonneg (M₁.rk X))]
        · rw [QMatroid.ofPavingCollection_rk_of_notMem le_rfl hkn h𝒮₁ h1, hX1, min_self,
            Nat.cast_one]
          nlinarith [mul_nonneg (sub_nonneg.mpr hw1.le) (Nat.cast_nonneg (M₂.rk X))]
      rcases (QPolymatroid.isCyclic_def M X).mp hcyc ⊥ bot_le (by rw [finrank_bot, hX1]) with
        heq | ⟨_, a, ha1, haX, _, halt⟩
      · rw [M.rk_bot] at heq; linarith
      · rw [Submodule.eq_of_le_of_finrank_eq haX (ha1.trans hX1.symm), M.rk_bot, sub_zero] at halt
        linarith
  · rcases hor with rfl | hge
    · exact M.isCyclic_bot
    · rw [QPolymatroid.isCyclic_def]; intro H hHX hdim
      have hrkX : M.rk X = 1 := by simp only [M, M₁, M₂, qMatroidConvComb_rk_apply,
        QMatroid.ofPavingCollection_rk_of_finrank_gt le_rfl hkn h𝒮₁ (V := X) (by omega),
        QMatroid.ofPavingCollection_rk_of_finrank_gt le_rfl hkn h𝒮₂ (V := X) (by omega)]; norm_num
      by_cases hH2 : 2 ≤ Module.finrank F H
      · left; rw [hrkX]; simp only [M, M₁, M₂, qMatroidConvComb_rk_apply,
          QMatroid.ofPavingCollection_rk_of_finrank_gt le_rfl hkn h𝒮₁ (V := H) (by omega),
          QMatroid.ofPavingCollection_rk_of_finrank_gt le_rfl hkn h𝒮₂ (V := H) (by omega)]; norm_num
      · have hH1 : Module.finrank F H = 1 := by omega
        have hX2 : Module.finrank F X = 2 := by omega
        by_cases h1 : H ∈ 𝒮₁
        · exact .inr (k_one_codim_mem_case hkn h𝒮₁ h𝒮₂ hdisj hw0 hw1 hHX hH1 hX2 h1)
        · by_cases h2 : H ∈ 𝒮₂
          · right; have h := k_one_codim_mem_case hkn h𝒮₂ h𝒮₁ hdisj.symm
              (by linarith : 0 < 1 - w) (by linarith : 1 - w < 1) hHX hH1 hX2 h2
            rwa [← qMatroidConvComb_symm M₁ M₂ w hw0.le hw1.le] at h
          · left; rw [hrkX]; simp only [M, M₁, M₂, qMatroidConvComb_rk_apply,
              QMatroid.ofPavingCollection_rk_of_notMem le_rfl hkn h𝒮₁ h1,
              QMatroid.ofPavingCollection_rk_of_notMem le_rfl hkn h𝒮₂ h2, hH1, min_self]; norm_num

/-- Exact cyclic-flat characterization at `k = 1`: `M.IsCyclicFlat X ↔ X = ⊥ ∨ X = ⊤`. -/
theorem pavingConvComb_k_one_isCyclicFlat_iff {𝒮₁ 𝒮₂ : Set (Submodule F E)}
    (hkn : 1 + 1 ≤ Module.finrank F E)
    (h𝒮₁ : QMatroid.IsPavingCollection 1 𝒮₁) (h𝒮₂ : QMatroid.IsPavingCollection 1 𝒮₂)
    (hdisj : Disjoint 𝒮₁ 𝒮₂) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (X : Submodule F E) :
    (qMatroidConvComb (QMatroid.ofPavingCollection le_rfl hkn h𝒮₁)
      (QMatroid.ofPavingCollection le_rfl hkn h𝒮₂) w hw0.le hw1.le).IsCyclicFlat X ↔
      X = ⊥ ∨ X = ⊤ := by
  rw [QPolymatroid.isCyclicFlat_def, pavingConvComb_isFlat_iff le_rfl hkn h𝒮₁ h𝒮₂ hdisj hw0 hw1 X,
    pavingConvComb_k_one_isCyclic_iff hkn h𝒮₁ h𝒮₂ hdisj hw0 hw1 X]
  refine ⟨?_, ?_⟩
  · rintro ⟨h1 | h2 | htop | hle, hbot | hge⟩
    all_goals first | exact .inl hbot | exact .inr htop |
      (have := h𝒮₁.finrank_eq h1; omega) | (have := h𝒮₂.finrank_eq h2; omega) | omega
  · rintro (rfl | rfl)
    · exact ⟨.inr (.inr (.inr (by rw [finrank_bot]))), .inl rfl⟩
    · exact ⟨.inr (.inr (.inl rfl)), .inr (by rw [finrank_top]; exact hkn)⟩

/-- Boundary counterexample to Theorem 5.12 and Corollary 5.13 at `k = 1` on `Fin 3 → ZMod 2`: for
disjoint singleton lines `{ℓ₁}`, `{ℓ₂}` and `q = 1 / 2`, `ℓ₁ ∈ 𝒮₁` is neither cyclic nor a cyclic
flat in `qMatroidRatConvComb M_{𝒮₁} M_{𝒮₂} (1 / 2)`. -/
theorem thm512_counterexample_k_eq_one :
    let ℓ₁ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := (ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)
    let ℓ₂ : Submodule (ZMod 2) (Fin 3 → ZMod 2) := (ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2)
    let h𝒮₁ : QMatroid.IsPavingCollection 1 ({ℓ₁} : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) :=
      (QMatroid.isPavingCollection_singleton 1 ℓ₁).mpr
        (finrank_span_singleton fun h ↦ by have h0 := congrFun h 0; simp at h0)
    let h𝒮₂ : QMatroid.IsPavingCollection 1 ({ℓ₂} : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) :=
      (QMatroid.isPavingCollection_singleton 1 ℓ₂).mpr
        (finrank_span_singleton fun h ↦ by have h1 := congrFun h 1; simp at h1)
    let hkn : 1 + 1 ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2) := by
      rw [Module.finrank_fin_fun]; decide
    let M := qMatroidRatConvComb (QMatroid.ofPavingCollection le_rfl hkn h𝒮₁)
      (QMatroid.ofPavingCollection le_rfl hkn h𝒮₂) (1 / 2) (by norm_num) (by norm_num)
    Disjoint ({ℓ₁} : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) {ℓ₂} ∧
      ¬ M.IsCyclic ℓ₁ ∧ ¬ M.IsCyclicFlat ℓ₁ := by
  intro ℓ₁ ℓ₂ h𝒮₁ h𝒮₂ hkn M
  have hdisj : Disjoint ({ℓ₁} : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) {ℓ₂} :=
    Set.disjoint_singleton.mpr fun heq ↦ by
      have hm : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ ℓ₂ := by rw [← heq]; exact mem_span_singleton_self _
      rcases mem_span_singleton.mp hm with ⟨c, hc⟩; have h0 := congrFun hc 0; simp at h0
  have hdim : Module.finrank (ZMod 2) ℓ₁ = 1 :=
    finrank_span_singleton fun h ↦ by have h0 := congrFun h 0; simp at h0
  have hnotCyc : ¬ M.IsCyclic ℓ₁ := by
    dsimp only [M]; rw [qMatroidRatConvComb_def,
      pavingConvComb_k_one_isCyclic_iff hkn h𝒮₁ h𝒮₂ hdisj (by norm_num) (by norm_num)]
    rintro (hbot | hge) <;> [rw [hbot, finrank_bot] at hdim; skip] <;> omega
  exact ⟨hdisj, hnotCyc, fun hcf ↦ hnotCyc ((QPolymatroid.isCyclicFlat_def M ℓ₁).mp hcf).2⟩

/-! ### 6. Intended-Domain Joint Non-Vacuity Witness on `Fin 4 → ZMod 2` -/

/-- Joint non-vacuity witness on `Fin 4 → ZMod 2` (`n = 4, k = 2`, `q = 1 / 2`): for disjoint
paving collections `{P₁}` and `{P₂}` of complementary coordinate planes, `M = (1 / 2) M_{P₁} +
(1 / 2) M_{P₂}` satisfies `IsMuPaving M 2` and Theorems 5.11–5.12 and Corollary 5.13. -/
theorem pavingConvComb_zmod4_joint_witness :
    let P₁ : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
      ((ZMod 2) ∙ (![1, 0, 0, 0] : Fin 4 → ZMod 2)) ⊔ ((ZMod 2) ∙ (![0, 1, 0, 0] : Fin 4 → ZMod 2))
    let P₂ : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
      ((ZMod 2) ∙ (![0, 0, 1, 0] : Fin 4 → ZMod 2)) ⊔ ((ZMod 2) ∙ (![0, 0, 0, 1] : Fin 4 → ZMod 2))
    let h𝒮₁ : QMatroid.IsPavingCollection 2 ({P₁} : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) :=
      (QMatroid.isPavingCollection_singleton 2 P₁).mpr <| by
        rw [Submodule.finrank_sup_span_singleton (fun h ↦ by
            rcases mem_span_singleton.mp h with ⟨c, hc⟩; have h1 := congrFun hc 1; simp at h1),
          finrank_span_singleton (fun h ↦ by have h0 := congrFun h 0; simp at h0)]
    let h𝒮₂ : QMatroid.IsPavingCollection 2 ({P₂} : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) :=
      (QMatroid.isPavingCollection_singleton 2 P₂).mpr <| by
        rw [Submodule.finrank_sup_span_singleton (fun h ↦ by
            rcases mem_span_singleton.mp h with ⟨c, hc⟩; have h3 := congrFun hc 3; simp at h3),
          finrank_span_singleton (fun h ↦ by have h2 := congrFun h 2; simp at h2)]
    let hkn : 2 + 1 ≤ Module.finrank (ZMod 2) (Fin 4 → ZMod 2) := by
      rw [Module.finrank_fin_fun]; decide
    let M := qMatroidRatConvComb (QMatroid.ofPavingCollection (by decide : 1 ≤ 2) hkn h𝒮₁)
      (QMatroid.ofPavingCollection (by decide : 1 ≤ 2) hkn h𝒮₂)
      (1 / 2) (by norm_num) (by norm_num)
    Disjoint ({P₁} : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) {P₂} ∧ IsMuPaving M 2 ∧
      (∀ X, M.IsFlat X ↔ X = P₁ ∨ X = P₂ ∨ X = ⊤ ∨ Module.finrank (ZMod 2) X ≤ 1) ∧
      (∀ X, M.IsCyclic X ↔ X = P₁ ∨ X = P₂ ∨ X = ⊥ ∨ 3 ≤ Module.finrank (ZMod 2) X) ∧
      (∀ X, M.IsCyclicFlat X ↔ X = P₁ ∨ X = P₂ ∨ X = ⊥ ∨ X = ⊤) := by
  intro P₁ P₂ h𝒮₁ h𝒮₂ hkn M
  have hdisj : Disjoint ({P₁} : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2))) {P₂} :=
    Set.disjoint_singleton.mpr fun heq ↦ by
      have hm : (![1, 0, 0, 0] : Fin 4 → ZMod 2) ∈ P₂ := by
        rw [← heq]; exact mem_sup_left (mem_span_singleton_self _)
      rcases mem_sup.mp hm with ⟨x, hx, y, hy, hxy⟩
      rcases mem_span_singleton.mp hx with ⟨a, rfl⟩
      rcases mem_span_singleton.mp hy with ⟨b, rfl⟩
      have h0 := congrFun hxy 0; simp at h0
  have hpav := pavingConvComb_isMuPaving (by decide : 1 ≤ 2) hkn h𝒮₁ h𝒮₂ hdisj
    (q := 1 / 2) (by norm_num) (by norm_num)
  rw [show ((1 / 2 : ℚ).den : ℚ) = 2 by simp [Rat.den_inv]] at hpav
  refine ⟨hdisj, hpav, fun X ↦ ?_, fun X ↦ ?_, fun X ↦ ?_⟩
  · simpa [M, qMatroidRatConvComb_def] using pavingConvComb_isFlat_iff (by decide : 1 ≤ 2) hkn h𝒮₁
      h𝒮₂ hdisj (w := ((1 / 2 : ℚ) : ℝ)) (by norm_num) (by norm_num) X
  · simpa [M, qMatroidRatConvComb_def] using pavingConvComb_isCyclic_iff (by decide : 2 ≤ 2) hkn
      h𝒮₁ h𝒮₂ hdisj (w := ((1 / 2 : ℚ) : ℝ)) (by norm_num) (by norm_num) X
  · simpa [M, qMatroidRatConvComb_def] using pavingConvComb_isCyclicFlat_iff (by decide : 2 ≤ 2)
      hkn h𝒮₁ h𝒮₂ hdisj (w := ((1 / 2 : ℚ) : ℝ)) (by norm_num) (by norm_num) X

end Main

end Papers.arxiv_2505_08018
