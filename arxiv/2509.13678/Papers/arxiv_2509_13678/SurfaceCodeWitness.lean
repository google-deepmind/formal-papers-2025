module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carolyn Mayer, Anand Ganti, Uzoma Onunkwo,
   Tzvetan Metodi, Benjamin Anker, Jacek Skryzalin, "Rare Event Simulation of Quantum
   Error-Correcting Circuits", arXiv:2509.13678 (v4), https://arxiv.org/abs/2509.13678, DOI:
   https://doi.org/10.22331/q-2026-10-15-2237. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.HypergraphProduct
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2509_13678.CircuitMetropolis
public import Papers.arxiv_2509_13678.GeneralRotatedCircuits
public import Papers.arxiv_2509_13678.SectorConvergence
public import Papers.arxiv_2509_13678.SurfaceCodeCircuits

/-!
# Surface Code Parameters, Threshold Containment, and Circuit-Metropolis Convergence Witnesses

Formalizes the surface-code threshold bridge (`simulation.tex`, `result.tex`) and direct
circuit-noise Metropolis convergence results on the decoder failure sets of rotated surface-code
syndrome-extraction circuits (`arXiv:2509.13678v4`):

1. **Planar tie-in & sub-threshold vanishing**: `planarSurfaceCode22_params` and
   `rotatedSurfaceCode3_condFailureProbAt_zero` (`splitting.tex:21`, `simulation.tex:15-16`).
2. **Structural convergence**: `isIrreducible_circuitMatrix_of_activeMono`,
   `isPrimitive_circuitMatrix_of_threshold`, `tendsto_maxTvDist_circuitMatrix_of_threshold`,
   `tendsto_maxTvDist_circuitMatrix_of_irred`, `failureEvents`, and orthogonal `X`/`Z`-sector
   irreducibility `isIrreducible_circuitMatrix_of_xzSector` (`splitting.tex:125, 137`,
   `circuits.tex:5-36`).
3. **Circuit-level logical failure & threshold bridge**: `rotatedSC3CausesFailure`,
   `mem_thresholdEvents_of_rotatedSC3CausesFailure`, `exists_rotatedSC3CausesFailure_card_two`,
   and `not_activeMono_rotatedSC3CausesFailure` (demonstrating non-monotonicity under active-gate
   supersets, resolved directly by orthogonal `X`/`Z`-sector step-connectedness).
4. **Spacetime & general-distance symmetric and asymmetric witnesses (`result.tex:12-21, 66-67`)**:
   - `syndromeCircuit_symmetric_witness`: `2d = 6`-round (`240`-gate) `RotatedSC3SpacetimeGate`
     convergence directly on the non-monotone decoder failure set
     `failureEvents rotatedSC3SpacetimeCausesFailure` (`p = 10^{-3}`).
   - `syndromeCircuit_asymmetric_witness`: `d = 11` (`k = 5`, `2d = 22` rounds)
     `RotatedSCSpacetimeGate 5` convergence directly on
     `failureEvents (rotatedSCSpacetimeCausesFailure 5)` with `10×` elevated highlighted-column
     noise (`isHighlightedColGate 5 ⟨2, _⟩`, Fig. 11(a)), together with the general odd-distance
     theorem `syndromeCircuit_d_asymmetric_witness`, `d = 3` spacetime witness
     `syndromeCircuit_d3_asymmetric_witness`, and 1-round witness
     `syndromeCircuit_singleRound_symmetric_witness`.
-/

public section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Finset Filter MeasureTheory ProbabilityTheory QuantumCoding

namespace Papers.arxiv_2509_13678

open scoped Papers.arxiv_2509_13678

/-! ### 1. Planar tie-in & sub-threshold conditional failure vanishing -/

section RotatedSurfaceCodeBridge

/-- Unrotated planar `(2, 2)` CSS surface code from `PaperLib` shares `d = 3` threshold
compatibility (`Commutes` and `1 ≤ logicalDim`). -/
theorem planarSurfaceCode22_params :
    (CSSCode.surfaceCode 2 2).Commutes ∧ 1 ≤ (CSSCode.surfaceCode 2 2).logicalDim :=
  ⟨CSSCode.surfaceCode_commutes 2 2, CSSCode.surfaceCode_one_le_logicalDim 2 2⟩

/-- Sub-threshold conditional failure probability vanishes below `t = ⌈3/2⌉ = 2` on
`rotatedSurfaceCode3` (`splitting.tex:21`, `simulation.tex:15-16`). -/
theorem rotatedSurfaceCode3_condFailureProbAt_zero {G : Type*} [Fintype G]
    {ℱ : Finset (Finset G)} (hft : ∀ S ∈ ℱ, faultThreshold rotatedSurfaceCode3.dist ≤ S.card)
    {k : ℕ} (hk : k < 2) :
    condFailureProbAt G ℱ k = 0 := by
  have ht : faultThreshold rotatedSurfaceCode3.dist = 2 := by
    rw [rotatedSurfaceCode3_dist, faultThreshold_def]
  exact condFailureProbAt_eq_zero_of_lt_threshold G hft (ht ▸ hk)

end RotatedSurfaceCodeBridge

/-! ### 2. Structural irreducibility, primitivity, and TV convergence for circuit chains -/

section StructuralConvergence

variable {G : Type*} {F : G → Type*} [Fintype G] [DecidableEq G]
  [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]

private lemma circuitMatrix_step_pos
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {ℱ : Finset (CircuitEvent G F)}
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1) (hq0 : ∀ g f, 0 < q g f)
    {A B : ℱ} (e : Σ g : G, F g) (hstep : circuitStep A.1 e = B.1) :
    0 < circuitMatrix p q ℱ A B := by
  have : Nonempty (Σ g : G, F g) := ⟨e⟩
  rw [circuitMatrix_apply_step hstep]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) ?_
  by_cases h1 : e.1 ∉ A.1.activeGates
  · rw [circuitAccept_case1 h1]
    exact mul_pos (div_pos (hp0 e.1) (sub_pos.mpr (hp1 e.1))) (hq0 e.1 e.2)
  · by_cases h2 : e ∈ A.1.pairs
    · rw [circuitAccept_case2_1 h2]; exact zero_lt_one
    · rw [circuitAccept_case2_2 (not_not.mp h1) h2]; exact hq0 e.1 e.2

private lemma circuitMatrix_reach_of_update_seq [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {ℱ : Finset (CircuitEvent G F)}
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1)
    (hmono : ∀ E ∈ ℱ, ∀ E' : CircuitEvent G F, E.activeGates ⊆ E'.activeGates → E' ∈ ℱ) :
    ∀ A B : ℱ, ∃ k : ℕ, 0 < (circuitMatrix p q ℱ ^ k) A B := by
  have hS := isStochasticMatrix_circuitMatrix ℱ (fun g ↦ (hp0 g).le) hp1
    (fun g f ↦ (hq0 g f).le) hq1 hcase1
  let P := circuitMatrix p q ℱ
  have hstep_reach : ∀ {A B : ℱ} (e : Σ g : G, F g),
      circuitStep A.1 e = B.1 → 0 < (P ^ 1) A B := fun e hstep ↦ by
    rw [pow_one]; exact circuitMatrix_step_pos hp0 hp1 hq0 e hstep
  have hmul_pow : ∀ {A B C : ℱ} {k₁ k₂ : ℕ},
      0 < (P ^ k₁) A B → 0 < (P ^ k₂) B C → 0 < (P ^ (k₁ + k₂)) A C := by
    intro A B C k₁ k₂ h1 h2
    rw [pow_add, Matrix.mul_apply]
    exact Finset.sum_pos' (fun D _ ↦ mul_nonneg ((hS.pow k₁).nonneg A D) ((hS.pow k₂).nonneg D C))
      ⟨B, Finset.mem_univ B, mul_pos h1 h2⟩
  have hgrow : ∀ n : ℕ, ∀ A : ℱ, ∀ T : CircuitEvent G F,
      (T.activeGates \ A.1.activeGates).card = n →
      ∃ M : ℱ, (∀ g ∈ T.activeGates, circuitEventToOption M.1 g = circuitEventToOption T g) ∧
        (∀ g ∉ T.activeGates, circuitEventToOption M.1 g = circuitEventToOption A.1 g) ∧
        A.1.activeGates ⊆ M.1.activeGates ∧
        ∃ k : ℕ, 0 < (P ^ k) A M := by
    intro n
    induction n with
    | zero =>
      intro A T h0
      have hsub : T.activeGates ⊆ A.1.activeGates :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      have hswap : ∀ m : ℕ, ∀ C : ℱ,
          (T.activeGates.filter
            fun g ↦ circuitEventToOption C.1 g ≠ circuitEventToOption T g).card = m →
          T.activeGates ⊆ C.1.activeGates →
          (∀ g ∉ T.activeGates, circuitEventToOption C.1 g = circuitEventToOption A.1 g) →
          ∃ M : ℱ,
            (∀ g ∈ T.activeGates, circuitEventToOption M.1 g = circuitEventToOption T g) ∧
            (∀ g ∉ T.activeGates, circuitEventToOption M.1 g = circuitEventToOption A.1 g) ∧
            A.1.activeGates ⊆ M.1.activeGates ∧
            ∃ k : ℕ, 0 < (P ^ k) C M := by
        intro m
        induction m with
        | zero =>
          intro C hm hTC hC_out
          have hemp : (T.activeGates.filter fun g ↦
              circuitEventToOption C.1 g ≠ circuitEventToOption T g) = ∅ :=
            Finset.card_eq_zero.mp hm
          refine ⟨C, fun g hg ↦ ?_, hC_out, ?_, 0, by simp⟩
          · by_contra hne
            have hmem : g ∈ T.activeGates.filter
                (fun g ↦ circuitEventToOption C.1 g ≠ circuitEventToOption T g) :=
              Finset.mem_filter.mpr ⟨hg, hne⟩
            rw [hemp] at hmem; exact Finset.notMem_empty g hmem
          · intro g hgA
            by_cases hgT : g ∈ T.activeGates
            · exact hTC hgT
            · rw [mem_activeGates_iff_isSome] at hgA ⊢; rwa [hC_out g hgT]
        | succ m ih_swap =>
          intro C hm hTC hC_out
          obtain ⟨g, hg⟩ := Finset.card_pos.mp (by omega : 0 < (T.activeGates.filter fun g ↦
            circuitEventToOption C.1 g ≠ circuitEventToOption T g).card)
          have hgT : g ∈ T.activeGates := (Finset.mem_filter.mp hg).1
          have hgne : circuitEventToOption C.1 g ≠ circuitEventToOption T g :=
            (Finset.mem_filter.mp hg).2
          rcases Option.isSome_iff_exists.mp ((mem_activeGates_iff_isSome T g).mp hgT) with ⟨f, hfT⟩
          let C'0 : CircuitEvent G F := circuitStep C.1 ⟨g, f⟩
          have hC'_act : C'0.activeGates = C.1.activeGates := by
            ext x
            rw [mem_activeGates_iff_isSome, mem_activeGates_iff_isSome,
              circuitEventToOption_circuitStep]
            by_cases hxg : x = g
            · subst hxg; rw [Function.update_self]
              have hCsome : (circuitEventToOption C.1 x).isSome :=
                (mem_activeGates_iff_isSome C.1 x).mp (hTC hgT)
              split_ifs with heq
              · exact absurd (heq.trans hfT.symm) hgne
              · simp [hCsome]
            · rw [Function.update_of_ne hxg]
          let C' : ℱ := ⟨C'0, hmono C.1 C.2 C'0 (by rw [hC'_act])⟩
          have hC'_opt : circuitEventToOption C'.1 g = some f := by
            rw [circuitEventToOption_circuitStep, Function.update_self]
            have hneq : circuitEventToOption C.1 g ≠ some f := by rwa [← hfT]
            simp [hneq]
          have hC'_out : ∀ x ∉ T.activeGates,
              circuitEventToOption C'.1 x = circuitEventToOption A.1 x := fun x hx ↦ by
            have hxg : x ≠ g := fun heq ↦ hx (heq ▸ hgT)
            rw [circuitEventToOption_circuitStep, Function.update_of_ne hxg]
            exact hC_out x hx
          have hfilter_eq : (T.activeGates.filter fun x ↦
              circuitEventToOption C'.1 x ≠ circuitEventToOption T x) =
              (T.activeGates.filter fun x ↦
                circuitEventToOption C.1 x ≠ circuitEventToOption T x).erase g := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hxT, hxne⟩
              by_cases hxg : x = g
              · subst hxg; exact absurd (hC'_opt.trans hfT.symm) hxne
              · refine ⟨hxg, hxT, ?_⟩
                rwa [circuitEventToOption_circuitStep, Function.update_of_ne hxg] at hxne
            · rintro ⟨hxg, hxT, hxne⟩
              refine ⟨hxT, ?_⟩
              rwa [circuitEventToOption_circuitStep, Function.update_of_ne hxg]
          have hm' : (T.activeGates.filter fun x ↦
              circuitEventToOption C'.1 x ≠ circuitEventToOption T x).card = m := by
            rw [hfilter_eq, Finset.card_erase_of_mem hg, hm]; omega
          obtain ⟨M, hMT, hMA, hAM, k, hk⟩ :=
            ih_swap C' hm' (show T.activeGates ⊆ C'0.activeGates by rw [hC'_act]; exact hTC)
              hC'_out
          exact ⟨M, hMT, hMA, hAM, 1 + k, hmul_pow (hstep_reach ⟨g, f⟩ rfl) hk⟩
      exact hswap _ A rfl hsub (fun _ _ ↦ rfl)
    | succ n ih =>
      intro A T hn
      obtain ⟨g, hg⟩ := Finset.card_pos.mp (by omega : 0 < (T.activeGates \ A.1.activeGates).card)
      have hgT : g ∈ T.activeGates := (Finset.mem_sdiff.mp hg).1
      have hgA : g ∉ A.1.activeGates := (Finset.mem_sdiff.mp hg).2
      rcases Option.isSome_iff_exists.mp ((mem_activeGates_iff_isSome T g).mp hgT) with ⟨f, hfT⟩
      let A'0 : CircuitEvent G F := circuitStep A.1 ⟨g, f⟩
      have hA'_sub : A.1.activeGates ⊆ A'0.activeGates := fun x hx ↦ by
        have hxg : x ≠ g := fun heq ↦ hgA (heq ▸ hx)
        rw [mem_activeGates_iff_isSome] at hx ⊢
        rwa [circuitEventToOption_circuitStep, Function.update_of_ne hxg]
      let A' : ℱ := ⟨A'0, hmono A.1 A.2 A'0 hA'_sub⟩
      have hgA' : g ∈ A'.1.activeGates := by
        rw [mem_activeGates_iff_isSome, circuitEventToOption_circuitStep, Function.update_self,
          (circuitEventToOption_eq_none_iff A.1 g).mpr hgA]
        simp
      have hsdiff_eq : T.activeGates \ A'.1.activeGates =
          (T.activeGates \ A.1.activeGates).erase g := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
        by_cases hxg : x = g
        · subst hxg; simp [hgA']
        · have hmem : x ∈ A'.1.activeGates ↔ x ∈ A.1.activeGates := by
            rw [mem_activeGates_iff_isSome, mem_activeGates_iff_isSome]
            dsimp [A', A'0]; rw [circuitEventToOption_circuitStep, Function.update_of_ne hxg]
          rw [hmem]; tauto
      have hn' : (T.activeGates \ A'.1.activeGates).card = n := by
        rw [hsdiff_eq, Finset.card_erase_of_mem hg, hn]; omega
      obtain ⟨M, hMT, hMA, hA'M, k, hk⟩ := ih A' T hn'
      have hMA_orig : ∀ x ∉ T.activeGates,
          circuitEventToOption M.1 x = circuitEventToOption A.1 x := fun x hxT ↦ by
        have hxg : x ≠ g := fun heq ↦ hxT (heq ▸ hgT)
        rw [hMA x hxT, circuitEventToOption_circuitStep, Function.update_of_ne hxg]
      exact ⟨M, hMT, hMA_orig, hA'_sub.trans hA'M, 1 + k, hmul_pow (hstep_reach ⟨g, f⟩ rfl) hk⟩
  have hshrink : ∀ n : ℕ, ∀ M B : ℱ,
      (M.1.activeGates \ B.1.activeGates).card = n →
      (∀ g ∈ B.1.activeGates, circuitEventToOption M.1 g = circuitEventToOption B.1 g) →
      ∃ k : ℕ, 0 < (P ^ k) M B := by
    intro n
    induction n with
    | zero =>
      intro M B h0 hMB
      have hsub : M.1.activeGates ⊆ B.1.activeGates :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      have hEq : M = B := by
        apply Subtype.ext
        have hopt : circuitEventToOption M.1 = circuitEventToOption B.1 := by
          funext g
          by_cases hgB : g ∈ B.1.activeGates
          · exact hMB g hgB
          · have hgM : g ∉ M.1.activeGates := fun hm ↦ hgB (hsub hm)
            rw [(circuitEventToOption_eq_none_iff M.1 g).mpr hgM,
              (circuitEventToOption_eq_none_iff B.1 g).mpr hgB]
        exact circuitEventEquivPiOption.injective hopt
      subst hEq; exact ⟨0, by simp⟩
    | succ n ih =>
      intro M B hn hMB
      obtain ⟨g, hg⟩ := Finset.card_pos.mp (by omega : 0 < (M.1.activeGates \ B.1.activeGates).card)
      have hgM : g ∈ M.1.activeGates := (Finset.mem_sdiff.mp hg).1
      have hgB : g ∉ B.1.activeGates := (Finset.mem_sdiff.mp hg).2
      rcases Option.isSome_iff_exists.mp ((mem_activeGates_iff_isSome M.1 g).mp hgM) with ⟨f, hfM⟩
      let M'0 : CircuitEvent G F := circuitStep M.1 ⟨g, f⟩
      have hBM' : B.1.activeGates ⊆ M'0.activeGates := fun x hxB ↦ by
        have hxg : x ≠ g := fun heq ↦ hgB (heq ▸ hxB)
        have hxeq := hMB x hxB
        rw [mem_activeGates_iff_isSome] at hxB ⊢
        rw [circuitEventToOption_circuitStep, Function.update_of_ne hxg, hxeq]; exact hxB
      let M' : ℱ := ⟨M'0, hmono B.1 B.2 M'0 hBM'⟩
      have hgM' : g ∉ M'.1.activeGates := by
        rw [mem_activeGates_iff_isSome, circuitEventToOption_circuitStep, Function.update_self, hfM]
        simp
      have hsdiff_eq : M'.1.activeGates \ B.1.activeGates =
          (M.1.activeGates \ B.1.activeGates).erase g := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
        by_cases hxg : x = g
        · subst hxg; simp [hgM']
        · have hmem : x ∈ M'.1.activeGates ↔ x ∈ M.1.activeGates := by
            rw [mem_activeGates_iff_isSome, mem_activeGates_iff_isSome]
            dsimp [M', M'0]; rw [circuitEventToOption_circuitStep, Function.update_of_ne hxg]
          rw [hmem]; tauto
      have hn' : (M'.1.activeGates \ B.1.activeGates).card = n := by
        rw [hsdiff_eq, Finset.card_erase_of_mem hg, hn]; omega
      have hM'B : ∀ x ∈ B.1.activeGates,
          circuitEventToOption M'.1 x = circuitEventToOption B.1 x := fun x hxB ↦ by
        have hxg : x ≠ g := fun heq ↦ hgB (heq ▸ hxB)
        rw [circuitEventToOption_circuitStep, Function.update_of_ne hxg]; exact hMB x hxB
      obtain ⟨k, hk⟩ := ih M' B hn' hM'B
      exact ⟨1 + k, hmul_pow (hstep_reach ⟨g, f⟩ rfl) hk⟩
  intro A B
  obtain ⟨M, hMB, _, _, k₁, hk₁⟩ := hgrow _ A B.1 rfl
  obtain ⟨k₂, hk₂⟩ := hshrink _ M B rfl hMB
  exact ⟨k₁ + k₂, hmul_pow hk₁ hk₂⟩

/-- **General irreducibility theorem**: whenever `ℱ` is closed under supersets of active gates,
`circuitMatrix p q ℱ` is irreducible. -/
theorem isIrreducible_circuitMatrix_of_activeMono [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1)
    (hmono : ∀ E ∈ ℱ, ∀ E' : CircuitEvent G F, E.activeGates ⊆ E'.activeGates → E' ∈ ℱ) :
    (circuitMatrix p q ℱ).IsIrreducible := by
  have hS := isStochasticMatrix_circuitMatrix ℱ (fun g ↦ (hp0 g).le) hp1
    (fun g f ↦ (hq0 g f).le) hq1 hcase1
  rw [Matrix.isIrreducible_iff_exists_pow_pos hS.nonneg]
  have hreach := circuitMatrix_reach_of_update_seq hp0 hp1 hq0 hq1 hcase1 hmono
  intro A B
  obtain ⟨k, hk⟩ := hreach A B
  by_cases hk0 : k = 0
  · subst hk0
    rw [pow_zero, Matrix.one_apply] at hk
    by_cases hAB : A = B
    · subst hAB
      let P := circuitMatrix p q ℱ
      by_cases hstep : ∃ e : Σ g : G, F g, circuitStep A.1 e ∈ ℱ
      · obtain ⟨e, he⟩ := hstep
        let C : ℱ := ⟨circuitStep A.1 e, he⟩
        obtain ⟨e', _, he'⟩ := circuitStep_reverse A.1 e
        have h1 : 0 < P A C := circuitMatrix_step_pos hp0 hp1 hq0 e rfl
        have h2 : 0 < P C A := circuitMatrix_step_pos hp0 hp1 hq0 e' he'
        refine ⟨2, by omega, ?_⟩
        rw [pow_two, Matrix.mul_apply]
        exact Finset.sum_pos' (fun D _ ↦ mul_nonneg (hS.nonneg A D) (hS.nonneg D A))
          ⟨C, Finset.mem_univ C, mul_pos h1 h2⟩
      · have hself : P A A = 1 := by
          dsimp only [P]; rw [circuitMatrix_apply_self]
          have hzero : ∑ e : Σ g : G, F g,
              (if circuitStep A.1 e ∈ ℱ then circuitAccept p q A.1 e else 0) = 0 :=
            Finset.sum_eq_zero fun e _ ↦ by
              have hn : circuitStep A.1 e ∉ ℱ := fun hm ↦ hstep ⟨e, hm⟩
              simp [hn]
          rw [hzero, mul_zero, sub_zero]
        exact ⟨1, by omega, by dsimp only [P] at hself; rw [pow_one, hself]; exact zero_lt_one⟩
    · simp [hAB] at hk
  · exact ⟨k, Nat.pos_of_ne_zero hk0, hk⟩

/-- **Irreducibility, aperiodicity, and primitivity for threshold circuit chains**:
whenever `1 ≤ t ≤ |G|`, the circuit-noise Metropolis chain on `thresholdEvents G F t` is
irreducible, aperiodic, and primitive. -/
theorem isPrimitive_circuitMatrix_of_threshold [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {t : ℕ} (ht1 : 1 ≤ t) (htG : t ≤ Fintype.card G)
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1) :
    let ℱ := thresholdEvents G F t
    (circuitMatrix p q ℱ).IsIrreducible ∧
      (circuitMatrix p q ℱ).IsAperiodic ∧
      (circuitMatrix p q ℱ).IsPrimitive := by
  intro ℱ
  have hmono : ∀ E ∈ ℱ, ∀ E' : CircuitEvent G F, E.activeGates ⊆ E'.activeGates → E' ∈ ℱ := by
    intro E hE E' hsub
    rw [mem_thresholdEvents_iff] at hE ⊢
    calc t ≤ E.pairs.card := hE
      _ = E.activeGates.card := (activeGates_card E).symm
      _ ≤ E'.activeGates.card := Finset.card_le_card hsub
      _ = E'.pairs.card := activeGates_card E'
  have hirr := isIrreducible_circuitMatrix_of_activeMono ℱ hp0 hp1 hq0 hq1 hcase1 hmono
  obtain ⟨E₀_raw, hcard⟩ := exists_circuitEvent_card_eq (F := F) htG
  let E₀ : ℱ := ⟨E₀_raw, (mem_thresholdEvents_iff t E₀_raw).mpr (by omega)⟩
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by rw [hcard]; exact ht1)
  have hstep_not : circuitStep E₀_raw e₀ ∉ ℱ := by
    rw [mem_thresholdEvents_iff, not_le, circuitStep_pairs_of_mem he₀, Finset.card_erase_of_mem he₀,
      hcard]
    omega
  have hself : 0 < circuitMatrix p q ℱ E₀ E₀ := by
    rw [circuitMatrix_apply_self]
    have hMpos : (0 : ℝ) < Fintype.card (Σ g : G, F g) :=
      (Nat.cast_pos (α := ℝ)).mpr (Fintype.card_pos_iff.mpr ⟨e₀⟩)
    have hsum_lt :
        ∑ e : Σ g : G, F g, (if circuitStep E₀.1 e ∈ ℱ then circuitAccept p q E₀.1 e else 0) <
          (Fintype.card (Σ g : G, F g) : ℝ) := by
      have hterm_le (e : Σ g : G, F g) :
          (if circuitStep E₀.1 e ∈ ℱ then circuitAccept p q E₀.1 e else 0) ≤ 1 := by
        split_ifs
        · by_cases h1 : e.1 ∉ E₀.1.activeGates
          · rw [circuitAccept_case1 h1]; exact hcase1 e.1 e.2
          · by_cases h2 : e ∈ E₀.1.pairs
            · rw [circuitAccept_case2_1 h2]
            · rw [circuitAccept_case2_2 (not_not.mp h1) h2]; exact hq1 e.1 e.2
        · exact zero_le_one
      have hterm_e0 :
          (if circuitStep E₀.1 e₀ ∈ ℱ then circuitAccept p q E₀.1 e₀ else 0) < 1 := by
        simp [E₀, hstep_not]
      have hcard_eq : (Fintype.card (Σ g : G, F g) : ℝ) = ∑ _e : Σ g : G, F g, (1 : ℝ) := by simp
      rw [hcard_eq]
      exact Finset.sum_lt_sum (fun e _ ↦ hterm_le e) ⟨e₀, Finset.mem_univ e₀, hterm_e0⟩
    have hmul : (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ *
        ∑ e : Σ g : G, F g,
          (if circuitStep E₀.1 e ∈ ℱ then circuitAccept p q E₀.1 e else 0) < 1 := by
      calc _ < (Fintype.card (Σ g : G, F g) : ℝ)⁻¹ * (Fintype.card (Σ g : G, F g) : ℝ) :=
            mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hMpos)
        _ = 1 := inv_mul_cancel₀ hMpos.ne'
    linarith
  have hap_prim := isAperiodic_circuitMatrix_of_pos_self ℱ (fun g ↦ (hp0 g).le) hp1
    (fun g f ↦ (hq0 g f).le) hq1 hcase1 hirr E₀ hself
  exact ⟨hirr, hap_prim.1, hap_prim.2⟩

/-- **Convergence to equilibrium (`circuits.tex:5`, `splitting.tex:125, 137`)**: for any threshold
`1 ≤ t ≤ |G|`, the circuit-noise Metropolis chain on `thresholdEvents G F t` converges to the
conditional failing distribution `condSubDist (thresholdEvents G F t) (circuitProb p q)` in total
variation distance. -/
theorem tendsto_maxTvDist_circuitMatrix_of_threshold [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} {t : ℕ} (ht1 : 1 ≤ t) (htG : t ≤ Fintype.card G)
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1) :
    let ℱ := thresholdEvents G F t
    let P := circuitMatrix p q ℱ
    let πCond := condSubDist ℱ (circuitProb p q)
    Tendsto (P.maxTvDist πCond) atTop (𝓝 0) := by
  intro ℱ P πCond
  have hS := isStochasticMatrix_circuitMatrix ℱ (fun g ↦ (hp0 g).le) hp1
    (fun g f ↦ (hq0 g f).le) hq1 hcase1
  have hPrim := (isPrimitive_circuitMatrix_of_threshold ht1 htG hp0 hp1 hq0 hq1 hcase1).2.2
  have hStat := isStationaryMeasure_circuitMatrix ℱ hp0 hp1 hq0 hq1 hcase1
  obtain ⟨E₀_raw, hcard⟩ := exists_circuitEvent_card_eq (F := F) htG
  have hE₀_mem : E₀_raw ∈ ℱ := (mem_thresholdEvents_iff t E₀_raw).mpr (by omega)
  have hpos : ∀ E ∈ ℱ, 0 < circuitProb p q E := fun E _ ↦ circuitProb_pos hp0 hp1 hq0 E
  have hsum : 0 < ∑ E ∈ ℱ, circuitProb p q E :=
    Finset.sum_pos (fun E hE ↦ hpos E hE) ⟨E₀_raw, hE₀_mem⟩
  have hprob := isProbDist_condSubDist (fun E hE ↦ (hpos E hE).le) hsum
  exact hPrim.tendsto_maxTvDist hS hStat hprob

/-- **Convergence from irreducibility and empty-event exclusion (`circuits.tex:5, 12-37`)**:
whenever `circuitMatrix p q ℱ` is irreducible on a nonempty `ℱ` with `emptyCircuitEvent ∉ ℱ`,
the chain is aperiodic, primitive, and converges in total variation distance to
`condSubDist ℱ (circuitProb p q)`. -/
theorem tendsto_maxTvDist_circuitMatrix_of_irred [Nonempty G] [∀ g, Nonempty (F g)]
    {p : G → ℝ} {q : (g : G) → F g → ℝ} (ℱ : Finset (CircuitEvent G F))
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1)
    (hirr : (circuitMatrix p q ℱ).IsIrreducible)
    (hℱ : ℱ.Nonempty) (hnot : emptyCircuitEvent ∉ ℱ) :
    Tendsto ((circuitMatrix p q ℱ).maxTvDist (condSubDist ℱ (circuitProb p q))) atTop (𝓝 0) := by
  have hS := isStochasticMatrix_circuitMatrix ℱ (fun g ↦ (hp0 g).le) hp1
    (fun g f ↦ (hq0 g f).le) hq1 hcase1
  obtain ⟨E₀, hself⟩ := exists_pos_self_circuitMatrix_of_notMem_empty ℱ hq1 hcase1 hℱ hnot
  have hPrim := (isAperiodic_circuitMatrix_of_pos_self ℱ (fun g ↦ (hp0 g).le) hp1
    (fun g f ↦ (hq0 g f).le) hq1 hcase1 hirr E₀ hself).2
  have hStat := isStationaryMeasure_circuitMatrix ℱ hp0 hp1 hq0 hq1 hcase1
  have hpos : ∀ E ∈ ℱ, 0 < circuitProb p q E := fun E _ ↦ circuitProb_pos hp0 hp1 hq0 E
  have hsum : 0 < ∑ E ∈ ℱ, circuitProb p q E := Finset.sum_pos (fun E hE ↦ hpos E hE) hℱ
  have hprob := isProbDist_condSubDist (fun E hE ↦ (hpos E hE).le) hsum
  exact hPrim.tendsto_maxTvDist hS hStat hprob

end StructuralConvergence

/-! ### 3. Circuit-level logical failure & threshold bridge (`simulation.tex`, `result.tex`) -/

section RotatedSC3ThresholdBridge

/-- Logical failure predicate on the 40-gate `RotatedSC3Gate` syndrome-extraction circuit under
minimum-weight decoding of `rotatedSurfaceCode3`. -/
@[expose] def rotatedSC3CausesFailure
    (E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind)) : Prop :=
  CausesLogicalFailure rotatedSurfaceCode3
    (propagateRotatedSC3Event E).1 (propagateRotatedSC3Event E).2

theorem rotatedSC3CausesFailure_def
    (E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind)) :
    rotatedSC3CausesFailure E ↔
      CausesLogicalFailure rotatedSurfaceCode3
        (propagateRotatedSC3Event E).1 (propagateRotatedSC3Event E).2 := by rfl

/-- Every fault configuration on the 40-gate `RotatedSC3Gate` circuit that induces a logical
failure under minimum-weight decoding contains at least
`faultThreshold rotatedSurfaceCode3.dist = 2` gate faults (`splitting.tex:21`,
`simulation.tex:15-16`). -/
theorem mem_thresholdEvents_of_rotatedSC3CausesFailure
    (E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind))
    (hfail : rotatedSC3CausesFailure E) :
    E ∈ thresholdEvents RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind)
      (faultThreshold rotatedSurfaceCode3.dist) := by
  rw [mem_thresholdEvents_iff, rotatedSurfaceCode3_dist, faultThreshold_def]
  by_contra hlt
  have hle : E.pairs.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have hemp : E.pairs = ∅ := Finset.card_eq_zero.mp h0
    have hprop : propagateRotatedSC3Event E = (0, 0) := by
      simp [propagateRotatedSC3Event_def, hemp]
    have hw : hammingNorm (0 : Fin 9 → ZMod 2) ≤ 1 := by decide
    have hno := not_causesLogicalFailure_of_weight_le_one hw hw
    rw [rotatedSC3CausesFailure, hprop] at hfail
    exact hno hfail
  · obtain ⟨⟨g, f⟩, hsing⟩ := Finset.card_eq_one.mp h1
    have hprop : propagateRotatedSC3Event E = propagateRotatedSC3Fault g f := by
      simp [propagateRotatedSC3Event_def, hsing]
    have hno := rotatedSurfaceCode3_single_fault_correctable g f
    rw [rotatedSC3CausesFailure, hprop] at hfail
    exact hno hfail

/-- Concrete weight-2 logical failure witness on the 40-gate `RotatedSC3Gate` circuit:
two single-qubit `X` data faults on `.xBdyCnot 0 0` (qubit `0`) and `.zPlaqCnot 0 1` (qubit `3`)
produce `eX = CSSCode.ofSupport {0, 3}`, which decodes to `CSSCode.ofSupport {6}` and leaves
the nontrivial logical operator `rotatedSurfaceCode3LogicalX`. -/
theorem exists_rotatedSC3CausesFailure_card_two :
    ∃ E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind),
      E.pairs.card = 2 ∧
        E ∈ thresholdEvents RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind)
          (faultThreshold rotatedSurfaceCode3.dist) ∧
        rotatedSC3CausesFailure E := by
  let g₁ : RotatedSC3Gate := .xBdyCnot 0 0
  let f₁ : CircuitGateFault g₁.kind := ⟨(.I, .X), by decide⟩
  let g₂ : RotatedSC3Gate := .zPlaqCnot 0 1
  let f₂ : CircuitGateFault g₂.kind := ⟨(.X, .I), by decide⟩
  let e₁ : Σ g : RotatedSC3Gate, CircuitGateFault g.kind := ⟨g₁, f₁⟩
  let e₂ : Σ g : RotatedSC3Gate, CircuitGateFault g.kind := ⟨g₂, f₂⟩
  have hgne : g₁ ≠ g₂ := fun h ↦ by dsimp [g₁, g₂] at h; cases h
  have hne : e₁ ≠ e₂ := fun h ↦ hgne (congrArg Sigma.fst h)
  let E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind) :=
    ⟨{e₁, e₂}, fun g fa fb ha hb ↦ by
      dsimp only [e₁, e₂] at ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · obtain ⟨hga, ha'⟩ := Sigma.mk.inj_iff.mp ha
        obtain ⟨_, hb'⟩ := Sigma.mk.inj_iff.mp hb
        cases hga; exact eq_of_heq (ha'.trans hb'.symm)
      · have h1 : g = g₁ := congrArg Sigma.fst ha
        have h2 : g = g₂ := congrArg Sigma.fst hb
        exact absurd (h1.symm.trans h2) hgne
      · have h1 : g = g₂ := congrArg Sigma.fst ha
        have h2 : g = g₁ := congrArg Sigma.fst hb
        exact absurd (h2.symm.trans h1) hgne
      · obtain ⟨hga, ha'⟩ := Sigma.mk.inj_iff.mp ha
        obtain ⟨_, hb'⟩ := Sigma.mk.inj_iff.mp hb
        cases hga; exact eq_of_heq (ha'.trans hb'.symm)⟩
  have hcard : E.pairs.card = 2 := Finset.card_pair hne
  have hmem : E ∈ thresholdEvents RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind)
      (faultThreshold rotatedSurfaceCode3.dist) := by
    rw [mem_thresholdEvents_iff, rotatedSurfaceCode3_dist, faultThreshold_def, hcard]
  have hpropX : (propagateRotatedSC3Event E).1 = CSSCode.ofSupport {0, 3} := by
    change ∑ x ∈ ({e₁, e₂} : Finset _), (propagateRotatedSC3Fault x.1 x.2).1 =
      CSSCode.ofSupport {0, 3}
    rw [Finset.sum_pair hne]
    ext q; fin_cases q <;> decide
  have hsyn : rotatedSurfaceCode3.xSyndrome (CSSCode.ofSupport {6}) =
      rotatedSurfaceCode3.xSyndrome (CSSCode.ofSupport ({0, 3} : Finset (Fin 9))) := by
    ext k; fin_cases k <;> decide
  have hmin : ∀ c' : Fin 9 → ZMod 2,
      rotatedSurfaceCode3.xSyndrome c' =
        rotatedSurfaceCode3.xSyndrome (CSSCode.ofSupport ({0, 3} : Finset (Fin 9))) →
      hammingNorm (CSSCode.ofSupport ({6} : Finset (Fin 9))) ≤ hammingNorm c' := by
    intro c' hc'
    rw [show hammingNorm (CSSCode.ofSupport ({6} : Finset (Fin 9))) = 1 by decide]
    by_contra hlt
    have hc0 : c' = 0 := by by_contra hnz; have := hammingNorm_pos_iff.mpr hnz; omega
    rw [hc0] at hc'
    exact (by decide : rotatedSurfaceCode3.xSyndrome (0 : Fin 9 → ZMod 2) ≠
      rotatedSurfaceCode3.xSyndrome (CSSCode.ofSupport {0, 3})) hc'
  have hsum : CSSCode.ofSupport ({0, 3} : Finset (Fin 9)) + CSSCode.ofSupport {6} =
      rotatedSurfaceCode3LogicalX := by
    ext q; fin_cases q <;> decide
  have hlast : rotatedSC3CausesFailure E := by
    refine Or.inl ⟨CSSCode.ofSupport {6}, ?_, ?_⟩
    · exact hpropX ▸ ⟨hsyn, hmin⟩
    · rw [hpropX, hsum]; exact rotatedSurfaceCode3LogicalX_notMem_xStabilizerCode
  exact ⟨E, hcard, hmem, hlast⟩

/-- **Non-monotonicity of circuit-level logical failure (`circuits.tex`, `simulation.tex`)**:
`rotatedSC3CausesFailure` is NOT closed under active-gate supersets on `RotatedSC3Gate`:
starting from `{.xBdyCnot 0 0, .zPlaqCnot 0 1, .zBdyCnot 1 1}` (propagating to
`(rotatedSurfaceCode3LogicalX, 0)`, which fails), adding faults on
`{.xBdyCnot 0 1, .xPlaqCnot 0 2, .xBdyCnot 1 0}` propagates to the `X`-stabilizer
`(rotatedSurfaceCode3HX.row 1 + rotatedSurfaceCode3HX.row 2, 0)`, which does not fail.
Section 2's `isIrreducible_circuitMatrix_of_xzSector` resolves this non-monotonicity directly via
CSS `X`/`Z`-sector factorization without passing to a monotone threshold superset. -/
theorem not_activeMono_rotatedSC3CausesFailure :
    ¬ ∀ E E' : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind),
      rotatedSC3CausesFailure E → E.activeGates ⊆ E'.activeGates →
        rotatedSC3CausesFailure E' := by
  let e₁ : Σ g : RotatedSC3Gate, CircuitGateFault g.kind :=
    ⟨.xBdyCnot 0 0, ⟨(.I, .X), by decide⟩⟩
  let e₂ : Σ g : RotatedSC3Gate, CircuitGateFault g.kind :=
    ⟨.zPlaqCnot 0 1, ⟨(.X, .I), by decide⟩⟩
  let e₃ : Σ g : RotatedSC3Gate, CircuitGateFault g.kind :=
    ⟨.zBdyCnot 1 1, ⟨(.X, .I), by decide⟩⟩
  let e₄ : Σ g : RotatedSC3Gate, CircuitGateFault g.kind :=
    ⟨.xBdyCnot 0 1, ⟨(.I, .X), by decide⟩⟩
  let e₅ : Σ g : RotatedSC3Gate, CircuitGateFault g.kind :=
    ⟨.xPlaqCnot 0 2, ⟨(.I, .X), by decide⟩⟩
  let e₆ : Σ g : RotatedSC3Gate, CircuitGateFault g.kind :=
    ⟨.xBdyCnot 1 0, ⟨(.I, .X), by decide⟩⟩
  let l : List (Σ g : RotatedSC3Gate, CircuitGateFault g.kind) := [e₁, e₂, e₃]
  let l' : List (Σ g : RotatedSC3Gate, CircuitGateFault g.kind) := [e₁, e₂, e₃, e₄, e₅, e₆]
  have hnodup : (l.map Sigma.fst).Nodup := by simp [l, e₁, e₂, e₃]
  have hnodup' : (l'.map Sigma.fst).Nodup := by
    simp [l', e₁, e₂, e₃, e₄, e₅, e₆]
  let E : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind) :=
    ⟨l.toFinset, unique_fault_of_list l hnodup⟩
  let E' : CircuitEvent RotatedSC3Gate (fun g ↦ CircuitGateFault g.kind) :=
    ⟨l'.toFinset, unique_fault_of_list l' hnodup'⟩
  have hsub : E.activeGates ⊆ E'.activeGates := by
    rw [CircuitEvent.activeGates_def, CircuitEvent.activeGates_def]
    refine Finset.image_subset_image fun e he ↦ ?_
    dsimp only [E, E'] at he ⊢
    rw [List.mem_toFinset] at he ⊢
    dsimp only [l, l'] at he ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    tauto
  have hE_X : (propagateRotatedSC3Event E).1 = rotatedSurfaceCode3LogicalX := by
    change ∑ x ∈ l.toFinset, (propagateRotatedSC3Fault x.1 x.2).1 = rotatedSurfaceCode3LogicalX
    rw [List.sum_toFinset _ (List.Nodup.of_map Sigma.fst hnodup)]
    simp only [l, e₁, e₂, e₃, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ext q; fin_cases q <;> decide
  have hE_Z : (propagateRotatedSC3Event E).2 = 0 := by
    change ∑ x ∈ l.toFinset, (propagateRotatedSC3Fault x.1 x.2).2 = 0
    rw [List.sum_toFinset _ (List.Nodup.of_map Sigma.fst hnodup)]
    simp only [l, e₁, e₂, e₃, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ext q; fin_cases q <;> decide
  have hfail : rotatedSC3CausesFailure E := by
    rw [rotatedSC3CausesFailure_def, hE_X, hE_Z]
    refine Or.inl ⟨0, ⟨?_, ?_⟩, ?_⟩
    · ext k; fin_cases k <;> decide
    · intro c' _
      rw [show hammingNorm (0 : Fin 9 → ZMod 2) = 0 by decide]
      exact Nat.zero_le _
    · rw [add_zero]
      exact rotatedSurfaceCode3LogicalX_notMem_xStabilizerCode
  have hE'_X : (propagateRotatedSC3Event E').1 =
      rotatedSurfaceCode3HX.row 1 + rotatedSurfaceCode3HX.row 2 := by
    change ∑ x ∈ l'.toFinset, (propagateRotatedSC3Fault x.1 x.2).1 =
      rotatedSurfaceCode3HX.row 1 + rotatedSurfaceCode3HX.row 2
    rw [List.sum_toFinset _ (List.Nodup.of_map Sigma.fst hnodup')]
    simp only [l', e₁, e₂, e₃, e₄, e₅, e₆, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    ext q; fin_cases q <;> decide
  have hE'_Z : (propagateRotatedSC3Event E').2 = 0 := by
    change ∑ x ∈ l'.toFinset, (propagateRotatedSC3Fault x.1 x.2).2 = 0
    rw [List.sum_toFinset _ (List.Nodup.of_map Sigma.fst hnodup')]
    simp only [l', e₁, e₂, e₃, e₄, e₅, e₆, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    ext q; fin_cases q <;> decide
  have hs : rotatedSurfaceCode3HX.row 1 + rotatedSurfaceCode3HX.row 2 ∈
      rotatedSurfaceCode3.xStabilizerCode :=
    rotatedSurfaceCode3.xStabilizerCode.add_mem
      (rotatedSurfaceCode3.hX.row_mem_generatedBy 1)
      (rotatedSurfaceCode3.hX.row_mem_generatedBy 2)
  have hnot_fail : ¬ rotatedSC3CausesFailure E' := by
    rw [rotatedSC3CausesFailure_def, hE'_X, hE'_Z]
    have heq := causesLogicalFailure_add_stabilizer rotatedSurfaceCode3_commutes
      (eX := (0 : Fin 9 → ZMod 2)) (eZ := (0 : Fin 9 → ZMod 2))
      hs rotatedSurfaceCode3.zStabilizerCode.zero_mem
    rw [zero_add, zero_add] at heq
    rw [heq]
    exact not_causesLogicalFailure_of_weight_le_one (by decide) (by decide)
  intro hmono
  exact hnot_fail (hmono E E' hfail hsub)

private lemma not_rotatedSC3CausesFailure_empty :
    ¬ rotatedSC3CausesFailure emptyCircuitEvent := by
  intro hfail
  exact absurd (mem_thresholdEvents_of_rotatedSC3CausesFailure emptyCircuitEvent hfail)
    (by rw [mem_thresholdEvents_iff, rotatedSurfaceCode3_dist, faultThreshold_def]; simp)

end RotatedSC3ThresholdBridge

/-! ### 4. Spacetime `2d`-round & `d = 11` decoder-failure-set convergence witnesses
  (`simulation.tex:27-40`, `result.tex:12-21, 66-67`) -/

section ConcreteWitnesses

/-- Joint non-vacuity, Markov-chain regularity, TV-convergence, and Metropolis-clamping conclusion
for circuit-noise Metropolis on `ℱ`. -/
@[expose] def CircuitConvergenceWitness {G : Type*} {F : G → Type*}
    [Fintype G] [DecidableEq G] [∀ g, Fintype (F g)] [∀ g, DecidableEq (F g)]
    (p : G → ℝ) (q : (g : G) → F g → ℝ) (ℱ : Finset (CircuitEvent G F)) : Prop :=
  let P := circuitMatrix p q ℱ
  let πCond := condSubDist ℱ (circuitProb p q)
  IsProbDist (circuitProb p q) ∧
    IsProbDist πCond ∧
    IsStochasticMatrix P ∧
    IsReversibleMeasure P πCond ∧
    IsStationaryMeasure P πCond ∧
    P.IsIrreducible ∧
    P.IsAperiodic ∧
    P.IsPrimitive ∧
    Tendsto (P.maxTvDist πCond) atTop (𝓝 0) ∧
    circuitMetropolisMatrix p q ℱ = P

private lemma card_circuitGateFault_eq_three_or_fifteen (k : CircuitGateKind) :
    Fintype.card (CircuitGateFault k) = 3 ∨ Fintype.card (CircuitGateFault k) = 15 := by
  cases k
  · exact Or.inl card_circuitGateFault_prepPlus
  · exact Or.inl card_circuitGateFault_prepZero
  · exact Or.inl card_circuitGateFault_measX
  · exact Or.inl card_circuitGateFault_measZ
  · exact Or.inr card_circuitGateFault_cnot

private lemma xzSector_witness_aux {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (gKind : G → CircuitGateKind)
    {p : G → ℝ} {q : (g : G) → CircuitGateFault (gKind g) → ℝ}
    (xFails zFails : CircuitEvent G (fun g ↦ CircuitGateFault (gKind g)) → Prop)
    (hp0 : ∀ g, 0 < p g) (hp1 : ∀ g, p g < 1)
    (hq0 : ∀ g f, 0 < q g f) (hq1 : ∀ g f, q g f ≤ 1)
    (hqsum : ∀ g, ∑ f : CircuitGateFault (gKind g), q g f = 1)
    (hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1)
    (hx_inv : ∀ A B,
      (∀ g, optXBit (circuitEventToOption A g) = optXBit (circuitEventToOption B g)) →
      (xFails A ↔ xFails B))
    (hz_inv : ∀ A B,
      (∀ g, optZBit (circuitEventToOption A g) = optZBit (circuitEventToOption B g)) →
      (zFails A ↔ zFails B))
    (Estar : CircuitEvent G (fun g ↦ CircuitGateFault (gKind g)))
    (hxStar : xFails Estar) (hzStar : zFails Estar)
    (hnot_empty : ¬ (xFails emptyCircuitEvent ∨ zFails emptyCircuitEvent)) :
    CircuitConvergenceWitness p q (failureEvents (fun E ↦ xFails E ∨ zFails E)) := by
  let ℱ := failureEvents (fun E ↦ xFails E ∨ zFails E)
  have hirr : (circuitMatrix p q ℱ).IsIrreducible :=
    isIrreducible_circuitMatrix_of_xzSector gKind xFails zFails hx_inv hz_inv
      Estar hxStar hzStar hp0 hp1 hq0 hq1 hcase1
  have hℱ : ℱ.Nonempty := ⟨Estar, (mem_failureEvents_iff _ _).mpr (Or.inl hxStar)⟩
  have hnot : emptyCircuitEvent ∉ ℱ := by
    rw [mem_failureEvents_iff]; exact hnot_empty
  obtain ⟨E₀, hself⟩ := exists_pos_self_circuitMatrix_of_notMem_empty ℱ hq1 hcase1 hℱ hnot
  have hap_prim := isAperiodic_circuitMatrix_of_pos_self ℱ (fun g ↦ (hp0 g).le) hp1
    (fun g f ↦ (hq0 g f).le) hq1 hcase1 hirr E₀ hself
  have hpos : ∀ E ∈ ℱ, 0 < circuitProb p q E := fun E _ ↦ circuitProb_pos hp0 hp1 hq0 E
  have hsum : 0 < ∑ E ∈ ℱ, circuitProb p q E := Finset.sum_pos (fun E hE ↦ hpos E hE) hℱ
  refine ⟨isProbDist_circuitProb (fun g ↦ (hp0 g).le) (fun g ↦ (hp1 g).le)
      (fun g f ↦ (hq0 g f).le) hqsum,
    isProbDist_condSubDist (fun E hE ↦ (hpos E hE).le) hsum,
    isStochasticMatrix_circuitMatrix ℱ (fun g ↦ (hp0 g).le) hp1
      (fun g f ↦ (hq0 g f).le) hq1 hcase1,
    isReversibleMeasure_circuitMatrix p q ℱ hp1,
    isStationaryMeasure_circuitMatrix ℱ hp0 hp1 hq0 hq1 hcase1,
    hirr, hap_prim.1, hap_prim.2,
    tendsto_maxTvDist_circuitMatrix_of_irred ℱ hp0 hp1 hq0 hq1 hcase1 hirr hℱ hnot,
    circuitMetropolisMatrix_eq_circuitMatrix_of_le_one ℱ hp0 hp1 hq0 hcase1⟩

private lemma depolarizing_xzSector_witness_aux {G : Type*} [Fintype G] [DecidableEq G]
    [Nonempty G] (gKind : G → CircuitGateKind)
    (xFails zFails : CircuitEvent G (fun g ↦ CircuitGateFault (gKind g)) → Prop)
    (hx_inv : ∀ A B,
      (∀ g, optXBit (circuitEventToOption A g) = optXBit (circuitEventToOption B g)) →
      (xFails A ↔ xFails B))
    (hz_inv : ∀ A B,
      (∀ g, optZBit (circuitEventToOption A g) = optZBit (circuitEventToOption B g)) →
      (zFails A ↔ zFails B))
    (Estar : CircuitEvent G (fun g ↦ CircuitGateFault (gKind g)))
    (hxStar : xFails Estar) (hzStar : zFails Estar)
    (hnot_empty : ¬ (xFails emptyCircuitEvent ∨ zFails emptyCircuitEvent)) :
    let F : G → Type := fun g ↦ CircuitGateFault (gKind g)
    let p : G → ℝ := fun _ ↦ 1 / 1000
    let q : (g : G) → F g → ℝ := fun g _ ↦ (Fintype.card (CircuitGateFault (gKind g)) : ℝ)⁻¹
    CircuitConvergenceWitness p q (failureEvents (fun E ↦ xFails E ∨ zFails E)) := by
  intro F p q
  have hp0 : ∀ g, 0 < p g := fun _ ↦ by norm_num
  have hp1 : ∀ g, p g < 1 := fun _ ↦ by norm_num
  have hq0 : ∀ g f, 0 < q g f := fun g _ ↦ by
    dsimp [q]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hq1 : ∀ g f, q g f ≤ 1 := fun g _ ↦ by
    dsimp [q]
    have hc : (1 : ℝ) ≤ Fintype.card (CircuitGateFault (gKind g)) := by
      exact_mod_cast (Fintype.card_pos (α := CircuitGateFault (gKind g)))
    exact inv_le_one_of_one_le₀ hc
  have hqsum : ∀ g, ∑ f : F g, q g f = 1 := fun g ↦ by
    dsimp only [q]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card (CircuitGateFault (gKind g)) : ℝ) ≠ 0 :=
      (Nat.cast_pos (α := ℝ)).mpr (Fintype.card_pos (α := CircuitGateFault (gKind g))) |>.ne'
    exact mul_inv_cancel₀ hpos
  have hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1 := fun g f ↦ by
    have hp_le : p g / (1 - p g) ≤ 1 := by dsimp [p]; norm_num
    calc p g / (1 - p g) * q g f ≤ 1 * q g f :=
          mul_le_mul_of_nonneg_right hp_le (hq0 g f).le
      _ = q g f := one_mul _
      _ ≤ 1 := hq1 g f
  exact xzSector_witness_aux gKind xFails zFails hp0 hp1 hq0 hq1 hqsum hcase1
    hx_inv hz_inv Estar hxStar hzStar hnot_empty

private lemma masked_biased_xzSector_witness_aux {G : Type*} [Fintype G] [DecidableEq G]
    [Nonempty G] (gKind : G → CircuitGateKind) (mask : G → Bool)
    (xFails zFails : CircuitEvent G (fun g ↦ CircuitGateFault (gKind g)) → Prop)
    (hx_inv : ∀ A B,
      (∀ g, optXBit (circuitEventToOption A g) = optXBit (circuitEventToOption B g)) →
      (xFails A ↔ xFails B))
    (hz_inv : ∀ A B,
      (∀ g, optZBit (circuitEventToOption A g) = optZBit (circuitEventToOption B g)) →
      (zFails A ↔ zFails B))
    (Estar : CircuitEvent G (fun g ↦ CircuitGateFault (gKind g)))
    (hxStar : xFails Estar) (hzStar : zFails Estar)
    (hnot_empty : ¬ (xFails emptyCircuitEvent ∨ zFails emptyCircuitEvent)) :
    let F : G → Type := fun g ↦ CircuitGateFault (gKind g)
    let p : G → ℝ := fun g ↦ if mask g then 1 / 100 else 1 / 1000
    let q : (g : G) → F g → ℝ := fun g f ↦
      if f = Classical.arbitrary (CircuitGateFault (gKind g)) then 1 / 2
      else (1 / 2) / ((Fintype.card (CircuitGateFault (gKind g)) - 1 : ℕ) : ℝ)
    CircuitConvergenceWitness p q (failureEvents (fun E ↦ xFails E ∨ zFails E)) := by
  intro F p q
  have hp0 : ∀ g, 0 < p g := fun g ↦ by dsimp [p]; split_ifs <;> norm_num
  have hp1 : ∀ g, p g < 1 := fun g ↦ by dsimp [p]; split_ifs <;> norm_num
  have hq0 : ∀ g f, 0 < q g f := fun g f ↦ by
    rcases card_circuitGateFault_eq_three_or_fifteen (gKind g) with hc | hc <;>
      dsimp [q] <;> split_ifs <;> simp [hc]
  have hq1 : ∀ g f, q g f ≤ 1 := fun g f ↦ by
    rcases card_circuitGateFault_eq_three_or_fifteen (gKind g) with hc | hc <;>
      dsimp [q] <;> split_ifs <;> simp [hc] <;> norm_num
  have hqsum : ∀ g, ∑ f : F g, q g f = 1 := fun g ↦ by
    let f₀ := Classical.arbitrary (CircuitGateFault (gKind g))
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ f₀)]
    have hfirst : q g f₀ = 1 / 2 := by dsimp [q, f₀]; simp
    have hrest : ∑ f ∈ Finset.univ.erase f₀, q g f =
        ((Fintype.card (CircuitGateFault (gKind g)) - 1 : ℕ) : ℝ) *
          ((1 / 2) / ((Fintype.card (CircuitGateFault (gKind g)) - 1 : ℕ) : ℝ)) := by
      have hcongr : ∑ f ∈ Finset.univ.erase f₀, q g f =
          ∑ _f ∈ Finset.univ.erase f₀,
            (1 / 2) / ((Fintype.card (CircuitGateFault (gKind g)) - 1 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun f hf ↦ by
          dsimp [q]; exact ite_eq_right_iff.mpr fun heq ↦ absurd heq (Finset.ne_of_mem_erase hf)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ f₀),
        Finset.card_univ, nsmul_eq_mul]
    have hden_ne : ((Fintype.card (CircuitGateFault (gKind g)) - 1 : ℕ) : ℝ) ≠ 0 := by
      rcases card_circuitGateFault_eq_three_or_fifteen (gKind g) with hc | hc <;> simp [hc]
    rw [hfirst, hrest, mul_div_cancel₀ _ hden_ne]
    norm_num
  have hcase1 : ∀ g f, p g / (1 - p g) * q g f ≤ 1 := fun g f ↦ by
    have hple : p g / (1 - p g) ≤ 1 := by dsimp [p]; split_ifs <;> norm_num
    calc p g / (1 - p g) * q g f ≤ 1 * q g f :=
          mul_le_mul_of_nonneg_right hple (hq0 g f).le
      _ = q g f := one_mul _
      _ ≤ 1 := hq1 g f
  exact xzSector_witness_aux gKind xFails zFails hp0 hp1 hq0 hq1 hqsum hcase1
    hx_inv hz_inv Estar hxStar hzStar hnot_empty

/-- Joint non-vacuity and TV-convergence witness on the `2d = 6`-round (`240`-gate)
`RotatedSC3SpacetimeGate` noisy-measurement syndrome-extraction circuit (`simulation.tex:27-40`,
`result.tex:12-21`) directly on the non-monotone decoder failure set
`failureEvents rotatedSC3SpacetimeCausesFailure` (`p = 10^{-3}`, depolarizing Pauli weights). -/
theorem syndromeCircuit_symmetric_witness :
    let G := RotatedSC3SpacetimeGate
    let F : G → Type := fun rg ↦ CircuitGateFault rg.kind
    let p : G → ℝ := fun _ ↦ 1 / 1000
    let q : (g : G) → F g → ℝ := fun g _ ↦ (Fintype.card (CircuitGateFault g.kind) : ℝ)⁻¹
    let ℱ := failureEvents rotatedSC3SpacetimeCausesFailure
    let P := circuitMatrix p q ℱ
    let πCond := condSubDist ℱ (circuitProb p q)
    IsProbDist (circuitProb p q) ∧
      IsProbDist πCond ∧
      IsStochasticMatrix P ∧
      IsReversibleMeasure P πCond ∧
      IsStationaryMeasure P πCond ∧
      P.IsIrreducible ∧
      P.IsAperiodic ∧
      P.IsPrimitive ∧
      Tendsto (P.maxTvDist πCond) atTop (𝓝 0) ∧
      circuitMetropolisMatrix p q ℱ = P := by
  let inst : Nonempty RotatedSC3SpacetimeGate :=
    ⟨(⟨0, by rw [syndromeExtractionRounds_def]; decide⟩, .xPlaqPrep 0)⟩
  obtain ⟨Estar, hxStar, hzStar⟩ := exists_rotatedSC3SpacetimeCausesFailure_joint
  exact @depolarizing_xzSector_witness_aux RotatedSC3SpacetimeGate _ _ inst
    RotatedSC3SpacetimeGate.kind
    rotatedSC3SpacetimeCausesXFailure rotatedSC3SpacetimeCausesZFailure
    rotatedSC3SpacetimeCausesXFailure_iff_of_optXBit
    rotatedSC3SpacetimeCausesZFailure_iff_of_optZBit
    Estar hxStar hzStar not_rotatedSC3SpacetimeCausesFailure_empty

/-- Direct decoder-failure-set TV-convergence witness on the 1-round `40`-gate `RotatedSC3Gate`
circuit (`failureEvents rotatedSC3CausesFailure`, `p = 10^{-3}`). -/
theorem syndromeCircuit_singleRound_symmetric_witness :
    let G := RotatedSC3Gate
    let F : G → Type := fun g ↦ CircuitGateFault g.kind
    let p : G → ℝ := fun _ ↦ 1 / 1000
    let q : (g : G) → F g → ℝ := fun g _ ↦ (Fintype.card (CircuitGateFault g.kind) : ℝ)⁻¹
    CircuitConvergenceWitness p q (failureEvents rotatedSC3CausesFailure) := by
  obtain ⟨Estar, hxStar, hzStar⟩ := exists_rotatedSC3CausesFailure_joint
  exact depolarizing_xzSector_witness_aux RotatedSC3Gate.kind
    rotatedSC3CausesXFailure rotatedSC3CausesZFailure
    rotatedSC3CausesXFailure_iff_of_optXBit
    rotatedSC3CausesZFailure_iff_of_optZBit
    Estar hxStar hzStar not_rotatedSC3CausesFailure_empty

/-- Marks the 10 CNOT gates in `RotatedSC3Gate` coupled to middle-column data qubits `{1, 4, 7}`
(`result.tex:66-67`, Fig. 11(a)). -/
@[expose] def isMiddleColGate : RotatedSC3Gate → Bool
  | .xPlaqCnot idx step =>
    match (xPlaqSchedule idx)[step.1]? with
    | some q => q ∈ ([1, 4, 7] : List (Fin 9))
    | none => false
  | .xBdyCnot idx step =>
    match (xBdySchedule idx)[step.1]? with
    | some q => q ∈ ([1, 4, 7] : List (Fin 9))
    | none => false
  | .zPlaqCnot idx step =>
    match (zPlaqSchedule idx)[step.1]? with
    | some q => q ∈ ([1, 4, 7] : List (Fin 9))
    | none => false
  | .zBdyCnot idx step =>
    match (zBdySchedule idx)[step.1]? with
    | some q => q ∈ ([1, 4, 7] : List (Fin 9))
    | none => false
  | _ => false

/-- Exactly 10 CNOT gates in `RotatedSC3Gate` couple to the middle data column `{1, 4, 7}`. -/
theorem card_isMiddleColGate :
    (Finset.univ.filter fun g ↦ isMiddleColGate g = true).card = 10 := by decide

/-- Highlighted check column `(2*jMid, 2*jMid + 1)` across all `2d` rounds (`asymmetric_plots.tex`,
Fig. 11(a)): for `d = 11` (`k = 5`) and `jMid = 2`, this selects the hatched vertical column of
`xBdy (.inl 2)`, `xPlaq (.inr (_, 2))`, and `zPlaq (.inl (_, 2))` checks in `[4, 5]`. -/
@[expose] def isHighlightedColGate (k : ℕ) (jMid : Fin k) : RotatedSCSpacetimeGate k → Bool
  | (_, .xBdyPrep (.inl j)) | (_, .xBdyCnot (.inl j) _) | (_, .xBdyMeas (.inl j)) => j = jMid
  | (_, .xPlaqPrep (.inr (_, j))) | (_, .xPlaqCnot (.inr (_, j)) _)
  | (_, .xPlaqMeas (.inr (_, j))) => j = jMid
  | (_, .zPlaqPrep (.inl (_, j))) | (_, .zPlaqCnot (.inl (_, j)) _)
  | (_, .zPlaqMeas (.inl (_, j))) => j = jMid
  | _ => false

/-- Asymmetric circuit-noise Metropolis convergence witness directly on the non-monotone spacetime
decoder failure set `failureEvents (rotatedSCSpacetimeCausesFailure k)` for any odd distance
`d = 2k + 1 ≥ 3` (`1 ≤ k`, `2d` rounds), with `10×` elevated noise on the highlighted column
`isHighlightedColGate k jMid`. -/
theorem syndromeCircuit_d_asymmetric_witness (k : ℕ) (hk : 1 ≤ k) (jMid : Fin k) :
    let G := RotatedSCSpacetimeGate k
    let F : G → Type := fun g ↦ CircuitGateFault g.kind
    let p : G → ℝ := fun g ↦ if isHighlightedColGate k jMid g then 1 / 100 else 1 / 1000
    let q : (g : G) → F g → ℝ := fun g f ↦
      if f = Classical.arbitrary (CircuitGateFault g.kind) then 1 / 2
      else (1 / 2) / ((Fintype.card (CircuitGateFault g.kind) - 1 : ℕ) : ℝ)
    CircuitConvergenceWitness p q (failureEvents (rotatedSCSpacetimeCausesFailure k)) := by
  let inst : Nonempty (RotatedSCSpacetimeGate k) :=
    ⟨(⟨0, by rw [syndromeExtractionRounds_def]; omega⟩, .xBdyPrep (.inl ⟨0, by omega⟩))⟩
  obtain ⟨hxStar, hzStar⟩ := canonicalLogicalXZEvent_fails_both k hk
  exact @masked_biased_xzSector_witness_aux (RotatedSCSpacetimeGate k) _ _ inst
    RotatedSCSpacetimeGate.kind (isHighlightedColGate k jMid)
    (rotatedSCSpacetimeCausesXFailure k) (rotatedSCSpacetimeCausesZFailure k)
    rotatedSCSpacetimeCausesXFailure_iff_of_optXBit
    rotatedSCSpacetimeCausesZFailure_iff_of_optZBit
    (canonicalLogicalXZEvent k hk) hxStar hzStar (not_rotatedSCSpacetimeCausesFailure_empty k)

/-- Asymmetric `d = 3` (`k = 1`, `2d = 6` rounds) spacetime convergence witness on
`failureEvents (rotatedSCSpacetimeCausesFailure 1)`. -/
theorem syndromeCircuit_d3_asymmetric_witness :
    let G := RotatedSCSpacetimeGate 1
    let F : G → Type := fun g ↦ CircuitGateFault g.kind
    let p : G → ℝ := fun g ↦
      if isHighlightedColGate 1 ⟨0, by decide⟩ g then 1 / 100 else 1 / 1000
    let q : (g : G) → F g → ℝ := fun g f ↦
      if f = Classical.arbitrary (CircuitGateFault g.kind) then 1 / 2
      else (1 / 2) / ((Fintype.card (CircuitGateFault g.kind) - 1 : ℕ) : ℝ)
    CircuitConvergenceWitness p q (failureEvents (rotatedSCSpacetimeCausesFailure 1)) :=
  syndromeCircuit_d_asymmetric_witness 1 (by decide) ⟨0, by decide⟩

/-- **Distance-11 (`k = 5`, `2d = 22` rounds) asymmetric circuit-noise witness (`result.tex:66-67`,
Fig. 11(a))**: `10×` elevated gate failure probability (`1/100` vs. `1/1000`) on the highlighted
check column `isHighlightedColGate 5 ⟨2, _⟩` and biased Pauli fault weights jointly satisfy all
hypotheses and converge in total variation distance directly on the non-monotone decoder failure set
`failureEvents (rotatedSCSpacetimeCausesFailure 5)`. -/
theorem syndromeCircuit_asymmetric_witness :
    let G := RotatedSCSpacetimeGate 5
    let F : G → Type := fun g ↦ CircuitGateFault g.kind
    let p : G → ℝ := fun g ↦
      if isHighlightedColGate 5 ⟨2, by decide⟩ g then 1 / 100 else 1 / 1000
    let q : (g : G) → F g → ℝ := fun g f ↦
      if f = Classical.arbitrary (CircuitGateFault g.kind) then 1 / 2
      else (1 / 2) / ((Fintype.card (CircuitGateFault g.kind) - 1 : ℕ) : ℝ)
    let ℱ := failureEvents (rotatedSCSpacetimeCausesFailure 5)
    let P := circuitMatrix p q ℱ
    let πCond := condSubDist ℱ (circuitProb p q)
    IsProbDist (circuitProb p q) ∧
      IsProbDist πCond ∧
      IsStochasticMatrix P ∧
      IsReversibleMeasure P πCond ∧
      IsStationaryMeasure P πCond ∧
      P.IsIrreducible ∧
      P.IsAperiodic ∧
      P.IsPrimitive ∧
      Tendsto (P.maxTvDist πCond) atTop (𝓝 0) ∧
      circuitMetropolisMatrix p q ℱ = P := by
  simpa only [CircuitConvergenceWitness] using
    syndromeCircuit_d_asymmetric_witness 5 (by decide) ⟨2, by decide⟩

end ConcreteWitnesses

attribute [nolint defsWithUnderscore]
  rotatedSC3CausesFailure CircuitConvergenceWitness isMiddleColGate isHighlightedColGate

end Papers.arxiv_2509_13678
