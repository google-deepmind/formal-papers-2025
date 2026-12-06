module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Ceccarello, Andrea Pietracaprina,
   Geppino Pucci, Francesco VisonÃ, "Fair Center Clustering in Sliding Windows",
   arXiv:2503.05260, https://arxiv.org/abs/2503.05260. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05260.Invariants
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Maximal Independent Representatives (Lemma 3), Theorem 1, and Corollary 1

Formalizes Lemma 3 (`lem:misrep`), Theorem 1 (`thm:approx`), and Corollary 1 of Section 3.2
(`sec-analysis`) of Ceccarello, Pietracaprina, Pucci, and Visonà,
*"Fair Center Clustering in Sliding Windows"* (`arXiv:2503.05260`).

## Main definitions

* `Papers.arxiv_2503_05260.attractedWindow`: the subset `W_{γ,t}(a) = {x ∈ W_t | φ_γ(x) = a}`.

## Main results

* `lemma_misrep`: **Lemma 3 (`lem:misrep`)**, proving `W_{γ,t}(a) ∩ R_{γ,t}` is a maximal
  independent set (`Matroid.IsBasis`) of `fairMatroid` restricted to `W_{γ,t}(a)` for every
  valid guess `γ`.
* `valid_guess_coreset`: for any valid guess `γ`, `R_{γ,t}` satisfies `(C1)` and `(C2)` of
  Lemma 2 (`IsCoreset`).
* `theorem_approx`: **Theorem 1 (`thm:approx`)**, proving `Query` returns a feasible
  `(α + ε)`-approximate fair center solution for `W_t`.
* `corollary_approx_three_plus_eps`: **Corollary 1**, instantiating Theorem 1 with
  `jonesFairCenter` (`α = 3`) to obtain an unconditional `(3 + ε)`-approximation under standard
  Lean axioms.
-/

public section

namespace Papers.arxiv_2503_05260

open Cslib.Algorithms.Lean.KCenter

/-- The set `W_{γ,t}(a) = {x ∈ W_t | φ_γ(x) = a}` of window points `c`-attracted by `a`. -/
@[nolint defsWithUnderscore]
noncomputable def attractedWindow {ι : Type*} (d : ℕ → ℕ → ℝ) (col : ℕ → ι) (cap : ι → ℕ)
    (n k : ℕ) (δ γ : ℝ) (t a : ℕ) : Finset ℕ := by
  classical
  exact (window n t).filter fun x ↦ phiAt d col cap n k δ γ x = a

/-- Membership characterization for `attractedWindow`. -/
theorem mem_attractedWindow_iff {ι : Type*} {d : ℕ → ℕ → ℝ} {col : ℕ → ι} {cap : ι → ℕ}
    {n k : ℕ} {δ γ : ℝ} {t a x : ℕ} :
    x ∈ attractedWindow d col cap n k δ γ t a ↔
      x ∈ window n t ∧ phiAt d col cap n k δ γ x = a := by
  classical
  simp only [attractedWindow, Finset.mem_filter]

/-- **Lemma 3 (`lem:misrep`)**: for any time `t`, valid guess `γ` (`|AV_{γ,t}| ≤ k`), and point
`a` (`1 ≤ a ≤ t`), the set `W_{γ,t}(a) ∩ R_{γ,t}` is a maximal independent set
(`Matroid.IsBasis`) of the partition matroid `fairMatroid` restricted to `W_{γ,t}(a)`. -/
theorem lemma_misrep {ι : Type*} {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) (k : ℕ) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (t a : ℕ) (ha1 : 1 ≤ a) (hat : a ≤ t)
    (hvalid : (runGuess d col cap n k δ γ t).av.card ≤ k) :
    let W_a := attractedWindow d col cap n k δ γ t a
    let R_t := (runGuess d col cap n k δ γ t).r
    (fairMatroid (window n t : Set ℕ) col cap).IsBasis ((W_a ∩ R_t : Finset ℕ) : Set ℕ)
      (W_a : Set ℕ) := by
  classical
  have hinv := runGuess_invariant hself hsymm col cap hcap hn k hδ hγ t
  dsimp only
  have hWa_sub : attractedWindow d col cap n k δ γ t a ⊆ window n t := fun x hx ↦
    (mem_attractedWindow_iff.mp hx).1
  rw [fairMatroid_isBasis_finset_iff hWa_sub]
  refine ⟨Finset.inter_subset_left, fun i ↦ ?_⟩
  have hEq_filt :
      ((attractedWindow d col cap n k δ γ t a ∩ (runGuess d col cap n k δ γ t).r).filter
        fun v ↦ col v = i) =
      ((runGuess d col cap n k δ γ t).r.filter fun x ↦
        phiAt d col cap n k δ γ x = a ∧ col x = i) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, mem_attractedWindow_iff]
    exact ⟨fun ⟨⟨⟨_, hphi⟩, hxr⟩, hcol⟩ ↦ ⟨hxr, hphi, hcol⟩,
      fun ⟨hxr, hphi, hcol⟩ ↦ ⟨⟨⟨hinv.r_sub hxr, hphi⟩, hxr⟩, hcol⟩⟩
  rw [hEq_filt]
  obtain ⟨hcap_le, _, hmax⟩ := hinv.r_top_ki a ha1 hat i
  have hsub_Wa : ((runGuess d col cap n k δ γ t).r.filter fun x ↦
      phiAt d col cap n k δ γ x = a ∧ col x = i) ⊆
      ((attractedWindow d col cap n k δ γ t a).filter fun v ↦ col v = i) := by
    intro x hx
    obtain ⟨hxr, hphi, hcol⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨mem_attractedWindow_iff.mpr ⟨hinv.r_sub hxr, hphi⟩, hcol⟩
  by_cases hlt : ((runGuess d col cap n k δ γ t).r.filter fun x ↦
      phiAt d col cap n k δ γ x = a ∧ col x = i).card < cap i
  · have hEq_all : ((runGuess d col cap n k δ γ t).r.filter fun x ↦
        phiAt d col cap n k δ γ x = a ∧ col x = i) =
        ((attractedWindow d col cap n k δ γ t a).filter fun v ↦ col v = i) := by
      refine Finset.Subset.antisymm hsub_Wa fun y hy ↦ ?_
      obtain ⟨hyWa, hycol⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyW, hyphi⟩ := mem_attractedWindow_iff.mp hyWa
      exact Finset.mem_filter.mpr ⟨hmax hlt y ⟨hyW, Or.inl hvalid⟩ hyphi hycol, hyphi, hycol⟩
    rw [hEq_all]
    exact (min_eq_right (by rw [← hEq_all]; exact hlt.le)).symm
  · have hEq_cap : ((runGuess d col cap n k δ γ t).r.filter fun x ↦
        phiAt d col cap n k δ γ x = a ∧ col x = i).card = cap i := by omega
    rw [hEq_cap]
    have hle_Wa := Finset.card_le_card hsub_Wa
    rw [hEq_cap] at hle_Wa
    exact (min_eq_left hle_Wa).symm

/-- For every valid guess `γ` (`|AV_{γ,t}| ≤ k`), the coreset `Q = R_{γ,t}` satisfies both
conditions `(C1)` and `(C2)` of Lemma 2 (`IsCoreset`) with precision `r₀ = δ * γ`. -/
theorem valid_guess_coreset {ι : Type*} {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n : ℕ} (hn : 0 < n) (k : ℕ) {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (t : ℕ) (hvalid : (runGuess d col cap n k δ γ t).av.card ≤ k) :
    IsCoreset d (window n t) (runGuess d col cap n k δ γ t).r col cap (δ * γ) := by
  classical
  have hinv := runGuess_invariant hself hsymm col cap hcap hn k hδ hγ t
  have hlem1 := (lemma_invariants hself hsymm htri col cap hcap hn k hδ hγ t).1 hvalid
  refine ⟨hinv.r_sub, fun p hpW ↦ (centerDist_le_coe_iff.mp (hlem1 p hpW).2), fun X hX ↦ ?_⟩
  rw [isFairSolution_iff] at hX
  let Q := (runGuess d col cap n k δ γ t).r
  let φ := phiAt d col cap n k δ γ
  have hbucket_le : ∀ a : ℕ, ∀ i : ι,
      (X.filter fun x ↦ φ x = a ∧ col x = i).card ≤
      (Q.filter fun y ↦ φ y = a ∧ col y = i).card := by
    intro a i
    by_cases hne : (X.filter fun x ↦ φ x = a ∧ col x = i).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      obtain ⟨hx0X, hx0a, _⟩ := Finset.mem_filter.mp hx0
      have hx0W := hX.1 hx0X
      have ha_spec := hinv.phi_spec x0 (pos_of_mem_window hx0W) (mem_window_iff.mp hx0W).2
      have ha1 : 1 ≤ a := hx0a ▸ ha_spec.1
      have hat : a ≤ t := hx0a ▸ ha_spec.2.1.trans (mem_window_iff.mp hx0W).2
      have hbasis := lemma_misrep hself hsymm col cap hcap hn k hδ hγ t a ha1 hat hvalid
      have hWa_sub : attractedWindow d col cap n k δ γ t a ⊆ window n t := fun x hx ↦
        (mem_attractedWindow_iff.mp hx).1
      have hCard := ((fairMatroid_isBasis_finset_iff hWa_sub).mp hbasis).2 i
      have hQeq : ((attractedWindow d col cap n k δ γ t a ∩ Q).filter fun v ↦ col v = i) =
          (Q.filter fun y ↦ φ y = a ∧ col y = i) := by
        ext y
        simp only [Q, φ, Finset.mem_filter, Finset.mem_inter, mem_attractedWindow_iff]
        exact ⟨fun ⟨⟨⟨_, hphi⟩, hyq⟩, hcol⟩ ↦ ⟨hyq, hphi, hcol⟩,
          fun ⟨hyq, hphi, hcol⟩ ↦ ⟨⟨⟨hinv.r_sub hyq, hphi⟩, hyq⟩, hcol⟩⟩
      rw [hQeq] at hCard
      rw [hCard]
      refine le_min ?_ ?_
      · exact (Finset.card_le_card fun x hx ↦
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.2⟩).trans
            (hX.2 i)
      · refine Finset.card_le_card fun x hx ↦ ?_
        obtain ⟨hxX, hxa, hxi⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨mem_attractedWindow_iff.mpr ⟨hX.1 hxX, hxa⟩, hxi⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hex_emb : ∀ (a : ℕ) (i : ι),
      ∃ e : {x // x ∈ X.filter fun x ↦ φ x = a ∧ col x = i} ↪
            {y // y ∈ Q.filter fun y ↦ φ y = a ∧ col y = i}, True := fun a i ↦ by
    have hle : Fintype.card {x // x ∈ X.filter fun x ↦ φ x = a ∧ col x = i} ≤
        Fintype.card {y // y ∈ Q.filter fun y ↦ φ y = a ∧ col y = i} := by
      simpa only [Fintype.card_coe] using hbucket_le a i
    exact ⟨(Function.Embedding.nonempty_of_card_le hle).some, trivial⟩
  choose emb _ using hex_emb
  let π : ℕ → ℕ := fun x ↦
    if hx : x ∈ X then
      (emb (φ x) (col x) ⟨x, Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩⟩).1
    else x
  have hπ_mem : ∀ x ∈ X, π x ∈ Q ∧ φ (π x) = φ x ∧ col (π x) = col x := by
    intro x hx
    simp only [π, hx, ↓reduceDIte]
    have hm := (emb (φ x) (col x) ⟨x, Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩⟩).2
    exact ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.1,
      (Finset.mem_filter.mp hm).2.2⟩
  have hπ_inj : Set.InjOn π (X : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hm₁ := hπ_mem x₁ hx₁
    have hm₂ := hπ_mem x₂ hx₂
    have hφeq : φ x₁ = φ x₂ := hm₁.2.1.symm.trans (hEq ▸ hm₂.2.1)
    have hcoleq : col x₁ = col x₂ := hm₁.2.2.symm.trans (hEq ▸ hm₂.2.2)
    have hsubEq : ∀ (a₁ a₂ : ℕ) (i₁ i₂ : ι), a₁ = a₂ → i₁ = i₂ →
        ∀ (u₁ : {x // x ∈ X.filter fun x ↦ φ x = a₁ ∧ col x = i₁})
          (u₂ : {x // x ∈ X.filter fun x ↦ φ x = a₂ ∧ col x = i₂}),
          (emb a₁ i₁ u₁).1 = (emb a₂ i₂ u₂).1 → u₁.1 = u₂.1 := by
      rintro a _ i _ rfl rfl u₁ u₂ h
      exact congrArg Subtype.val ((emb a i).injective (Subtype.ext h))
    have hx₁' : x₁ ∈ X := hx₁
    have hx₂' : x₂ ∈ X := hx₂
    simp only [π, hx₁', hx₂', ↓reduceDIte] at hEq
    exact hsubEq (φ x₁) (φ x₂) (col x₁) (col x₂) hφeq hcoleq
      ⟨x₁, Finset.mem_filter.mpr ⟨hx₁', rfl, rfl⟩⟩
      ⟨x₂, Finset.mem_filter.mpr ⟨hx₂', rfl, rfl⟩⟩ hEq
  refine ⟨π, hπ_inj, fun x hx ↦ (hπ_mem x hx).1, fun x hx ↦ ?_, fun S hS ↦ ?_⟩
  · have hxW := hX.1 hx
    have hπQ := (hπ_mem x hx).1
    have hπW := hinv.r_sub hπQ
    have hd1 := (hinv.phi_spec x (pos_of_mem_window hxW) (mem_window_iff.mp hxW).2).2.2.1
    have hd2 := (hinv.phi_spec (π x) (pos_of_mem_window hπW) (mem_window_iff.mp hπW).2).2.2.1
    have htri' : d x (π x) ≤ d x (φ x) + d (φ x) (π x) := htri _ _ _
    have hcomm : d (φ x) (π x) = d (π x) (φ (π x)) := by rw [(hπ_mem x hx).2.1, hsymm]
    linarith
  · rw [isFairSolution_iff]
    have hSeq : S = X.image π := by
      ext y; rw [hS, Finset.mem_image]
    rw [hSeq]
    refine ⟨fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (hπ_mem x hx).1, fun i ↦ ?_⟩
    have hsub : ((X.image π).filter fun y ↦ col y = i) ⊆ (X.filter fun x ↦ col x = i).image π := by
      intro y hy
      obtain ⟨hyImg, hyCol⟩ := Finset.mem_filter.mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyImg
      exact Finset.mem_image.mpr
        ⟨x, Finset.mem_filter.mpr ⟨hx, (hπ_mem x hx).2.2.symm.trans hyCol⟩, rfl⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hX.2 i)

/-- Helper: sorting a `Finset ℤ` by `· ≤ ·` produces a strictly increasing list. -/
theorem sort_pairwise_lt (S : Finset ℤ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  exact List.pairwise_iff_get.mpr fun i j hij ↦
    lt_of_le_of_ne (List.pairwise_iff_get.mp hle i j hij) fun hEq ↦
      hij.ne ((List.nodup_iff_injective_get.mp hnd) hEq)

/-- **Theorem 1 (`thm:approx`)**: for any sequential `α`-approximate fair center algorithm `alg`
(`0 ≤ α`), fixed accuracy `ε ∈ (0, 1)`, `β > 0`, and `δ = ε / ((1 + β) * (1 + 2α))`, running
`Query` at time `t > 0` returns a feasible fair center solution for `W_t` of radius at most
`(α + ε) * OPT_{W_t}`. -/
theorem theorem_approx {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hnonneg : ∀ x y, 0 ≤ d x y)
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    {dmin dmax β ε α : ℝ} (hdmin : 0 < dmin) (hdle : dmin ≤ dmax)
    (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1) (hα : 0 ≤ α)
    (hDistMax : ∀ u ∈ window n t, ∀ v ∈ window n t, d u v ≤ dmax)
    (hDistMin : ∀ u ∈ window n t, ∀ v ∈ window n t, d u v = 0 ∨ dmin ≤ d u v)
    {alg : Finset ℕ → Finset ℕ} (halg : IsApproxFairCenterAlg d col cap α alg) :
    let k := ∑ i : ι, cap i
    let δ := ε / ((1 + β) * (1 + 2 * α))
    let stOf : ℤ → GuessState := fun i ↦ runGuess d col cap n k δ (guessVal β i) t
    let sol := querySolution d k dmin dmax β stOf alg
    IsFairSolution (window n t) col cap sol ∧
      clusterRadius d (window n t) sol ≤
        (((α + ε) * optFairRadiusReal d (window n t) col cap : ℝ) : WithTop ℝ) := by
  classical
  intro k δ stOf sol
  have hk_pos : 0 < k := by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    have hle : cap i0 ≤ ∑ i : ι, cap i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0)
    exact lt_of_lt_of_le (hcap i0) hle
  have hδ_pos : 0 < δ := by
    have : 0 < (1 + β) * (1 + 2 * α) := by nlinarith
    exact div_pos hε0 this
  have hδ_lt_one : δ < 1 := by
    have hden : 1 < (1 + β) * (1 + 2 * α) := by nlinarith
    rw [div_lt_one (by linarith)]
    linarith
  have hWne : (window n t).Nonempty := window_nonempty hn ht
  let exps := (guessExponents dmin dmax β).sort (· ≤ ·)
  have hexps_mem : ∀ i : ℤ, i ∈ exps ↔ i ∈ guessExponents dmin dmax β := fun i ↦
    Finset.mem_sort _
  have hexps_sorted : exps.Pairwise (· < ·) := sort_pairwise_lt _
  have hmax_mem : maxExp dmax β ∈ exps := by
    rw [hexps_mem, mem_guessExponents_iff]
    exact ⟨minExp_le_maxExp hdmin hdle hβ, le_rfl⟩
  have hmax_pass : guessPassesQuery d k β stOf (maxExp dmax β) := by
    rw [guessPassesQuery_iff]
    have hγmax_pos : 0 < guessVal β (maxExp dmax β) := guessVal_pos hβ _
    have hγmax_ge : dmax ≤ guessVal β (maxExp dmax β) :=
      le_guessVal_maxExp (lt_of_lt_of_le hdmin hdle) hβ
    have hinv_max := runGuess_invariant hself hsymm col cap hcap hn k hδ_pos.le hγmax_pos.le t
    have hav_le_one : (stOf (maxExp dmax β)).av.card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp hgt
      have hgt_d := hinv_max.av_pairwise u hu v hv hne
      have hle_d := hDistMax u (hinv_max.av_sub hu) v (hinv_max.av_sub hv)
      linarith
    have hrv_bound : ∀ x ∈ (stOf (maxExp dmax β)).rv.sort (· ≤ ·),
        ∀ y ∈ (stOf (maxExp dmax β)).rv.sort (· ≤ ·),
          d x y ≤ 2 * guessVal β (maxExp dmax β) := by
      intro x hx y hy
      rw [Finset.mem_sort] at hx hy
      have hle_d := hDistMax x (hinv_max.rv_sub hx) y (hinv_max.rv_sub hy)
      linarith
    have hC_le_one := queryGreedyCluster_card_le_one (k := k) hsymm hrv_bound
    exact ⟨hav_le_one.trans hk_pos, hC_le_one.trans hk_pos⟩
  obtain ⟨iHat, hiHat_exps, hiHat_eq, hiHat_pass, hiHat_min⟩ :=
    querySelectExp_spec ⟨maxExp dmax β, hmax_mem, hmax_pass⟩
  have hsol_eq : sol = alg (stOf iHat).r := querySolution_eq_of_select hiHat_eq
  let γHat := guessVal β iHat
  have hγHat_pos : 0 < γHat := guessVal_pos hβ iHat
  have hcoreset : IsCoreset d (window n t) (stOf iHat).r col cap (δ * γHat) :=
    valid_guess_coreset hself hsymm htri col cap hcap hn k hδ_pos.le hγHat_pos.le t
      (guessPassesQuery_iff.mp hiHat_pass).1
  have hQne : (stOf iHat).r.Nonempty := by
    obtain ⟨w, hw⟩ := hWne
    obtain ⟨q, hq, _⟩ := hcoreset.c1 w hw
    exact ⟨q, hq⟩
  obtain ⟨hAlgFair, hAlgRad⟩ := halg.apply hQne
  have hOpt_nonneg : 0 ≤ optFairRadiusReal d (window n t) col cap :=
    optFairRadiusReal_nonneg hnonneg hWne hcap
  have hpred_bound : minExp dmin β < iHat →
      γHat ≤ (1 + β) * optFairRadiusReal d (window n t) col cap := by
    intro hlt_min
    let j := iHat - 1
    have hj_mem : j ∈ exps := by
      rw [hexps_mem, mem_guessExponents_iff]
      have hiHat_icc := mem_guessExponents_iff.mp ((hexps_mem iHat).mp hiHat_exps)
      omega
    have hj_fail : ¬ guessPassesQuery d k β stOf j :=
      hiHat_min j hj_mem hexps_sorted (by omega)
    let γ' := guessVal β j
    have hγ'_pos : 0 < γ' := guessVal_pos hβ j
    have hinv_j := runGuess_invariant hself hsymm col cap hcap hn k hδ_pos.le hγ'_pos.le t
    have hγ'_lt_opt : γ' < optFairRadiusReal d (window n t) col cap := by
      by_cases hav_j : (stOf j).av.card ≤ k
      · have hC_gt : k < (queryGreedyCluster d k γ' ((stOf j).rv.sort (· ≤ ·)) ∅).1.card := by
          by_contra hle
          exact hj_fail (guessPassesQuery_iff.mpr ⟨hav_j, Nat.le_of_not_lt hle⟩)
        let C := (queryGreedyCluster d k γ' ((stOf j).rv.sort (· ≤ ·)) ∅).1
        let M := C.toList
        have hM_len : k < M.length := by simpa [M] using hC_gt
        have hM_sub : ∀ v ∈ M, v ∈ window n t := by
          intro v hv
          have hvC : v ∈ C := Finset.mem_toList.mp hv
          have hvL := (queryGreedyCluster_subset hvC).resolve_left (by simp)
          exact hinv_j.rv_sub ((Finset.mem_sort _).mp hvL)
        have hM_pair : M.Pairwise fun a b ↦ 2 * γ' < d a b := by
          have hnodup : M.Nodup := Finset.nodup_toList C
          rw [List.pairwise_iff_get]
          intro u₁ u₂ hlt
          have hne : M.get u₁ ≠ M.get u₂ := by
            intro hEq
            have := (List.nodup_iff_injective_get.mp hnodup) hEq
            exact hlt.ne this
          exact queryGreedyCluster_pairwise hsymm (by simp)
            (M.get u₁) (Finset.mem_toList.mp (List.get_mem M u₁))
            (M.get u₂) (Finset.mem_toList.mp (List.get_mem M u₂)) hne
        exact lt_optFairRadiusReal_of_pairwise_lt hsymm htri hWne hcap hM_sub hM_pair hM_len
      · push Not at hav_j
        let M := (stOf j).av.toList
        have hM_len : k < M.length := by simpa [M] using hav_j
        have hM_sub : ∀ v ∈ M, v ∈ window n t := fun v hv ↦
          hinv_j.av_sub (Finset.mem_toList.mp hv)
        have hM_pair : M.Pairwise fun a b ↦ 2 * γ' < d a b := by
          have hnodup : M.Nodup := Finset.nodup_toList _
          rw [List.pairwise_iff_get]
          intro u₁ u₂ hlt
          have hne : M.get u₁ ≠ M.get u₂ := by
            intro hEq
            have := (List.nodup_iff_injective_get.mp hnodup) hEq
            exact hlt.ne this
          exact hinv_j.av_pairwise
            (M.get u₁) (Finset.mem_toList.mp (List.get_mem M u₁))
            (M.get u₂) (Finset.mem_toList.mp (List.get_mem M u₂)) hne
        exact lt_optFairRadiusReal_of_pairwise_lt hsymm htri hWne hcap hM_sub hM_pair hM_len
    have hstep : γHat = (1 + β) * γ' := by
      have : iHat = j + 1 := by omega
      rw [show γHat = guessVal β iHat from rfl, this, guessVal_add_one hβ j]
    rw [hstep]
    nlinarith
  rw [hsol_eq]
  rcases eq_or_lt_of_le hOpt_nonneg with hOpt0 | hOpt_pos
  · have hOpt0' : optFairRadiusReal d (window n t) col cap = 0 := hOpt0.symm
    have hiHat_min_eq : iHat = minExp dmin β := by
      by_contra hne
      have hiHat_ge : minExp dmin β ≤ iHat :=
        (mem_guessExponents_iff.mp ((hexps_mem iHat).mp hiHat_exps)).1
      have hle := hpred_bound (lt_of_le_of_ne hiHat_ge (Ne.symm hne))
      rw [hOpt0', mul_zero] at hle
      linarith
    have hγHat_le_dmin : γHat ≤ dmin := by
      rw [show γHat = guessVal β iHat from rfl, hiHat_min_eq]
      exact guessVal_minExp_le hdmin hβ
    have hδγ_lt_dmin : δ * γHat < dmin := by nlinarith
    have hQ0 : optFairRadiusReal d (stOf iHat).r col cap = 0 := by
      have hle := coreset_optFairRadiusReal_le_sharp htri hcoreset hWne hcap
      rw [hOpt0', zero_add] at hle
      obtain ⟨p, hpQ, c, hcQ, hpc⟩ := optFairRadiusReal_exists_dist (d := d) (col := col) hQne hcap
      rcases hDistMin p (hcoreset.subset hpQ) c (hcoreset.subset hcQ) with h0 | hge
      · linarith
      · linarith
    have hAlgRad0 : clusterRadius d (stOf iHat).r (alg (stOf iHat).r) ≤ ((0 : ℝ) : WithTop ℝ) := by
      rw [hQ0, mul_zero] at hAlgRad
      exact hAlgRad
    have htrans := coreset_zero_radius_transfer hnonneg htri hcoreset hWne hcap hDistMin
      hδγ_lt_dmin hOpt0' hAlgRad0
    refine ⟨hAlgFair.mono_ground hcoreset.subset, ?_⟩
    rw [hOpt0', mul_zero]
    exact htrans.2
  · have hγHat_le : γHat ≤ (1 + β) * optFairRadiusReal d (window n t) col cap := by
      have hiHat_ge : minExp dmin β ≤ iHat :=
        (mem_guessExponents_iff.mp ((hexps_mem iHat).mp hiHat_exps)).1
      rcases eq_or_lt_of_le hiHat_ge with hEq | hlt
      · obtain ⟨p, hpW, c, hcW, hpc⟩ :=
          optFairRadiusReal_exists_dist (d := d) (col := col) hWne hcap
        have hdmin_le_opt : dmin ≤ optFairRadiusReal d (window n t) col cap := by
          rcases hDistMin p hpW c hcW with h0 | hge
          · linarith
          · linarith
        have hγ_le_dmin : γHat ≤ dmin := by
          rw [show γHat = guessVal β iHat from rfl, ← hEq]
          exact guessVal_minExp_le hdmin hβ
        nlinarith
      · exact hpred_bound hlt
    have hP1 := coreset_optFairRadiusReal_le htri (by positivity) hcoreset hWne hcap
    have hP2 := coreset_property_P2 htri hcoreset hWne hAlgFair hAlgRad
    refine ⟨hP2.1, hP2.2.trans ?_⟩
    apply WithTop.coe_le_coe.mpr
    have h1 : α * optFairRadiusReal d (stOf iHat).r col cap + δ * γHat ≤
        α * (optFairRadiusReal d (window n t) col cap + 2 * (δ * γHat)) + δ * γHat := by
      nlinarith
    have h2 : α * (optFairRadiusReal d (window n t) col cap + 2 * (δ * γHat)) + δ * γHat =
        α * optFairRadiusReal d (window n t) col cap + (1 + 2 * α) * δ * γHat := by
      ring
    have h3 : (1 + 2 * α) * δ * ((1 + β) * optFairRadiusReal d (window n t) col cap) =
        ε * optFairRadiusReal d (window n t) col cap := by
      have hden1 : (1 + β : ℝ) ≠ 0 := by linarith
      have hden2 : (1 + 2 * α : ℝ) ≠ 0 := by linarith
      simp only [δ]
      field_simp
    have h4 : (1 + 2 * α) * δ * γHat ≤
        (1 + 2 * α) * δ * ((1 + β) * optFairRadiusReal d (window n t) col cap) :=
      mul_le_mul_of_nonneg_left hγHat_le (by positivity)
    linarith

/-- **Corollary 1**: for any fixed `ε ∈ (0, 1)` and `β > 0`, instantiating Procedure `Query`
with the sequential 3-approximation fair center algorithm `jonesFairCenter` (Jones–Nguyen–Nguyen,
ICML 2020) yields a feasible `(3 + ε)`-approximate solution to fair center for `W_t` at any time
`t > 0`, unconditionally under standard Lean axioms. -/
theorem corollary_approx_three_plus_eps {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ → ℕ → ℝ}
    (hself : ∀ x, d x x = 0) (hnonneg : ∀ x y, 0 ≤ d x y)
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (col : ℕ → ι) (cap : ι → ℕ) (hcap : ∀ i, 0 < cap i)
    {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    {dmin dmax β ε : ℝ} (hdmin : 0 < dmin) (hdle : dmin ≤ dmax)
    (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hDistMax : ∀ u ∈ window n t, ∀ v ∈ window n t, d u v ≤ dmax)
    (hDistMin : ∀ u ∈ window n t, ∀ v ∈ window n t, d u v = 0 ∨ dmin ≤ d u v) :
    let k := ∑ i : ι, cap i
    let δ := ε / ((1 + β) * (1 + 2 * 3))
    let stOf : ℤ → GuessState := fun i ↦ runGuess d col cap n k δ (guessVal β i) t
    let sol := querySolution d k dmin dmax β stOf (jonesFairCenter d col cap)
    IsFairSolution (window n t) col cap sol ∧
      clusterRadius d (window n t) sol ≤
        (((3 + ε) * optFairRadiusReal d (window n t) col cap : ℝ) : WithTop ℝ) :=
  theorem_approx hself hnonneg hsymm htri col cap hcap hn ht hdmin hdle hβ hε0 hε1
    (by norm_num : (0 : ℝ) ≤ 3) hDistMax hDistMin
    (jonesFairCenter_isApproxFairCenterAlg hself hnonneg hsymm htri col cap hcap)

end Papers.arxiv_2503_05260
