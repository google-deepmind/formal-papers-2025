module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamal Dingle, Boumediene Hamzi, Marcus
   Hutter, Houman Owhadi, "Retrodicting Chaotic Systems: An Algorithmic Information Theory
   Approach", arXiv:2507.04780v2, https://arxiv.org/abs/2507.04780. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Problem Set-up: Deterministic Orbits, Candidate Preimages, and Rank Coding

Formalization of the deterministic dynamical system set-up, candidate preimage sets, exponential
branching, uniform Shannon entropy baseline, and candidate rank coding from Section II ("Problem
set-up") of Kamal Dingle, Boumediene Hamzi, Marcus Hutter, and Houman Owhadi, *Retrodicting Chaotic
Systems: An Algorithmic Information Theory Approach*, `arXiv:2507.04780v2`
(`main_PhysD_revision.tex`).

## Main declarations

* Deterministic orbits and retrodiction candidate preimage sets:
  `Papers.arxiv_2507_04780.eq_iterate_of_orbit_rec`,
  `Papers.arxiv_2507_04780.retrodictionCandidatesOn`,
  `Papers.arxiv_2507_04780.retrodictionCandidates`,
  `Papers.arxiv_2507_04780.retrodictionCandidatesOn_succ`,
  `Papers.arxiv_2507_04780.nonempty_retrodictionCandidatesOn_of_surjOn`,
  `Papers.arxiv_2507_04780.nonempty_retrodictionCandidates_of_surjective`,
  `Papers.arxiv_2507_04780.retrodictionCandidatesOn_eq_singleton_of_injOn`,
  `Papers.arxiv_2507_04780.iterate_symm_ofBijective_apply`,
  `Papers.arxiv_2507_04780.finite_retrodictionCandidatesOn_of_const_fiber`,
  `Papers.arxiv_2507_04780.ncard_retrodictionCandidatesOn_of_const_fiber`,
  `Papers.arxiv_2507_04780.ncard_retrodictionCandidatesOn_of_two_to_one`,
  `Papers.arxiv_2507_04780.logb_ncard_retrodictionCandidatesOn_of_two_to_one`.
* Uniform baseline entropy and rank-based coding:
  `Papers.arxiv_2507_04780.pmfEntropyBase_two_uniformFintype`,
  `Papers.arxiv_2507_04780.pmfEntropyBase_two_uniformFintype_two_to_one`,
  `Papers.arxiv_2507_04780.strictRank`,
  `Papers.arxiv_2507_04780.tieBrokenRank`,
  `Papers.arxiv_2507_04780.bijOn_tieBrokenRank`,
  `Papers.arxiv_2507_04780.plainRankCodeLength`,
  `Papers.arxiv_2507_04780.rankBitsSaved`,
  `Papers.arxiv_2507_04780.rankBitsSaved_eq_logb_div`.

## Source correspondence

In `main_PhysD_revision.tex` (`arXiv:2507.04780v2`, Section II):
* Eqs. (1)–(4) (lines 182–204): orbit recurrence, forward $n$-step iteration, invertibility under
  injectivity/bijectivity, candidate preimage set $\mathcal{X}_0 = \bar{g}(y)$, surjectivity
  nonemptiness, and $k$-to-$1$ / $2$-to-$1$ exponential branching $|\mathcal{X}_0| = 2^n$.
* Uniform baseline and rank coding (lines 206–212, 238): base-2 Shannon entropy $\log_2 m$ of the
  uniform distribution on $\mathcal{X}_0$, candidate ranking $1 \le r \le m$, plain rank code length
  $\log_2 r$, and bit savings $\log_2 m - \log_2 r$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_04780

noncomputable section

open InformationTheory
open scoped BigOperators

section OrbitAndCandidates

variable {α : Type*}

/-- If `seq 0 = x₀` and `seq (i + 1) = f (seq i)` for all `i < n`, then `seq n = (f^[n]) x₀`. -/
theorem eq_iterate_of_orbit_rec (f : α → α) {x₀ : α} {seq : ℕ → α} (n : ℕ) (h0 : seq 0 = x₀)
    (hrec : ∀ i < n, seq (i + 1) = f (seq i)) : seq n = (f^[n]) x₀ := by
  induction n with
  | zero => simpa using h0
  | succ k ih =>
    have hk : k < k + 1 := Nat.lt_succ_self k
    rw [hrec k hk, ih fun i hi ↦ hrec i (hi.trans hk), Function.iterate_succ_apply']

/-- If `x₀ ∈ X`, `f` maps `X` into `X`, and `seq` obeys the orbit recurrence up to `n`, then every
point `seq i` for `i ≤ n` lies in `X`. -/
theorem orbit_mem_of_mapsTo {f : α → α} {X : Set α} (hmaps : Set.MapsTo f X X) {x₀ : α}
    (hx₀ : x₀ ∈ X) {seq : ℕ → α} {n : ℕ} (h0 : seq 0 = x₀)
    (hrec : ∀ i < n, seq (i + 1) = f (seq i)) : ∀ i ≤ n, seq i ∈ X := by
  intro i hi
  have heq : seq i = (f^[i]) x₀ :=
    eq_iterate_of_orbit_rec f i h0 fun j hj ↦ hrec j (hj.trans_le hi)
  rw [heq]
  exact hmaps.iterate i hx₀

/-- Candidate starting-state preimage set inside a domain `X : Set α` after `n` iterations of `f`
terminating at `y`: $\mathcal{X}_0 = \{x \in X \mid f^n(x) = y\}$. -/
@[nolint defsWithUnderscore]
def retrodictionCandidatesOn (f : α → α) (X : Set α) (n : ℕ) (y : α) : Set α :=
  {x ∈ X | (f^[n]) x = y}

/-- Definitional unfolding of `retrodictionCandidatesOn`. -/
lemma retrodictionCandidatesOn_def (f : α → α) (X : Set α) (n : ℕ) (y : α) :
    retrodictionCandidatesOn f X n y = {x ∈ X | (f^[n]) x = y} := by rfl

/-- Membership characterization for `retrodictionCandidatesOn`. -/
@[simp, grind =] lemma mem_retrodictionCandidatesOn_iff {f : α → α} {X : Set α} {n : ℕ}
    {y x : α} : x ∈ retrodictionCandidatesOn f X n y ↔ x ∈ X ∧ (f^[n]) x = y := Iff.rfl

/-- Ambient candidate starting-state preimage set `(f^[n]) ⁻¹' {y}` after `n` iterations of `f`. -/
@[nolint defsWithUnderscore] def retrodictionCandidates (f : α → α) (n : ℕ) (y : α) : Set α :=
  (f^[n]) ⁻¹' {y}

/-- Definitional unfolding of `retrodictionCandidates`. -/
lemma retrodictionCandidates_def (f : α → α) (n : ℕ) (y : α) :
    retrodictionCandidates f n y = (f^[n]) ⁻¹' {y} := by rfl

/-- Membership characterization for `retrodictionCandidates`. -/
@[simp, grind =] lemma mem_retrodictionCandidates_iff {f : α → α} {n : ℕ} {y x : α} :
    x ∈ retrodictionCandidates f n y ↔ (f^[n]) x = y := Iff.rfl

/-- On `Set.univ`, `retrodictionCandidatesOn` coincides with `retrodictionCandidates`. -/
@[simp] lemma retrodictionCandidatesOn_univ (f : α → α) (n : ℕ) (y : α) :
    retrodictionCandidatesOn f Set.univ n y = retrodictionCandidates f n y := by
  ext x; simp

/-- Every element of `retrodictionCandidatesOn f X n y` lies in `X`. -/
lemma retrodictionCandidatesOn_subset (f : α → α) (X : Set α) (n : ℕ) (y : α) :
    retrodictionCandidatesOn f X n y ⊆ X := fun _ hx ↦ hx.1

/-- After `0` iterations, the candidate set on `X` for `y ∈ X` is `{y}`. -/
@[simp] lemma retrodictionCandidatesOn_zero_of_mem {f : α → α} {X : Set α} {y : α}
    (hy : y ∈ X) : retrodictionCandidatesOn f X 0 y = {y} := by
  ext x; simp only [mem_retrodictionCandidatesOn_iff, Function.iterate_zero, id_eq,
    Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hy, h⟩⟩

/-- After `0` iterations, the ambient candidate set for `y` is `{y}`. -/
@[simp] lemma retrodictionCandidates_zero (f : α → α) (y : α) :
    retrodictionCandidates f 0 y = {y} := by
  ext x; simp

/-- Any `x₀ ∈ X` belongs to the `n`-step candidate set of its iterate `(f^[n]) x₀`. -/
lemma mem_retrodictionCandidatesOn_self (f : α → α) {X : Set α} (n : ℕ) {x₀ : α}
    (hx₀ : x₀ ∈ X) : x₀ ∈ retrodictionCandidatesOn f X n ((f^[n]) x₀) := ⟨hx₀, rfl⟩

/-- Any starting point `x₀` belongs to the ambient `n`-step candidate set of `(f^[n]) x₀`. -/
lemma mem_retrodictionCandidates_self (f : α → α) (n : ℕ) (x₀ : α) :
    x₀ ∈ retrodictionCandidates f n ((f^[n]) x₀) := by rfl

/-- One-step recursive decomposition of the candidate preimage set on an invariant domain `X`. -/
theorem retrodictionCandidatesOn_succ {f : α → α} {X : Set α} (hmaps : Set.MapsTo f X X)
    (n : ℕ) (y : α) :
    retrodictionCandidatesOn f X (n + 1) y =
      ⋃ z ∈ retrodictionCandidatesOn f X n y, {x ∈ X | f x = z} := by
  ext x
  simp only [mem_retrodictionCandidatesOn_iff, Function.iterate_succ_apply, Set.mem_iUnion,
    Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨hx, hfx⟩
    exact ⟨f x, ⟨hmaps hx, hfx⟩, hx, rfl⟩
  · rintro ⟨z, ⟨_, hzy⟩, hx, hxz⟩
    exact ⟨hx, hxz ▸ hzy⟩

/-- One-step recursive decomposition of the ambient candidate preimage set. -/
theorem retrodictionCandidates_succ (f : α → α) (n : ℕ) (y : α) :
    retrodictionCandidates f (n + 1) y =
      ⋃ z ∈ retrodictionCandidates f n y, f ⁻¹' {z} := by
  ext x
  simp only [mem_retrodictionCandidates_iff, Function.iterate_succ_apply, Set.mem_iUnion,
    Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
  exact ⟨fun h ↦ ⟨f x, h, rfl⟩, fun ⟨z, hz, hxz⟩ ↦ hxz ▸ hz⟩

/-- Surjectivity of `f` on `X` implies nonemptiness of `retrodictionCandidatesOn f X n y` for
every `y ∈ X`. -/
theorem nonempty_retrodictionCandidatesOn_of_surjOn {f : α → α} {X : Set α}
    (hsurj : Set.SurjOn f X X) (n : ℕ) {y : α} (hy : y ∈ X) :
    (retrodictionCandidatesOn f X n y).Nonempty := by
  obtain ⟨x, hx, hfx⟩ := (hsurj.iterate n) hy
  exact ⟨x, hx, hfx⟩

/-- Global surjectivity of `f` implies nonemptiness of `retrodictionCandidates f n y`. -/
theorem nonempty_retrodictionCandidates_of_surjective {f : α → α} (hf : Function.Surjective f)
    (n : ℕ) (y : α) : (retrodictionCandidates f n y).Nonempty := by
  obtain ⟨x, hfx⟩ := (hf.iterate n) y
  exact ⟨x, hfx⟩

/-- When `f` is invariant and injective on `X`, every true starting value `x₀ ∈ X` with
`(f^[n]) x₀ = y` is the unique element of `retrodictionCandidatesOn f X n y`. -/
theorem retrodictionCandidatesOn_eq_singleton_of_injOn {f : α → α} {X : Set α}
    (hmaps : Set.MapsTo f X X) (hinj : Set.InjOn f X) {n : ℕ} {x₀ y : α}
    (hx₀ : x₀ ∈ X) (hy : (f^[n]) x₀ = y) :
    retrodictionCandidatesOn f X n y = {x₀} := by
  ext x
  simp only [mem_retrodictionCandidatesOn_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hfx⟩ ↦ (hinj.iterate hmaps n) hx hx₀ (hfx.trans hy.symm), fun h ↦ ?_⟩
  subst h; exact ⟨hx₀, hy⟩

/-- Under invariance and injectivity on `X`, the candidate preimage set of any `y = (f^[n]) x₀`
(`x₀ ∈ X`) has cardinality `1` (zero bits of uncertainty). -/
theorem ncard_retrodictionCandidatesOn_of_injOn {f : α → α} {X : Set α}
    (hmaps : Set.MapsTo f X X) (hinj : Set.InjOn f X) {n : ℕ} {x₀ y : α}
    (hx₀ : x₀ ∈ X) (hy : (f^[n]) x₀ = y) :
    Set.ncard (retrodictionCandidatesOn f X n y) = 1 := by
  rw [retrodictionCandidatesOn_eq_singleton_of_injOn hmaps hinj hx₀ hy, Set.ncard_singleton]

/-- Under invariance and injectivity on `X`, the uncertainty `log₂ |X₀|` vanishes. -/
theorem logb_ncard_retrodictionCandidatesOn_of_injOn {f : α → α} {X : Set α}
    (hmaps : Set.MapsTo f X X) (hinj : Set.InjOn f X) {n : ℕ} {x₀ y : α}
    (hx₀ : x₀ ∈ X) (hy : (f^[n]) x₀ = y) :
    Real.logb 2 (Set.ncard (retrodictionCandidatesOn f X n y)) = 0 := by
  rw [ncard_retrodictionCandidatesOn_of_injOn hmaps hinj hx₀ hy]
  simp

/-- For a globally injective map `f`, `retrodictionCandidates f n ((f^[n]) x₀) = {x₀}`. -/
theorem retrodictionCandidates_of_injective {f : α → α} (hf : Function.Injective f) (n : ℕ)
    (x₀ : α) : retrodictionCandidates f n ((f^[n]) x₀) = {x₀} := by
  simpa using retrodictionCandidatesOn_eq_singleton_of_injOn
    (Set.mapsTo_univ f Set.univ) hf.injOn (Set.mem_univ x₀) rfl

/-- Inverse-iteration recovery formula for a globally bijective map `f`: iterating the inverse
of `Equiv.ofBijective f hf` `n` times recovers `x₀` from `(f^[n]) x₀`. -/
theorem iterate_symm_ofBijective_apply {f : α → α} (hf : Function.Bijective f) (n : ℕ)
    (x₀ : α) : ((Equiv.ofBijective f hf).symm^[n]) ((f^[n]) x₀) = x₀ := by
  induction n generalizing x₀ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      show (Equiv.ofBijective f hf).symm (f ((f^[k]) x₀)) = (f^[k]) x₀ from
        (Equiv.ofBijective f hf).symm_apply_apply ((f^[k]) x₀),
      ih]

/-- Forward-after-backward cancellation for a globally bijective map `f`. -/
theorem iterate_apply_symm_ofBijective {f : α → α} (hf : Function.Bijective f) (n : ℕ)
    (y : α) : (f^[n]) (((Equiv.ofBijective f hf).symm^[n]) y) = y := by
  induction n generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply,
      ih ((Equiv.ofBijective f hf).symm y),
      show f ((Equiv.ofBijective f hf).symm y) = y from
        (Equiv.ofBijective f hf).apply_symm_apply y]

private lemma finite_and_ncard_retrodictionCandidatesOn_of_const_fiber {f : α → α} {X : Set α}
    (hmaps : Set.MapsTo f X X) {k : ℕ}
    (hfib : ∀ z ∈ X, ({x ∈ X | f x = z}).Finite ∧ Set.ncard {x ∈ X | f x = z} = k) :
    ∀ (n : ℕ) {y : α}, y ∈ X →
      (retrodictionCandidatesOn f X n y).Finite ∧
        Set.ncard (retrodictionCandidatesOn f X n y) = k ^ n := by
  intro n
  induction n with
  | zero =>
    intro y hy
    rw [retrodictionCandidatesOn_zero_of_mem hy, pow_zero]
    exact ⟨Set.finite_singleton y, Set.ncard_singleton y⟩
  | succ n ih =>
    classical
    intro y hy
    obtain ⟨hS_fin, hS_card⟩ := ih hy
    let S : Set α := retrodictionCandidatesOn f X n y
    let F : Finset α := hS_fin.toFinset
    let G : α → Finset α := fun z ↦ if hz : z ∈ X then (hfib z hz).1.toFinset else ∅
    have hunion :
        retrodictionCandidatesOn f X (n + 1) y = ((F.biUnion G : Finset α) : Set α) := by
      rw [retrodictionCandidatesOn_succ hmaps n y]
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Finset.mem_coe,
        Finset.mem_biUnion, F, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨z, hzS, hxX, hfx⟩
        have hzX : z ∈ X := retrodictionCandidatesOn_subset f X n y hzS
        exact ⟨z, hzS, by simp [G, hzX, hxX, hfx]⟩
      · rintro ⟨z, hzS, hxG⟩
        have hzX : z ∈ X := retrodictionCandidatesOn_subset f X n y hzS
        simp only [G, hzX, dite_true, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hxG
        exact ⟨z, hzS, hxG⟩
    have hdisj : (F : Set α).PairwiseDisjoint G := by
      intro z₁ hz₁ z₂ hz₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hz₁X : z₁ ∈ X :=
        retrodictionCandidatesOn_subset f X n y (hS_fin.mem_toFinset.mp hz₁)
      have hz₂X : z₂ ∈ X :=
        retrodictionCandidatesOn_subset f X n y (hS_fin.mem_toFinset.mp hz₂)
      simp only [G, hz₁X, hz₂X, dite_true, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)
    refine ⟨hunion ▸ (F.biUnion G).finite_toSet, ?_⟩
    rw [hunion, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
    have hterm : ∀ z ∈ F, (G z).card = k := fun z hz ↦ by
      have hzX : z ∈ X := retrodictionCandidatesOn_subset f X n y (hS_fin.mem_toFinset.mp hz)
      simp only [G, hzX, dite_true]
      rw [← Set.ncard_eq_toFinset_card _ (hfib z hzX).1]
      exact (hfib z hzX).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card S hS_fin, hS_card, pow_succ]

/-- Under invariance `Set.MapsTo f X X`, if every point `z ∈ X` has a finite fiber in `X` of
constant cardinality `k`, then `retrodictionCandidatesOn f X n y` is finite for every `y ∈ X`. -/
theorem finite_retrodictionCandidatesOn_of_const_fiber {f : α → α} {X : Set α}
    (hmaps : Set.MapsTo f X X) {k : ℕ}
    (hfib : ∀ z ∈ X, ({x ∈ X | f x = z}).Finite ∧ Set.ncard {x ∈ X | f x = z} = k)
    (n : ℕ) {y : α} (hy : y ∈ X) :
    (retrodictionCandidatesOn f X n y).Finite :=
  (finite_and_ncard_retrodictionCandidatesOn_of_const_fiber hmaps hfib n hy).1

/-- Exact $k$-to-$1$ exponential branching: if `f` maps `X` into `X` and every `z ∈ X` has
precisely `k` preimages in `X`, then `Set.ncard (retrodictionCandidatesOn f X n y) = k ^ n`. -/
theorem ncard_retrodictionCandidatesOn_of_const_fiber {f : α → α} {X : Set α}
    (hmaps : Set.MapsTo f X X) {k : ℕ}
    (hfib : ∀ z ∈ X, ({x ∈ X | f x = z}).Finite ∧ Set.ncard {x ∈ X | f x = z} = k)
    (n : ℕ) {y : α} (hy : y ∈ X) :
    Set.ncard (retrodictionCandidatesOn f X n y) = k ^ n :=
  (finite_and_ncard_retrodictionCandidatesOn_of_const_fiber hmaps hfib n hy).2

/-- Exact $2$-to-$1$ exponential branching: if `f` maps `X` into `X` and every `z ∈ X` has
precisely `2` preimages in `X`, then `Set.ncard (retrodictionCandidatesOn f X n y) = 2 ^ n`. -/
theorem ncard_retrodictionCandidatesOn_of_two_to_one {f : α → α} {X : Set α}
    (hmaps : Set.MapsTo f X X)
    (h2 : ∀ z ∈ X, ({x ∈ X | f x = z}).Finite ∧ Set.ncard {x ∈ X | f x = z} = 2)
    (n : ℕ) {y : α} (hy : y ∈ X) :
    Set.ncard (retrodictionCandidatesOn f X n y) = 2 ^ n :=
  ncard_retrodictionCandidatesOn_of_const_fiber hmaps h2 n hy

/-- In a $2$-to-$1$ system on `X`, `retrodictionCandidatesOn f X n y` is nonempty for all `n` and
`y ∈ X`. -/
theorem nonempty_retrodictionCandidatesOn_of_two_to_one {f : α → α} {X : Set α}
    (hmaps : Set.MapsTo f X X)
    (h2 : ∀ z ∈ X, ({x ∈ X | f x = z}).Finite ∧ Set.ncard {x ∈ X | f x = z} = 2)
    (n : ℕ) {y : α} (hy : y ∈ X) :
    (retrodictionCandidatesOn f X n y).Nonempty := by
  have hcard : 0 < Set.ncard (retrodictionCandidatesOn f X n y) := by
    rw [ncard_retrodictionCandidatesOn_of_two_to_one hmaps h2 n hy]
    exact pow_pos (by norm_num) n
  exact Set.nonempty_of_ncard_ne_zero hcard.ne'

/-- In a $2$-to-$1$ system on `X`, the base-$2$ logarithm of the candidate-set cardinality equals
`n` bits. -/
theorem logb_ncard_retrodictionCandidatesOn_of_two_to_one {f : α → α} {X : Set α}
    (hmaps : Set.MapsTo f X X)
    (h2 : ∀ z ∈ X, ({x ∈ X | f x = z}).Finite ∧ Set.ncard {x ∈ X | f x = z} = 2)
    (n : ℕ) {y : α} (hy : y ∈ X) :
    Real.logb 2 (Set.ncard (retrodictionCandidatesOn f X n y)) = n := by
  rw [ncard_retrodictionCandidatesOn_of_two_to_one hmaps h2 n hy, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

end OrbitAndCandidates

section UniformEntropyAndRank

/-- Base-$D$ Shannon entropy of the uniform distribution `PMF.uniformFintype C` on a finite
nonempty type `C` equals `Real.logb D (Fintype.card C)`. -/
theorem pmfEntropyBase_uniformFintype (D : ℕ) (C : Type*) [Fintype C] [Nonempty C] :
    pmfEntropyBase D (PMF.uniformFintype C) = Real.logb D (Fintype.card C) := by
  rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype C)).2 rfl, Real.logb]

/-- Base-$2$ Shannon entropy of the uniform baseline `PMF.uniformFintype C` on a finite nonempty
candidate type `C` equals `Real.logb 2 (Fintype.card C)` bits. -/
@[simp] theorem pmfEntropyBase_two_uniformFintype (C : Type*) [Fintype C] [Nonempty C] :
    pmfEntropyBase 2 (PMF.uniformFintype C) = Real.logb 2 (Fintype.card C) :=
  pmfEntropyBase_uniformFintype 2 C

/-- In a $2$-to-$1$ dynamical system on `X`, the uniform baseline distribution over the `n`-step
retrodiction candidate set has `n` bits of Shannon entropy. -/
theorem pmfEntropyBase_two_uniformFintype_two_to_one {α : Type*} {f : α → α} {X : Set α}
    (hmaps : Set.MapsTo f X X)
    (h2 : ∀ z ∈ X, ({x ∈ X | f x = z}).Finite ∧ Set.ncard {x ∈ X | f x = z} = 2)
    (n : ℕ) {y : α} (hy : y ∈ X)
    [Fintype ↥(retrodictionCandidatesOn f X n y)] :
    have _ : Nonempty ↥(retrodictionCandidatesOn f X n y) :=
      (nonempty_retrodictionCandidatesOn_of_two_to_one hmaps h2 n hy).to_subtype
    pmfEntropyBase 2 (PMF.uniformFintype ↥(retrodictionCandidatesOn f X n y)) = n := by
  have _ : Nonempty ↥(retrodictionCandidatesOn f X n y) :=
    (nonempty_retrodictionCandidatesOn_of_two_to_one hmaps h2 n hy).to_subtype
  dsimp only
  rw [pmfEntropyBase_two_uniformFintype]
  have hcard : Fintype.card ↥(retrodictionCandidatesOn f X n y) =
      Set.ncard (retrodictionCandidatesOn f X n y) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [hcard, logb_ncard_retrodictionCandidatesOn_of_two_to_one hmaps h2 n hy]

/-- Strict rank of `x` within finite candidate set `C` with respect to a scoring function
`score : α → β`: one plus the number of candidates with strictly lower score. -/
@[nolint defsWithUnderscore]
def strictRank {α β : Type*} [LT β] (C : Finset α) (score : α → β) (x : α) : ℕ := by
  classical exact (C.filter (fun z ↦ score z < score x)).card + 1

/-- Definitional unfolding of `strictRank`. -/
lemma strictRank_def {α β : Type*} [LT β] (C : Finset α) (score : α → β) (x : α) :
    strictRank C score x =
      by classical exact (C.filter (fun z ↦ score z < score x)).card + 1 := by rfl

/-- `strictRank` is always at least `1`. -/
lemma one_le_strictRank {α β : Type*} [LT β] (C : Finset α) (score : α → β) (x : α) :
    1 ≤ strictRank C score x := by
  rw [strictRank_def]; exact Nat.le_add_left 1 _

/-- For any candidate `x ∈ C`, `strictRank C score x ≤ C.card`. -/
theorem strictRank_le_card {α β : Type*} [Preorder β] {C : Finset α} (score : α → β) {x : α}
    (hx : x ∈ C) : strictRank C score x ≤ C.card := by
  classical
  rw [strictRank_def]
  have hsub : C.filter (fun z ↦ score z < score x) ⊆ C.erase x := by
    intro z hz
    simp only [Finset.mem_filter] at hz
    refine Finset.mem_erase.mpr ⟨fun hzx ↦ ?_, hz.1⟩
    subst hzx; exact lt_irrefl (score z) hz.2
  have hle : (C.filter (fun z ↦ score z < score x)).card ≤ C.card - 1 := by
    simpa [Finset.card_erase_of_mem hx] using Finset.card_le_card hsub
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

/-- Deterministic tie-broken rank of `x` within `C`: ranks candidates first by `score` and breaks
ties by `<` on `α`. -/
@[nolint defsWithUnderscore]
def tieBrokenRank {α β : Type*} [LT α] [LT β] (C : Finset α) (score : α → β) (x : α) : ℕ := by
  classical exact (C.filter (fun z ↦ score z < score x ∨ (score z = score x ∧ z < x))).card + 1

/-- Definitional unfolding of `tieBrokenRank`. -/
lemma tieBrokenRank_def {α β : Type*} [LT α] [LT β] (C : Finset α) (score : α → β) (x : α) :
    tieBrokenRank C score x =
      by classical exact
        (C.filter (fun z ↦ score z < score x ∨ (score z = score x ∧ z < x))).card + 1 := by rfl

/-- `tieBrokenRank` is always at least `1`. -/
lemma one_le_tieBrokenRank {α β : Type*} [LT α] [LT β] (C : Finset α) (score : α → β)
    (x : α) : 1 ≤ tieBrokenRank C score x := by
  rw [tieBrokenRank_def]; exact Nat.le_add_left 1 _

/-- `strictRank` never exceeds `tieBrokenRank`. -/
theorem strictRank_le_tieBrokenRank {α β : Type*} [LT α] [LT β] (C : Finset α) (score : α → β)
    (x : α) : strictRank C score x ≤ tieBrokenRank C score x := by
  classical
  rw [strictRank_def, tieBrokenRank_def]
  refine Nat.add_le_add_right (Finset.card_le_card fun z hz ↦ ?_) 1
  simp only [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, Or.inl hz.2⟩

/-- For any candidate `x ∈ C`, `tieBrokenRank C score x ≤ C.card`. -/
theorem tieBrokenRank_le_card {α β : Type*} [Preorder α] [Preorder β] {C : Finset α}
    (score : α → β) {x : α} (hx : x ∈ C) : tieBrokenRank C score x ≤ C.card := by
  classical
  rw [tieBrokenRank_def]
  have hsub :
      C.filter (fun z ↦ score z < score x ∨ (score z = score x ∧ z < x)) ⊆ C.erase x := by
    intro z hz
    simp only [Finset.mem_filter] at hz
    refine Finset.mem_erase.mpr ⟨fun hzx ↦ ?_, hz.1⟩
    subst hzx
    rcases hz.2 with hlt | ⟨_, hlt⟩
    · exact lt_irrefl _ hlt
    · exact lt_irrefl _ hlt
  have hle : (C.filter (fun z ↦ score z < score x ∨ (score z = score x ∧ z < x))).card ≤
      C.card - 1 := by
    simpa [Finset.card_erase_of_mem hx] using Finset.card_le_card hsub
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨x, hx⟩
  omega

private lemma lex_lt_trans {α β : Type*} [Preorder α] [Preorder β] {score : α → β} {a b c : α}
    (hab : score a < score b ∨ (score a = score b ∧ a < b))
    (hbc : score b < score c ∨ (score b = score c ∧ b < c)) :
    score a < score c ∨ (score a = score c ∧ a < c) := by
  rcases hab with hab | ⟨hab_eq, hab_lt⟩ <;> rcases hbc with hbc | ⟨hbc_eq, hbc_lt⟩
  · exact Or.inl (lt_trans hab hbc)
  · exact Or.inl (hbc_eq ▸ hab)
  · exact Or.inl (hab_eq ▸ hbc)
  · exact Or.inr ⟨hab_eq.trans hbc_eq, lt_trans hab_lt hbc_lt⟩

/-- Strictly lower lexicographic `(score x, x)` yields strictly smaller `tieBrokenRank` on `C`. -/
theorem tieBrokenRank_lt_of_lex {α β : Type*} [Preorder α] [Preorder β] {C : Finset α}
    (score : α → β) {x y : α} (hx : x ∈ C)
    (hxy : score x < score y ∨ (score x = score y ∧ x < y)) :
    tieBrokenRank C score x < tieBrokenRank C score y := by
  classical
  rw [tieBrokenRank_def, tieBrokenRank_def]
  refine Nat.add_lt_add_right (Finset.card_lt_card ?_) 1
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, fun hmem ↦ ?_⟩
    simp only [Finset.mem_filter] at hmem
    rcases hmem.2 with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lex_lt_trans hz.2 hxy⟩

/-- On linearly ordered `α` and `β`, `tieBrokenRank C score` is injective on `C`. -/
theorem injOn_tieBrokenRank {α β : Type*} [LinearOrder α] [LinearOrder β] (C : Finset α)
    (score : α → β) : Set.InjOn (tieBrokenRank C score) (C : Set α) := by
  intro x hx y hy heq
  by_contra hne
  rcases lt_trichotomy (score x) (score y) with hlt | hsc | hgt
  · exact (tieBrokenRank_lt_of_lex score hx (Or.inl hlt)).ne heq
  · rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (tieBrokenRank_lt_of_lex score hx (Or.inr ⟨hsc, hxy⟩)).ne heq
    · exact hne rfl
    · exact (tieBrokenRank_lt_of_lex score hy (Or.inr ⟨hsc.symm, hyx⟩)).ne heq.symm
  · exact (tieBrokenRank_lt_of_lex score hy (Or.inl hgt)).ne heq.symm

/-- `tieBrokenRank C score` maps `(C : Set α)` bijectively onto `Finset.Icc 1 C.card`. -/
theorem bijOn_tieBrokenRank {α β : Type*} [LinearOrder α] [LinearOrder β] (C : Finset α)
    (score : α → β) :
    Set.BijOn (tieBrokenRank C score) (C : Set α) (Finset.Icc 1 C.card : Set ℕ) := by
  classical
  have hmaps : Set.MapsTo (tieBrokenRank C score) (C : Set α) (Finset.Icc 1 C.card : Set ℕ) :=
    fun x hx ↦ Finset.mem_coe.mpr
      (Finset.mem_Icc.mpr ⟨one_le_tieBrokenRank C score x, tieBrokenRank_le_card score hx⟩)
  have hinj := injOn_tieBrokenRank C score
  have himg_sub : C.image (tieBrokenRank C score) ⊆ Finset.Icc 1 C.card := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_coe.mp (hmaps (Finset.mem_coe.mpr hx))
  have himg_card : (Finset.Icc 1 C.card).card ≤ (C.image (tieBrokenRank C score)).card := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have himg_eq : C.image (tieBrokenRank C score) = Finset.Icc 1 C.card :=
    Finset.eq_of_subset_of_card_le himg_sub himg_card
  refine ⟨hmaps, hinj, fun r hr ↦ ?_⟩
  rw [Finset.mem_coe, ← himg_eq, Finset.mem_image] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  exact ⟨x, Finset.mem_coe.mpr hx, rfl⟩

/-- Plain (non-prefix-free) rank code length `log₂ r` in bits. -/
@[nolint defsWithUnderscore] def plainRankCodeLength (r : ℕ) : ℝ := Real.logb 2 r

/-- Definitional unfolding of `plainRankCodeLength`. -/
lemma plainRankCodeLength_def (r : ℕ) : plainRankCodeLength r = Real.logb 2 r := by rfl

/-- Bits saved by plain rank coding relative to the uniform baseline over `m` candidates:
`log₂ m - log₂ r`. -/
@[nolint defsWithUnderscore] def rankBitsSaved (m r : ℕ) : ℝ := Real.logb 2 m - Real.logb 2 r

/-- Definitional unfolding of `rankBitsSaved`. -/
lemma rankBitsSaved_def (m r : ℕ) : rankBitsSaved m r = Real.logb 2 m - Real.logb 2 r := by rfl

/-- At rank `1`, `plainRankCodeLength 1 = 0`. -/
@[simp] lemma plainRankCodeLength_one : plainRankCodeLength 1 = 0 := by
  simp [plainRankCodeLength_def]

/-- At rank `1`, `rankBitsSaved m 1 = Real.logb 2 m`. -/
@[simp] lemma rankBitsSaved_one (m : ℕ) : rankBitsSaved m 1 = Real.logb 2 m := by
  simp [rankBitsSaved_def]

/-- For `1 ≤ r`, `0 ≤ plainRankCodeLength r`. -/
lemma plainRankCodeLength_nonneg {r : ℕ} (hr : 1 ≤ r) : 0 ≤ plainRankCodeLength r := by
  rw [plainRankCodeLength_def]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hr)

/-- For `1 ≤ r ≤ m`, `plainRankCodeLength r ≤ Real.logb 2 m`. -/
lemma plainRankCodeLength_le_logb {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    plainRankCodeLength r ≤ Real.logb 2 m := by
  rw [plainRankCodeLength_def]
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hr) (by exact_mod_cast hrm)

/-- For `1 ≤ r ≤ m`, `0 ≤ rankBitsSaved m r`. -/
lemma rankBitsSaved_nonneg {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) : 0 ≤ rankBitsSaved m r := by
  rw [rankBitsSaved_def, sub_nonneg]
  exact plainRankCodeLength_le_logb hr hrm

/-- For `1 ≤ r ≤ m`, `rankBitsSaved m r = Real.logb 2 ((m : ℝ) / (r : ℝ))`. -/
theorem rankBitsSaved_eq_logb_div {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    rankBitsSaved m r = Real.logb 2 ((m : ℝ) / (r : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rankBitsSaved_def, Real.logb_div hm_ne hr_ne]

/-- Conservation identity `plainRankCodeLength r + rankBitsSaved m r = Real.logb 2 m`. -/
lemma plainRankCodeLength_add_rankBitsSaved (m r : ℕ) :
    plainRankCodeLength r + rankBitsSaved m r = Real.logb 2 m := by
  rw [plainRankCodeLength_def, rankBitsSaved_def]; ring

end UniformEntropyAndRank

end

end Papers.arxiv_2507_04780
