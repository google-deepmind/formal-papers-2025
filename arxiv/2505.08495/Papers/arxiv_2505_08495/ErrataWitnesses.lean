module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ka Hin Leung, Ran Tao, Daohua Wang, Tao
   Zhang, "On lattice tilings of $\mathbb{Z}^n$ by limited magnitude error balls
   $\mathcal{B}(n,2,k_{1},k_{2})$ with $k_1>k_2$", arXiv:2505.08495,
   https://arxiv.org/abs/2505.08495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2505_08495.GeneralIndexBounds
public import Papers.arxiv_2505_08495.CaseThreeZeroBounds
public import Papers.arxiv_2505_08495.CaseDiffOneBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Genuine-Carrier Counterexamples and Sharpness Witnesses for `arXiv:2505.08495v1`

This module provides compiling, zero-`sorry`, standard-Lean-axiom counterexamples and structural
sharpness witnesses supporting `Papers/arxiv_2505_08495/README.md` (`## Formalization Notes`)
for Sections 1–5 of `arXiv:2505.08495v1`.

## Main declarations

* `Papers.arxiv_2505_08495.counterexample_lem13_proof_step`: refutes `(k₁ + k₂)^2 + (k₁ + k₂)
  < p^3 y^2` in the proof of Lemma 2.8 (`\label{lem13}`, `L292`) at `(p, k₁, k₂, y) =
  (7, 13, 6, 1)`.
* `Papers.arxiv_2505_08495.no_neg_diag_psi_of_ncard_two`: shows `ψ(2j, j, j) = 0` for any
  2-element tiling set (`-i = j` multiplicity `2` at `L356`/`L674`/`L687` requires `|T| ≥ 3`).
* `Papers.arxiv_2505_08495.counterexample_lemma_2_11`: refutes the unadjusted formula in
  Lemma 2.11 on `Multiplicative (ZMod 4 × ZMod 4)` (`k₁ = 3, k₂ = 0`).
* `Papers.arxiv_2505_08495.counterexample_lem3_eq`: refutes the equality in Lemma 2.12
  (`\label{lem3}`, `L452`) on `{1, 4} ⊂ ZMod 16` (`k₁ = 3, k₂ = 0`).
* `Papers.arxiv_2505_08495.counterexample_sec3_psi_four_four`: refutes `ψ(4, 4) ≤ 2(C - 1)n`
  (Section 3, `L525`) on `zmod37TilingSet`.
* `Papers.arxiv_2505_08495.counterexample_sec4_eq`: refutes the Section 4 equality (`L581`) on
  `{(0, 1), (1, 2)} ⊂ ZMod 2 × ZMod 8` (`k₁ = 2, k₂ = 1, u = -1`).
* `Papers.arxiv_2505_08495.counterexample_m1`: refutes Lemma 5.4 (`\label{m1}`, `L717–733`) on
  `zmod16TilingSet`.
* `Papers.arxiv_2505_08495.counterexample_l2_c2_zero`,
  `Papers.arxiv_2505_08495.counterexample_l2`,
  `Papers.arxiv_2505_08495.counterexample_l2_inter`: refutes Lemma 5.6 (`\label{l2}`,
  `L763–773`) on `{1, 45}` and `{1, 9}` in `ZMod 81` (`k₁ = 7, k₂ = 1, M = 2`).
* `Papers.arxiv_2505_08495.counterexample_l4`,
  `Papers.arxiv_2505_08495.counterexample_l4_psi`: refutes Lemma 5.8 (`\label{l4}`,
  `L802–824`) on `{1, 45}` and `{1, 9}` in `ZMod 81` (`k₁ = 7, k₂ = 1, M = 2`).
* `Papers.arxiv_2505_08495.counterexample_le`: refutes Lemma 5.11 (`\label{le}`, `L912–926`) on
  `zmod16TilingSet`.
* `Papers.arxiv_2505_08495.counterexample_eq13`: refutes Eq `(7)` (`\label{x1}`, `L939`) on
  `{(1, 0), (1, 1)} ⊂ ZMod 6 × ZMod 6` (`k₁ = 3, k₂ = 2, M = 1`).
* `Papers.arxiv_2505_08495.counterexample_eq14`: refutes Eq `(8)` (`\label{x3}`, `L946`) on
  `{1, 6} ⊂ ZMod 36` (`k₁ = 3, k₂ = 2, M = 1`).
* `Papers.arxiv_2505_08495.counterexample_mainthm1_floor_vs_ratio`: witnesses `⌊B/A⌋ + 1 <
  B/A + 1` in Theorem 1.3 (`\label{mainthm1}`, `L97` vs `L975`) for `(k₁, k₂, M, p) = (2, 1, 1, 2)`.
-/

public section

namespace Papers.arxiv_2505_08495

/-! ### 1. Fast finite-group helpers for two-element tiling sets -/

private def puncturedList (k₁ k₂ : ℕ) : List ℤ :=
  (List.range k₂).map (fun n ↦ -((n + 1 : ℕ) : ℤ)) ++
    (List.range k₁).map (fun n ↦ ((n + 1 : ℕ) : ℤ))

private theorem mem_puncturedList_iff {k₁ k₂ : ℕ} {i : ℤ} :
    i ∈ puncturedList k₁ k₂ ↔ i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ) := by
  simp only [puncturedList, List.mem_append, List.mem_map, List.mem_range, mem_puncturedIcc]
  constructor
  · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> omega
  · rintro ⟨hlo, hhi, hne⟩
    by_cases hneg : i < 0
    · exact Or.inl ⟨(-i - 1).toNat, by omega, by omega⟩
    · exact Or.inr ⟨(i - 1).toNat, by omega, by omega⟩

private def powFin {A : Type*} [AddCommGroup A] [DecidableEq A] (g₁ g₂ : A) (i : ℤ) : Finset A :=
  {i • g₁, i • g₂}

private def pairFin {A : Type*} [AddCommGroup A] [DecidableEq A] (g₁ g₂ : A) (i j : ℤ) :
    Finset A :=
  {i • g₁ + j • g₂, i • g₂ + j • g₁}

private def ballTagList {A : Type*} [AddCommGroup A] (k₁ k₂ : ℕ) (g₁ g₂ : A) :
    List ((ℤ × ℤ × Bool) × A) :=
  let I := puncturedList k₁ k₂
  ((0, 0, false), (0 : A)) ::
    ((I.map fun i ↦ ((i, 0, false), i • g₁)) ++
      (I.map fun i ↦ ((i, 0, true), i • g₂)) ++
      (I.map fun i ↦ ((i, i, false), i • g₁ + i • g₂)) ++
      (I.flatMap fun i ↦ (I.filter (i < ·)).flatMap fun j ↦
        [((i, j, false), i • g₁ + j • g₂), ((i, j, true), i • g₂ + j • g₁)]))

private def ballList {A : Type*} [AddCommGroup A] (k₁ k₂ : ℕ) (g₁ g₂ : A) : List A :=
  let I := puncturedList k₁ k₂
  (0 : A) ::
    ((I.map fun i ↦ i • g₁) ++
      (I.map fun i ↦ i • g₂) ++
      (I.map fun i ↦ i • g₁ + i • g₂) ++
      (I.flatMap fun i ↦ (I.filter (i < ·)).flatMap fun j ↦
        [i • g₁ + j • g₂, i • g₂ + j • g₁]))

private theorem ballList_eq_map_snd {A : Type*} [AddCommGroup A] (k₁ k₂ : ℕ) (g₁ g₂ : A) :
    ballList k₁ k₂ g₁ g₂ = (ballTagList k₁ k₂ g₁ g₂).map Prod.snd := by
  dsimp only [ballList, ballTagList]
  simp only [List.map_cons, List.map_append, List.map_map, List.map_flatMap]
  rfl

private theorem eq_of_mem_nodup_map_snd {α β : Type*} {L : List (α × β)}
    (h : (L.map Prod.snd).Nodup) :
    ∀ {x y : α × β}, x ∈ L → y ∈ L → x.2 = y.2 → x = y := by
  intro x y hx hy heq
  induction L with
  | nil => simp at hx
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;>
      rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd ⟨y, hy', heq.symm⟩ h.1
    · exact absurd ⟨x, hx', heq⟩ h.1
    · exact ih h.2 hx' hy'

private theorem mem_ballTagList_zero {A : Type*} [AddCommGroup A] (k₁ k₂ : ℕ) (g₁ g₂ : A) :
    ((0, 0, false), (0 : A)) ∈ ballTagList k₁ k₂ g₁ g₂ := by
  simp [ballTagList]

private theorem mem_ballTagList_pow₁ {A : Type*} [AddCommGroup A] {k₁ k₂ : ℕ} (g₁ g₂ : A)
    {i : ℤ} (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    ((i, 0, false), i • g₁) ∈ ballTagList k₁ k₂ g₁ g₂ := by
  simp only [ballTagList, List.mem_cons, List.mem_append, List.mem_map]
  exact Or.inr (Or.inl (Or.inl (Or.inl ⟨i, mem_puncturedList_iff.mpr hi, rfl⟩)))

private theorem mem_ballTagList_pow₂ {A : Type*} [AddCommGroup A] {k₁ k₂ : ℕ} (g₁ g₂ : A)
    {i : ℤ} (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    ((i, 0, true), i • g₂) ∈ ballTagList k₁ k₂ g₁ g₂ := by
  simp only [ballTagList, List.mem_cons, List.mem_append, List.mem_map]
  exact Or.inr (Or.inl (Or.inl (Or.inr ⟨i, mem_puncturedList_iff.mpr hi, rfl⟩)))

private theorem mem_ballTagList_diag {A : Type*} [AddCommGroup A] {k₁ k₂ : ℕ} (g₁ g₂ : A)
    {i : ℤ} (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) :
    ((i, i, false), i • g₁ + i • g₂) ∈ ballTagList k₁ k₂ g₁ g₂ := by
  simp only [ballTagList, List.mem_cons, List.mem_append, List.mem_map]
  exact Or.inr (Or.inl (Or.inr ⟨i, mem_puncturedList_iff.mpr hi, rfl⟩))

private theorem mem_ballTagList_lt₁ {A : Type*} [AddCommGroup A] {k₁ k₂ : ℕ} (g₁ g₂ : A)
    {i j : ℤ} (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (hij : i < j) :
    ((i, j, false), i • g₁ + j • g₂) ∈ ballTagList k₁ k₂ g₁ g₂ := by
  simp only [ballTagList, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq]
  exact Or.inr (Or.inr ⟨i, mem_puncturedList_iff.mpr hi, j,
    ⟨mem_puncturedList_iff.mpr hj, hij⟩, by simp⟩)

private theorem mem_ballTagList_lt₂ {A : Type*} [AddCommGroup A] {k₁ k₂ : ℕ} (g₁ g₂ : A)
    {i j : ℤ} (hi : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
    (hj : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (hij : i < j) :
    ((i, j, true), i • g₂ + j • g₁) ∈ ballTagList k₁ k₂ g₁ g₂ := by
  simp only [ballTagList, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq]
  exact Or.inr (Or.inr ⟨i, mem_puncturedList_iff.mpr hi, j,
    ⟨mem_puncturedList_iff.mpr hj, hij⟩, by simp⟩)

private theorem isBallTilingSet_of_pair {A : Type*} [AddCommGroup A] [Fintype A]
    (k₁ k₂ : ℕ) (g₁ g₂ : A) (hne : g₁ ≠ g₂)
    (hcard : Fintype.card A = (k₁ + k₂ + 1) ^ 2)
    (hnodup : (ballList k₁ k₂ g₁ g₂).Nodup)
    (hlen : (ballList k₁ k₂ g₁ g₂).length = Fintype.card A) :
    IsBallTilingSet k₁ k₂ ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} :
      Set (Multiplicative A)) := by
  classical
  let T : Set (Multiplicative A) := {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂}
  have hneM : Multiplicative.ofAdd g₁ ≠ Multiplicative.ofAdd g₂ :=
    fun h ↦ hne (Multiplicative.ofAdd.injective h)
  have hTcard : T.ncard = 2 := Set.ncard_pair hneM
  have hnodupT : ((ballTagList k₁ k₂ g₁ g₂).map Prod.snd).Nodup :=
    ballList_eq_map_snd k₁ k₂ g₁ g₂ ▸ hnodup
  have hinj : ∀ {x y}, x ∈ ballTagList k₁ k₂ g₁ g₂ → y ∈ ballTagList k₁ k₂ g₁ g₂ →
      x.2 = y.2 → x = y := fun hx hy heq ↦ eq_of_mem_nodup_map_snd hnodupT hx hy heq
  have hpow_tag : ∀ {i : ℤ} (_ : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) {x : Multiplicative A},
      x ∈ powerSet T i → ∃ s : Bool, ((i, (0 : ℤ), s), x.toAdd) ∈ ballTagList k₁ k₂ g₁ g₂ := by
    intro i hi x ⟨g, hg, hxg⟩
    subst hxg
    rcases hg with hg | hg <;> rw [hg]
    · exact ⟨false, by simpa [← ofAdd_zsmul] using mem_ballTagList_pow₁ g₁ g₂ hi⟩
    · exact ⟨true, by simpa [← ofAdd_zsmul] using mem_ballTagList_pow₂ g₁ g₂ hi⟩
  have hpair_tag : ∀ {i j : ℤ} (_ : i ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ))
      (_ : j ∈ puncturedIcc (-(k₂ : ℤ)) (k₁ : ℤ)) (_ : i ≤ j) {x : Multiplicative A},
      x ∈ pairPowerSet T i j →
        ∃ s : Bool, ((i, j, s), x.toAdd) ∈ ballTagList k₁ k₂ g₁ g₂ := by
    intro i j hi hj hij x ⟨a, ha, b, hb, hab, hxab⟩
    subst hxab
    rcases lt_or_eq_of_le hij with hlt | rfl
    · rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab ⊢
      · exact absurd rfl hab
      · exact ⟨false, by
          simpa [← ofAdd_zsmul, ← ofAdd_add] using mem_ballTagList_lt₁ g₁ g₂ hi hj hlt⟩
      · exact ⟨true, by
          simpa [← ofAdd_zsmul, ← ofAdd_add] using mem_ballTagList_lt₂ g₁ g₂ hi hj hlt⟩
      · exact absurd rfl hab
    · rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hab ⊢
      · exact absurd rfl hab
      · exact ⟨false, by
          simpa [← ofAdd_zsmul, ← ofAdd_add] using mem_ballTagList_diag g₁ g₂ hi⟩
      · exact ⟨false, by
          simpa [← ofAdd_zsmul, ← ofAdd_add, add_comm] using mem_ballTagList_diag g₁ g₂ hi⟩
      · exact absurd rfl hab
  rw [isBallTilingSet_iff]
  refine ⟨Finite.of_equiv A Multiplicative.ofAdd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_congr Multiplicative.ofAdd.symm, Nat.card_eq_fintype_card, hcard, hTcard]
    norm_num; ring
  · intro i hi hx
    obtain ⟨s, hs⟩ := hpow_tag hi hx
    have heq := hinj hs (mem_ballTagList_zero k₁ k₂ g₁ g₂) (by simp)
    exact (mem_puncturedIcc.mp hi).2.2 (congr_arg (fun p ↦ p.1.1) heq)
  · intro i hi j hj hij hx
    obtain ⟨s, hs⟩ := hpair_tag hi hj hij hx
    have heq := hinj hs (mem_ballTagList_zero k₁ k₂ g₁ g₂) (by simp)
    exact (mem_puncturedIcc.mp hj).2.2 (congr_arg (fun p ↦ p.1.2.1) heq)
  · intro i hi j hj hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨s₁, hs₁⟩ := hpow_tag hi hxi
    obtain ⟨s₂, hs₂⟩ := hpow_tag hj hxj
    exact hij (congr_arg (fun p ↦ p.1.1) (hinj hs₁ hs₂ rfl))
  · intro l hl i hi j hj hij
    rw [Set.disjoint_left]
    intro x hxl hxij
    obtain ⟨s₁, hs₁⟩ := hpow_tag hl hxl
    obtain ⟨s₂, hs₂⟩ := hpair_tag hi hj hij hxij
    exact (mem_puncturedIcc.mp hj).2.2 (congr_arg (fun p ↦ p.1.2.1) (hinj hs₁ hs₂ rfl)).symm
  · intro i₁ hi₁ j₁ hj₁ hle₁ i₂ hi₂ j₂ hj₂ hle₂ hpne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨s₁, hs₁⟩ := hpair_tag hi₁ hj₁ hle₁ hx₁
    obtain ⟨s₂, hs₂⟩ := hpair_tag hi₂ hj₂ hle₂ hx₂
    have heq := hinj hs₁ hs₂ rfl
    exact hpne (Prod.ext (congr_arg (fun p ↦ p.1.1) heq) (congr_arg (fun p ↦ p.1.2.1) heq))
  · have huniv : (ballList k₁ k₂ g₁ g₂).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ ((List.toFinset_card_of_nodup hnodup).trans hlen)
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
      Set.mem_univ, iff_true]
    have hmem : x.toAdd ∈ ballList k₁ k₂ g₁ g₂ :=
      List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ x.toAdd)
    rw [ballList_eq_map_snd, List.mem_map] at hmem
    obtain ⟨⟨t, a⟩, hta, ha⟩ := hmem
    change a = x.toAdd at ha
    have hxa : x = Multiplicative.ofAdd a := by rw [ha]; rfl
    rw [hxa]
    simp only [ballTagList, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq] at hta
    rcases hta with h0 | ((⟨i, hi, hia⟩ | ⟨i, hi, hia⟩) | ⟨i, hi, hia⟩) |
        ⟨i, hi, j, ⟨hj, hij⟩, hmem⟩
    · have ha0 : a = 0 := congrArg Prod.snd h0
      rw [ha0]; exact Or.inl (Or.inl rfl)
    · have hia' : a = i • g₁ := congrArg Prod.snd hia.symm
      rw [hia', ofAdd_zsmul]
      exact Or.inl (Or.inr ⟨i, mem_puncturedList_iff.mp hi, Multiplicative.ofAdd g₁,
        Or.inl rfl, rfl⟩)
    · have hia' : a = i • g₂ := congrArg Prod.snd hia.symm
      rw [hia', ofAdd_zsmul]
      exact Or.inl (Or.inr ⟨i, mem_puncturedList_iff.mp hi, Multiplicative.ofAdd g₂,
        Or.inr rfl, rfl⟩)
    · have hia' : a = i • g₁ + i • g₂ := congrArg Prod.snd hia.symm
      rw [hia', ofAdd_add, ofAdd_zsmul, ofAdd_zsmul]
      exact Or.inr ⟨i, mem_puncturedList_iff.mp hi, i, ⟨mem_puncturedList_iff.mp hi, le_rfl⟩,
        Multiplicative.ofAdd g₁, Or.inl rfl, Multiplicative.ofAdd g₂, Or.inr rfl, hneM, rfl⟩
    · simp only [List.not_mem_nil, or_false] at hmem
      rcases hmem with hfa | htr
      · have ha' : a = i • g₁ + j • g₂ := congrArg Prod.snd hfa
        rw [ha', ofAdd_add, ofAdd_zsmul, ofAdd_zsmul]
        exact Or.inr ⟨i, mem_puncturedList_iff.mp hi, j,
          ⟨mem_puncturedList_iff.mp hj, hij.le⟩, Multiplicative.ofAdd g₁, Or.inl rfl,
          Multiplicative.ofAdd g₂, Or.inr rfl, hneM, rfl⟩
      · have ha' : a = i • g₂ + j • g₁ := congrArg Prod.snd htr
        rw [ha', ofAdd_add, ofAdd_zsmul, ofAdd_zsmul]
        exact Or.inr ⟨i, mem_puncturedList_iff.mp hi, j,
          ⟨mem_puncturedList_iff.mp hj, hij.le⟩, Multiplicative.ofAdd g₂, Or.inr rfl,
          Multiplicative.ofAdd g₁, Or.inl rfl, hneM.symm, rfl⟩

private theorem powerSet_pair_eq {A : Type*} [AddCommGroup A] [DecidableEq A]
    (g₁ g₂ : A) (i : ℤ) :
    powerSet ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} : Set (Multiplicative A)) i =
      Multiplicative.ofAdd '' (powFin g₁ g₂ i : Set A) := by
  ext x
  simp only [powerSet_def, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe, powFin, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨g, hg | hg, hxg⟩
    · exact ⟨i • g₁, Or.inl rfl, by rw [← hxg, hg, ofAdd_zsmul]⟩
    · exact ⟨i • g₂, Or.inr rfl, by rw [← hxg, hg, ofAdd_zsmul]⟩
  · rintro ⟨a, ha | ha, rfl⟩
    · exact ⟨Multiplicative.ofAdd g₁, Or.inl rfl, by rw [ha, ofAdd_zsmul]⟩
    · exact ⟨Multiplicative.ofAdd g₂, Or.inr rfl, by rw [ha, ofAdd_zsmul]⟩

private theorem pairPowerSet_pair_eq {A : Type*} [AddCommGroup A] [DecidableEq A]
    {g₁ g₂ : A} (hne : g₁ ≠ g₂) (i j : ℤ) :
    pairPowerSet ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} : Set (Multiplicative A))
        i j = Multiplicative.ofAdd '' (pairFin g₁ g₂ i j : Set A) := by
  have hneM : Multiplicative.ofAdd g₁ ≠ Multiplicative.ofAdd g₂ :=
    fun h ↦ hne (Multiplicative.ofAdd.injective h)
  ext x
  simp only [mem_pairPowerSet, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
    Finset.mem_coe, pairFin, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha | ha, b, hb | hb, hab, hx⟩
    · exact absurd (ha.trans hb.symm) hab
    · exact ⟨i • g₁ + j • g₂, Or.inl rfl, by
        rw [← hx, ha, hb, ofAdd_add, ofAdd_zsmul, ofAdd_zsmul]⟩
    · exact ⟨i • g₂ + j • g₁, Or.inr rfl, by
        rw [← hx, ha, hb, ofAdd_add, ofAdd_zsmul, ofAdd_zsmul]⟩
    · exact absurd (ha.trans hb.symm) hab
  · rintro ⟨a, ha | ha, rfl⟩
    · exact ⟨Multiplicative.ofAdd g₁, Or.inl rfl, Multiplicative.ofAdd g₂, Or.inr rfl, hneM,
        by rw [ha, ofAdd_add, ofAdd_zsmul, ofAdd_zsmul]⟩
    · exact ⟨Multiplicative.ofAdd g₂, Or.inr rfl, Multiplicative.ofAdd g₁, Or.inl rfl, hneM.symm,
        by rw [ha, ofAdd_add, ofAdd_zsmul, ofAdd_zsmul]⟩

private theorem ncard_inter_pairPowerSet_pair {A : Type*} [AddCommGroup A] [DecidableEq A]
    {g₁ g₂ : A} (hne : g₁ ≠ g₂) (i₁ j₁ i₂ j₂ : ℤ) :
    (pairPowerSet ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} :
        Set (Multiplicative A)) i₁ j₁ ∩
      pairPowerSet ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} :
        Set (Multiplicative A)) i₂ j₂).ncard =
      (pairFin g₁ g₂ i₁ j₁ ∩ pairFin g₁ g₂ i₂ j₂).card := by
  rw [pairPowerSet_pair_eq hne i₁ j₁, pairPowerSet_pair_eq hne i₂ j₂,
    ← Set.image_inter Multiplicative.ofAdd.injective, ← Finset.coe_inter,
    Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective, Set.ncard_coe_finset]

private theorem ncard_pairPowerSet_inter_powerSet_pair {A : Type*} [AddCommGroup A]
    [DecidableEq A] {g₁ g₂ : A} (hne : g₁ ≠ g₂) (i j u : ℤ) :
    (pairPowerSet ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} :
        Set (Multiplicative A)) i j ∩
      powerSet ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} :
        Set (Multiplicative A)) u).ncard =
      (pairFin g₁ g₂ i j ∩ powFin g₁ g₂ u).card := by
  rw [pairPowerSet_pair_eq hne i j, powerSet_pair_eq g₁ g₂ u,
    ← Set.image_inter Multiplicative.ofAdd.injective, ← Finset.coe_inter,
    Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective, Set.ncard_coe_finset]

private theorem ncard_pair_sep {α : Type*} {a b : α} (hab : a ≠ b) (P : α → Prop)
    [Decidable (P a)] [Decidable (P b)] :
    ({x ∈ ({a, b} : Set α) | P x}).ncard = (if P a then 1 else 0) + (if P b then 1 else 0) := by
  by_cases ha : P a <;> by_cases hb : P b
  · have hs : {x ∈ ({a, b} : Set α) | P x} = {a, b} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hx.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)⟩⟩
    rw [hs, Set.ncard_pair hab]; simp [ha, hb]
  · have hs : {x ∈ ({a, b} : Set α) | P x} = {a} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, hP⟩ ↦ hx.elim id (fun h ↦ absurd (h ▸ hP) hb), fun hx ↦ ⟨Or.inl hx, hx ▸ ha⟩⟩
    rw [hs, Set.ncard_singleton]; simp [ha, hb]
  · have hs : {x ∈ ({a, b} : Set α) | P x} = {b} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, hP⟩ ↦ hx.elim (fun h ↦ absurd (h ▸ hP) ha) id, fun hx ↦ ⟨Or.inr hx, hx ▸ hb⟩⟩
    rw [hs, Set.ncard_singleton]; simp [ha, hb]
  · have hs : {x ∈ ({a, b} : Set α) | P x} = ∅ := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false]
      exact fun ⟨hx, hP⟩ ↦ hx.elim (fun h ↦ ha (h ▸ hP)) (fun h ↦ hb (h ▸ hP))
    rw [hs, Set.ncard_empty]; simp [ha, hb]

private theorem psi_pair_eq {A : Type*} [AddCommGroup A] [DecidableEq A]
    {g₁ g₂ : A} (hne : g₁ ≠ g₂) (m i j : ℤ) :
    psi ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} : Set (Multiplicative A)) m i j =
      (if m • g₁ ∈ pairFin g₁ g₂ i j then 1 else 0) +
        (if m • g₂ ∈ pairFin g₁ g₂ i j then 1 else 0) := by
  classical
  have hneM : Multiplicative.ofAdd g₁ ≠ Multiplicative.ofAdd g₂ :=
    fun h ↦ hne (Multiplicative.ofAdd.injective h)
  have hmem : ∀ a : A, (Multiplicative.ofAdd a) ^ m ∈ pairPowerSet
      ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} : Set (Multiplicative A)) i j ↔
      m • a ∈ pairFin g₁ g₂ i j := fun a ↦ by
    rw [pairPowerSet_pair_eq hne i j, Set.mem_image]
    simp only [Finset.mem_coe, ← ofAdd_zsmul, Multiplicative.ofAdd.injective.eq_iff,
      exists_eq_right]
  rw [psi_def, ncard_pair_sep hneM]
  exact congrArg₂ (· + ·) (if_congr (hmem g₁) rfl rfl) (if_congr (hmem g₂) rfl rfl)

private theorem psiPow_pair_eq {A : Type*} [AddCommGroup A] [DecidableEq A]
    {g₁ g₂ : A} (hne : g₁ ≠ g₂) (m i : ℤ) :
    psiPow ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} : Set (Multiplicative A)) m i =
      (if m • g₁ ∈ powFin g₁ g₂ i then 1 else 0) +
        (if m • g₂ ∈ powFin g₁ g₂ i then 1 else 0) := by
  classical
  have hneM : Multiplicative.ofAdd g₁ ≠ Multiplicative.ofAdd g₂ :=
    fun h ↦ hne (Multiplicative.ofAdd.injective h)
  have hmem : ∀ a : A, (Multiplicative.ofAdd a) ^ m ∈ powerSet
      ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} : Set (Multiplicative A)) i ↔
      m • a ∈ powFin g₁ g₂ i := fun a ↦ by
    rw [powerSet_pair_eq g₁ g₂ i, Set.mem_image]
    simp only [Finset.mem_coe, ← ofAdd_zsmul, Multiplicative.ofAdd.injective.eq_iff,
      exists_eq_right]
  rw [psiPow_def, ncard_pair_sep hneM]
  exact congrArg₂ (· + ·) (if_congr (hmem g₁) rfl rfl) (if_congr (hmem g₂) rfl rfl)

private theorem psiOne_pair_eq {A : Type*} [AddCommGroup A] [DecidableEq A]
    {g₁ g₂ : A} (hne : g₁ ≠ g₂) (m : ℤ) :
    psiOne ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} : Set (Multiplicative A)) m =
      (if m • g₁ = 0 then 1 else 0) + (if m • g₂ = 0 then 1 else 0) := by
  classical
  have hneM : Multiplicative.ofAdd g₁ ≠ Multiplicative.ofAdd g₂ :=
    fun h ↦ hne (Multiplicative.ofAdd.injective h)
  have hmem : ∀ a : A, (Multiplicative.ofAdd a) ^ m = 1 ↔ m • a = 0 := fun a ↦ by
    rw [← ofAdd_zsmul, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
  rw [psiOne_def, ncard_pair_sep hneM]
  exact congrArg₂ (· + ·) (if_congr (hmem g₁) rfl rfl) (if_congr (hmem g₂) rfl rfl)

private theorem zmod16TilingSet_eq :
    zmod16TilingSet =
      ({Multiplicative.ofAdd (1 : ZMod 16), Multiplicative.ofAdd 4} :
        Set (Multiplicative (ZMod 16))) :=
  Set.ext fun _ ↦ Iff.rfl

private theorem zmod81_pair_isBallTiling (g₁ g₂ : ZMod 81) (hne : g₁ ≠ g₂)
    (hnodup : (ballList 7 1 g₁ g₂).Nodup)
    (hlen : (ballList 7 1 g₁ g₂).length = Fintype.card (ZMod 81)) :
    IsBallTilingSet 7 1
        ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} : Set (Multiplicative (ZMod 81))) ∧
      ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} :
        Set (Multiplicative (ZMod 81))).ncard = 2 :=
  ⟨isBallTilingSet_of_pair 7 1 g₁ g₂ hne (by decide) hnodup hlen,
    Set.ncard_pair (fun h ↦ hne (Multiplicative.ofAdd.injective h))⟩

/-! ### 2. Sections 2–4 counterexamples and sharpness lemmas -/

/-- Counterexample to `(k₁ + k₂)^2 + (k₁ + k₂) < p^3 y^2` in the proof of Lemma 2.8
(`\label{lem13}`, `L292`) at `(p, k₁, k₂, y) = (7, 13, 6, 1)`. -/
theorem counterexample_lem13_proof_step :
    ∃ p k₁ k₂ y : ℕ,
      p.Prime ∧ 7 ≤ p ∧ p ≤ k₁ ∧ k₂ < k₁ ∧ y = k₁ / p + k₂ / p ∧
        p ^ 3 * y ^ 2 < (k₁ + k₂) ^ 2 + (k₁ + k₂) :=
  ⟨7, 13, 6, 1, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- On any 2-element set `T` on which `t ↦ t^j` is injective, `ψ(2j, j, j) = 0`. -/
private theorem psi_two_mul_self_eq_zero_of_ncard_two_injOn {G : Type*} [CommGroup G]
    {T : Set G} (hT : T.ncard = 2) {j : ℤ} (hinj : Set.InjOn (fun t : G ↦ t ^ j) T) :
    psi T (2 * j) j j = 0 := by
  have hemp : {t ∈ T | t ^ (2 * j) ∈ pairPowerSet T j j} = ∅ := by
    ext t
    simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ht ⟨g, hg, h', hh', hne, heq⟩
    obtain ⟨a, b, hab, rfl⟩ := Set.ncard_eq_two.mp hT
    have hprod : g ^ j * h' ^ j = a ^ j * b ^ j := by
      rcases hg with hga | hgb <;> rcases hh' with hha | hhb
      · exact absurd (hga.trans hha.symm) hne
      · rw [hga, hhb]
      · rw [hgb, hha, mul_comm]
      · exact absurd (hgb.trans hhb.symm) hne
    have hpow : t ^ j * t ^ j = a ^ j * b ^ j := by
      rw [← zpow_add, show j + j = 2 * j by omega, ← heq, hprod]
    rcases ht with hta | htb
    · rw [hta] at hpow
      exact hab (hinj (Or.inl rfl) (Or.inr rfl) (mul_left_cancel hpow))
    · rw [htb] at hpow
      exact hab (hinj (Or.inr rfl) (Or.inl rfl) (mul_right_cancel hpow)).symm
  rw [psi_def, hemp, Set.ncard_empty]

/-- For any 2-element ball-tiling set `T` and `j ∈ [-(k₁ + k₂), k₁ + k₂]^*`, `ψ(2j, j, j) = 0`,
showing that the `-i = j` multiplicity `2` at `L356`/`L674`/`L687` requires `|T| ≥ 3`. -/
theorem no_neg_diag_psi_of_ncard_two {k₁ k₂ : ℕ} {G : Type*} [CommGroup G] {T : Set G}
    (h : IsBallTilingSet k₁ k₂ T) (hT : T.ncard = 2) {j : ℤ}
    (hj : j ∈ puncturedIcc (-((k₁ : ℤ) + (k₂ : ℤ))) ((k₁ : ℤ) + (k₂ : ℤ))) :
    psi T (2 * j) j j = 0 :=
  psi_two_mul_self_eq_zero_of_ncard_two_injOn hT (h.injOn_zpow_of_mem_puncturedIcc_sum hj)

/-- Genuine `IsBallTilingSet 3 0` counterexample to the unadjusted formula in Lemma 2.11 in `G =
Multiplicative (ZMod 4 × ZMod 4)` (`k₁ = 3 > k₂ = 0`,
`k₁ + k₂ = 3 ≥ 3`, `k₁ + k₂ + 1 = 4` composite, `|T| = 2`): at `i = -3 ∈ [-3, 0]^*`,
`j = 1 ∈ [0, 3]^*`, and `l = 2 ∈ [0, 3]^*` (`l - i = 5 ≥ 4`), `|S(-3, 1) ∩ T^{(2)}| = 0`
whereas `ψ(5, 1) = 2`. -/
theorem counterexample_lemma_2_11 :
    ∃ T : Set (Multiplicative (ZMod 4 × ZMod 4)),
      IsBallTilingSet 3 0 T ∧ T.ncard = 2 ∧
        (pairPowerSet T (-3) 1 ∩ powerSet T 2).ncard = 0 ∧
        psiPow T (2 - (-3)) 1 = 2 := by
  let G := Multiplicative (ZMod 4 × ZMod 4)
  let e₁ : G := Multiplicative.ofAdd (1, 0)
  let e₂ : G := Multiplicative.ofAdd (0, 1)
  let T : Set G := {e₁, e₂}
  have he12 : e₁ ≠ e₂ := by decide
  have hTcard : T.ncard = 2 := Set.ncard_pair he12
  have he₁_pow : ∀ m : ℤ, e₁ ^ m = Multiplicative.ofAdd ((m : ZMod 4), 0) := fun m ↦ by
    change Multiplicative.ofAdd (m • ((1, 0) : ZMod 4 × ZMod 4)) = _
    simp [Prod.smul_mk, zsmul_eq_mul]
  have he₂_pow : ∀ m : ℤ, e₂ ^ m = Multiplicative.ofAdd (0, (m : ZMod 4)) := fun m ↦ by
    change Multiplicative.ofAdd (m • ((0, 1) : ZMod 4 × ZMod 4)) = _
    simp [Prod.smul_mk, zsmul_eq_mul]
  have hzmod_ne_zero : ∀ i ∈ puncturedIcc (-(0 : ℤ)) (3 : ℤ), (i : ZMod 4) ≠ 0 := by
    intro i hi; obtain ⟨_, _, _⟩ := mem_puncturedIcc.mp hi
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;> decide
  have hzmod_inj : ∀ i ∈ puncturedIcc (-(0 : ℤ)) (3 : ℤ),
      ∀ j ∈ puncturedIcc (-(0 : ℤ)) (3 : ℤ), (i : ZMod 4) = (j : ZMod 4) → i = j := by
    intro i hi j hj heq
    obtain ⟨_, _, _⟩ := mem_puncturedIcc.mp hi; obtain ⟨_, _, _⟩ := mem_puncturedIcc.mp hj
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;>
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl <;>
      first | rfl | exact absurd heq (by decide)
  have hT : IsBallTilingSet 3 0 T := by
    rw [isBallTilingSet_def]
    refine ⟨Finite.of_equiv (ZMod 4 × ZMod 4) Multiplicative.ofAdd, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.card_congr Multiplicative.ofAdd.symm, Nat.card_prod, Nat.card_zmod, hTcard]; decide
    · intro i hi ⟨g, hg, heq⟩; have hnz := hzmod_ne_zero i hi
      dsimp only at heq
      rcases hg with rfl | rfl <;> [rw [he₁_pow] at heq; rw [he₂_pow] at heq]
      · exact hnz (Prod.ext_iff.mp (Multiplicative.ofAdd.injective heq)).1
      · exact hnz (Prod.ext_iff.mp (Multiplicative.ofAdd.injective heq)).2
    · intro i hi j _ _ ⟨g, hg, h', hh', hne, heq⟩; have hnz := hzmod_ne_zero i hi
      rcases hg with rfl | rfl <;> rcases hh' with rfl | rfl
      · exact hne rfl
      · rw [he₁_pow, he₂_pow, ← ofAdd_add] at heq
        exact hnz (by simpa using (Prod.ext_iff.mp (Multiplicative.ofAdd.injective heq)).1)
      · rw [he₂_pow, he₁_pow, ← ofAdd_add] at heq
        exact hnz (by simpa using (Prod.ext_iff.mp (Multiplicative.ofAdd.injective heq)).2)
      · exact hne rfl
    · intro i hi j hj hij; rw [Set.disjoint_left]; rintro _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, heq⟩
      dsimp only at heq
      have hnzi := hzmod_ne_zero i hi
      rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
      · rw [he₁_pow, he₁_pow] at heq
        exact hij (hzmod_inj i hi j hj
          (Prod.ext_iff.mp (Multiplicative.ofAdd.injective heq)).1.symm)
      · rw [he₂_pow, he₁_pow] at heq
        exact hnzi (Prod.ext_iff.mp (Multiplicative.ofAdd.injective heq)).1.symm
      · rw [he₁_pow, he₂_pow] at heq
        exact hnzi (Prod.ext_iff.mp (Multiplicative.ofAdd.injective heq)).2.symm
      · rw [he₂_pow, he₂_pow] at heq
        exact hij (hzmod_inj i hi j hj
          (Prod.ext_iff.mp (Multiplicative.ofAdd.injective heq)).2.symm)
    · intro l _ i hi j hj _; rw [Set.disjoint_left]
      rintro _ ⟨g, hg, rfl⟩ ⟨g₁, hg₁, g₂, hg₂, hne, heq⟩
      dsimp only at heq
      have hnzi := hzmod_ne_zero i hi; have hnzj := hzmod_ne_zero j hj
      rcases hg with rfl | rfl <;> rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
      · exact hne rfl
      · rw [he₁_pow, he₂_pow, he₁_pow, ← ofAdd_add] at heq
        exact hnzj (by simpa using (Prod.ext_iff.mp (Multiplicative.ofAdd.injective heq)).2)
      · rw [he₂_pow, he₁_pow, he₁_pow, ← ofAdd_add] at heq
        exact hnzi (by simpa using (Prod.ext_iff.mp (Multiplicative.ofAdd.injective heq)).2)
      · exact hne rfl
      · exact hne rfl
      · rw [he₁_pow, he₂_pow, he₂_pow, ← ofAdd_add] at heq
        exact hnzi (by simpa using (Prod.ext_iff.mp (Multiplicative.ofAdd.injective heq)).1)
      · rw [he₂_pow, he₁_pow, he₂_pow, ← ofAdd_add] at heq
        exact hnzj (by simpa using (Prod.ext_iff.mp (Multiplicative.ofAdd.injective heq)).1)
      · exact hne rfl
    · intro i₁ hi₁ j₁ hj₁ hle₁ i₂ hi₂ j₂ hj₂ hle₂ hpair; rw [Set.disjoint_left]
      rintro _ ⟨a₁, ha₁, b₁, hb₁, hne₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, hne₂, heq⟩
      have pair_eq : ∀ u₁ ∈ puncturedIcc (-(0 : ℤ)) (3 : ℤ),
          ∀ v₁ ∈ puncturedIcc (-(0 : ℤ)) (3 : ℤ),
          ∀ u₂ ∈ puncturedIcc (-(0 : ℤ)) (3 : ℤ),
          ∀ v₂ ∈ puncturedIcc (-(0 : ℤ)) (3 : ℤ),
          ((u₁ : ZMod 4), (v₁ : ZMod 4)) = ((u₂ : ZMod 4), (v₂ : ZMod 4)) → u₁ = u₂ ∧ v₁ = v₂ :=
        fun u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hp ↦ ⟨hzmod_inj u₁ hu₁ u₂ hu₂ (Prod.ext_iff.mp hp).1,
          hzmod_inj v₁ hv₁ v₂ hv₂ (Prod.ext_iff.mp hp).2⟩
      rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl <;>
        rcases ha₂ with rfl | rfl <;> rcases hb₂ with rfl | rfl
      all_goals try exact absurd rfl hne₁
      all_goals try exact absurd rfl hne₂
      · rw [he₁_pow, he₂_pow, he₁_pow, he₂_pow, ← ofAdd_add, ← ofAdd_add] at heq
        obtain ⟨e1, e2⟩ := pair_eq i₂ hi₂ j₂ hj₂ i₁ hi₁ j₁ hj₁
          (by simpa using Multiplicative.ofAdd.injective heq)
        exact hpair (Prod.ext e1.symm e2.symm)
      · rw [he₁_pow, he₂_pow, he₂_pow, he₁_pow, ← ofAdd_add, ← ofAdd_add] at heq
        obtain ⟨e1, e2⟩ := pair_eq j₂ hj₂ i₂ hi₂ i₁ hi₁ j₁ hj₁
          (by simpa using Multiplicative.ofAdd.injective heq)
        exact hpair (Prod.ext (by omega) (by omega))
      · rw [he₂_pow, he₁_pow, he₁_pow, he₂_pow, ← ofAdd_add, ← ofAdd_add] at heq
        obtain ⟨e1, e2⟩ := pair_eq i₂ hi₂ j₂ hj₂ j₁ hj₁ i₁ hi₁
          (by simpa using Multiplicative.ofAdd.injective heq)
        exact hpair (Prod.ext (by omega) (by omega))
      · rw [he₂_pow, he₁_pow, he₂_pow, he₁_pow, ← ofAdd_add, ← ofAdd_add] at heq
        obtain ⟨e1, e2⟩ := pair_eq j₂ hj₂ i₂ hi₂ j₁ hj₁ i₁ hi₁
          (by simpa using Multiplicative.ofAdd.injective heq)
        exact hpair (Prod.ext e2.symm e1.symm)
    · ext g; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
        Set.mem_univ, iff_true]
      let x : ZMod 4 := (Multiplicative.toAdd g).1; let y : ZMod 4 := (Multiplicative.toAdd g).2
      have hg_eq : g = Multiplicative.ofAdd (x, y) :=
        Multiplicative.toAdd.injective (Prod.ext rfl rfl)
      rw [hg_eq]
      have hmem_val : ∀ z : ZMod 4, z ≠ 0 →
          (z.val : ℤ) ∈ puncturedIcc (-(0 : ℤ)) (3 : ℤ) ∧ ((z.val : ℤ) : ZMod 4) = z := by
        intro z hz; have hlt : z.val < 4 := ZMod.val_lt z
        have hpos : 0 < z.val := Nat.pos_of_ne_zero fun h0 ↦ hz ((ZMod.val_eq_zero z).mp h0)
        exact ⟨mem_puncturedIcc.mpr ⟨by omega, by omega, by omega⟩, by simp⟩
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · rw [hx, hy]; exact Or.inl (Or.inl rfl)
      · rw [hx]; obtain ⟨hyI, hyc⟩ := hmem_val y hy
        exact Or.inl (Or.inr ⟨(y.val : ℤ), hyI, e₂, Or.inr rfl, by dsimp only; rw [he₂_pow, hyc]⟩)
      · rw [hy]; obtain ⟨hxI, hxc⟩ := hmem_val x hx
        exact Or.inl (Or.inr ⟨(x.val : ℤ), hxI, e₁, Or.inl rfl, by dsimp only; rw [he₁_pow, hxc]⟩)
      · obtain ⟨hxI, hxc⟩ := hmem_val x hx; obtain ⟨hyI, hyc⟩ := hmem_val y hy
        rcases le_total (x.val : ℤ) (y.val : ℤ) with hle | hle
        · exact Or.inr ⟨(x.val : ℤ), hxI, (y.val : ℤ), ⟨hyI, hle⟩, e₁, Or.inl rfl, e₂, Or.inr rfl,
            he12, by rw [he₁_pow, he₂_pow, ← ofAdd_add, hxc, hyc]; simp⟩
        · exact Or.inr ⟨(y.val : ℤ), hyI, (x.val : ℤ), ⟨hxI, hle⟩, e₂, Or.inr rfl, e₁, Or.inl rfl,
            he12.symm, by rw [he₂_pow, he₁_pow, ← ofAdd_add, hxc, hyc]; simp⟩
  have hzpow4 : ∀ g ∈ T, g ^ (4 : ℤ) = 1 := by
    rintro g (rfl | rfl) <;> [rw [he₁_pow]; rw [he₂_pow]] <;> decide
  have hpsi1 : psiOne T 4 = 2 := by
    rw [psiOne_def, show {t ∈ T | t ^ (4 : ℤ) = 1} = T from
      Set.Subset.antisymm (fun _ ht ↦ ht.1) (fun t ht ↦ ⟨ht, hzpow4 t ht⟩), hTcard]
  have hpsi5 : psiPow T 5 1 = 2 := by
    have heq : {t ∈ T | t ^ (5 : ℤ) ∈ powerSet T 1} = T :=
      Set.Subset.antisymm (fun _ ht ↦ ht.1) fun t ht ↦
        ⟨ht, t, ht, by rw [show (5 : ℤ) = 4 + 1 by decide, zpow_add, hzpow4 t ht, one_mul]⟩
    rw [psiPow_def, heq, hTcard]
  have hinter : (pairPowerSet T (-3) 1 ∩ powerSet T 2).ncard = 0 := by
    rw [hT.ncard_pairPowerSet_inter_powerSet (by decide : 0 ≤ 3)
      (by rw [mem_puncturedIcc]; omega) (by rw [mem_puncturedIcc]; omega)
      (by rw [mem_puncturedIcc]; omega)]
    simp [show (2 : ℤ) - (-3 : ℤ) = 5 by decide, hpsi5, hpsi1]
  exact ⟨T, hT, hTcard, hinter, by simpa [show (2 : ℤ) - (-3 : ℤ) = 5 by decide] using hpsi5⟩

/-- Counterexample to the equality claim in Lemma 2.12 (`\label{lem3}`, `L452`) on
`{1, 4} ⊂ ZMod 16` with `k₁ = 3, k₂ = 0` at `(-1, 3)` and `(-3, 1)`. -/
theorem counterexample_lem3_eq :
    let T : Set (Multiplicative (ZMod 16)) := {Multiplicative.ofAdd 1, Multiplicative.ofAdd 4}
    IsBallTilingSet 3 0 T ∧ T.ncard = 2 ∧
      (pairPowerSet T (-1) 3 ∩ pairPowerSet T (-3) 1).ncard = 0 ∧
      psi T 6 1 1 + psi T 2 3 3 + psiPow T 6 2 = 1 := by
  let g₁ : ZMod 16 := 1
  let g₂ : ZMod 16 := 4
  let T : Set (Multiplicative (ZMod 16)) := {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂}
  have hne : g₁ ≠ g₂ := by decide
  have hT : IsBallTilingSet 3 0 T :=
    isBallTilingSet_of_pair 3 0 g₁ g₂ hne (by decide) (by decide) (by decide)
  have hcard : T.ncard = 2 := Set.ncard_pair (fun h ↦ hne (Multiplicative.ofAdd.injective h))
  refine ⟨hT, hcard, ?_, ?_⟩
  · rw [ncard_inter_pairPowerSet_pair hne]; decide
  · rw [psi_pair_eq hne, psi_pair_eq hne, psiPow_pair_eq hne]; decide

/-- Counterexample to `ψ(4, 4) ≤ 2(C - 1)n` (`L525`) on `zmod37TilingSet`: `C = 1`, so
`2(C - 1)n = 0 < 3 = ψ(4, 4)`. -/
theorem counterexample_sec3_psi_four_four :
    IsBallTilingSet 3 0 zmod37TilingSet ∧ zmod37TilingSet.ncard = 3 ∧
      maxFiberCard zmod37TilingSet 4 = 1 ∧ psiPow zmod37TilingSet 4 4 = 3 ∧
      2 * (maxFiberCard zmod37TilingSet 4 - 1) * zmod37TilingSet.ncard <
        psiPow zmod37TilingSet 4 4 := by
  have hmax : maxFiberCard zmod37TilingSet 4 = 1 := by
    have hinj : ∀ g ∈ zmod37TilingSet, ∀ h ∈ zmod37TilingSet,
        g ^ (4 : ℤ) = h ^ (4 : ℤ) → g = h := by
      intro g hg h hh heq
      rw [zmod37TilingSet_def] at hg hh
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg hh
      rcases hg with rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl <;>
        first | rfl | exact absurd heq (by decide)
    have hrange : (Set.range fun g : zmod37TilingSet ↦
        {h ∈ zmod37TilingSet | g.1 ^ (4 : ℤ) = h ^ (4 : ℤ)}.ncard) = {1} := by
      ext k
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨g, hg⟩, rfl⟩
        have hfib : {h ∈ zmod37TilingSet | g ^ (4 : ℤ) = h ^ (4 : ℤ)} = {g} := by
          ext h; simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hh, heq⟩ ↦ (hinj g hg h hh heq).symm, fun hh ↦ by rw [hh]; exact ⟨hg, rfl⟩⟩
        rw [hfib, Set.ncard_singleton]
      · rintro rfl
        have h1 : Multiplicative.ofAdd (1 : ZMod 37) ∈ zmod37TilingSet := by
          rw [zmod37TilingSet_def]; simp
        refine ⟨⟨Multiplicative.ofAdd 1, h1⟩, ?_⟩
        have hfib : {h ∈ zmod37TilingSet |
            (Multiplicative.ofAdd (1 : ZMod 37)) ^ (4 : ℤ) = h ^ (4 : ℤ)} =
            {Multiplicative.ofAdd 1} := by
          ext h; simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hh, heq⟩ ↦ (hinj _ h1 h hh heq).symm, fun hh ↦ by rw [hh]; exact ⟨h1, rfl⟩⟩
        rw [hfib, Set.ncard_singleton]
    rw [maxFiberCard_def, hrange, csSup_singleton]
  have hpsi : psiPow zmod37TilingSet 4 4 = 3 := by
    have hset : {t ∈ zmod37TilingSet | t ^ (4 : ℤ) ∈ powerSet zmod37TilingSet 4} =
        zmod37TilingSet := by
      ext t; simp only [Set.mem_sep_iff, powerSet_def, Set.mem_image]
      exact ⟨fun h ↦ h.1, fun ht ↦ ⟨ht, t, ht, rfl⟩⟩
    rw [psiPow_def, hset, zmod37TilingSet_ncard]
  refine ⟨isBallTilingSet_three_zero_zmod37, zmod37TilingSet_ncard, hmax, hpsi, ?_⟩
  rw [hmax, hpsi, zmod37TilingSet_ncard]; decide

/-- Counterexample to the equality at `L581` (Section 4) on `{(0, 1), (1, 2)} ⊂ ZMod 2 × ZMod 8`
with `k₁ = 2, k₂ = 1` and `u = -1`. -/
theorem counterexample_sec4_eq :
    let T : Set (Multiplicative (ZMod 2 × ZMod 8)) :=
      {Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 2)}
    IsBallTilingSet 2 1 T ∧ T.ncard = 2 ∧
      (pairPowerSet T (-2) (-1) ∩
        (powerSet T 2 ∪ ⋃ j ∈ puncturedIcc (-1) 1, pairPowerSet T j 2)).ncard = 2 ∧
      psiPow T 4 (-1) + psiOne T 4 * (T.ncard - 1) +
        ∑ j ∈ (puncturedIcc (-1) 1).filter (· ≠ -1),
          (psi T 4 (-j) (-1) + psi T (-1 - j) 2 2 + psiPow T 4 (-1 - j)) = 3 := by
  let g₁ : ZMod 2 × ZMod 8 := (0, 1)
  let g₂ : ZMod 2 × ZMod 8 := (1, 2)
  let T : Set (Multiplicative (ZMod 2 × ZMod 8)) :=
    {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂}
  have hne : g₁ ≠ g₂ := by decide
  have hT : IsBallTilingSet 2 1 T :=
    isBallTilingSet_of_pair 2 1 g₁ g₂ hne (by decide) (by decide) (by decide)
  have hcard : T.ncard = 2 := Set.ncard_pair (fun h ↦ hne (Multiplicative.ofAdd.injective h))
  refine ⟨hT, hcard, ?_, ?_⟩
  · have hunion : (⋃ j ∈ puncturedIcc (-1) 1,
          pairPowerSet ({Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} :
            Set (Multiplicative (ZMod 2 × ZMod 8))) j 2) =
        Multiplicative.ofAdd ''
          (((puncturedIcc (-1) 1).biUnion fun j ↦ pairFin g₁ g₂ j 2 :
            Finset (ZMod 2 × ZMod 8)) : Set (ZMod 2 × ZMod 8)) := by
      ext x
      simp only [Set.mem_iUnion, exists_prop, pairPowerSet_pair_eq hne, Set.mem_image,
        Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨fun ⟨j, hj, a, ha, hx⟩ ↦ ⟨a, ⟨j, hj, ha⟩, hx⟩,
        fun ⟨a, ⟨j, hj, ha⟩, hx⟩ ↦ ⟨j, hj, a, ha, hx⟩⟩
    rw [pairPowerSet_pair_eq hne, powerSet_pair_eq, hunion, ← Set.image_union,
      ← Set.image_inter Multiplicative.ofAdd.injective, ← Finset.coe_union, ← Finset.coe_inter,
      Set.ncard_image_of_injective _ Multiplicative.ofAdd.injective, Set.ncard_coe_finset]
    simp only [puncturedIcc_def]; decide
  · rw [hcard]
    change psiPow {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} 4 (-1) +
        psiOne {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} 4 * (2 - 1) +
        ∑ j ∈ (puncturedIcc (-1) 1).filter (· ≠ -1),
          (psi {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} 4 (-j) (-1) +
            psi {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} (-1 - j) 2 2 +
            psiPow {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} 4 (-1 - j)) = 3
    simp_rw [psi_pair_eq hne, psiOne_pair_eq hne, psiPow_pair_eq hne, puncturedIcc_def]
    decide

/-! ### 3. Section 5 counterexamples and sharpness witnesses -/

/-- Counterexample to Lemma 5.4 (`\label{m1}`, `L717–733`) on `zmod16TilingSet` (`k₁ = 2, k₂ = 1,
M = 1`). -/
theorem counterexample_m1 :
    IsBallTilingSet 2 1 zmod16TilingSet ∧ zmod16TilingSet.ncard = 2 ∧
      1 ≤ ∑ p ∈ idxX 2 1 1, ∑ u ∈ puncturedIcc (-1) 2,
        (pairPowerSet zmod16TilingSet p.1 p.2 ∩ powerSet zmod16TilingSet u).ncard ∧
      ∑ ℓ ∈ Finset.Icc 4 4, ∑ j ∈ Finset.Icc 2 2,
        2 * countC1 2 1 ℓ * psiPow zmod16TilingSet ℓ j = 0 := by
  let g₁ : ZMod 16 := 1
  let g₂ : ZMod 16 := 4
  have hne : g₁ ≠ g₂ := by decide
  have hset : zmod16TilingSet = {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} :=
    zmod16TilingSet_eq
  refine ⟨isBallTilingSet_zmod16, ?_, ?_, ?_⟩
  · rw [hset]
    exact Set.ncard_pair (fun h ↦ hne (Multiplicative.ofAdd.injective h))
  · rw [hset]
    simp_rw [ncard_pairPowerSet_inter_powerSet_pair hne]
    rw [idxX_def, idxX1_def, idxX2_def, puncturedIcc_def]; decide
  · rw [hset]
    simp_rw [countC1_def, psiPow_pair_eq hne]; decide

/-- The literal Lemma 5.6 (`\label{l2}`, `L770`) definition
`c₂(ℓ) = |{(-i₂, j₁) ∈ [k₂ + 1, k₂ + M] × [k₂ + 1, k₁] : j₁ + i₂ = ℓ}|` vanishes identically on
`[k₁ + 1, 2k₁]`. -/
theorem counterexample_l2_c2_zero (k₁ k₂ M : ℕ) {ℓ : ℤ} (hℓ : (k₁ : ℤ) + 1 ≤ ℓ) :
    {p ∈ Finset.Icc ((k₂ : ℤ) + 1) ((k₂ : ℤ) + (M : ℤ)) ×ˢ
        Finset.Icc ((k₂ : ℤ) + 1) (k₁ : ℤ) | p.2 - p.1 = ℓ}.card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  simp only [Finset.mem_product, Finset.mem_Icc] at hp
  omega

/-- Counterexample to Lemma 5.6 (`\label{l2}`, `L763–773`) on `{1, 45} ⊂ ZMod 81` (`k₁ = 7,
k₂ = 1, M = 2`, with `[9, 10]` composite): literal `S₃ = 3 > 0 = RHS_lit` and the intersection
sum equals `1 > 0`. -/
theorem counterexample_l2 :
    let T : Set (Multiplicative (ZMod 81)) := {Multiplicative.ofAdd 1, Multiplicative.ofAdd 45}
    IsBallTilingSet 7 1 T ∧ T.ncard = 2 ∧
      (∑ p ∈ idxX1 7 1, ∑ q ∈ idxX2 1 2,
        (psi T (p.2 - q.1) (-p.1) q.2 + psi T (q.2 - p.1) (-q.1) p.2)) = 3 ∧
      (∑ p ∈ idxX1 7 1, ∑ q ∈ idxX2 1 2,
        (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) = 1 ∧
      (∑ ℓ ∈ Finset.Icc 8 14,
        ∑ r ∈ Finset.Icc 2 7 ×ˢ puncturedIcc (-1) 1,
          {p ∈ Finset.Icc (2 : ℤ) 3 ×ˢ Finset.Icc (2 : ℤ) 7 | p.2 - p.1 = ℓ}.card *
            psi T ℓ r.1 r.2) +
        (∑ ℓ ∈ Finset.Icc 8 14,
          ∑ r ∈ Finset.Icc 2 3 ×ˢ Finset.Icc 2 7,
            countC3 7 1 ℓ * psi T ℓ r.1 r.2) = 0 := by
  let g₁ : ZMod 81 := 1
  let g₂ : ZMod 81 := 45
  have hne : g₁ ≠ g₂ := by decide
  obtain ⟨hT, hcard⟩ := zmod81_pair_isBallTiling g₁ g₂ hne (by decide) (by decide)
  refine ⟨hT, hcard, ?_, ?_, ?_⟩
  · change (∑ p ∈ idxX1 7 1, ∑ q ∈ idxX2 1 2,
        (psi {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} (p.2 - q.1) (-p.1) q.2 +
          psi {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} (q.2 - p.1) (-q.1) p.2)) = 3
    simp_rw [psi_pair_eq hne]
    rw [idxX1_def, idxX2_def, puncturedIcc_def]; decide
  · change (∑ p ∈ idxX1 7 1, ∑ q ∈ idxX2 1 2,
        (pairPowerSet {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} p.1 p.2 ∩
          pairPowerSet {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} q.1 q.2).ncard) = 1
    simp_rw [ncard_inter_pairPowerSet_pair hne]
    rw [idxX1_def, idxX2_def, puncturedIcc_def]; decide
  · change (∑ ℓ ∈ Finset.Icc 8 14, ∑ r ∈ Finset.Icc 2 7 ×ˢ puncturedIcc (-1) 1,
          {p ∈ Finset.Icc (2 : ℤ) 3 ×ˢ Finset.Icc (2 : ℤ) 7 | p.2 - p.1 = ℓ}.card *
            psi {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} ℓ r.1 r.2) +
        (∑ ℓ ∈ Finset.Icc 8 14, ∑ r ∈ Finset.Icc 2 3 ×ˢ Finset.Icc 2 7,
            countC3 7 1 ℓ *
              psi {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} ℓ r.1 r.2) = 0
    simp_rw [countC3_def, psi_pair_eq hne, puncturedIcc_def]; decide

/-- Even with `c₂` corrected to `countC2`, the `S₃` intersection sum exceeds the Lemma 5.6 RHS
on `{1, 9} ⊂ ZMod 81` (`k₁ = 7, k₂ = 1, M = 2`), because Case (4) terms are
omitted. -/
theorem counterexample_l2_inter :
    let T : Set (Multiplicative (ZMod 81)) := {Multiplicative.ofAdd 1, Multiplicative.ofAdd 9}
    IsBallTilingSet 7 1 T ∧ T.ncard = 2 ∧
      (∑ p ∈ idxX1 7 1, ∑ q ∈ idxX2 1 2,
        (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) = 2 ∧
      (∑ ℓ ∈ Finset.Icc 8 14,
        ∑ r ∈ Finset.Icc 2 7 ×ˢ puncturedIcc (-1) 1,
          countC2 7 1 2 ℓ * psi T ℓ r.1 r.2) +
        (∑ ℓ ∈ Finset.Icc 8 14,
          ∑ r ∈ Finset.Icc 2 3 ×ˢ Finset.Icc 2 7,
            countC3 7 1 ℓ * psi T ℓ r.1 r.2) = 0 := by
  let g₁ : ZMod 81 := 1
  let g₂ : ZMod 81 := 9
  have hne : g₁ ≠ g₂ := by decide
  obtain ⟨hT, hcard⟩ := zmod81_pair_isBallTiling g₁ g₂ hne (by decide) (by decide)
  refine ⟨hT, hcard, ?_, ?_⟩
  · change (∑ p ∈ idxX1 7 1, ∑ q ∈ idxX2 1 2,
        (pairPowerSet {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} p.1 p.2 ∩
          pairPowerSet {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} q.1 q.2).ncard) = 2
    simp_rw [ncard_inter_pairPowerSet_pair hne]
    rw [idxX1_def, idxX2_def, puncturedIcc_def]; decide
  · change (∑ ℓ ∈ Finset.Icc 8 14, ∑ r ∈ Finset.Icc 2 7 ×ˢ puncturedIcc (-1) 1,
          countC2 7 1 2 ℓ *
            psi {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} ℓ r.1 r.2) +
        (∑ ℓ ∈ Finset.Icc 8 14, ∑ r ∈ Finset.Icc 2 3 ×ˢ Finset.Icc 2 7,
            countC3 7 1 ℓ *
              psi {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} ℓ r.1 r.2) = 0
    simp_rw [countC2_def, countC3_def, psi_pair_eq hne, puncturedIcc_def]; decide

/-- Counterexample to Lemma 5.8 (`\label{l4}`, `L802–824`) on `{1, 45} ⊂ ZMod 81` (`k₁ = 7,
k₂ = 1, M = 2`, with `[9, 10]` composite): the `S₅` intersection sum equals `6 > 4` against both
the literal `c₂` RHS and the `countC2`-corrected RHS. -/
theorem counterexample_l4 :
    let T : Set (Multiplicative (ZMod 81)) := {Multiplicative.ofAdd 1, Multiplicative.ofAdd 45}
    IsBallTilingSet 7 1 T ∧ T.ncard = 2 ∧
      (∑ p ∈ idxX2 1 2, ∑ q ∈ idxY 7 1,
        (pairPowerSet T p.1 p.2 ∩ pairPowerSet T q.1 q.2).ncard) = 6 ∧
      1 * (1 + 1) * T.ncard +
        ∑ ℓ ∈ Finset.Icc 8 14,
          ∑ r ∈ puncturedIcc (-1) 1 ×ˢ puncturedIcc (-1) 1,
            countC2 7 1 2 ℓ * psi T ℓ r.1 r.2 = 4 ∧
      1 * (1 + 1) * T.ncard +
        ∑ ℓ ∈ Finset.Icc 8 14,
          ∑ r ∈ puncturedIcc (-1) 1 ×ˢ puncturedIcc (-1) 1,
            {p ∈ Finset.Icc (2 : ℤ) 3 ×ˢ Finset.Icc (2 : ℤ) 7 | p.2 - p.1 = ℓ}.card *
              psi T ℓ r.1 r.2 = 4 := by
  let g₁ : ZMod 81 := 1
  let g₂ : ZMod 81 := 45
  have hne : g₁ ≠ g₂ := by decide
  obtain ⟨hT, hcard⟩ := zmod81_pair_isBallTiling g₁ g₂ hne (by decide) (by decide)
  refine ⟨hT, hcard, ?_, ?_, ?_⟩
  · change (∑ p ∈ idxX2 1 2, ∑ q ∈ idxY 7 1,
        (pairPowerSet {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} p.1 p.2 ∩
          pairPowerSet {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} q.1 q.2).ncard) = 6
    simp_rw [ncard_inter_pairPowerSet_pair hne]
    rw [idxX2_def, idxY_def, puncturedIcc_def]; decide
  · rw [hcard]
    change 1 * (1 + 1) * 2 + ∑ ℓ ∈ Finset.Icc 8 14,
          ∑ r ∈ puncturedIcc (-1) 1 ×ˢ puncturedIcc (-1) 1,
            countC2 7 1 2 ℓ *
              psi {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} ℓ r.1 r.2 = 4
    simp_rw [countC2_def, psi_pair_eq hne, puncturedIcc_def]; decide
  · rw [hcard]
    change 1 * (1 + 1) * 2 + ∑ ℓ ∈ Finset.Icc 8 14,
          ∑ r ∈ puncturedIcc (-1) 1 ×ˢ puncturedIcc (-1) 1,
            {p ∈ Finset.Icc (2 : ℤ) 3 ×ˢ Finset.Icc (2 : ℤ) 7 | p.2 - p.1 = ℓ}.card *
              psi {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} ℓ r.1 r.2 = 4
    simp_rw [psi_pair_eq hne, puncturedIcc_def]; decide

/-- On `{1, 9} ⊂ ZMod 81` (`k₁ = 7, k₂ = 1, M = 2`), even the literal `ψ`-sum `S₅` equals `5 > 4`
against the literal Lemma 5.8 RHS using Lemma 5.6 (`L770`)'s `c₂`. -/
theorem counterexample_l4_psi :
    let T : Set (Multiplicative (ZMod 81)) := {Multiplicative.ofAdd 1, Multiplicative.ofAdd 9}
    IsBallTilingSet 7 1 T ∧ T.ncard = 2 ∧
      (∑ p ∈ idxX2 1 2, ∑ q ∈ idxY 7 1,
        (psi T (p.2 - q.1) (-p.1) q.2 + psi T (q.2 - p.1) (-q.1) p.2)) = 5 ∧
      1 * (1 + 1) * T.ncard +
        ∑ ℓ ∈ Finset.Icc 8 14,
          ∑ r ∈ puncturedIcc (-1) 1 ×ˢ puncturedIcc (-1) 1,
            {p ∈ Finset.Icc (2 : ℤ) 3 ×ˢ Finset.Icc (2 : ℤ) 7 | p.2 - p.1 = ℓ}.card *
              psi T ℓ r.1 r.2 = 4 := by
  let g₁ : ZMod 81 := 1
  let g₂ : ZMod 81 := 9
  have hne : g₁ ≠ g₂ := by decide
  obtain ⟨hT, hcard⟩ := zmod81_pair_isBallTiling g₁ g₂ hne (by decide) (by decide)
  refine ⟨hT, hcard, ?_, ?_⟩
  · change (∑ p ∈ idxX2 1 2, ∑ q ∈ idxY 7 1,
        (psi {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} (p.2 - q.1) (-p.1) q.2 +
          psi {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} (q.2 - p.1) (-q.1) p.2)) = 5
    simp_rw [psi_pair_eq hne]
    rw [idxX2_def, idxY_def, puncturedIcc_def]; decide
  · rw [hcard]
    change 1 * (1 + 1) * 2 + ∑ ℓ ∈ Finset.Icc 8 14,
          ∑ r ∈ puncturedIcc (-1) 1 ×ˢ puncturedIcc (-1) 1,
            {p ∈ Finset.Icc (2 : ℤ) 3 ×ˢ Finset.Icc (2 : ℤ) 7 | p.2 - p.1 = ℓ}.card *
              psi {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} ℓ r.1 r.2 = 4
    simp_rw [psi_pair_eq hne, puncturedIcc_def]; decide

/-- Counterexample to Lemma 5.11 (`\label{le}`, `L912–926`) on `zmod16TilingSet` (`k₁ = 2,
k₂ = 1`): the literal `L913` sum equals `3 > 2`. -/
theorem counterexample_le :
    IsBallTilingSet 2 1 zmod16TilingSet ∧ zmod16TilingSet.ncard = 2 ∧
      ∑ p ∈ idxX1 2 1, ∑ q ∈ idxY 2 1,
        psiPow zmod16TilingSet (p.2 - q.1) (q.2 - p.1) = 3 ∧
      ((2 - 1) ^ 2 * (2 - 1 + 1) * zmod16TilingSet.ncard) / 2 = 2 := by
  let g₁ : ZMod 16 := 1
  let g₂ : ZMod 16 := 4
  have hne : g₁ ≠ g₂ := by decide
  have hset : zmod16TilingSet = {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} :=
    zmod16TilingSet_eq
  have hcard : zmod16TilingSet.ncard = 2 := by
    rw [hset]
    exact Set.ncard_pair (fun h ↦ hne (Multiplicative.ofAdd.injective h))
  refine ⟨isBallTilingSet_zmod16, hcard, ?_, ?_⟩
  · rw [hset]; simp_rw [psiPow_pair_eq hne]
    rw [idxX1_def, idxY_def, puncturedIcc_def]; decide
  · rw [hcard]; decide

/-- Counterexample to Eq `(7)` (`\label{x1}`, `L939`) on `{(1, 0), (1, 1)} ⊂ ZMod 6 × ZMod 6`
(`k₁ = 3, k₂ = 2, M = 1`): both the unguarded sum (`32`) and the `i₂ = j₁` diagonal sum (`8`)
exceed `6`. -/
theorem counterexample_eq13 :
    let T : Set (Multiplicative (ZMod 6 × ZMod 6)) :=
      {Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 1)}
    IsBallTilingSet 3 2 T ∧ T.ncard = 2 ∧
      (∑ p ∈ idxX2 2 1, ∑ q ∈ idxY 3 2, (T.ncard - 1) * psiOne T (q.2 - p.1)) = 32 ∧
      (∑ p ∈ idxX2 2 1, ∑ q ∈ (idxY 3 2).filter (fun q ↦ q.1 = p.2),
        (T.ncard - 1) * psiOne T (q.2 - p.1)) = 8 ∧
      (3 * 1 * (1 + 1) * T.ncard) / 2 = 6 := by
  let g₁ : ZMod 6 × ZMod 6 := (1, 0)
  let g₂ : ZMod 6 × ZMod 6 := (1, 1)
  let T : Set (Multiplicative (ZMod 6 × ZMod 6)) :=
    {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂}
  have hne : g₁ ≠ g₂ := by decide
  have hT : IsBallTilingSet 3 2 T :=
    isBallTilingSet_of_pair 3 2 g₁ g₂ hne (by decide) (by decide) (by decide)
  have hcard : T.ncard = 2 := Set.ncard_pair (fun h ↦ hne (Multiplicative.ofAdd.injective h))
  refine ⟨hT, hcard, ?_, ?_, ?_⟩
  · rw [hcard]
    change (∑ p ∈ idxX2 2 1, ∑ q ∈ idxY 3 2,
      (2 - 1) * psiOne {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} (q.2 - p.1)) = 32
    simp_rw [psiOne_pair_eq hne]
    rw [idxX2_def, idxY_def, puncturedIcc_def]; decide
  · rw [hcard]
    change (∑ p ∈ idxX2 2 1, ∑ q ∈ (idxY 3 2).filter (fun q ↦ q.1 = p.2),
      (2 - 1) * psiOne {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} (q.2 - p.1)) = 8
    simp_rw [psiOne_pair_eq hne]
    rw [idxX2_def, idxY_def, puncturedIcc_def]; decide
  · rw [hcard]

/-- Counterexample to Eq `(8)` (`\label{x3}`, `L946`) on `{1, 6} ⊂ ZMod 36` (`k₁ = 3, k₂ = 2,
M = 1`): the unguarded literal `L946` sum equals `11 > 8`. -/
theorem counterexample_eq14 :
    let T : Set (Multiplicative (ZMod 36)) := {Multiplicative.ofAdd 1, Multiplicative.ofAdd 6}
    IsBallTilingSet 3 2 T ∧ T.ncard = 2 ∧
      (∑ p ∈ idxX2 2 1, ∑ q ∈ (idxY 3 2).filter (fun q ↦ q.1 ≠ p.2),
        psiPow T (p.2 - q.1) (q.2 - p.1)) = 11 ∧
      2 * 1 * (1 + 1) * T.ncard = 8 := by
  let g₁ : ZMod 36 := 1
  let g₂ : ZMod 36 := 6
  let T : Set (Multiplicative (ZMod 36)) := {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂}
  have hne : g₁ ≠ g₂ := by decide
  have hT : IsBallTilingSet 3 2 T :=
    isBallTilingSet_of_pair 3 2 g₁ g₂ hne (by decide) (by decide) (by decide)
  have hcard : T.ncard = 2 := Set.ncard_pair (fun h ↦ hne (Multiplicative.ofAdd.injective h))
  refine ⟨hT, hcard, ?_, ?_⟩
  · change (∑ p ∈ idxX2 2 1, ∑ q ∈ (idxY 3 2).filter (fun q ↦ q.1 ≠ p.2),
      psiPow {Multiplicative.ofAdd g₁, Multiplicative.ofAdd g₂} (p.2 - q.1) (q.2 - p.1)) = 11
    simp_rw [psiPow_pair_eq hne]
    rw [idxX2_def, idxY_def, puncturedIcc_def]; decide
  · rw [hcard]

/-- Counterexample showing `n ≥ ⌊B / A⌋ + 1` in Theorem 1.3 (`\label{mainthm1}`, `L97`) is strictly
weaker than `n ≥ B / A + 1` (`L975`) at `(k₁, k₂, M, p) = (2, 1, 1, 2)`: for the paper's `B_paper`,
`⌊B_paper / A⌋ + 1 = 9 < B_paper / A + 1` (`n = 9 ≤ 13`), and for the repaired `B_true`,
`⌊B_true / A⌋ + 1 = 15 < B_true / A + 1` (`n = 15`). -/
theorem counterexample_mainthm1_floor_vs_ratio :
    let A : ℝ := 2 + (4 * 1 - 1) * 1
    let B_paper : ℝ := (4 * 1 + 8 * 2 + 3 * Real.sqrt 2) * (2 - 1) + 2 * 1 * 2 +
      2 * (2 - 1) ^ 2 * (2 - 1 + 1) + (3 + 2 * 1) * 1 * (1 + 1)
    let B_true : ℝ := (6 * 1 + 10 * 1 + 8 * 2 + 3 * Real.sqrt 2) * (2 - 1) +
      2 * 1 * 2 + 4 * 0 * 1 + 2 * (2 - 1) ^ 2 * (2 - 1 + 1) + 15 * 1 * 1 * 2
    (⌊B_paper / A⌋ + 1 = (9 : ℤ) ∧ ⌊B_paper / A⌋ + 1 ≤ (13 : ℤ) ∧
        (9 : ℝ) < B_paper / A + 1) ∧
      (⌊B_true / A⌋ + 1 = (15 : ℤ) ∧ (15 : ℝ) < B_true / A + 1) := by
  intro A B_paper B_true
  have hsqrt_lo : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_hi : Real.sqrt 2 < (5 : ℝ) / 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hA : A = 5 := by dsimp only [A]; norm_num
  have hBp : B_paper = 38 + 3 * Real.sqrt 2 := by dsimp only [B_paper]; ring
  have hBt : B_true = 70 + 3 * Real.sqrt 2 := by dsimp only [B_true]; ring
  have hBp_lo : (8 : ℝ) < B_paper / A := by rw [hA, hBp]; linarith
  have hBp_hi : B_paper / A < (9 : ℝ) := by rw [hA, hBp]; linarith
  have hBt_lo : (14 : ℝ) < B_true / A := by rw [hA, hBt]; linarith
  have hBt_hi : B_true / A < (15 : ℝ) := by rw [hA, hBt]; linarith
  have hfl_p : ⌊B_paper / A⌋ = (8 : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hBp_lo.le, by exact_mod_cast hBp_hi⟩
  have hfl_t : ⌊B_true / A⌋ = (14 : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by exact_mod_cast hBt_lo.le, by exact_mod_cast hBt_hi⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> first | omega | linarith

end Papers.arxiv_2505_08495
