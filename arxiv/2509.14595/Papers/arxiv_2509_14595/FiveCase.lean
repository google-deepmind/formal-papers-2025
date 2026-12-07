module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keane Maverick Irawan (Keane Maverick),
   "Monochromatic 4-AP avoidance in 2-colorings of Z/pZ for primes p >= 5 and a computation of
   W_c(4,2)", arXiv:2509.14595 (v2), https://arxiv.org/abs/2509.14595. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2509_14595.Preliminaries

/-!
# Monochromatic 4-AP Avoidance and Orbit Enumeration for `p = 5`

This module formalizes the explicit witnesses, periodic lifting, minimal period `5`, mixed van der
Waerden divergence, solution enumeration, and dihedral / color-swap orbit counts for `p = 5`,
strictly inside `namespace Papers.arxiv_2509_14595`:

1. **Explicit period-`5` witnesses**: the residue words `fiveWitness` (`BBBRR`) and
   `fiveWitnessAlt` (`BBRBR`), representing the two `(DihedralGroup 5 × Equiv.Perm Bool)`-orbits
   of avoiding words on `ZMod 5`.
2. **Global avoidance, mixed `4`-AP avoidance, and minimal period `5`**: verification of
   `avoidsNonzeroFourAP_fiveWitness` and `avoidsNondegFourAP_fiveWitness`, periodic lifting to `ℤ`
   (`avoidsMonoFourAPNondiv_periodicColoring_fiveWitness`,
   `not_isMonoFourAP_periodicColoring_fiveWitness`), mixed `4`-AP avoidance
   (`avoidsMixedFourAP_periodicColoring_fiveWitness`), divergence
   `mixedFourVanDerWaerden_eq_top_of_not_five_dvd`, and exact minimal period
   `isLeast_period_avoidsMonoFourAPNondiv_five`.
3. **Solution enumeration and symmetry orbits**: boundary normalization, unit propagation, and
   stabilizer analysis establishing `20` valid words on `ZMod 5` (`card_avoidsNonzeroFourAP_five`,
   `card_avoidsNondegFourAP_five`), `4` `DihedralGroup 5`-orbits
   (`setOf_avoidsNonzeroFourAP_five_eq_orbit_union`, `card_dihedralOrbits_avoidsNonzeroFourAP_five`,
   `card_dihedralOrbits_avoidsNondegFourAP_five`), and `2` `(DihedralGroup 5 × Equiv.Perm Bool)`-
   orbits (`setOf_avoidsNonzeroFourAP_five_eq_prod_orbit_union`,
   `disjoint_prod_orbit_fiveWitness_fiveWitnessAlt`,
   `card_dihedralSwapOrbits_avoidsNonzeroFourAP_five`,
   `card_dihedralSwapOrbits_avoidsNondegFourAP_five`).

## Main declarations

- `fiveWitness`, `fiveWitness_def`, `fiveWitnessAlt`, `fiveWitnessAlt_def`: explicit length-`5`
  Boolean words `BBBRR` and `BBRBR`.
- `avoidsNonzeroFourAP_fiveWitness`, `avoidsNondegFourAP_fiveWitness`,
  `avoidsNonzeroFourAP_fiveWitnessAlt`, `avoidsNondegFourAP_fiveWitnessAlt`,
  `avoidsMonoFourAPNondiv_periodicColoring_fiveWitness`,
  `not_isMonoFourAP_periodicColoring_fiveWitness`: residue and global `ℤ` avoidance for `p = 5`.
- `avoidsMixedFourAP_periodicColoring_fiveWitness`,
  `mixedFourVanDerWaerden_eq_top_of_not_five_dvd`: mixed `4`-AP avoidance and
  `W_{D_R, D_B}(2, 4) = ⊤` for step sets avoiding multiples of `5`.
- `five_le_period_of_avoidsMonoFourAPNondiv`, `isLeast_period_avoidsMonoFourAPNondiv_five`:
  minimal period `5` among periodic avoiding colorings.
- `setOf_avoidsNonzeroFourAP_five_eq_prod_orbit_union`,
  `disjoint_prod_orbit_fiveWitness_fiveWitnessAlt`,
  `setOf_avoidsNonzeroFourAP_five_eq_orbit_union`, `card_avoidsNonzeroFourAP_five`,
  `card_avoidsNondegFourAP_five`, `card_dihedralOrbits_avoidsNonzeroFourAP_five`,
  `card_dihedralOrbits_avoidsNondegFourAP_five`,
  `card_dihedralSwapOrbits_avoidsNonzeroFourAP_five`,
  `card_dihedralSwapOrbits_avoidsNondegFourAP_five`: complete enumeration (`20` words) and `D_5` /
  `D_5 × ⟨τ⟩` orbit decompositions (`4` and `2` orbits).

## Source correspondence

- `\label{sec:smallprime-summary}` (`\label{tab:smallprimes}` and the explicit witnesses remark):
  `fiveWitness`, `avoidsNonzeroFourAP_fiveWitness`, `avoidsNondegFourAP_fiveWitness`,
  `avoidsMonoFourAPNondiv_periodicColoring_fiveWitness`,
  `not_isMonoFourAP_periodicColoring_fiveWitness`,
  `avoidsMixedFourAP_periodicColoring_fiveWitness`, `five_le_period_of_avoidsMonoFourAPNondiv`,
  `isLeast_period_avoidsMonoFourAPNondiv_five`, `mixedFourVanDerWaerden_eq_top_of_not_five_dvd`.
- `\label{sec:enum-orbits}`: `fiveWitnessAlt`,
  `setOf_avoidsNonzeroFourAP_five_eq_prod_orbit_union`,
  `disjoint_prod_orbit_fiveWitness_fiveWitnessAlt`,
  `setOf_avoidsNonzeroFourAP_five_eq_orbit_union`, `card_avoidsNonzeroFourAP_five`,
  `card_avoidsNondegFourAP_five`, `card_dihedralOrbits_avoidsNonzeroFourAP_five`,
  `card_dihedralOrbits_avoidsNondegFourAP_five`,
  `card_dihedralSwapOrbits_avoidsNonzeroFourAP_five`,
  `card_dihedralSwapOrbits_avoidsNondegFourAP_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_14595

open scoped Papers.arxiv_2509_14595

/-! ### 1. Explicit witnesses and period-`5` avoidance -/

private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The primary length-`5` witness word `BBBRR` (`[false, false, false, true, true]`) on `ZMod 5`.
-/
@[expose] def fiveWitness : ZMod 5 → Bool := wordOfList [false, false, false, true, true]

/-- Definitional equality for `fiveWitness`. -/
theorem fiveWitness_def : fiveWitness = wordOfList [false, false, false, true, true] := rfl

@[simp, grind =] theorem fiveWitness_apply (i : ZMod 5) :
    fiveWitness i = [false, false, false, true, true].getD i.val false := rfl

/-- The alternating-pair length-`5` witness word `BBRBR` (`[false, false, true, false, true]`) on
`ZMod 5`, representing the second `(DihedralGroup 5 × Equiv.Perm Bool)`-orbit. -/
@[expose] def fiveWitnessAlt : ZMod 5 → Bool := wordOfList [false, false, true, false, true]

/-- Definitional equality for `fiveWitnessAlt`. -/
theorem fiveWitnessAlt_def : fiveWitnessAlt = wordOfList [false, false, true, false, true] := rfl

@[simp, grind =] theorem fiveWitnessAlt_apply (i : ZMod 5) :
    fiveWitnessAlt i = [false, false, true, false, true].getD i.val false := rfl

/-- The length-`5` word `fiveWitness` (`BBBRR`) avoids monochromatic `4`-APs for every nonzero
residue step in `ZMod 5`. -/
theorem avoidsNonzeroFourAP_fiveWitness : AvoidsNonzeroFourAP fiveWitness := by decide

/-- The length-`5` word `fiveWitness` (`BBBRR`) avoids all non-degenerate monochromatic residue
`4`-APs in `ZMod 5`. -/
theorem avoidsNondegFourAP_fiveWitness : AvoidsNondegFourAP fiveWitness :=
  avoidsNonzeroFourAP_fiveWitness.avoidsNondegFourAP

/-- The length-`5` word `fiveWitnessAlt` (`BBRBR`) avoids monochromatic `4`-APs for every nonzero
residue step in `ZMod 5`. -/
theorem avoidsNonzeroFourAP_fiveWitnessAlt : AvoidsNonzeroFourAP fiveWitnessAlt := by decide

/-- The length-`5` word `fiveWitnessAlt` (`BBRBR`) avoids all non-degenerate monochromatic residue
`4`-APs in `ZMod 5`. -/
theorem avoidsNondegFourAP_fiveWitnessAlt : AvoidsNondegFourAP fiveWitnessAlt :=
  avoidsNonzeroFourAP_fiveWitnessAlt.avoidsNondegFourAP

/-- The period-`5` integer coloring lifted from `fiveWitness` (`BBBRR`) avoids monochromatic `4`-APs
for every integer step not divisible by `5`. -/
theorem avoidsMonoFourAPNondiv_periodicColoring_fiveWitness :
    AvoidsMonoFourAPNondiv 5 (periodicColoring fiveWitness) :=
  (avoidsMonoFourAPNondiv_periodicColoring_iff fiveWitness).mpr avoidsNonzeroFourAP_fiveWitness

/-- For every starting integer `a : ℤ` and step `d : ℤ` with `¬ (5 : ℤ) ∣ d`, the progression
`(a, a + d, a + 2 * d, a + 3 * d)` is not monochromatic under `periodicColoring fiveWitness`. -/
theorem not_isMonoFourAP_periodicColoring_fiveWitness {a d : ℤ} (hd : ¬ (5 : ℤ) ∣ d) :
    ¬ IsMonoFourAP (periodicColoring fiveWitness) a d :=
  avoidsMonoFourAPNondiv_periodicColoring_fiveWitness a d hd

/-! ### 2. Mixed `4`-AP avoidance and minimal period `5` -/

/-- For any positive step sets `D_R, D_B ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 5 ∣ d}`, the period-`5` coloring
`periodicColoring fiveWitness` avoids red `4`-APs with steps in `D_R` and blue `4`-APs with steps
in `D_B`. -/
theorem avoidsMixedFourAP_periodicColoring_fiveWitness {D_R D_B : Set ℕ}
    (hR : D_R ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 5 ∣ d}) (hB : D_B ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 5 ∣ d}) :
    AvoidsMixedFourAP D_R D_B (periodicColoring fiveWitness) :=
  avoidsMonoFourAPNondiv_periodicColoring_fiveWitness.avoidsMixedFourAP
    (fun _ hd _ ↦ (hR hd).2) (fun _ hd _ ↦ (hB hd).2)

/-- Every positive integer period `T ≥ 1` of a `2`-coloring `c : ℤ → Bool` avoiding monochromatic
`4`-APs of all steps not divisible by `5` satisfies `5 ≤ T`. -/
theorem five_le_period_of_avoidsMonoFourAPNondiv {T : ℕ} (hT : 1 ≤ T) {c : ℤ → Bool}
    (hper : Function.Periodic c (T : ℤ)) (hc : AvoidsMonoFourAPNondiv 5 c) :
    5 ≤ T :=
  prime_le_period_of_avoidsMonoFourAPNondiv (by decide) hT hper hc

/-- The minimal positive period among periodic `2`-colorings of `ℤ` avoiding monochromatic `4`-APs
for all steps not divisible by `5` is `5`. -/
theorem isLeast_period_avoidsMonoFourAPNondiv_five :
    IsLeast {T : ℕ | 1 ≤ T ∧
      ∃ c : ℤ → Bool, Function.Periodic c (T : ℤ) ∧ AvoidsMonoFourAPNondiv 5 c} 5 := by
  refine ⟨⟨by omega, periodicColoring fiveWitness,
    periodic_periodicColoring fiveWitness,
    avoidsMonoFourAPNondiv_periodicColoring_fiveWitness⟩, ?_⟩
  rintro T ⟨hT, c, hper, hc⟩
  exact five_le_period_of_avoidsMonoFourAPNondiv hT hper hc

/-- For any positive step sets `D_R, D_B ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 5 ∣ d}`, the mixed `2`-color `4`-term
van der Waerden quantity `mixedFourVanDerWaerden D_R D_B` equals `⊤`. -/
theorem mixedFourVanDerWaerden_eq_top_of_not_five_dvd {D_R D_B : Set ℕ}
    (hR : D_R ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 5 ∣ d}) (hB : D_B ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 5 ∣ d}) :
    mixedFourVanDerWaerden D_R D_B = ⊤ :=
  (mixedFourVanDerWaerden_eq_top_iff D_R D_B).mpr
    ⟨periodicColoring fiveWitness, avoidsMixedFourAP_periodicColoring_fiveWitness hR hB⟩

/-! ### 3. Enumeration and dihedral/color-swap orbits for `p = 5` -/

private lemma ap_force₀ {M : ℕ} {w : ZMod M → Bool} (hw : AvoidsNonzeroFourAP w)
    (d y x₁ x₂ x₃ : ZMod M) (b : Bool)
    (h : d ≠ 0 ∧ x₁ = y + d ∧ x₂ = y + 2 • d ∧ x₃ = y + 3 • d)
    (h1 : w x₁ = b) (h2 : w x₂ = b) (h3 : w x₃ = b) : w y = !b := by
  rcases h with ⟨hd, rfl, rfl, rfl⟩
  have hnm := hw y d hd
  rw [zmodIsMonoFourAP_iff] at hnm
  cases hy : w y <;> cases b <;> simp_all

private lemma ap_force₁ {M : ℕ} {w : ZMod M → Bool} (hw : AvoidsNonzeroFourAP w)
    (d x₀ y x₂ x₃ : ZMod M) (b : Bool)
    (h : d ≠ 0 ∧ y = x₀ + d ∧ x₂ = x₀ + 2 • d ∧ x₃ = x₀ + 3 • d)
    (h0 : w x₀ = b) (h2 : w x₂ = b) (h3 : w x₃ = b) : w y = !b := by
  rcases h with ⟨hd, rfl, rfl, rfl⟩
  have hnm := hw x₀ d hd
  rw [zmodIsMonoFourAP_iff] at hnm
  cases hy : w (x₀ + d) <;> cases b <;> simp_all

private lemma perm_bool_eq_one_or_swap (σ : Equiv.Perm Bool) :
    σ = 1 ∨ σ = Equiv.swap false true := by
  cases hf : σ false <;> cases ht : σ true
  · exact absurd (σ.injective (hf.trans ht.symm)) Bool.false_ne_true
  · left; ext b; cases b <;> simp [hf, ht]
  · right; ext b; cases b <;> simp [hf, ht]
  · exact absurd (σ.injective (hf.trans ht.symm)) Bool.false_ne_true

private lemma fst_one_smul {M : ℕ} (g : DihedralGroup M) (w : ZMod M → Bool) :
    ((g, (1 : Equiv.Perm Bool)) : DihedralGroup M × Equiv.Perm Bool) • w = g • w := rfl

private lemma fst_swap_smul {M : ℕ} (g : DihedralGroup M) (w : ZMod M → Bool) :
    ((g, Equiv.swap false true) : DihedralGroup M × Equiv.Perm Bool) • w =
      g • swapColorWord w := by
  ext i
  cases g <;> simp

private lemma card_filter_equiv {M : ℕ} [NeZero M] (e : ZMod M ≃ ZMod M)
    (p q : ZMod M → Prop) [DecidablePred p] [DecidablePred q] (hpq : ∀ i, p i ↔ q (e i)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card :=
  Finset.card_bij (fun i _ ↦ e i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpq i).mp (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hpq (e.symm j)).mpr (by simpa using (Finset.mem_filter.mp hj).2)⟩, e.apply_symm_apply j⟩)

private def trueCount {M : ℕ} [NeZero M] (w : ZMod M → Bool) : ℕ :=
  (Finset.univ.filter (fun i : ZMod M ↦ w i = true)).card

private lemma trueCount_dihedral_smul {M : ℕ} [NeZero M] (g : DihedralGroup M)
    (w : ZMod M → Bool) : trueCount (g • w) = trueCount w := by
  rcases g with k | k
  · exact card_filter_equiv (Equiv.subRight k) _ _ fun _ ↦ Iff.rfl
  · exact card_filter_equiv (Equiv.subLeft (-k)) _ _ fun _ ↦ Iff.rfl

private lemma trueCount_swapColorWord_add {M : ℕ} [NeZero M] (w : ZMod M → Bool) :
    trueCount (swapColorWord w) + trueCount w = M := by
  have hneg : (Finset.univ.filter (fun i : ZMod M ↦ swapColorWord w i = true)) =
      Finset.univ.filter (fun i : ZMod M ↦ ¬ w i = true) := by ext i; simp
  rw [trueCount, trueCount, hneg, add_comm, Finset.card_filter_add_card_filter_not,
    Finset.card_univ, ZMod.card]

private lemma swap_smul_ne_self_of_odd {M : ℕ} [NeZero M] (hodd : Odd M) (g : DihedralGroup M)
    (w : ZMod M → Bool) :
    ((g, Equiv.swap false true) : DihedralGroup M × Equiv.Perm Bool) • w ≠ w := by
  intro hg
  have hswap : swapColorWord (g • w) = w := by ext i; simpa using congrFun hg i
  have hsum := trueCount_swapColorWord_add (g • w)
  rw [hswap, trueCount_dihedral_smul] at hsum
  obtain ⟨m, rfl⟩ := hodd; omega

private def adjEqCount {M : ℕ} [NeZero M] (w : ZMod M → Bool) : ℕ :=
  (Finset.univ.filter (fun i : ZMod M ↦ w i = w (i + 1))).card

private lemma adjEqCount_dihedral_smul {M : ℕ} [NeZero M] (g : DihedralGroup M)
    (w : ZMod M → Bool) : adjEqCount (g • w) = adjEqCount w := by
  rcases g with k | k
  · refine card_filter_equiv (Equiv.subRight k) _ _ fun i ↦ ?_
    have hsub : i + 1 - k = i - k + 1 := by ring
    simp [hsub]
  · refine card_filter_equiv ((Equiv.subLeft (-k)).trans (Equiv.subRight 1)) _ _ fun i ↦ ?_
    have h1 : -k - i - 1 + 1 = -k - i := by ring
    have h2 : -k - (i + 1) = -k - i - 1 := by ring
    simp [h1, h2, eq_comm]

private lemma adjEqCount_prod_smul {M : ℕ} [NeZero M]
    (p : DihedralGroup M × Equiv.Perm Bool) (w : ZMod M → Bool) :
    adjEqCount (p • w) = adjEqCount w := by
  have heq : (Finset.univ.filter (fun i : ZMod M ↦ (p • w) i = (p • w) (i + 1))) =
      Finset.univ.filter (fun i : ZMod M ↦ (p.1 • w) i = (p.1 • w) (i + 1)) := by
    ext i; simp [p.2.injective.eq_iff]
  rw [adjEqCount, heq, ← adjEqCount, adjEqCount_dihedral_smul]

private lemma disjoint_orbit_of_invariant {G X α : Type*} [Group G] [MulAction G X] (f : X → α)
    (hinv : ∀ (g : G) (x : X), f (g • x) = f x) {u v : X} (hne : f u ≠ f v) :
    Disjoint (MulAction.orbit G u) (MulAction.orbit G v) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨g₁, rfl⟩ := MulAction.mem_orbit_iff.mp hx₁
  obtain ⟨g₂, hg₂⟩ := MulAction.mem_orbit_iff.mp hx₂
  exact hne (by rw [← hinv g₁ u, ← hg₂, hinv g₂ v])

private def orbitQuotientNondegEquivNonzero {p : ℕ} [Fact p.Prime] (hp : 4 ≤ p) {G : Type*}
    [Group G] [MulAction G (ZMod p → Bool)]
    [MulAction G {w : ZMod p → Bool // AvoidsNondegFourAP w}]
    [MulAction G {w : ZMod p → Bool // AvoidsNonzeroFourAP w}]
    (hsmul₁ : ∀ (g : G) (w : {w : ZMod p → Bool // AvoidsNondegFourAP w}), (g • w).1 = g • w.1)
    (hsmul₂ : ∀ (g : G) (w : {w : ZMod p → Bool // AvoidsNonzeroFourAP w}), (g • w).1 = g • w.1) :
    MulAction.orbitRel.Quotient G {w : ZMod p → Bool // AvoidsNondegFourAP w} ≃
      MulAction.orbitRel.Quotient G {w : ZMod p → Bool // AvoidsNonzeroFourAP w} :=
  Quotient.congr (Equiv.subtypeEquivRight fun _ ↦ avoidsNondegFourAP_iff_avoidsNonzeroFourAP hp)
    fun _ _ ↦ by
      simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subtype.ext_iff, hsmul₁, hsmul₂]
      rfl

private lemma card_two_orbits_of_union_disjoint {M : ℕ} {G : Type*} [Group G]
    [MulAction G (ZMod M → Bool)] [MulAction G {w : ZMod M → Bool // AvoidsNonzeroFourAP w}]
    [Fintype (MulAction.orbitRel.Quotient G {w : ZMod M → Bool // AvoidsNonzeroFourAP w})]
    (hsmul : ∀ (g : G) (w : {w : ZMod M → Bool // AvoidsNonzeroFourAP w}), (g • w).1 = g • w.1)
    {u₀ u₁ : ZMod M → Bool} (hu₀ : AvoidsNonzeroFourAP u₀) (hu₁ : AvoidsNonzeroFourAP u₁)
    (hunion : {w : ZMod M → Bool | AvoidsNonzeroFourAP w} =
      MulAction.orbit G u₀ ∪ MulAction.orbit G u₁)
    (hdisj : Disjoint (MulAction.orbit G u₀) (MulAction.orbit G u₁)) :
    Fintype.card (MulAction.orbitRel.Quotient G
      {w : ZMod M → Bool // AvoidsNonzeroFourAP w}) = 2 := by
  let w₀ : {w : ZMod M → Bool // AvoidsNonzeroFourAP w} := ⟨u₀, hu₀⟩
  let w₁ : {w : ZMod M → Bool // AvoidsNonzeroFourAP w} := ⟨u₁, hu₁⟩
  let toQuot : Bool → MulAction.orbitRel.Quotient G {w : ZMod M → Bool // AvoidsNonzeroFourAP w} :=
    fun b ↦ cond b ⟦w₁⟧ ⟦w₀⟧
  have hbij : Function.Bijective toQuot := ⟨fun b₁ b₂ hb ↦ by
    cases b₁ <;> cases b₂
    · rfl
    · obtain ⟨g, hg⟩ := Quotient.exact hb
      exact absurd ⟨g, (hsmul g w₁).symm.trans (congrArg Subtype.val hg)⟩
        (Set.disjoint_left.mp hdisj (MulAction.mem_orbit_self u₀))
    · obtain ⟨g, hg⟩ := Quotient.exact hb.symm
      exact absurd ⟨g, (hsmul g w₁).symm.trans (congrArg Subtype.val hg)⟩
        (Set.disjoint_left.mp hdisj (MulAction.mem_orbit_self u₀))
    · rfl, fun q ↦ Quotient.inductionOn' q fun w ↦ by
      have hw : w.1 ∈ {v : ZMod M → Bool | AvoidsNonzeroFourAP v} := w.2
      rw [hunion] at hw
      rcases hw with ⟨g, hg⟩ | ⟨g, hg⟩
      · refine ⟨false, ?_⟩
        have hsub : g • w₀ = w := Subtype.ext ((hsmul g w₀).trans hg)
        simp [toQuot, ← hsub]
      · refine ⟨true, ?_⟩
        have hsub : g • w₁ = w := Subtype.ext ((hsmul g w₁).trans hg)
        simp [toQuot, ← hsub]⟩
  rw [← Fintype.card_congr (Equiv.ofBijective toQuot hbij), Fintype.card_bool]

private lemma eq_of_vals_five {w v : ZMod 5 → Bool}
    (h0 : w 0 = v 0) (h1 : w 1 = v 1) (h2 : w 2 = v 2) (h3 : w 3 = v 3) (h4 : w 4 = v 4) :
    w = v := by
  ext i; fin_cases i <;> assumption

private lemma mem_prod_orbit_union_five_of_normalized {w : ZMod 5 → Bool}
    (hw : AvoidsNonzeroFourAP w) (hw0 : w 0 = false) (hw4 : w 4 = true) :
    w ∈ MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) fiveWitness ∪
      MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) fiveWitnessAlt := by
  cases hw1 : w 1
  · cases hw2 : w 2
    · have hw3 : w 3 = true := ap_force₀ hw 4 3 2 1 0 false (by decide) hw2 hw1 hw0
      exact Or.inl ⟨(DihedralGroup.r 0, 1), (eq_of_vals_five hw0 hw1 hw2 hw3 hw4).symm⟩
    · cases hw3 : w 3
      · exact Or.inr ⟨(DihedralGroup.r 0, 1), (eq_of_vals_five hw0 hw1 hw2 hw3 hw4).symm⟩
      · exact Or.inl ⟨(DihedralGroup.sr 1, Equiv.swap false true),
          (eq_of_vals_five hw0 hw1 hw2 hw3 hw4).symm⟩
  · cases hw2 : w 2
    · cases hw3 : w 3
      · exact Or.inr ⟨(DihedralGroup.r 2, 1), (eq_of_vals_five hw0 hw1 hw2 hw3 hw4).symm⟩
      · exact Or.inr ⟨(DihedralGroup.sr 1, Equiv.swap false true),
          (eq_of_vals_five hw0 hw1 hw2 hw3 hw4).symm⟩
    · have hw3 : w 3 = false := ap_force₁ hw 4 4 3 2 1 true (by decide) hw4 hw2 hw1
      exact Or.inr ⟨(DihedralGroup.r 1, Equiv.swap false true),
        (eq_of_vals_five hw0 hw1 hw2 hw3 hw4).symm⟩

private lemma exists_ne_of_avoidsNonzeroFourAP {M : ℕ} [NeZero M] {w : ZMod M → Bool}
    (hw : AvoidsNonzeroFourAP w) (h1 : (1 : ZMod M) ≠ 0) : ∃ i j : ZMod M, w i ≠ w j := by
  by_contra! hall
  exact hw 0 1 h1 ⟨hall 0 _, hall 0 _, hall 0 _⟩

/-- Every valid length-`5` word avoiding nonzero-step monochromatic `4`-APs lies in the
`(DihedralGroup 5 × Equiv.Perm Bool)`-orbit of `fiveWitness` (`BBBRR`) or `fiveWitnessAlt`
(`BBRBR`). -/
theorem setOf_avoidsNonzeroFourAP_five_eq_prod_orbit_union :
    {w : ZMod 5 → Bool | AvoidsNonzeroFourAP w} =
      MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) fiveWitness ∪
        MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) fiveWitnessAlt := by
  ext w
  rw [Set.mem_ofPred_eq, Set.mem_union, MulAction.mem_orbit_iff, MulAction.mem_orbit_iff]
  constructor
  · intro hw
    obtain ⟨g, hg0, hg4⟩ := exists_smul_zero_eq_false_and_neg_one_eq_true
      (exists_ne_of_avoidsNonzeroFourAP hw (by decide))
    have hgw : AvoidsNonzeroFourAP (g • w) := (avoidsNonzeroFourAP_prod_smul_iff g w).mpr hw
    rcases mem_prod_orbit_union_five_of_normalized hgw hg0 hg4 with hmem | hmem
    · obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp hmem
      exact Or.inl ⟨g⁻¹ * h, by rw [mul_smul, hh, inv_smul_smul]⟩
    · obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp hmem
      exact Or.inr ⟨g⁻¹ * h, by rw [mul_smul, hh, inv_smul_smul]⟩
  · rintro (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · exact (avoidsNonzeroFourAP_prod_smul_iff g fiveWitness).mpr avoidsNonzeroFourAP_fiveWitness
    · exact (avoidsNonzeroFourAP_prod_smul_iff g fiveWitnessAlt).mpr
        avoidsNonzeroFourAP_fiveWitnessAlt

/-- The `(DihedralGroup 5 × Equiv.Perm Bool)`-orbits of `fiveWitness` (`3` monochromatic adjacent
edges) and `fiveWitnessAlt` (`1` monochromatic adjacent edge) are disjoint. -/
theorem disjoint_prod_orbit_fiveWitness_fiveWitnessAlt :
    Disjoint (MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) fiveWitness)
      (MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) fiveWitnessAlt) :=
  disjoint_orbit_of_invariant adjEqCount adjEqCount_prod_smul (by decide)

/-- The set of length-`5` words avoiding nonzero-step monochromatic `4`-APs decomposes into four
`DihedralGroup 5`-orbits represented by `fiveWitness`, `swapColorWord fiveWitness`,
`fiveWitnessAlt`, and `swapColorWord fiveWitnessAlt`. -/
theorem setOf_avoidsNonzeroFourAP_five_eq_orbit_union :
    {w : ZMod 5 → Bool | AvoidsNonzeroFourAP w} =
      (MulAction.orbit (DihedralGroup 5) fiveWitness ∪
        MulAction.orbit (DihedralGroup 5) (swapColorWord fiveWitness)) ∪
      (MulAction.orbit (DihedralGroup 5) fiveWitnessAlt ∪
        MulAction.orbit (DihedralGroup 5) (swapColorWord fiveWitnessAlt)) := by
  have hsplit (v : ZMod 5 → Bool) :
      MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) v =
        MulAction.orbit (DihedralGroup 5) v ∪
          MulAction.orbit (DihedralGroup 5) (swapColorWord v) := by
    ext x
    simp only [Set.mem_union, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨g, σ⟩, rfl⟩
      rcases perm_bool_eq_one_or_swap σ with rfl | rfl
      · exact Or.inl ⟨g, rfl⟩
      · exact Or.inr ⟨g, (fst_swap_smul g v).symm⟩
    · rintro (⟨g, rfl⟩ | ⟨g, rfl⟩)
      · exact ⟨(g, 1), rfl⟩
      · exact ⟨(g, Equiv.swap false true), fst_swap_smul g v⟩
  rw [setOf_avoidsNonzeroFourAP_five_eq_prod_orbit_union, hsplit fiveWitness,
    hsplit fiveWitnessAlt]

private lemma mem_prod_stabilizer_five_of_sr {w : ZMod 5 → Bool} (hw : AvoidsNonzeroFourAP w)
    (k₀ : ZMod 5) (hfix : DihedralGroup.sr k₀ • w = w)
    (hne : ∀ k : ZMod 5, k ≠ k₀ → DihedralGroup.sr k • w ≠ w)
    (p : DihedralGroup 5 × Equiv.Perm Bool) :
    p ∈ MulAction.stabilizer (DihedralGroup 5 × Equiv.Perm Bool) w ↔
      p = 1 ∨ p = (DihedralGroup.sr k₀, 1) := by
  rw [MulAction.mem_stabilizer_iff]
  refine ⟨?_, fun h ↦ h.elim (fun hp ↦ hp ▸ one_smul _ _) (fun hp ↦ hp ▸ hfix)⟩
  rcases p with ⟨g, σ⟩; intro hg
  rcases perm_bool_eq_one_or_swap σ with rfl | rfl
  · rcases g with k | k
    · by_cases hk : k = 0
      · subst hk; exact Or.inl rfl
      · exact absurd hg (r_notMem_stabilizer_of_not_zmodIsMonoFourAP_one
          (fun i ↦ hw i 1 (by decide)) hk)
    · by_cases hk : k = k₀
      · subst hk; exact Or.inr rfl
      · exact absurd hg (hne k hk)
  · exact absurd hg (swap_smul_ne_self_of_odd ⟨2, rfl⟩ g w)

private lemma mem_prod_stabilizer_fiveWitness_iff (p : DihedralGroup 5 × Equiv.Perm Bool) :
    p ∈ MulAction.stabilizer (DihedralGroup 5 × Equiv.Perm Bool) fiveWitness ↔
      p = 1 ∨ p = (DihedralGroup.sr 3, 1) :=
  mem_prod_stabilizer_five_of_sr avoidsNonzeroFourAP_fiveWitness 3 (by ext i; fin_cases i <;> rfl)
    (fun k hk hg ↦ by
      fin_cases k <;>
        first | exact hk rfl | exact absurd (congrFun hg 0) (by decide)
              | exact absurd (congrFun hg 1) (by decide)
              | exact absurd (congrFun hg 2) (by decide)) p

private lemma mem_prod_stabilizer_fiveWitnessAlt_iff (p : DihedralGroup 5 × Equiv.Perm Bool) :
    p ∈ MulAction.stabilizer (DihedralGroup 5 × Equiv.Perm Bool) fiveWitnessAlt ↔
      p = 1 ∨ p = (DihedralGroup.sr 4, 1) :=
  mem_prod_stabilizer_five_of_sr avoidsNonzeroFourAP_fiveWitnessAlt 4
    (by ext i; fin_cases i <;> rfl) (fun k hk hg ↦ by
      fin_cases k <;>
        first | exact hk rfl | exact absurd (congrFun hg 0) (by decide)
              | exact absurd (congrFun hg 1) (by decide)) p

private lemma card_prod_orbit_of_two_elem_stabilizer {w : ZMod 5 → Bool}
    {s : DihedralGroup 5 × Equiv.Perm Bool} (hs : s ≠ 1)
    (hmem : ∀ p : DihedralGroup 5 × Equiv.Perm Bool,
      p ∈ MulAction.stabilizer (DihedralGroup 5 × Equiv.Perm Bool) w ↔ p = 1 ∨ p = s)
    [Fintype (MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) w)] :
    Fintype.card (MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) w) = 10 := by
  classical
  let eStab : Bool ≃ MulAction.stabilizer (DihedralGroup 5 × Equiv.Perm Bool) w :=
    Equiv.ofBijective
      (fun b ↦ cond b ⟨s, (hmem s).mpr (Or.inr rfl)⟩ ⟨1, (hmem 1).mpr (Or.inl rfl)⟩)
      ⟨fun b₁ b₂ hb ↦ by
        cases b₁ <;> cases b₂
        · rfl
        · exact absurd (congrArg Subtype.val hb).symm hs
        · exact absurd (congrArg Subtype.val hb) hs
        · rfl, fun ⟨p, hp⟩ ↦ (hmem p).mp hp |>.elim (fun h ↦ ⟨false, Subtype.ext h.symm⟩)
          (fun h ↦ ⟨true, Subtype.ext h.symm⟩)⟩
  have hprod : Fintype.card (MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) w) * 2 = 20 := by
    calc Fintype.card (MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) w) * 2
        = Fintype.card (MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) w) *
            Fintype.card (MulAction.stabilizer (DihedralGroup 5 × Equiv.Perm Bool) w) := by
          rw [← Fintype.card_congr eStab, Fintype.card_bool]
      _ = Fintype.card (DihedralGroup 5 × Equiv.Perm Bool) := by
          rw [← Fintype.card_prod]
          exact Fintype.card_congr (MulAction.orbitProdStabilizerEquivGroup _ w)
      _ = 20 := by
          rw [Fintype.card_prod, DihedralGroup.card]
          have hperm : Fintype.card (Equiv.Perm Bool) = 2 := by decide
          omega
  omega

/-- There are exactly `20` length-`5` words avoiding nonzero-step monochromatic `4`-APs. -/
theorem card_avoidsNonzeroFourAP_five :
    Fintype.card {w : ZMod 5 → Bool // AvoidsNonzeroFourAP w} = 20 := by
  classical
  have h1 := card_prod_orbit_of_two_elem_stabilizer (by decide) mem_prod_stabilizer_fiveWitness_iff
  have h2 := card_prod_orbit_of_two_elem_stabilizer (by decide)
    mem_prod_stabilizer_fiveWitnessAlt_iff
  calc Fintype.card {w : ZMod 5 → Bool // AvoidsNonzeroFourAP w}
      = Fintype.card ↑(MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) fiveWitness ∪
          MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) fiveWitnessAlt) :=
        Fintype.card_congr (Set.equivOfEq setOf_avoidsNonzeroFourAP_five_eq_prod_orbit_union)
    _ = Fintype.card (MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) fiveWitness ⊕
          MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) fiveWitnessAlt) :=
        Fintype.card_congr (Equiv.Set.union disjoint_prod_orbit_fiveWitness_fiveWitnessAlt)
    _ = Fintype.card (MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) fiveWitness) +
          Fintype.card (MulAction.orbit (DihedralGroup 5 × Equiv.Perm Bool) fiveWitnessAlt) :=
        Fintype.card_sum
    _ = 20 := by omega

/-- There are exactly `20` length-`5` words avoiding non-degenerate monochromatic `4`-APs. -/
theorem card_avoidsNondegFourAP_five :
    Fintype.card {w : ZMod 5 → Bool // AvoidsNondegFourAP w} = 20 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
    avoidsNondegFourAP_iff_avoidsNonzeroFourAP (by omega))]
  exact card_avoidsNonzeroFourAP_five

/-- Under `DihedralGroup 5`, the `20` valid length-`5` words avoiding nonzero-step monochromatic
`4`-APs form `4` orbits. -/
theorem card_dihedralOrbits_avoidsNonzeroFourAP_five :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 5)
      {w : ZMod 5 → Bool // AvoidsNonzeroFourAP w}) = 4 := by
  classical
  let w₀₀ : {w : ZMod 5 → Bool // AvoidsNonzeroFourAP w} :=
    ⟨fiveWitness, avoidsNonzeroFourAP_fiveWitness⟩
  let w₁₀ : {w : ZMod 5 → Bool // AvoidsNonzeroFourAP w} :=
    ⟨swapColorWord fiveWitness,
      (avoidsNonzeroFourAP_swapColorWord_iff fiveWitness).mpr avoidsNonzeroFourAP_fiveWitness⟩
  let w₀₁ : {w : ZMod 5 → Bool // AvoidsNonzeroFourAP w} :=
    ⟨fiveWitnessAlt, avoidsNonzeroFourAP_fiveWitnessAlt⟩
  let w₁₁ : {w : ZMod 5 → Bool // AvoidsNonzeroFourAP w} :=
    ⟨swapColorWord fiveWitnessAlt,
      (avoidsNonzeroFourAP_swapColorWord_iff fiveWitnessAlt).mpr avoidsNonzeroFourAP_fiveWitnessAlt⟩
  let toQuot : Bool × Bool → MulAction.orbitRel.Quotient (DihedralGroup 5)
      {w : ZMod 5 → Bool // AvoidsNonzeroFourAP w}
    | (false, false) => ⟦w₀₀⟧ | (true, false) => ⟦w₁₀⟧
    | (false, true) => ⟦w₀₁⟧ | (true, true) => ⟦w₁₁⟧
  let invMap : MulAction.orbitRel.Quotient (DihedralGroup 5)
      {w : ZMod 5 → Bool // AvoidsNonzeroFourAP w} → Bool × Bool :=
    Quotient.lift (fun w ↦ (decide (trueCount w.1 = 3), decide (adjEqCount w.1 = 1)))
      fun a b ⟨g, hg⟩ ↦ by
        have hval : g • b.1 = a.1 := congrArg Subtype.val hg
        rw [← hval, trueCount_dihedral_smul, adjEqCount_dihedral_smul]
  have hleft : Function.LeftInverse invMap toQuot := fun ⟨b₁, b₂⟩ ↦ by
    cases b₁ <;> cases b₂ <;> decide
  have hsurj : Function.Surjective toQuot := fun q ↦ Quotient.inductionOn' q fun w ↦ by
    have hw : w.1 ∈ {v : ZMod 5 → Bool | AvoidsNonzeroFourAP v} := w.2
    rw [setOf_avoidsNonzeroFourAP_five_eq_orbit_union] at hw
    rcases hw with (⟨g, hg⟩ | ⟨g, hg⟩) | (⟨g, hg⟩ | ⟨g, hg⟩)
    · exact ⟨(false, false), by have hsub : g • w₀₀ = w := Subtype.ext hg; simp [toQuot, ← hsub]⟩
    · exact ⟨(true, false), by have hsub : g • w₁₀ = w := Subtype.ext hg; simp [toQuot, ← hsub]⟩
    · exact ⟨(false, true), by have hsub : g • w₀₁ = w := Subtype.ext hg; simp [toQuot, ← hsub]⟩
    · exact ⟨(true, true), by have hsub : g • w₁₁ = w := Subtype.ext hg; simp [toQuot, ← hsub]⟩
  rw [← Fintype.card_congr (Equiv.ofBijective toQuot ⟨hleft.injective, hsurj⟩),
    Fintype.card_prod, Fintype.card_bool]

/-- Under `DihedralGroup 5`, the `20` valid length-`5` words avoiding non-degenerate monochromatic
`4`-APs form `4` orbits. -/
theorem card_dihedralOrbits_avoidsNondegFourAP_five :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 5)
      {w : ZMod 5 → Bool // AvoidsNondegFourAP w}) = 4 := by
  classical
  exact (Fintype.card_congr (orbitQuotientNondegEquivNonzero (by omega)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))).trans card_dihedralOrbits_avoidsNonzeroFourAP_five

/-- Under `DihedralGroup 5 × Equiv.Perm Bool` (`D_5 × ⟨τ⟩`), the `20` valid length-`5` words
avoiding nonzero-step monochromatic `4`-APs form `2` orbits. -/
theorem card_dihedralSwapOrbits_avoidsNonzeroFourAP_five :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 5 × Equiv.Perm Bool)
      {w : ZMod 5 → Bool // AvoidsNonzeroFourAP w}) = 2 := by
  classical
  exact card_two_orbits_of_union_disjoint (fun _ _ ↦ rfl) avoidsNonzeroFourAP_fiveWitness
    avoidsNonzeroFourAP_fiveWitnessAlt setOf_avoidsNonzeroFourAP_five_eq_prod_orbit_union
    disjoint_prod_orbit_fiveWitness_fiveWitnessAlt

/-- Under `DihedralGroup 5 × Equiv.Perm Bool` (`D_5 × ⟨τ⟩`), the `20` valid length-`5` words
avoiding non-degenerate monochromatic `4`-APs form `2` orbits. -/
theorem card_dihedralSwapOrbits_avoidsNondegFourAP_five :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 5 × Equiv.Perm Bool)
      {w : ZMod 5 → Bool // AvoidsNondegFourAP w}) = 2 := by
  classical
  exact (Fintype.card_congr (orbitQuotientNondegEquivNonzero (by omega)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))).trans card_dihedralSwapOrbits_avoidsNonzeroFourAP_five

end Papers.arxiv_2509_14595
