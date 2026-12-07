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
# Monochromatic 4-AP Avoidance and Orbit Enumeration for `p = 11`

This module formalizes the complete resolution of monochromatic `4`-term arithmetic progression
(`4`-AP) avoidance on the prime cycle `ZMod 11`, its periodic lifting to `ℤ`, mixed van der
Waerden divergence, minimal period `11`, and the `12`-leaf algebraic unit-propagation enumeration
and symmetry orbit counts, strictly inside `namespace Papers.arxiv_2509_14595`:

1. **Explicit period-`11` witnesses**: `elevenWitness` (`BBBRBBRBRRR`) and `elevenWitnessSwap`
   (`BBBRBRRBRRR`), related by `(DihedralGroup.sr 1, Equiv.swap false true)`.
2. **Global `ℤ` avoidance, mixed `4`-APs, and minimal period `11`**:
   `avoidsNonzeroFourAP_elevenWitness`, `avoidsNondegFourAP_elevenWitness`,
   `avoidsMonoFourAPNondiv_periodicColoring_elevenWitness`,
   `not_isMonoFourAP_periodicColoring_elevenWitness`,
   `avoidsMixedFourAP_periodicColoring_elevenWitness`,
   `mixedFourVanDerWaerden_eq_top_of_not_eleven_dvd`,
   `eleven_le_period_of_avoidsMonoFourAPNondiv`, and
   `isLeast_period_avoidsMonoFourAPNondiv_eleven`.
3. **Solution enumeration and symmetry orbits**: boundary normalization and `12`-leaf unit
   propagation identifying all valid words on `ZMod 11` as a single free orbit of size `44` under
   `DihedralGroup 11 × Equiv.Perm Bool` (`setOf_avoidsNonzeroFourAP_eleven_eq_prod_orbit`,
   `card_avoidsNonzeroFourAP_eleven`, `card_dihedralSwapOrbits_avoidsNonzeroFourAP_eleven`),
   decomposing into `2` disjoint free `DihedralGroup 11`-orbits represented by `elevenWitness` and
   `elevenWitnessSwap` (`stabilizer_eq_bot_of_avoidsNonzeroFourAP_eleven`,
   `setOf_avoidsNonzeroFourAP_eleven_eq_orbit_union`,
   `disjoint_orbit_elevenWitness_elevenWitnessSwap`,
   `card_dihedralOrbits_avoidsNonzeroFourAP_eleven`), together with the corresponding
   `AvoidsNondegFourAP` counts.

## Main declarations

- `elevenWitness`, `elevenWitnessSwap`, `elevenWitness_def`, `elevenWitnessSwap_def`: explicit
  length-`11` Boolean words `BBBRBBRBRRR` and `BBBRBRRBRRR`.
- `avoidsNonzeroFourAP_elevenWitness`, `avoidsNondegFourAP_elevenWitness`,
  `avoidsNonzeroFourAP_elevenWitnessSwap`, `avoidsNondegFourAP_elevenWitnessSwap`,
  `avoidsMonoFourAPNondiv_periodicColoring_elevenWitness`,
  `not_isMonoFourAP_periodicColoring_elevenWitness`,
  `avoidsMixedFourAP_periodicColoring_elevenWitness`,
  `mixedFourVanDerWaerden_eq_top_of_not_eleven_dvd`,
  `eleven_le_period_of_avoidsMonoFourAPNondiv`,
  `isLeast_period_avoidsMonoFourAPNondiv_eleven`: residue and global `ℤ` avoidance, mixed
  van der Waerden divergence, and minimal period `11`.
- `setOf_avoidsNonzeroFourAP_eleven_eq_prod_orbit`,
  `setOf_avoidsNonzeroFourAP_eleven_eq_orbit_union`,
  `disjoint_orbit_elevenWitness_elevenWitnessSwap`,
  `stabilizer_eq_bot_of_avoidsNonzeroFourAP_eleven`,
  `card_avoidsNonzeroFourAP_eleven`, `card_avoidsNondegFourAP_eleven`,
  `card_dihedralOrbits_avoidsNonzeroFourAP_eleven`,
  `card_dihedralOrbits_avoidsNondegFourAP_eleven`,
  `card_dihedralSwapOrbits_avoidsNonzeroFourAP_eleven`,
  `card_dihedralSwapOrbits_avoidsNondegFourAP_eleven`: complete enumeration (`44` words) and
  `D_{11}` / `D_{11} × ⟨τ⟩` orbit decompositions (`2` and `1` orbits).

## Source correspondence

- `\label{sec:smallprime-summary}` (`\label{tab:smallprimes}` and the explicit witnesses remark for
  `p ∈ {5, 7, 11}`): `elevenWitness`, `avoidsNonzeroFourAP_elevenWitness`,
  `avoidsNondegFourAP_elevenWitness`, `avoidsMonoFourAPNondiv_periodicColoring_elevenWitness`,
  `isLeast_period_avoidsMonoFourAPNondiv_eleven`,
  `mixedFourVanDerWaerden_eq_top_of_not_eleven_dvd`.
- `\label{sec:enum-orbits}`: `elevenWitnessSwap`,
  `setOf_avoidsNonzeroFourAP_eleven_eq_prod_orbit`,
  `setOf_avoidsNonzeroFourAP_eleven_eq_orbit_union`,
  `disjoint_orbit_elevenWitness_elevenWitnessSwap`,
  `stabilizer_eq_bot_of_avoidsNonzeroFourAP_eleven`,
  `card_avoidsNonzeroFourAP_eleven`, `card_avoidsNondegFourAP_eleven`,
  `card_dihedralOrbits_avoidsNonzeroFourAP_eleven`,
  `card_dihedralOrbits_avoidsNondegFourAP_eleven`,
  `card_dihedralSwapOrbits_avoidsNonzeroFourAP_eleven`,
  `card_dihedralSwapOrbits_avoidsNondegFourAP_eleven`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_14595

open scoped Papers.arxiv_2509_14595

/-! ### 1. Private unit-propagation and symmetry invariants -/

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

private lemma exists_ne_of_avoidsNonzeroFourAP {M : ℕ} (hM : 2 ≤ M) {w : ZMod M → Bool}
    (hw : AvoidsNonzeroFourAP w) : ∃ i j : ZMod M, w i ≠ w j := by
  have : NeZero M := ⟨by omega⟩
  by_contra! hconst
  have h1 : ((1 : ℕ) : ZMod M) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hM, ZMod.val_zero] at hv
    omega
  rw [Nat.cast_one] at h1
  exact hw 0 1 h1 ⟨hconst 0 _, hconst 0 _, hconst 0 _⟩

private lemma perm_bool_eq_one_or_swap (σ : Equiv.Perm Bool) :
    σ = 1 ∨ σ = Equiv.swap false true := by
  cases hf : σ false <;> cases ht : σ true
  · exact absurd (σ.injective (hf.trans ht.symm)) Bool.false_ne_true
  · left; ext b; cases b <;> simp [hf, ht]
  · right; ext b; cases b <;> simp [hf, ht]
  · exact absurd (σ.injective (hf.trans ht.symm)) Bool.false_ne_true

private lemma fst_one_smul {M : ℕ} (g : DihedralGroup M) (w : ZMod M → Bool) :
    ((g, (1 : Equiv.Perm Bool)) : DihedralGroup M × Equiv.Perm Bool) • w = g • w := rfl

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

/-! ### 2. Explicit witnesses and period-`11` avoidance -/

private instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The length-`11` witness word `BBBRBBRBRRR`
(`[false, false, false, true, false, false, true, false, true, true, true]`) on `ZMod 11`, with
`false` encoding blue (`B`) and `true` encoding red (`R`). -/
@[expose] def elevenWitness : ZMod 11 → Bool :=
  wordOfList [false, false, false, true, false, false, true, false, true, true, true]

/-- Definitional equality for `elevenWitness`. -/
theorem elevenWitness_def :
    elevenWitness =
      wordOfList [false, false, false, true, false, false, true, false, true, true, true] := rfl

@[simp, grind =] theorem elevenWitness_apply (i : ZMod 11) :
    elevenWitness i =
      [false, false, false, true, false, false, true, false, true, true, true].getD
        i.val false := rfl

/-- The second `DihedralGroup 11`-orbit representative `BBBRBRRBRRR`
(`[false, false, false, true, false, true, true, false, true, true, true]`) on `ZMod 11`, obtained
from `elevenWitness` by reversing and swapping colors. -/
@[expose] def elevenWitnessSwap : ZMod 11 → Bool :=
  wordOfList [false, false, false, true, false, true, true, false, true, true, true]

/-- Definitional equality for `elevenWitnessSwap`. -/
theorem elevenWitnessSwap_def :
    elevenWitnessSwap =
      wordOfList [false, false, false, true, false, true, true, false, true, true, true] := rfl

@[simp, grind =] theorem elevenWitnessSwap_apply (i : ZMod 11) :
    elevenWitnessSwap i =
      [false, false, false, true, false, true, true, false, true, true, true].getD
        i.val false := rfl

/-- Reversal `DihedralGroup.sr 1` combined with global color swap `Equiv.swap false true` carries
`elevenWitness` (`BBBRBBRBRRR`) to `elevenWitnessSwap` (`BBBRBRRBRRR`). -/
theorem sr_one_swap_smul_elevenWitness :
    ((DihedralGroup.sr 1, Equiv.swap false true) : DihedralGroup 11 × Equiv.Perm Bool) •
      elevenWitness = elevenWitnessSwap := by ext i; fin_cases i <;> rfl

/-- The length-`11` word `elevenWitness` (`BBBRBBRBRRR`) avoids monochromatic `4`-APs for every
nonzero residue step in `ZMod 11`. -/
theorem avoidsNonzeroFourAP_elevenWitness : AvoidsNonzeroFourAP elevenWitness := by decide

/-- The length-`11` word `elevenWitness` (`BBBRBBRBRRR`) avoids all non-degenerate monochromatic
residue `4`-APs in `ZMod 11`. -/
theorem avoidsNondegFourAP_elevenWitness : AvoidsNondegFourAP elevenWitness :=
  avoidsNonzeroFourAP_elevenWitness.avoidsNondegFourAP

/-- The second representative `elevenWitnessSwap` (`BBBRBRRBRRR`) avoids monochromatic `4`-APs for
every nonzero residue step in `ZMod 11`. -/
theorem avoidsNonzeroFourAP_elevenWitnessSwap : AvoidsNonzeroFourAP elevenWitnessSwap :=
  sr_one_swap_smul_elevenWitness ▸
    (avoidsNonzeroFourAP_prod_smul_iff _ elevenWitness).mpr avoidsNonzeroFourAP_elevenWitness

/-- The second representative `elevenWitnessSwap` (`BBBRBRRBRRR`) avoids all non-degenerate
monochromatic residue `4`-APs in `ZMod 11`. -/
theorem avoidsNondegFourAP_elevenWitnessSwap : AvoidsNondegFourAP elevenWitnessSwap :=
  avoidsNonzeroFourAP_elevenWitnessSwap.avoidsNondegFourAP

/-- The period-`11` integer coloring lifted from `elevenWitness` (`BBBRBBRBRRR`) avoids
monochromatic `4`-APs for every integer step not divisible by `11`. -/
theorem avoidsMonoFourAPNondiv_periodicColoring_elevenWitness :
    AvoidsMonoFourAPNondiv 11 (periodicColoring elevenWitness) :=
  (avoidsMonoFourAPNondiv_periodicColoring_iff elevenWitness).mpr
    avoidsNonzeroFourAP_elevenWitness

/-- For every starting integer `a : ℤ` and step `d : ℤ` with `¬ (11 : ℤ) ∣ d`, the progression
`(a, a + d, a + 2 * d, a + 3 * d)` is not monochromatic under `periodicColoring elevenWitness`. -/
theorem not_isMonoFourAP_periodicColoring_elevenWitness {a d : ℤ} (hd : ¬ (11 : ℤ) ∣ d) :
    ¬ IsMonoFourAP (periodicColoring elevenWitness) a d :=
  avoidsMonoFourAPNondiv_periodicColoring_elevenWitness a d hd

/-- For any positive step sets `D_R, D_B ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 11 ∣ d}`, the period-`11` coloring
`periodicColoring elevenWitness` avoids red `4`-APs with steps in `D_R` and blue `4`-APs with steps
in `D_B`. -/
theorem avoidsMixedFourAP_periodicColoring_elevenWitness {D_R D_B : Set ℕ}
    (hR : D_R ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 11 ∣ d}) (hB : D_B ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 11 ∣ d}) :
    AvoidsMixedFourAP D_R D_B (periodicColoring elevenWitness) :=
  avoidsMonoFourAPNondiv_periodicColoring_elevenWitness.avoidsMixedFourAP
    (fun _ hd _ ↦ (hR hd).2) (fun _ hd _ ↦ (hB hd).2)

/-- Every positive integer period `T ≥ 1` of a `2`-coloring `c : ℤ → Bool` avoiding monochromatic
`4`-APs of all steps not divisible by `11` satisfies `11 ≤ T`. -/
theorem eleven_le_period_of_avoidsMonoFourAPNondiv {T : ℕ} (hT : 1 ≤ T) {c : ℤ → Bool}
    (hper : Function.Periodic c (T : ℤ)) (hc : AvoidsMonoFourAPNondiv 11 c) :
    11 ≤ T :=
  prime_le_period_of_avoidsMonoFourAPNondiv (by decide) hT hper hc

/-- The minimal positive period among periodic `2`-colorings of `ℤ` avoiding monochromatic `4`-APs
for all steps not divisible by `11` is `11`. -/
theorem isLeast_period_avoidsMonoFourAPNondiv_eleven :
    IsLeast {T : ℕ | 1 ≤ T ∧
      ∃ c : ℤ → Bool, Function.Periodic c (T : ℤ) ∧ AvoidsMonoFourAPNondiv 11 c} 11 := by
  refine ⟨⟨by omega, periodicColoring elevenWitness,
    periodic_periodicColoring elevenWitness,
    avoidsMonoFourAPNondiv_periodicColoring_elevenWitness⟩, ?_⟩
  rintro T ⟨hT, c, hper, hc⟩
  exact eleven_le_period_of_avoidsMonoFourAPNondiv hT hper hc

/-- For any positive step sets `D_R, D_B ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 11 ∣ d}`, the mixed `2`-color
`4`-term van der Waerden quantity `mixedFourVanDerWaerden D_R D_B` equals `⊤`. -/
theorem mixedFourVanDerWaerden_eq_top_of_not_eleven_dvd {D_R D_B : Set ℕ}
    (hR : D_R ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 11 ∣ d}) (hB : D_B ⊆ {d : ℕ | 1 ≤ d ∧ ¬ 11 ∣ d}) :
    mixedFourVanDerWaerden D_R D_B = ⊤ :=
  (mixedFourVanDerWaerden_eq_top_iff D_R D_B).mpr
    ⟨periodicColoring elevenWitness,
      avoidsMixedFourAP_periodicColoring_elevenWitness hR hB⟩

/-! ### 3. Algebraic `12`-leaf enumeration and symmetry orbits -/

private lemma mem_orbit_eleven {w : ZMod 11 → Bool}
    (g : DihedralGroup 11 × Equiv.Perm Bool)
    (h0 : w 0 = (g • elevenWitness) 0) (h1 : w 1 = (g • elevenWitness) 1)
    (h2 : w 2 = (g • elevenWitness) 2) (h3 : w 3 = (g • elevenWitness) 3)
    (h4 : w 4 = (g • elevenWitness) 4) (h5 : w 5 = (g • elevenWitness) 5)
    (h6 : w 6 = (g • elevenWitness) 6) (h7 : w 7 = (g • elevenWitness) 7)
    (h8 : w 8 = (g • elevenWitness) 8) (h9 : w 9 = (g • elevenWitness) 9)
    (h10 : w 10 = (g • elevenWitness) 10) :
    w ∈ MulAction.orbit (DihedralGroup 11 × Equiv.Perm Bool) elevenWitness :=
  ⟨g, by ext i; fin_cases i <;> exact (by assumption : w _ = _).symm⟩

private lemma mem_prod_orbit_elevenWitness_of_normalized {w : ZMod 11 → Bool}
    (hw : AvoidsNonzeroFourAP w) (hw0 : w 0 = false) (hw10 : w 10 = true) :
    w ∈ MulAction.orbit (DihedralGroup 11 × Equiv.Perm Bool) elevenWitness := by
  let τ := Equiv.swap false true
  cases hw1 : w 1
  · cases hw2 : w 2
    · have hw3 : w 3 = true := ap_force₀ hw 10 3 2 1 0 false (by decide) hw2 hw1 hw0
      cases hw4 : w 4
      · have hw9 : w 9 = true := ap_force₀ hw 2 9 0 2 4 false (by decide) hw0 hw2 hw4
        have hw8 : w 8 = true := ap_force₁ hw 7 1 8 4 0 false (by decide) hw1 hw4 hw0
        have hw7 : w 7 = false := ap_force₀ hw 1 7 8 9 10 true (by decide) hw8 hw9 hw10
        have hw6 : w 6 = true := ap_force₀ hw 6 6 1 7 2 false (by decide) hw1 hw7 hw2
        cases hw5 : w 5
        · exact mem_orbit_eleven (.r 0, 1) hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10
        · exact mem_orbit_eleven (.sr 1, τ) hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10
      · have hw9 : w 9 = false := ap_force₁ hw 6 3 9 4 10 true (by decide) hw3 hw4 hw10
        have hw7 : w 7 = true := ap_force₀ hw 2 7 9 0 2 false (by decide) hw9 hw0 hw2
        have hw6 : w 6 = false := ap_force₀ hw 4 6 10 3 7 true (by decide) hw10 hw3 hw7
        have hw5 : w 5 = true := ap_force₀ hw 4 5 9 2 6 false (by decide) hw9 hw2 hw6
        cases hw8 : w 8
        · exact mem_orbit_eleven (.sr 9, 1) hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10
        · exact mem_orbit_eleven (.r 3, τ) hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10
    · cases hw4 : w 4
      · have hw8 : w 8 = true := ap_force₁ hw 7 1 8 4 0 false (by decide) hw1 hw4 hw0
        have hw5 : w 5 = false := ap_force₁ hw 8 8 5 2 10 true (by decide) hw8 hw2 hw10
        have hw6 : w 6 = true := ap_force₁ hw 5 1 6 0 5 false (by decide) hw1 hw0 hw5
        have hw9 : w 9 = false := ap_force₀ hw 4 9 2 6 10 true (by decide) hw2 hw6 hw10
        have hw7 : w 7 = true := ap_force₁ hw 2 5 7 9 0 false (by decide) hw5 hw9 hw0
        have hw3 : w 3 = false := ap_force₀ hw 5 3 8 2 7 true (by decide) hw8 hw2 hw7
        exact mem_orbit_eleven (.sr 6, 1) hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10
      · have hw7 : w 7 = false := ap_force₁ hw 3 4 7 10 2 true (by decide) hw4 hw10 hw2
        have hw6 : w 6 = true := ap_force₁ hw 6 0 6 1 7 false (by decide) hw0 hw1 hw7
        have hw9 : w 9 = false := ap_force₀ hw 4 9 2 6 10 true (by decide) hw2 hw6 hw10
        have hw5 : w 5 = true := ap_force₀ hw 2 5 7 9 0 false (by decide) hw7 hw9 hw0
        have hw3 : w 3 = false := ap_force₀ hw 1 3 4 5 6 true (by decide) hw4 hw5 hw6
        have hw8 : w 8 = false := ap_force₀ hw 8 8 5 2 10 true (by decide) hw5 hw2 hw10
        exact mem_orbit_eleven (.r 7, 1) hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10
  · cases hw2 : w 2
    · cases hw4 : w 4
      · have hw9 : w 9 = true := ap_force₀ hw 2 9 0 2 4 false (by decide) hw0 hw2 hw4
        have hw6 : w 6 = true := ap_force₀ hw 9 6 4 2 0 false (by decide) hw4 hw2 hw0
        have hw8 : w 8 = false := ap_force₁ hw 2 6 8 10 1 true (by decide) hw6 hw10 hw1
        have hw3 : w 3 = false := ap_force₀ hw 3 3 6 9 1 true (by decide) hw6 hw9 hw1
        have hw5 : w 5 = true := ap_force₀ hw 3 5 8 0 3 false (by decide) hw8 hw0 hw3
        have hw7 : w 7 = true := ap_force₀ hw 4 7 0 4 8 false (by decide) hw0 hw4 hw8
        exact mem_orbit_eleven (.r 5, τ) hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10
      · have hw7 : w 7 = false := ap_force₁ hw 8 10 7 4 1 true (by decide) hw10 hw4 hw1
        have hw9 : w 9 = true := ap_force₁ hw 2 7 9 0 2 false (by decide) hw7 hw0 hw2
        have hw6 : w 6 = false := ap_force₀ hw 3 6 9 1 4 true (by decide) hw9 hw1 hw4
        have hw5 : w 5 = false := ap_force₀ hw 5 5 10 4 9 true (by decide) hw10 hw4 hw9
        have hw3 : w 3 = false := ap_force₀ hw 6 3 9 4 10 true (by decide) hw9 hw4 hw10
        have hw8 : w 8 = true := ap_force₀ hw 3 8 0 3 6 false (by decide) hw0 hw3 hw6
        exact mem_orbit_eleven (.sr 4, 1) hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10
    · cases hw3 : w 3
      · cases hw5 : w 5
        · have hw8 : w 8 = true := ap_force₁ hw 3 5 8 0 3 false (by decide) hw5 hw0 hw3
          have hw6 : w 6 = false := ap_force₀ hw 2 6 8 10 1 true (by decide) hw8 hw10 hw1
          have hw4 : w 4 = true := ap_force₁ hw 1 3 4 5 6 false (by decide) hw3 hw5 hw6
          have hw7 : w 7 = false := ap_force₁ hw 3 4 7 10 2 true (by decide) hw4 hw10 hw2
          have hw9 : w 9 = true := ap_force₀ hw 8 9 6 3 0 false (by decide) hw6 hw3 hw0
          exact mem_orbit_eleven (.r 8, τ) hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10
        · have hw7 : w 7 = false := ap_force₀ hw 3 7 10 2 5 true (by decide) hw10 hw2 hw5
          have hw4 : w 4 = true := ap_force₀ hw 7 4 0 7 3 false (by decide) hw0 hw7 hw3
          have hw8 : w 8 = false := ap_force₁ hw 4 4 8 1 5 true (by decide) hw4 hw1 hw5
          have hw9 : w 9 = false := ap_force₀ hw 6 9 4 10 5 true (by decide) hw4 hw10 hw5
          have hw6 : w 6 = true := ap_force₀ hw 1 6 7 8 9 false (by decide) hw7 hw8 hw9
          exact mem_orbit_eleven (.sr 5, τ) hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10
      · have hw8 : w 8 = false := ap_force₀ hw 2 8 10 1 3 true (by decide) hw10 hw1 hw3
        have hw6 : w 6 = false := ap_force₁ hw 4 2 6 10 3 true (by decide) hw2 hw10 hw3
        have hw5 : w 5 = false := ap_force₀ hw 9 5 3 1 10 true (by decide) hw3 hw1 hw10
        have hw4 : w 4 = false := ap_force₀ hw 10 4 3 2 1 true (by decide) hw3 hw2 hw1
        have hw7 : w 7 = true := ap_force₀ hw 4 7 0 4 8 false (by decide) hw0 hw4 hw8
        cases hw9 : w 9
        · exact mem_orbit_eleven (.r 4, 1) hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10
        · exact mem_orbit_eleven (.sr 8, τ) hw0 hw1 hw2 hw3 hw4 hw5 hw6 hw7 hw8 hw9 hw10

/-- The set of length-`11` words avoiding nonzero-step monochromatic `4`-APs forms a single orbit
under `DihedralGroup 11 × Equiv.Perm Bool`, generated by `elevenWitness`. -/
theorem setOf_avoidsNonzeroFourAP_eleven_eq_prod_orbit :
    {w : ZMod 11 → Bool | AvoidsNonzeroFourAP w} =
      MulAction.orbit (DihedralGroup 11 × Equiv.Perm Bool) elevenWitness := by
  ext w
  rw [Set.mem_ofPred_eq, MulAction.mem_orbit_iff]
  constructor
  · intro hw
    obtain ⟨g, hg0, hg10⟩ := exists_smul_zero_eq_false_and_neg_one_eq_true
      (exists_ne_of_avoidsNonzeroFourAP (by omega) hw)
    have hgw : AvoidsNonzeroFourAP (g • w) := (avoidsNonzeroFourAP_prod_smul_iff g w).mpr hw
    obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.mp
      (mem_prod_orbit_elevenWitness_of_normalized hgw hg0 hg10)
    exact ⟨g⁻¹ * h, by rw [mul_smul, hh, inv_smul_smul]⟩
  · rintro ⟨g, rfl⟩
    exact (avoidsNonzeroFourAP_prod_smul_iff g elevenWitness).mpr avoidsNonzeroFourAP_elevenWitness

/-- The set of length-`11` words avoiding nonzero-step monochromatic `4`-APs decomposes into the
union of the `DihedralGroup 11`-orbits of `elevenWitness` (`BBBRBBRBRRR`) and `elevenWitnessSwap`
(`BBBRBRRBRRR`). -/
theorem setOf_avoidsNonzeroFourAP_eleven_eq_orbit_union :
    {w : ZMod 11 → Bool | AvoidsNonzeroFourAP w} =
      MulAction.orbit (DihedralGroup 11) elevenWitness ∪
        MulAction.orbit (DihedralGroup 11) elevenWitnessSwap := by
  rw [setOf_avoidsNonzeroFourAP_eleven_eq_prod_orbit]
  ext w
  simp only [Set.mem_union, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, σ⟩, rfl⟩
    rcases perm_bool_eq_one_or_swap σ with rfl | rfl
    · exact Or.inl ⟨g, rfl⟩
    · refine Or.inr ⟨g * DihedralGroup.sr 1, ?_⟩
      rw [← sr_one_swap_smul_elevenWitness, ← fst_one_smul, ← mul_smul]
      have hmul : ((g * DihedralGroup.sr 1, (1 : Equiv.Perm Bool)) :
          DihedralGroup 11 × Equiv.Perm Bool) *
          (DihedralGroup.sr 1, Equiv.swap false true) = (g, Equiv.swap false true) := by
        ext1 <;> simp [mul_assoc]
      rw [hmul]
  · rintro (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · exact ⟨(g, 1), rfl⟩
    · refine ⟨(g, 1) * (DihedralGroup.sr 1, Equiv.swap false true), ?_⟩
      rw [mul_smul, sr_one_swap_smul_elevenWitness, fst_one_smul]

/-- The `DihedralGroup 11`-orbits of `elevenWitness` (`5` reds) and `elevenWitnessSwap` (`6` reds)
are disjoint. -/
theorem disjoint_orbit_elevenWitness_elevenWitnessSwap :
    Disjoint (MulAction.orbit (DihedralGroup 11) elevenWitness)
      (MulAction.orbit (DihedralGroup 11) elevenWitnessSwap) :=
  disjoint_orbit_of_invariant trueCount trueCount_dihedral_smul (by decide)

private lemma stabilizer_elevenWitness_eq_bot :
    MulAction.stabilizer (DihedralGroup 11) elevenWitness = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rcases g with k | k
  · by_cases hk : k = 0
    · rw [hk, DihedralGroup.r_zero]; exact Subgroup.one_mem ⊥
    · exact absurd hg (r_notMem_stabilizer_of_not_zmodIsMonoFourAP_one
        (fun i ↦ avoidsNonzeroFourAP_elevenWitness i 1 (by decide)) hk)
  · rw [MulAction.mem_stabilizer_iff] at hg
    exfalso
    fin_cases k <;>
      first | exact absurd (congrFun hg 0) (by decide)
            | exact absurd (congrFun hg 1) (by decide)
            | exact absurd (congrFun hg 2) (by decide)
            | exact absurd (congrFun hg 4) (by decide)

private lemma prod_stabilizer_elevenWitness_eq_bot :
    MulAction.stabilizer (DihedralGroup 11 × Equiv.Perm Bool) elevenWitness = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨g, σ⟩ hg; rw [MulAction.mem_stabilizer_iff] at hg
  rcases perm_bool_eq_one_or_swap σ with rfl | rfl
  · have hg' : g ∈ MulAction.stabilizer (DihedralGroup 11) elevenWitness := hg
    rw [stabilizer_elevenWitness_eq_bot, Subgroup.mem_bot] at hg'
    exact hg' ▸ Subgroup.one_mem ⊥
  · exact absurd hg (swap_smul_ne_self_of_odd ⟨5, rfl⟩ g elevenWitness)

/-- Every length-`11` word avoiding nonzero-step monochromatic `4`-APs has trivial stabilizer in
`DihedralGroup 11` (the dihedral action on valid length-`11` words is free). -/
theorem stabilizer_eq_bot_of_avoidsNonzeroFourAP_eleven {w : ZMod 11 → Bool}
    (hw : AvoidsNonzeroFourAP w) :
    MulAction.stabilizer (DihedralGroup 11) w = ⊥ := by
  have hmem : w ∈ {v : ZMod 11 → Bool | AvoidsNonzeroFourAP v} := hw
  rw [setOf_avoidsNonzeroFourAP_eleven_eq_prod_orbit, MulAction.mem_orbit_iff] at hmem
  obtain ⟨p, rfl⟩ := hmem
  rw [eq_bot_iff]; intro g hg; rw [MulAction.mem_stabilizer_iff] at hg
  have hconj : p⁻¹ * (g, (1 : Equiv.Perm Bool)) * p ∈
      MulAction.stabilizer (DihedralGroup 11 × Equiv.Perm Bool) elevenWitness := by
    rw [MulAction.mem_stabilizer_iff, mul_assoc, mul_smul, inv_smul_eq_iff, mul_smul]; exact hg
  rw [prod_stabilizer_elevenWitness_eq_bot, Subgroup.mem_bot] at hconj
  have hg1 : ((g, (1 : Equiv.Perm Bool)) : DihedralGroup 11 × Equiv.Perm Bool) = 1 := by
    calc ((g, (1 : Equiv.Perm Bool)) : DihedralGroup 11 × Equiv.Perm Bool)
        = p * (p⁻¹ * (g, 1) * p) * p⁻¹ := by simp [mul_assoc]
      _ = 1 := by rw [hconj]; simp
  exact Subgroup.mem_bot.mpr (congrArg Prod.fst hg1)

/-- There are exactly `44` length-`11` words avoiding nonzero-step monochromatic `4`-APs. -/
theorem card_avoidsNonzeroFourAP_eleven :
    Fintype.card {w : ZMod 11 → Bool // AvoidsNonzeroFourAP w} = 44 := by
  classical
  have huniq : Unique (MulAction.stabilizer (DihedralGroup 11 × Equiv.Perm Bool) elevenWitness) :=
    ⟨⟨1⟩, fun ⟨g, hg⟩ ↦ Subtype.ext
      (by rwa [prod_stabilizer_elevenWitness_eq_bot, Subgroup.mem_bot] at hg)⟩
  calc Fintype.card {w : ZMod 11 → Bool // AvoidsNonzeroFourAP w}
      = Fintype.card (MulAction.orbit (DihedralGroup 11 × Equiv.Perm Bool) elevenWitness) :=
        Fintype.card_congr (Set.equivOfEq setOf_avoidsNonzeroFourAP_eleven_eq_prod_orbit)
    _ = Fintype.card (MulAction.orbit (DihedralGroup 11 × Equiv.Perm Bool) elevenWitness ×
          MulAction.stabilizer (DihedralGroup 11 × Equiv.Perm Bool) elevenWitness) :=
        (Fintype.card_congr (Equiv.prodUnique _ _)).symm
    _ = Fintype.card (DihedralGroup 11 × Equiv.Perm Bool) :=
        Fintype.card_congr (MulAction.orbitProdStabilizerEquivGroup _ elevenWitness)
    _ = 44 := by
        rw [Fintype.card_prod, DihedralGroup.card]
        have hperm : Fintype.card (Equiv.Perm Bool) = 2 := by decide
        omega

/-- There are exactly `44` length-`11` words avoiding non-degenerate monochromatic `4`-APs. -/
theorem card_avoidsNondegFourAP_eleven :
    Fintype.card {w : ZMod 11 → Bool // AvoidsNondegFourAP w} = 44 :=
  (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
    avoidsNondegFourAP_iff_avoidsNonzeroFourAP (by omega))).trans card_avoidsNonzeroFourAP_eleven

/-- Under `DihedralGroup 11`, the `44` valid length-`11` words avoiding nonzero-step monochromatic
`4`-APs form `2` orbits. -/
theorem card_dihedralOrbits_avoidsNonzeroFourAP_eleven :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 11)
      {w : ZMod 11 → Bool // AvoidsNonzeroFourAP w}) = 2 :=
  card_two_orbits_of_union_disjoint (fun _ _ ↦ rfl) avoidsNonzeroFourAP_elevenWitness
    avoidsNonzeroFourAP_elevenWitnessSwap setOf_avoidsNonzeroFourAP_eleven_eq_orbit_union
    disjoint_orbit_elevenWitness_elevenWitnessSwap

/-- Under `DihedralGroup 11`, the `44` valid length-`11` words avoiding non-degenerate monochromatic
`4`-APs form `2` orbits. -/
theorem card_dihedralOrbits_avoidsNondegFourAP_eleven :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 11)
      {w : ZMod 11 → Bool // AvoidsNondegFourAP w}) = 2 :=
  (Fintype.card_congr (orbitQuotientNondegEquivNonzero (by omega)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))).trans card_dihedralOrbits_avoidsNonzeroFourAP_eleven

/-- Under `DihedralGroup 11 × Equiv.Perm Bool` (`D_{11} × ⟨τ⟩`), the `44` valid length-`11` words
avoiding nonzero-step monochromatic `4`-APs form a single orbit. -/
theorem card_dihedralSwapOrbits_avoidsNonzeroFourAP_eleven :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 11 × Equiv.Perm Bool)
      {w : ZMod 11 → Bool // AvoidsNonzeroFourAP w}) = 1 := by
  rw [Fintype.card_eq_one_iff]
  let w₀ : {w : ZMod 11 → Bool // AvoidsNonzeroFourAP w} :=
    ⟨elevenWitness, avoidsNonzeroFourAP_elevenWitness⟩
  refine ⟨⟦w₀⟧, fun q ↦ Quotient.inductionOn' q fun w ↦ ?_⟩
  have hw : w.1 ∈ {v : ZMod 11 → Bool | AvoidsNonzeroFourAP v} := w.2
  rw [setOf_avoidsNonzeroFourAP_eleven_eq_prod_orbit, MulAction.mem_orbit_iff] at hw
  obtain ⟨g, hg⟩ := hw
  have hsub : g • w₀ = w := Subtype.ext hg
  rw [← hsub]
  exact MulAction.orbitRel.Quotient.quotient_smul_eq

/-- Under `DihedralGroup 11 × Equiv.Perm Bool` (`D_{11} × ⟨τ⟩`), the `44` valid length-`11` words
avoiding non-degenerate monochromatic `4`-APs form a single orbit. -/
theorem card_dihedralSwapOrbits_avoidsNondegFourAP_eleven :
    Fintype.card (MulAction.orbitRel.Quotient (DihedralGroup 11 × Equiv.Perm Bool)
      {w : ZMod 11 → Bool // AvoidsNondegFourAP w}) = 1 :=
  (Fintype.card_congr (orbitQuotientNondegEquivNonzero (by omega)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))).trans card_dihedralSwapOrbits_avoidsNonzeroFourAP_eleven

end Papers.arxiv_2509_14595
