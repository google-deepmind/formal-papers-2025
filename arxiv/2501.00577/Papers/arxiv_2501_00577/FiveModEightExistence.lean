module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natália Bátorová, Stevan Gajović,
   "Arithmetic-geometric mean sequences over finite fields $\mathbb{F}_q$, where
   $q\equiv5\pmod{8}$", arXiv:2501.00577, https://arxiv.org/abs/2501.00577v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2501_00577.Defs
public import Papers.arxiv_2501_00577.SumOfPowers

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Existence of Nontrivial AGM Components, Vertex Counts, Examples, and the $1 \pmod 8$ Challenge

This module formalizes the existence, vertex-counting, and small-field classification results of
Section 5 and the three-step quadratic-character analysis of Section 6 from Natália Bátorová and
Stevan Gajović, *Arithmetic-geometric mean sequences over finite fields $\mathbb{F}_q$, where
$q \equiv 5 \pmod{8}$* (`arXiv:2501.00577v2`), under standard Lean axioms.

## Main declarations

* `IsNontrivialAgmComponent`, `isNontrivialAgmComponent_iff_one_lt_ncard`,
  `exists_nontrivialAgmComponent_of_ge_twenty_nine`,
  `not_isNontrivialAgmComponent_of_lt_twenty_nine`: nontrivial AGM connected components, existence
  for $q \ge 29$, and sharpness for $q < 29$.
* `exists_square_cycle_zmod_twenty_nine`, `exists_square_cycle_zmod_thirty_seven`,
  `exists_square_cycle_zmod_fifty_three`, `exists_square_cycle_zmod_sixty_one`,
  `exists_all_squares_nontrivialAgmComponent`: explicit square-vertex cycles over
  $\mathbb{F}_{29}, \mathbb{F}_{37}, \mathbb{F}_{53}, \mathbb{F}_{61}$ and nontrivial all-squares
  components for all $|F| \equiv 5 \pmod 8$, $|F| \ge 29$.
* `equivUnitsProdVertsWithFstOne`, `card_agmVertex_of_mod_eight_eq_five`: `Fˣ`-scaling
  decomposition and vertex count $(q - 1)(q - 5) / 2$.
* `card_agmVertex_zmod_five`, `numAgmComponents_zmod_five`, `vertsWithFstOne_zmod_thirteen`,
  `not_agmDigraph_adj_zmod_thirteen`, `agmDigraph_zmod_thirteen_eq_bot`,
  `card_agmVertex_zmod_thirteen`, `numAgmComponents_zmod_thirteen`,
  `card_agmVertex_zmod_twenty_nine`, `numDirectedCycles_zmod_twenty_nine_twenty_eight`,
  `numDirectedCycles_zmod_twenty_nine_seven`, `numDirectedCycles_zmod_twenty_nine_eq_zero_of_ne`,
  `numAgmComponents_zmod_twenty_nine`: worked analyses for $q = 5, 13, 29$.
* `exists_isPrimitiveRoot_eight_of_mod_eight_eq_one`,
  `not_isSquare_isPrimitiveRoot_eight_of_mod_sixteen_eq_nine`,
  `quadCharHom_isPrimitiveRoot_eight_of_mod_sixteen_eq_nine`, `quadCharHom_next_agm_fst_eq`,
  `quadCharHom_three_step_branch_prod`, `exists_three_step_square_geom_prod_zmod_seventy_three`:
  Section 6 analysis for $q \equiv 1 \pmod 8$, $q \equiv 9 \pmod{16}$, and $q = 73$.

## Source correspondence

* Section 5 (`\ref{chap5mod8}`, lines 525–601): Theorem 5.9,
  line 544 sharpness, Corollary 5.11, Theorem 5.12, and Examples 5.13–5.15 (`q = 5, 13, 29`,
  Figure 3).
* Section 6 (`\label{sec-challenge}`, lines 629–642): primitive eighth roots, quadratic-character
  identities $\phi_q(a_5) = \phi_q(a_7) = \phi_q(a_2)$ and
  $\phi_q(a_5 b_4 a_7 b_5) = \phi_q(b_4 b_5)$, and failure of
  $b_4 b_5 \in \zeta_8 (\mathbb{F}_q^\times)^2$ over $\mathbb{F}_{73}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00577

scoped instance instFactPrimeThirteenAgm : Fact (Nat.Prime 13) := ⟨by decide⟩
scoped instance instFactPrimeTwentyNineAgm : Fact (Nat.Prime 29) := ⟨by decide⟩
scoped instance instFactPrimeThirtySevenAgm : Fact (Nat.Prime 37) := ⟨by decide⟩
scoped instance instFactPrimeFiftyThreeAgm : Fact (Nat.Prime 53) := ⟨by decide⟩
scoped instance instFactPrimeSixtyOneAgm : Fact (Nat.Prime 61) := ⟨by decide⟩
scoped instance instFactPrimeSeventyThreeAgm : Fact (Nat.Prime 73) := ⟨by decide⟩

/-! ### Arithmetic, scaling, and finite-field helpers -/

private lemma odd_card_of_mod_eight_eq_five {F : Type*} [Fintype F]
    (hq : Fintype.card F % 8 = 5) : Odd (Fintype.card F) :=
  ⟨Fintype.card F / 2, by omega⟩

private lemma isSquare_iff_eq_zero_or_pow_div_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) (a : F) :
    IsSquare a ↔ a = 0 ∨ a ^ (Fintype.card F / 2) = 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [IsSquare.zero]
  · simp [ha, FiniteField.isSquare_iff hchar ha]

private lemma orderOf_mk0_eq {F : Type*} [Field F] {a : F} (ha : a ≠ 0) {n : ℕ} (hn : 0 < n)
    (hpow : a ^ n = 1) (hmin : ∀ m ∈ Finset.Ico 1 n, a ^ m ≠ 1) :
    orderOf (Units.mk0 a ha) = n := by
  rw [orderOf_eq_iff hn]
  refine ⟨Units.ext (by simpa using hpow), fun m hmn hm0 h => ?_⟩
  exact hmin m (Finset.mem_Ico.mpr ⟨hm0, hmn⟩) (by simpa using congrArg Units.val h)

private lemma agmScaleAut_one {F : Type*} [Field F] (v : AgmVertex F) :
    agmScaleAut (1 : Fˣ) v = v := by ext <;> simp

private lemma agmScaleAut_mul {F : Type*} [Field F] (α β : Fˣ) (v : AgmVertex F) :
    agmScaleAut (α * β) v = agmScaleAut α (agmScaleAut β v) := by ext <;> simp [mul_assoc]

private lemma agmDigraph_adj_of_mul_two {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {u v : AgmVertex F} (hf : 2 * v.fst = u.fst + u.snd) (hs : v.snd ^ 2 = u.fst * u.snd) :
    (agmDigraph F).Adj u v := by
  rw [agmDigraph_adj]
  exact ⟨by field_simp [h2]; linear_combination hf, hs⟩

private lemma ne_prime_pow_of_two_prime_factors {p r n q₁ q₂ : ℕ} (hp : p.Prime)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) (h₁ : q₁ ∣ n) (h₂ : q₂ ∣ n) :
    p ^ r ≠ n := fun h =>
  hne (((Nat.prime_dvd_prime_iff_eq hq₁ hp).mp (hq₁.dvd_of_dvd_pow (h ▸ h₁))).trans
    ((Nat.prime_dvd_prime_iff_eq hq₂ hp).mp (hq₂.dvd_of_dvd_pow (h ▸ h₂))).symm)

private lemma not_isSquare_generator {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) :
    ¬IsSquare (g : F) := by
  classical
  intro hsq
  obtain ⟨h, hh⟩ := (isQuadraticResidue_iff_isSquare_units g).mp hsq
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨m, hm⟩ := hq
  have hpow1 : g ^ m = 1 := by
    calc
      g ^ m = (h * h) ^ m := by rw [hh]
      _ = h ^ (2 * m) := by rw [← sq, ← pow_mul]
      _ = h ^ Fintype.card Fˣ := by congr 1; rw [Fintype.card_units]; omega
      _ = 1 := pow_card_eq_one
  have hle : orderOf g ≤ m := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hpow1)
  omega

/-! ### Nontrivial connected components and existence for $q \ge 29$ -/

/-- A connected component `K` of `agmUnderlyingGraph F` is *nontrivial* if it contains a directed
edge of `agmDigraph F`. -/
def IsNontrivialAgmComponent {F : Type*} [Field F]
    (K : (agmUnderlyingGraph F).ConnectedComponent) : Prop :=
  ∃ u v : AgmVertex F, u ∈ K ∧ (agmDigraph F).Adj u v

theorem isNontrivialAgmComponent_def {F : Type*} [Field F]
    (K : (agmUnderlyingGraph F).ConnectedComponent) :
    IsNontrivialAgmComponent K = ∃ u v : AgmVertex F, u ∈ K ∧ (agmDigraph F).Adj u v := by rfl

@[simp, grind =] theorem isNontrivialAgmComponent_iff {F : Type*} [Field F]
    (K : (agmUnderlyingGraph F).ConnectedComponent) :
    IsNontrivialAgmComponent K ↔ ∃ u v : AgmVertex F, u ∈ K ∧ (agmDigraph F).Adj u v := by rfl

/-- Over any field of characteristic different from `2`, a connected component of
`agmUnderlyingGraph F` is nontrivial if and only if it contains an undirected edge. -/
theorem isNontrivialAgmComponent_iff_underlyingAdj {F : Type*} [Field F] (hchar : ringChar F ≠ 2)
    (K : (agmUnderlyingGraph F).ConnectedComponent) :
    IsNontrivialAgmComponent K ↔ ∃ u v : AgmVertex F, u ∈ K ∧ (agmUnderlyingGraph F).Adj u v := by
  rw [isNontrivialAgmComponent_iff]
  refine ⟨fun ⟨u, v, hu, huv⟩ => ⟨u, v, hu, (agmUnderlyingGraph_adj hchar u v).mpr (Or.inl huv)⟩,
    ?_⟩
  rintro ⟨u, v, hu, huv⟩
  have hv : v ∈ K := K.mem_supp_of_adj_mem_supp hu huv
  exact ((agmUnderlyingGraph_adj hchar u v).mp huv).elim
    (fun h => ⟨u, v, hu, h⟩) (fun h => ⟨v, u, hv, h⟩)

/-- Over a finite field of odd cardinality, a connected component `K` of `agmUnderlyingGraph F` is
nontrivial if and only if `(K : Set (AgmVertex F))` has strictly more than one vertex. -/
theorem isNontrivialAgmComponent_iff_one_lt_ncard {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) (K : (agmUnderlyingGraph F).ConnectedComponent) :
    IsNontrivialAgmComponent K ↔ 1 < (K : Set (AgmVertex F)).ncard := by
  rw [isNontrivialAgmComponent_iff_underlyingAdj (ringChar_ne_two_of_odd_card hq),
    Set.one_lt_ncard_iff]
  refine ⟨fun ⟨u, v, hu, huv⟩ => ⟨u, v, hu, K.mem_supp_of_adj_mem_supp hu huv, huv.ne⟩, ?_⟩
  rintro ⟨u, w, hu, hw, huw⟩
  obtain ⟨v, huv⟩ := (K.reachable_of_mem_supp hu hw).nonempty_neighborSet_left huw
  exact ⟨u, v, hu, huv⟩

private lemma exists_nontrivialAgmComponent_of_hasParent {F : Type*} [Field F] {v : AgmVertex F}
    (hv : HasParent (agmDigraph F) v) :
    ∃ K : (agmUnderlyingGraph F).ConnectedComponent, IsNontrivialAgmComponent K := by
  obtain ⟨u, huv⟩ := (hasParent_iff (agmDigraph F) v).mp hv
  exact ⟨(agmUnderlyingGraph F).connectedComponentMk u,
    (isNontrivialAgmComponent_iff _).mpr
      ⟨u, v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem, huv⟩⟩

private lemma pow_ne_one_of_pos_lt_orderOf {F : Type*} [Field F] (g : Fˣ) {m : ℕ}
    (hm0 : 0 < m) (hmlt : m < orderOf g) : (g : F) ^ m ≠ 1 := fun h1 => by
  have hle : orderOf g ≤ m := Nat.le_of_dvd hm0
    (orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [Units.val_pow_eq_pow_val] using h1)))
  omega

private lemma pow_ne_neg_one_of_pos_two_mul_lt_orderOf {F : Type*} [Field F] (g : Fˣ) {m : ℕ}
    (hm0 : 0 < m) (hmlt : 2 * m < orderOf g) : (g : F) ^ m ≠ -1 := fun hneg =>
  pow_ne_one_of_pos_lt_orderOf g (by omega) hmlt
    (by calc (g : F) ^ (2 * m) = ((g : F) ^ m) ^ 2 := by ring
             _ = 1 := by rw [hneg]; norm_num)

/-- For every finite field `F` with `Fintype.card F % 8 = 5` and `29 ≤ Fintype.card F`, the AGM
graph over `F` has at least one nontrivial connected component. -/
theorem exists_nontrivialAgmComponent_of_ge_twenty_nine {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 8 = 5) (hq29 : 29 ≤ Fintype.card F) :
    ∃ K : (agmUnderlyingGraph F).ConnectedComponent, IsNontrivialAgmComponent K := by
  classical
  have hodd : Odd (Fintype.card F) := odd_card_of_mod_eight_eq_five hq
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hpow_vert : ∀ (k : ℕ), 0 < k → 4 * k < orderOf g → IsSquare ((g : F) ^ (4 * k) - 1) →
      ∃ K : (agmUnderlyingGraph F).ConnectedComponent, IsNontrivialAgmComponent K := by
    intro k hk0 hklt hsq
    let vk : AgmVertex F := AgmVertex.mk' ((g : F) ^ (2 * k)) 1 (pow_ne_zero _ g.ne_zero)
      one_ne_zero ⟨(g : F) ^ k, by ring⟩
      (pow_ne_one_of_pos_lt_orderOf g (by omega) (by omega))
      (pow_ne_neg_one_of_pos_two_mul_lt_orderOf g (by omega) (by omega))
    refine exists_nontrivialAgmComponent_of_hasParent (v := vk) ?_
    rw [hasParent_agmDigraph_iff_isSquare hodd]
    change IsSquare (((g : F) ^ (2 * k)) ^ 2 - 1 ^ 2)
    convert hsq using 1; ring
  by_cases h4 : IsSquare ((g : F) ^ 4 - 1)
  · exact hpow_vert 1 (by decide) (by omega) h4
  by_cases h8 : IsSquare ((g : F) ^ 8 - 1)
  · exact hpow_vert 2 (by decide) (by omega) h8
  by_cases h12 : IsSquare ((g : F) ^ 12 - 1)
  · exact hpow_vert 3 (by decide) (by omega) h12
  have hg4m_ne : (g : F) ^ 4 - 1 ≠ 0 :=
    sub_ne_zero.mpr (pow_ne_one_of_pos_lt_orderOf g (by decide) (by omega))
  have hg8m_ne : (g : F) ^ 8 - 1 ≠ 0 :=
    sub_ne_zero.mpr (pow_ne_one_of_pos_lt_orderOf g (by decide) (by omega))
  have hg12m_ne : (g : F) ^ 12 - 1 ≠ 0 :=
    sub_ne_zero.mpr (pow_ne_one_of_pos_lt_orderOf g (by decide) (by omega))
  have hfac8 : (g : F) ^ 8 - 1 = ((g : F) ^ 4 - 1) * ((g : F) ^ 4 + 1) := by ring
  have hfac12 : (g : F) ^ 12 - 1 = ((g : F) ^ 4 - 1) * ((g : F) ^ 8 + (g : F) ^ 4 + 1) := by ring
  have hg4p_ne : (g : F) ^ 4 + 1 ≠ 0 := right_ne_zero_of_mul (hfac8 ▸ hg8m_ne)
  have hcyc_ne : (g : F) ^ 8 + (g : F) ^ 4 + 1 ≠ 0 := right_ne_zero_of_mul (hfac12 ▸ hg12m_ne)
  have hsq_of_mul : ∀ {y : F} (hy : y ≠ 0), ¬IsSquare (((g : F) ^ 4 - 1) * y) → IsSquare y := by
    intro y hy hny
    let ux : Fˣ := Units.mk0 ((g : F) ^ 4 - 1) hg4m_ne
    let uy : Fˣ := Units.mk0 y hy
    let uxy : Fˣ := Units.mk0 (((g : F) ^ 4 - 1) * y) (mul_ne_zero hg4m_ne hy)
    have hm : quadCharHom F uxy = quadCharHom F ux * quadCharHom F uy :=
      (map_mul (quadCharHom F) ux uy) ▸ congrArg (quadCharHom F) (Units.ext rfl)
    rw [(quadCharHom_eq_neg_one_iff uxy).mpr hny, (quadCharHom_eq_neg_one_iff ux).mpr h4] at hm
    have h1 : quadCharHom F uy = 1 := mul_left_cancel (a := (-1 : ℤˣ)) (by simpa using hm.symm)
    simpa [uy] using (quadCharHom_eq_one_iff uy).mp h1
  obtain ⟨a, ha⟩ := hsq_of_mul hg4p_ne (hfac8 ▸ h8)
  have hsq_cyc : IsSquare ((g : F) ^ 8 + (g : F) ^ 4 + 1) := hsq_of_mul hcyc_ne (hfac12 ▸ h12)
  have hne_pos : (g : F) ^ 4 + 1 ≠ (g : F) ^ 2 := fun heq =>
    pow_ne_neg_one_of_pos_two_mul_lt_orderOf g (m := 6) (by decide) (by omega)
      (by linear_combination ((g : F) ^ 2 + 1) * heq)
  have hne_neg : (g : F) ^ 4 + 1 ≠ -((g : F) ^ 2) := fun heq =>
    pow_ne_one_of_pos_lt_orderOf g (m := 6) (by decide) (by omega)
      (by linear_combination ((g : F) ^ 2 - 1) * heq)
  let w : AgmVertex F := AgmVertex.mk' ((g : F) ^ 4 + 1) ((g : F) ^ 2)
    hg4p_ne (pow_ne_zero 2 g.ne_zero) ⟨a * (g : F), by linear_combination (g : F) ^ 2 * ha⟩
    hne_pos hne_neg
  refine exists_nontrivialAgmComponent_of_hasParent (v := w) ?_
  rw [hasParent_agmDigraph_iff_isSquare hodd]
  change IsSquare (((g : F) ^ 4 + 1) ^ 2 - ((g : F) ^ 2) ^ 2)
  convert hsq_cyc using 1; ring

/-! ### Scaling orbits, small-field square cycles, and all-squares components -/

private def rootedCycleOfScaleStep {F : Type*} [Field F] (v : AgmVertex F) (r : Fˣ) {n : ℕ}
    (hn : 0 < n) (hord : orderOf r = n) (hadj : (agmDigraph F).Adj v (agmScaleAut r v)) :
    RootedDirectedCycle (agmDigraph F) n where
  pos := hn
  toFun i := agmScaleAut (r ^ i.val) v
  injective i j hij := by
    have : NeZero n := ⟨hn.ne'⟩
    have hr : r ^ i.val = r ^ j.val :=
      Units.ext (mul_right_cancel₀ v.fst_ne_zero (congrArg AgmVertex.fst hij))
    exact ZMod.val_injective n (pow_injOn_Iio_orderOf (hord.symm ▸ ZMod.val_lt i)
      (hord.symm ▸ ZMod.val_lt j) hr)
  adj_succ i := by
    have : NeZero n := ⟨hn.ne'⟩
    have hpow : r ^ (i + 1).val = r ^ i.val * r := by
      rcases eq_or_ne n 1 with rfl | hn1
      · have h0 : (i + 1).val = 0 := by rw [Subsingleton.elim (i + 1) 0, ZMod.val_zero]
        have hi : i.val = 0 := by rw [Subsingleton.elim i 0, ZMod.val_zero]
        rw [h0, hi, pow_zero, one_mul, ← pow_one r, ← hord, pow_orderOf_eq_one]
      · have hlt := ZMod.val_lt i
        by_cases hlast : i.val + 1 = n
        · have hi1 : (i + 1 : ZMod n) = 0 := by
            apply ZMod.val_injective n
            rw [ZMod.val_add, ZMod.val_one'' hn1, hlast, Nat.mod_self, ZMod.val_zero]
          rw [hi1, ZMod.val_zero, pow_zero, ← pow_succ, hlast, ← hord, pow_orderOf_eq_one]
        · rw [ZMod.val_add, ZMod.val_one'' hn1, Nat.mod_eq_of_lt (by omega), pow_succ]
    rw [hpow, agmScaleAut_mul]
    exact (agmScaleAut (r ^ i.val)).map_rel_iff.mpr hadj

private def rootedCycleOfTwoStepScale {F : Type*} [Field F] (v₀ v₁ : AgmVertex F) (r : Fˣ)
    {m : ℕ} (hm : 0 < m) (hord : orderOf r = m)
    (hadj0 : (agmDigraph F).Adj v₀ v₁) (hadj1 : (agmDigraph F).Adj v₁ (agmScaleAut r v₀))
    (hratio : v₀.snd * v₁.fst ≠ v₁.snd * v₀.fst) :
    RootedDirectedCycle (agmDigraph F) (2 * m) where
  pos := by omega
  toFun i :=
    if i.val % 2 = 0 then agmScaleAut (r ^ (i.val / 2)) v₀
    else agmScaleAut (r ^ (i.val / 2)) v₁
  injective i j hij := by
    have : NeZero (2 * m) := ⟨by omega⟩
    have hno_cross : ∀ α β : Fˣ, agmScaleAut α v₀ ≠ agmScaleAut β v₁ := fun α β heq => by
      have hf := congrArg AgmVertex.fst heq
      have hs := congrArg AgmVertex.snd heq
      simp only [fst_agmScaleAut, snd_agmScaleAut] at hf hs
      have hcross : (α : F) * (β : F) * (v₀.snd * v₁.fst - v₁.snd * v₀.fst) = 0 := by
        linear_combination (β : F) * v₁.fst * hs - (β : F) * v₁.snd * hf
      exact hratio (sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left
        (mul_ne_zero α.ne_zero β.ne_zero)))
    have hpar : i.val % 2 = j.val % 2 := by
      by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
      · rw [hi, hj]
      · simp only [hi, hj, ↓reduceIte] at hij; exact (hno_cross _ _ hij).elim
      · simp only [hi, hj, ↓reduceIte] at hij; exact (hno_cross _ _ hij.symm).elim
      · omega
    have hdiv : i.val / 2 = j.val / 2 := by
      have hi_lt : i.val / 2 < orderOf r := by have := ZMod.val_lt i; omega
      have hj_lt : j.val / 2 < orderOf r := by have := ZMod.val_lt j; omega
      by_cases hi : i.val % 2 = 0 <;> (have hj := hpar ▸ hi; simp only [hi, hj, ↓reduceIte] at hij)
      · exact pow_injOn_Iio_orderOf hi_lt hj_lt
          (Units.ext (mul_right_cancel₀ v₀.fst_ne_zero (congrArg AgmVertex.fst hij)))
      · exact pow_injOn_Iio_orderOf hi_lt hj_lt
          (Units.ext (mul_right_cancel₀ v₁.fst_ne_zero (congrArg AgmVertex.fst hij)))
    exact ZMod.val_injective (2 * m) (by omega)
  adj_succ i := by
    have : NeZero (2 * m) := ⟨by omega⟩
    have hn1 : 2 * m ≠ 1 := by omega
    have hlt := ZMod.val_lt i
    by_cases hi : i.val % 2 = 0
    · have hval1 : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one'' hn1, Nat.mod_eq_of_lt (by omega)]
      have hmod1 : (i + 1).val % 2 ≠ 0 := by omega
      have hdiv1 : (i + 1).val / 2 = i.val / 2 := by omega
      simp only [hi, hmod1, ↓reduceIte, hdiv1]
      exact (agmScaleAut (r ^ (i.val / 2))).map_rel_iff.mpr hadj0
    · by_cases hlast : i.val + 1 = 2 * m
      · have hi1 : (i + 1 : ZMod (2 * m)) = 0 := by
          apply ZMod.val_injective (2 * m)
          rw [ZMod.val_add, ZMod.val_one'' hn1, hlast, Nat.mod_self, ZMod.val_zero]
        have hdiv_m : i.val / 2 + 1 = m := by omega
        simp only [hi, ↓reduceIte, hi1, ZMod.val_zero, Nat.zero_mod, Nat.zero_div, pow_zero]
        have hEnd : agmScaleAut (1 : Fˣ) v₀ = agmScaleAut (r ^ (i.val / 2)) (agmScaleAut r v₀) := by
          rw [← agmScaleAut_mul, ← pow_succ, hdiv_m, ← hord, pow_orderOf_eq_one]
        rw [hEnd]
        exact (agmScaleAut (r ^ (i.val / 2))).map_rel_iff.mpr hadj1
      · have hval1 : (i + 1).val = i.val + 1 := by
          rw [ZMod.val_add, ZMod.val_one'' hn1, Nat.mod_eq_of_lt (by omega)]
        have hmod0 : (i + 1).val % 2 = 0 := by omega
        have hdiv1 : (i + 1).val / 2 = i.val / 2 + 1 := by omega
        simp only [hi, hmod0, ↓reduceIte, hdiv1, pow_succ, agmScaleAut_mul]
        exact (agmScaleAut (r ^ (i.val / 2))).map_rel_iff.mpr hadj1

private lemma mem_same_component_of_rootedCycle {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {n : ℕ} (c : RootedDirectedCycle (agmDigraph F) n)
    {v : AgmVertex F} (hv : v ∈ DirectedCycle.mk c) :
    v ∈ (agmUnderlyingGraph F).connectedComponentMk (c.toFun 0) := by
  have : NeZero n := ⟨c.pos.ne'⟩
  have hstep : ∀ k : ℕ, c.toFun (k : ZMod n) ∈
      (agmUnderlyingGraph F).connectedComponentMk (c.toFun 0) := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero]; exact SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    | succ k ih =>
      push_cast
      exact SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp _ ih
        ((agmUnderlyingGraph_adj_of_odd_card hq _ _).mpr (Or.inl (c.adj_succ _)))
  obtain ⟨i, rfl⟩ := DirectedCycle.mem_mk_iff.mp hv
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective i
  exact hstep k

private lemma forall_isSquareVertex_of_rootedCycle {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {n : ℕ} (c : RootedDirectedCycle (agmDigraph F) n)
    (h0 : (c.toFun 0).IsSquareVertex) (h1 : (c.toFun (0 + 1)).IsSquareVertex) :
    ∀ v ∈ DirectedCycle.mk c, v.IsSquareVertex := fun _ hv =>
  isSquareVertex_of_mem_component_of_adj hq
    SimpleGraph.ConnectedComponent.connectedComponentMk_mem (c.adj_succ 0) h0 h1
    (mem_same_component_of_rootedCycle hq c hv)

private lemma exists_square_cycle_of_scale_step {p n : ℕ} [Fact p.Prime]
    (hodd : Odd (Fintype.card (ZMod p))) (h2 : (2 : ZMod p) ≠ 0) (hn : 1 < n)
    (a b s r₀ sa sb sr : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = s * s)
    (hne : a ≠ b) (hneg : a ≠ -b) (hr0 : r₀ ≠ 0) (hord : orderOf (Units.mk0 r₀ hr0) = n)
    (hf : 2 * (r₀ * a) = a + b) (hs : (r₀ * b) ^ 2 = a * b)
    (hsa : a = sa * sa) (hsb : b = sb * sb) (hsr : r₀ = sr * sr) :
    ∃ C : DirectedCycle (agmDigraph (ZMod p)) n,
      (∃ v ∈ C, v.fst = a ∧ v.snd = b) ∧ ∀ v ∈ C, v.IsSquareVertex := by
  have : NeZero n := ⟨by omega⟩
  let v₀ : AgmVertex (ZMod p) := AgmVertex.mk' a b ha hb ⟨s, hab⟩ hne hneg
  let r : (ZMod p)ˣ := Units.mk0 r₀ hr0
  have hadj : (agmDigraph (ZMod p)).Adj v₀ (agmScaleAut r v₀) := agmDigraph_adj_of_mul_two h2 hf hs
  let c := rootedCycleOfScaleStep v₀ r (by omega) hord hadj
  have hc0 : c.toFun 0 = v₀ := by
    simp [c, rootedCycleOfScaleStep, agmScaleAut_one]
  have h0 : (c.toFun 0).IsSquareVertex := by
    rw [hc0, AgmVertex.isSquareVertex_def]; exact ⟨⟨sa, hsa⟩, ⟨sb, hsb⟩⟩
  have h1 : (c.toFun (0 + 1)).IsSquareVertex := by
    rw [AgmVertex.isSquareVertex_def]
    have hv1 : ((0 + 1 : ZMod n)).val = 1 := by rw [zero_add, ZMod.val_one'' (by omega)]
    exact ⟨⟨sr * sa, by
      change (r ^ ((0 + 1 : ZMod n)).val : (ZMod p)ˣ).val * a = _
      rw [hv1, pow_one]; dsimp [r]; rw [hsa, hsr]; ring⟩,
      ⟨sr * sb, by
      change (r ^ ((0 + 1 : ZMod n)).val : (ZMod p)ˣ).val * b = _
      rw [hv1, pow_one]; dsimp [r]; rw [hsb, hsr]; ring⟩⟩
  exact ⟨DirectedCycle.mk c, ⟨c.toFun 0, ⟨0, rfl⟩, by rw [hc0]; exact ⟨rfl, rfl⟩⟩,
    forall_isSquareVertex_of_rootedCycle hodd c h0 h1⟩

/-- Over `ZMod 29`, there is a directed cycle of length `7` consisting entirely of square vertices
and containing `(9, 6)`. -/
theorem exists_square_cycle_zmod_twenty_nine :
    ∃ C : DirectedCycle (agmDigraph (ZMod 29)) 7,
      (∃ v ∈ C, v.fst = 9 ∧ v.snd = 6) ∧ ∀ v ∈ C, v.IsSquareVertex :=
  exists_square_cycle_of_scale_step (by rw [ZMod.card]; decide) (by decide) (by decide)
    9 6 24 25 3 8 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (orderOf_mk0_eq (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Over `ZMod 37`, there is a directed cycle of length `18` consisting entirely of square vertices
and containing `(27, 4)`. -/
theorem exists_square_cycle_zmod_thirty_seven :
    ∃ C : DirectedCycle (agmDigraph (ZMod 37)) 18,
      (∃ v ∈ C, v.fst = 27 ∧ v.snd = 4) ∧ ∀ v ∈ C, v.IsSquareVertex :=
  exists_square_cycle_of_scale_step (by rw [ZMod.card]; decide) (by decide) (by decide)
    27 4 16 4 8 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (orderOf_mk0_eq (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Over `ZMod 53`, there is a directed cycle of length `26` consisting entirely of square vertices
and containing `(25, 7)`. -/
theorem exists_square_cycle_zmod_fifty_three :
    ∃ C : DirectedCycle (agmDigraph (ZMod 53)) 26,
      (∃ v ∈ C, v.fst = 25 ∧ v.snd = 7) ∧ ∀ v ∈ C, v.IsSquareVertex :=
  exists_square_cycle_of_scale_step (by rw [ZMod.card]; decide) (by decide) (by decide)
    25 7 4 7 5 22 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (orderOf_mk0_eq (by decide) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Over `ZMod 61`, there is a directed cycle of length `60` consisting entirely of square vertices
and containing `(1, 9)`. -/
theorem exists_square_cycle_zmod_sixty_one :
    ∃ C : DirectedCycle (agmDigraph (ZMod 61)) 60,
      (∃ v ∈ C, v.fst = 1 ∧ v.snd = 9) ∧ ∀ v ∈ C, v.IsSquareVertex := by
  let v₀ : AgmVertex (ZMod 61) := AgmVertex.mk' 1 9 (by decide) (by decide)
    ⟨3, by decide⟩ (by decide) (by decide)
  let v₁ : AgmVertex (ZMod 61) := AgmVertex.mk' 5 3 (by decide) (by decide)
    ⟨36, by decide⟩ (by decide) (by decide)
  let r : (ZMod 61)ˣ := Units.mk0 4 (by decide)
  have hord : orderOf r = 30 := orderOf_mk0_eq (by decide) (by decide) (by decide) (by decide)
  have hadj0 : (agmDigraph (ZMod 61)).Adj v₀ v₁ :=
    agmDigraph_adj_of_mul_two (by decide) (by decide) (by decide)
  have hadj1 : (agmDigraph (ZMod 61)).Adj v₁ (agmScaleAut r v₀) :=
    agmDigraph_adj_of_mul_two (by decide) (by decide) (by decide)
  let c := rootedCycleOfTwoStepScale v₀ v₁ r (m := 30) (by decide) hord hadj0 hadj1 (by decide)
  have hc0 : c.toFun 0 = v₀ := by
    simp [c, rootedCycleOfTwoStepScale, agmScaleAut_one]
  have hc1 : c.toFun (0 + 1) = v₁ := by
    dsimp only [c, rootedCycleOfTwoStepScale]
    have hv1 : ((0 + 1 : ZMod (2 * 30))).val = 1 := by decide
    simp only [hv1, Nat.one_mod, Nat.one_ne_zero, ↓reduceIte,
      show 1 / 2 = 0 by decide, pow_zero, agmScaleAut_one]
  have h0 : (c.toFun 0).IsSquareVertex := by
    rw [hc0, AgmVertex.isSquareVertex_def]; exact ⟨⟨1, by decide⟩, ⟨3, by decide⟩⟩
  have h1 : (c.toFun (0 + 1)).IsSquareVertex := by
    rw [hc1, AgmVertex.isSquareVertex_def]; exact ⟨⟨26, by decide⟩, ⟨8, by decide⟩⟩
  exact ⟨DirectedCycle.mk c, ⟨c.toFun 0, ⟨0, rfl⟩, by rw [hc0]; exact ⟨rfl, rfl⟩⟩,
    forall_isSquareVertex_of_rootedCycle (by rw [ZMod.card]; decide) c h0 h1⟩

private def mapAgmVertex {E F : Type*} [Field E] [Field F] (φ : E →+* F) (v : AgmVertex E) :
    AgmVertex F :=
  AgmVertex.mk' (φ v.fst) (φ v.snd)
    ((map_ne_zero_iff φ φ.injective).mpr v.fst_ne_zero)
    ((map_ne_zero_iff φ φ.injective).mpr v.snd_ne_zero)
    (by rw [← map_mul]; exact v.isSquare_mul.map φ)
    (fun h => v.fst_ne_snd (φ.injective h))
    (fun h => v.fst_ne_neg_snd (φ.injective (by rwa [← map_neg] at h)))

private lemma mapAgmVertex_adj {E F : Type*} [Field E] [Field F] (φ : E →+* F)
    {u v : AgmVertex E} (huv : (agmDigraph E).Adj u v) :
    (agmDigraph F).Adj (mapAgmVertex φ u) (mapAgmVertex φ v) := by
  rw [agmDigraph_adj] at huv ⊢
  rcases huv with ⟨hf, hs⟩
  refine ⟨?_, ?_⟩
  · change φ v.fst = (φ u.fst + φ u.snd) / 2
    simpa [map_add, map_div₀, map_ofNat] using congrArg φ hf
  · change (φ v.snd) ^ 2 = φ u.fst * φ u.snd
    simpa [map_pow, map_mul] using congrArg φ hs

private lemma mapAgmVertex_isSquareVertex {E F : Type*} [Field E] [Field F] (φ : E →+* F)
    {v : AgmVertex E} (hv : v.IsSquareVertex) : (mapAgmVertex φ v).IsSquareVertex := by
  rw [AgmVertex.isSquareVertex_def] at hv ⊢
  exact ⟨hv.1.map φ, hv.2.map φ⟩

private lemma exists_all_squares_from_cycle {E F : Type*} [Field E] [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) (φ : E →+* F) {n : ℕ}
    (C : DirectedCycle (agmDigraph E) n) (hsq : ∀ v ∈ C, v.IsSquareVertex) :
    ∃ K : (agmUnderlyingGraph F).ConnectedComponent,
      IsNontrivialAgmComponent K ∧ ∀ v ∈ K, v.IsSquareVertex := by
  induction C using DirectedCycle.ind with
  | h c =>
    let u := mapAgmVertex φ (c.toFun 0)
    let v := mapAgmVertex φ (c.toFun (0 + 1))
    have huv : (agmDigraph F).Adj u v := mapAgmVertex_adj φ (c.adj_succ 0)
    let K := (agmUnderlyingGraph F).connectedComponentMk u
    have huK : u ∈ K := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    exact ⟨K, (isNontrivialAgmComponent_iff K).mpr ⟨u, v, huK, huv⟩, fun w hwK =>
      isSquareVertex_of_mem_component_of_adj hodd huK huv
        (mapAgmVertex_isSquareVertex φ (hsq _ ⟨0, rfl⟩))
        (mapAgmVertex_isSquareVertex φ (hsq _ ⟨0 + 1, rfl⟩)) hwK⟩

private lemma ringChar_mem_small_primes_of_le_eighty_one {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 8 = 5) (hq29 : 29 ≤ Fintype.card F) (hq81 : Fintype.card F ≤ 81) :
    ringChar F = 29 ∨ ringChar F = 37 ∨ ringChar F = 53 ∨ ringChar F = 61 := by
  obtain ⟨r, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hcases : Fintype.card F = 29 ∨ Fintype.card F = 37 ∨ Fintype.card F = 45 ∨
      Fintype.card F = 53 ∨ Fintype.card F = 61 ∨ Fintype.card F = 69 ∨ Fintype.card F = 77 := by
    omega
  have eq_of_prime : ∀ {q : ℕ}, q.Prime → Fintype.card F = q → ringChar F = q := fun {q} hqp hcq =>
    (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hcq ▸ hcard ▸ dvd_pow_self _ r.ne_zero)
  rcases hcases with hc | hc | hc | hc | hc | hc | hc
  · exact Or.inl (eq_of_prime (by decide) hc)
  · exact Or.inr (Or.inl (eq_of_prime (by decide) hc))
  · exact (ne_prime_pow_of_two_prime_factors hp (q₁ := 3) (q₂ := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (hcard.symm.trans hc)).elim
  · exact Or.inr (Or.inr (Or.inl (eq_of_prime (by decide) hc)))
  · exact Or.inr (Or.inr (Or.inr (eq_of_prime (by decide) hc)))
  · exact (ne_prime_pow_of_two_prime_factors hp (q₁ := 3) (q₂ := 23)
      (by decide) (by decide) (by decide) (by decide) (by decide) (hcard.symm.trans hc)).elim
  · exact (ne_prime_pow_of_two_prime_factors hp (q₁ := 7) (q₂ := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (hcard.symm.trans hc)).elim

/-- For every finite field `F` with `Fintype.card F % 8 = 5` and `29 ≤ Fintype.card F`, there
exists a nontrivial connected component of `agmUnderlyingGraph F` whose vertices are all square
vertices. -/
theorem exists_all_squares_nontrivialAgmComponent {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 8 = 5) (hq29 : 29 ≤ Fintype.card F) :
    ∃ K : (agmUnderlyingGraph F).ConnectedComponent,
      IsNontrivialAgmComponent K ∧ ∀ v ∈ K, v.IsSquareVertex := by
  have hodd : Odd (Fintype.card F) := odd_card_of_mod_eight_eq_five hq
  have h2ne : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  by_cases hgt : 81 < Fintype.card F
  · have hgcd : (Fintype.card F - 1).gcd 4 = 4 :=
      Nat.gcd_eq_right (by omega : 4 ∣ Fintype.card F - 1)
    have hbound : ((Fintype.card F - 1).gcd 4 - 1) ^ 4 < Fintype.card F := by rw [hgcd]; exact hgt
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hnot_sq_g : ¬IsSquare (g : F) := not_isSquare_generator hodd hg
    have hnot_sq_two : ¬IsSquare (2 : F) := by rw [FiniteField.isSquare_two_iff]; omega
    have hsq_neg_one : IsSquare (-1 : F) := by rw [FiniteField.isSquare_neg_one_iff]; omega
    obtain ⟨x, y, hxy⟩ :=
      exists_add_pow_eq_of_gt_gcd_sub_one_pow_four F (k := 4) (by decide) hbound (2 * (g : F) ^ 2)
    have hne0 : ∀ {z w : F}, z ^ 4 + w ^ 4 = 2 * (g : F) ^ 2 → z ≠ 0 := by
      rintro z w hzw rfl
      exact hnot_sq_two ⟨w ^ 2 / (g : F), by
        field_simp [show (g : F) ≠ 0 from g.ne_zero]; linear_combination -hzw⟩
    have hx0 : x ≠ 0 := hne0 hxy
    have hy0 : y ≠ 0 := hne0 (z := y) (w := x) (by linear_combination hxy)
    have hx4_ne_y4 : x ^ 4 ≠ y ^ 4 := by
      intro heq
      have hxg : (x ^ 2) ^ 2 = (g : F) ^ 2 :=
        mul_left_cancel₀ h2ne (by linear_combination hxy + heq)
      obtain ⟨i, hi⟩ := hsq_neg_one
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxg with hpos | hneg
      · exact hnot_sq_g ⟨x, by linear_combination -hpos⟩
      · exact hnot_sq_g ⟨i * x, by linear_combination hneg + x ^ 2 * hi⟩
    have hx4_ne_neg_y4 : x ^ 4 ≠ -(y ^ 4) := fun heq =>
      mul_ne_zero h2ne (pow_ne_zero 2 g.ne_zero) (by linear_combination -hxy + heq)
    have hg2_ne_pos : (g : F) ^ 2 ≠ x ^ 2 * y ^ 2 := fun heq =>
      hx4_ne_y4 (by
        have hsq_eq : x ^ 2 = y ^ 2 :=
          sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hxy + 2 * heq))
        linear_combination (x ^ 2 + y ^ 2) * hsq_eq)
    have hg2_ne_neg : (g : F) ^ 2 ≠ -(x ^ 2 * y ^ 2) := fun heq =>
      hx4_ne_y4 (by
        have hsq_eq : x ^ 2 = -(y ^ 2) :=
          add_eq_zero_iff_eq_neg.mp (sq_eq_zero_iff.mp (by linear_combination hxy + 2 * heq))
        linear_combination (x ^ 2 - y ^ 2) * hsq_eq)
    let u : AgmVertex F := AgmVertex.mk' (x ^ 4) (y ^ 4)
      (pow_ne_zero 4 hx0) (pow_ne_zero 4 hy0) ⟨x ^ 2 * y ^ 2, by ring⟩ hx4_ne_y4 hx4_ne_neg_y4
    let v : AgmVertex F := AgmVertex.mk' ((g : F) ^ 2) (x ^ 2 * y ^ 2)
      (pow_ne_zero 2 g.ne_zero) (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 2 hy0))
      ⟨(g : F) * x * y, by ring⟩ hg2_ne_pos hg2_ne_neg
    have huv : (agmDigraph F).Adj u v :=
      agmDigraph_adj_of_mul_two h2ne
        (by change 2 * (g : F) ^ 2 = x ^ 4 + y ^ 4; exact hxy.symm)
        (by change (x ^ 2 * y ^ 2) ^ 2 = x ^ 4 * y ^ 4; ring)
    have hu_sq : u.IsSquareVertex :=
      ⟨⟨x ^ 2, by change x ^ 4 = _; ring⟩, ⟨y ^ 2, by change y ^ 4 = _; ring⟩⟩
    have hv_sq : v.IsSquareVertex :=
      ⟨⟨(g : F), by change (g : F) ^ 2 = _; ring⟩, ⟨x * y, by change x ^ 2 * y ^ 2 = _; ring⟩⟩
    let K := (agmUnderlyingGraph F).connectedComponentMk u
    have huK : u ∈ K := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    exact ⟨K, (isNontrivialAgmComponent_iff K).mpr ⟨u, v, huK, huv⟩, fun w hwK =>
      isSquareVertex_of_mem_component_of_adj hodd huK huv hu_sq hv_sq hwK⟩
  · push Not at hgt
    rcases ringChar_mem_small_primes_of_le_eighty_one hq hq29 hgt with hp | hp | hp | hp
    · have : CharP F 29 := hp ▸ ringChar.of_eq rfl
      obtain ⟨C, -, hsq⟩ := exists_square_cycle_zmod_twenty_nine
      exact exists_all_squares_from_cycle hodd (ZMod.castHom dvd_rfl F) C hsq
    · have : CharP F 37 := hp ▸ ringChar.of_eq rfl
      obtain ⟨C, -, hsq⟩ := exists_square_cycle_zmod_thirty_seven
      exact exists_all_squares_from_cycle hodd (ZMod.castHom dvd_rfl F) C hsq
    · have : CharP F 53 := hp ▸ ringChar.of_eq rfl
      obtain ⟨C, -, hsq⟩ := exists_square_cycle_zmod_fifty_three
      exact exists_all_squares_from_cycle hodd (ZMod.castHom dvd_rfl F) C hsq
    · have : CharP F 61 := hp ▸ ringChar.of_eq rfl
      obtain ⟨C, -, hsq⟩ := exists_square_cycle_zmod_sixty_one
      exact exists_all_squares_from_cycle hodd (ZMod.castHom dvd_rfl F) C hsq

/-! ### Scaling decomposition and vertex count for $q \equiv 5 \pmod 8$ -/

/-- Normalized AGM vertex `(1, b)` constructed from `hb : IsAgmVertexPair (1, b)`. -/
def agmVertexOfFstOne {F : Type*} [Field F] (b : F) (hb : IsAgmVertexPair (1, b)) :
    AgmVertex F :=
  AgmVertex.mk' 1 b hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2

@[simp, grind =] theorem fst_agmVertexOfFstOne {F : Type*} [Field F] (b : F)
    (hb : IsAgmVertexPair (1, b)) : (agmVertexOfFstOne b hb).fst = 1 := by rfl

@[simp, grind =] theorem snd_agmVertexOfFstOne {F : Type*} [Field F] (b : F)
    (hb : IsAgmVertexPair (1, b)) : (agmVertexOfFstOne b hb).snd = b := by rfl

private lemma isAgmVertexPair_one_div {F : Type*} [Field F] (v : AgmVertex F) :
    IsAgmVertexPair (1, v.snd / v.fst) := by
  rw [isAgmVertexPair_iff]; have ha : v.fst ≠ 0 := v.fst_ne_zero
  refine ⟨one_ne_zero, div_ne_zero v.snd_ne_zero ha, ?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := v.isSquare_mul
    exact ⟨r / v.fst, by dsimp; field_simp [ha]; linear_combination hr⟩
  · intro h; dsimp at h; exact v.fst_ne_snd ((div_eq_one_iff_eq ha).mp h.symm).symm
  · intro h; dsimp at h; field_simp [ha] at h; exact v.fst_ne_neg_snd h

/-- Equivalence decomposing `AgmVertex F` into its first coordinate `α : Fˣ` and normalized ratio
`b = v.snd / v.fst` satisfying `IsAgmVertexPair (1, b)`. -/
def equivUnitsProdVertsWithFstOne (F : Type*) [Field F] :
    Fˣ × {b : F // IsAgmVertexPair (1, b)} ≃ AgmVertex F where
  toFun p := agmScaleAut p.1 (agmVertexOfFstOne p.2.1 p.2.2)
  invFun v := (Units.mk0 v.fst v.fst_ne_zero, ⟨v.snd / v.fst, isAgmVertexPair_one_div v⟩)
  left_inv p := by rcases p with ⟨α, ⟨b, hb⟩⟩; ext <;> simp [mul_div_cancel_left₀ b α.ne_zero]
  right_inv v := by ext <;> simp [mul_div_cancel₀ _ v.fst_ne_zero]

private lemma card_nonzero_squares_of_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Odd (Fintype.card F)) :
    (Finset.univ.filter fun b : F => b ≠ 0 ∧ IsSquare b).card = (Fintype.card F - 1) / 2 := by
  classical
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card hq
  let S := Finset.univ.filter fun b : F => b ≠ 0 ∧ IsSquare b
  have htwo_mul : 2 * S.card = Fintype.card Fˣ := by
    have hpart : (Finset.univ : Finset Fˣ).card = ∑ b ∈ S,
        (Finset.univ.filter fun u : Fˣ => (u : F) ^ 2 = b).card :=
      Finset.card_eq_sum_card_fiberwise fun u _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_ne_zero 2 u.ne_zero, ⟨u, by ring⟩⟩
    have hfib : ∀ b ∈ S, (Finset.univ.filter fun u : Fˣ => (u : F) ^ 2 = b).card = 2 := by
      intro b hb
      rcases (Finset.mem_filter.mp hb).2 with ⟨hb0, r, hr⟩
      have hr0 : r ≠ 0 := by rintro rfl; exact hb0 (by simpa using hr)
      let u₀ : Fˣ := Units.mk0 r hr0
      have hpair : (Finset.univ.filter fun u : Fˣ => (u : F) ^ 2 = b) = {u₀, -u₀} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rw [show b = (u₀ : F) ^ 2 by dsimp [u₀]; linear_combination hr, sq_eq_sq_iff_eq_or_eq_neg]
        exact ⟨fun h => h.imp (fun h1 => Units.ext h1) (fun h2 => Units.ext h2),
          fun h => h.imp (congrArg Units.val) (congrArg Units.val)⟩
      have hne : u₀ ≠ -u₀ := fun heq =>
        mul_ne_zero (Ring.two_ne_zero hchar) hr0
          (by have := congrArg Units.val heq; dsimp [u₀] at this; linear_combination this)
      rw [hpair, Finset.card_pair hne]
    rw [Finset.card_univ] at hpart
    rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Fintype.card_units] at htwo_mul
  calc S.card = 2 * S.card / 2 := (Nat.mul_div_right S.card (by decide)).symm
       _ = (Fintype.card F - 1) / 2 := by rw [htwo_mul]

/-- Over any finite field `F` with `Fintype.card F % 8 = 5`, the number of AGM vertices is
`(Fintype.card F - 1) * (Fintype.card F - 5) / 2`. -/
theorem card_agmVertex_of_mod_eight_eq_five {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 8 = 5) :
    Fintype.card (AgmVertex F) = (Fintype.card F - 1) * (Fintype.card F - 5) / 2 := by
  classical
  have hodd : Odd (Fintype.card F) := odd_card_of_mod_eight_eq_five hq
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card hodd
  rw [← Fintype.card_congr (equivUnitsProdVertsWithFstOne F), Fintype.card_prod, Fintype.card_units]
  let S := Finset.univ.filter fun b : F => b ≠ 0 ∧ IsSquare b
  let T := Finset.univ.filter fun b : F => IsAgmVertexPair (1, b)
  rw [Fintype.card_of_subtype T fun b => by simp [T]]
  have hsq_neg1 : IsSquare (-1 : F) := by rw [FiniteField.isSquare_neg_one_iff]; omega
  have h1_mem : (1 : F) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_ne_zero, IsSquare.one⟩
  have hneg1_mem : (-1 : F) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, neg_ne_zero.mpr one_ne_zero, hsq_neg1⟩
  have h1_ne_neg1 : (1 : F) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two hchar).symm
  have hT_eq : T = (S.erase 1).erase (-1) := by
    ext b
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      isAgmVertexPair_iff, one_mul]
    refine ⟨fun ⟨_, hb0, hsq, h1, hn1⟩ =>
        ⟨fun h => hn1 (by linear_combination h), Ne.symm h1, hb0, hsq⟩,
      fun ⟨hn1, h1, hb0, hsq⟩ =>
        ⟨one_ne_zero, hb0, hsq, Ne.symm h1, fun h => hn1 (by linear_combination h)⟩⟩
  have hT_card : T.card = (Fintype.card F - 5) / 2 := by
    rw [hT_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h1_ne_neg1.symm, hneg1_mem⟩),
      Finset.card_erase_of_mem h1_mem, card_nonzero_squares_of_odd hodd]; omega
  rw [hT_card]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card F = 8 * k + 5 := ⟨Fintype.card F / 8, by omega⟩
  have heven : (8 * k + 4) * (8 * k) = 2 * ((8 * k + 4) * (4 * k)) := by ring
  rw [show Fintype.card F - 1 = 8 * k + 4 by omega, show Fintype.card F - 5 = 8 * k by omega,
    show (8 * k) / 2 = 4 * k by omega, heven, Nat.mul_div_right _ (by decide)]

/-! ### Worked examples $q = 5$, $q = 13$, and sharpness for $q < 29$ -/

/-- Over `ZMod 5`, there are `0` AGM vertices. -/
theorem card_agmVertex_zmod_five : Fintype.card (AgmVertex (ZMod 5)) = 0 := by
  rw [card_agmVertex_of_mod_eight_eq_five (by rw [ZMod.card]), ZMod.card]

/-- Over `ZMod 5`, the AGM graph has `0` connected components. -/
theorem numAgmComponents_zmod_five : numAgmComponents (ZMod 5) = 0 := by
  have : IsEmpty (AgmVertex (ZMod 5)) := isEmpty_agmVertex_zmod_five
  have : IsEmpty (agmUnderlyingGraph (ZMod 5)).ConnectedComponent :=
    ⟨SimpleGraph.ConnectedComponent.ind fun v => isEmptyElim v⟩
  rw [numAgmComponents_def, Fintype.card_eq_zero]

/-- Over `ZMod 13`, the elements `b` such that `(1, b)` is an AGM vertex are `{3, 4, 9, 10}`. -/
theorem vertsWithFstOne_zmod_thirteen :
    {b : ZMod 13 | IsAgmVertexPair ((1 : ZMod 13), b)} = {3, 4, 9, 10} := by
  have hchar : ringChar (ZMod 13) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  ext b; simp only [Set.mem_ofPred_eq, isAgmVertexPair_iff, one_mul,
    isSquare_iff_eq_zero_or_pow_div_two hchar, ZMod.card, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert b; decide

private lemma not_hasParent_fstOne_zmod_thirteen (b : ZMod 13)
    (hb : IsAgmVertexPair ((1 : ZMod 13), b)) :
    ¬HasParent (agmDigraph (ZMod 13)) (agmVertexOfFstOne b hb) := by
  have hodd : Odd (Fintype.card (ZMod 13)) := by rw [ZMod.card]; decide
  rw [hasParent_agmDigraph_iff_isSquare hodd, fst_agmVertexOfFstOne, snd_agmVertexOfFstOne,
    isSquare_iff_eq_zero_or_pow_div_two (ringChar_ne_two_of_odd_card hodd), ZMod.card]
  have hmem : b ∈ ({3, 4, 9, 10} : Set (ZMod 13)) := vertsWithFstOne_zmod_thirteen ▸ hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> decide

/-- Over `ZMod 13`, the AGM directed graph has no edges. -/
theorem not_agmDigraph_adj_zmod_thirteen (u v : AgmVertex (ZMod 13)) :
    ¬(agmDigraph (ZMod 13)).Adj u v := by
  intro huv
  let α : (ZMod 13)ˣ := Units.mk0 v.fst v.fst_ne_zero
  have hv_eq : v = agmScaleAut α
      (agmVertexOfFstOne (v.snd / v.fst) (isAgmVertexPair_one_div v)) :=
    ((equivUnitsProdVertsWithFstOne (ZMod 13)).right_inv v).symm
  rw [hv_eq] at huv
  have h := (agmScaleAut α⁻¹).map_rel_iff.mpr huv
  rw [← agmScaleAut_mul, inv_mul_cancel, agmScaleAut_one] at h
  exact not_hasParent_fstOne_zmod_thirteen (v.snd / v.fst) (isAgmVertexPair_one_div v)
    ((hasParent_iff (agmDigraph (ZMod 13)) _).mpr ⟨_, h⟩)

/-- Over `ZMod 13`, `agmDigraph (ZMod 13)` equals the empty digraph `⊥`. -/
theorem agmDigraph_zmod_thirteen_eq_bot : agmDigraph (ZMod 13) = ⊥ := by
  ext u v; exact iff_false_intro (not_agmDigraph_adj_zmod_thirteen u v)

/-- Over `ZMod 13`, there are `48` AGM vertices. -/
theorem card_agmVertex_zmod_thirteen : Fintype.card (AgmVertex (ZMod 13)) = 48 := by
  rw [card_agmVertex_of_mod_eight_eq_five (by rw [ZMod.card]), ZMod.card]

/-- Over `ZMod 13`, the AGM graph has `48` connected components (all isolated vertices). -/
theorem numAgmComponents_zmod_thirteen : numAgmComponents (ZMod 13) = 48 := by
  have hodd : Odd (Fintype.card (ZMod 13)) := by rw [ZMod.card]; decide
  have hno_undir : ∀ u v : AgmVertex (ZMod 13), ¬(agmUnderlyingGraph (ZMod 13)).Adj u v :=
    fun u v h => ((agmUnderlyingGraph_adj_of_odd_card hodd u v).mp h).elim
      (not_agmDigraph_adj_zmod_thirteen u v) (not_agmDigraph_adj_zmod_thirteen v u)
  have hbij : Function.Bijective (agmUnderlyingGraph (ZMod 13)).connectedComponentMk := by
    refine ⟨fun u v heq => ?_, SimpleGraph.ConnectedComponent.ind fun v => ⟨v, rfl⟩⟩
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact heq
    cases p with
    | nil => rfl
    | cons hadj _ => exact (hno_undir _ _ hadj).elim
  rw [numAgmComponents_def, ← Fintype.card_of_bijective hbij, card_agmVertex_zmod_thirteen]

/-- Sharpness of `29 ≤ Fintype.card F`: for any finite field `F` with `Fintype.card F % 8 = 5` and
`Fintype.card F < 29` (namely $q \in \{5, 13\}$), `agmUnderlyingGraph F` has no nontrivial
connected components. -/
theorem not_isNontrivialAgmComponent_of_lt_twenty_nine {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 8 = 5) (hlt : Fintype.card F < 29)
    (K : (agmUnderlyingGraph F).ConnectedComponent) : ¬IsNontrivialAgmComponent K := by
  obtain ⟨r, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  rcases (by omega : Fintype.card F = 5 ∨ Fintype.card F = 13 ∨ Fintype.card F = 21) with
    hc5 | hc13 | hc21
  · have : IsEmpty (AgmVertex F) := Fintype.card_eq_zero_iff.mp
      (by rw [card_agmVertex_of_mod_eight_eq_five hq, hc5])
    exact SimpleGraph.ConnectedComponent.ind (fun v => isEmptyElim v) K
  · have hp13 : ringChar F = 13 :=
      (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hc13 ▸ hcard ▸ dvd_pow_self _ r.ne_zero)
    have : CharP F 13 := hp13 ▸ ringChar.of_eq rfl
    let φ : ZMod 13 →+* F := ZMod.castHom dvd_rfl F
    have hbij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, by rw [ZMod.card, hc13]⟩
    let e : F ≃+* ZMod 13 := (RingEquiv.ofBijective φ hbij).symm
    rintro hK; rcases (isNontrivialAgmComponent_iff K).mp hK with ⟨u, v, -, huv⟩
    exact not_agmDigraph_adj_zmod_thirteen (mapAgmVertex e.toRingHom u)
      (mapAgmVertex e.toRingHom v) (mapAgmVertex_adj e.toRingHom huv)
  · exact (ne_prime_pow_of_two_prime_factors hp (q₁ := 3) (q₂ := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (hcard.symm.trans hc21)).elim

/-! ### Complete cycle and component classification for $q = 29$ -/

/-- Over `ZMod 29`, there are `336` AGM vertices. -/
theorem card_agmVertex_zmod_twenty_nine : Fintype.card (AgmVertex (ZMod 29)) = 336 := by
  rw [card_agmVertex_of_mod_eight_eq_five (by rw [ZMod.card]), ZMod.card]

private def normRatios29 : Finset (ZMod 29) :=
  {4, 5, 6, 7, 9, 13, 16, 20, 22, 23, 24, 25}

private lemma mem_normRatios29_iff (b : ZMod 29) :
    b ∈ normRatios29 ↔ IsAgmVertexPair ((1 : ZMod 29), b) := by
  have hchar : ringChar (ZMod 29) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  simp only [normRatios29, Finset.mem_insert, Finset.mem_singleton, isAgmVertexPair_iff, one_mul,
    isSquare_iff_eq_zero_or_pow_div_two hchar, ZMod.card]
  revert b; decide

private abbrev HasRatio {F : Type*} [Field F] (v : AgmVertex F) (r : F) : Prop :=
  v.snd = r * v.fst

private lemma hasRatio_scale {F : Type*} [Field F] (α : Fˣ) (v : AgmVertex F) (r : F) :
    HasRatio (agmScaleAut α v) r ↔ HasRatio v r :=
  ⟨fun h => mul_left_cancel₀ α.ne_zero (by
    change (α : F) * v.snd = r * ((α : F) * v.fst) at h; linear_combination h),
   fun h => by change (α : F) * v.snd = r * ((α : F) * v.fst); linear_combination (α : F) * h⟩

private lemma hasRatio_unique {F : Type*} [Field F] {v : AgmVertex F} {r₁ r₂ : F}
    (h1 : HasRatio v r₁) (h2 : HasRatio v r₂) : r₁ = r₂ :=
  mul_right_cancel₀ v.fst_ne_zero (h1.symm.trans h2)

/-- Division-free single-parameter edge representation over `ZMod 29`. -/
private lemma exists_norm_edge_param_zmod29 {u v : AgmVertex (ZMod 29)}
    (huv : (agmDigraph (ZMod 29)).Adj u v) :
    ∃ d : ZMod 29, d ≠ 0 ∧ d ^ 2 ≠ 1 ∧ d ^ 2 ≠ -1 ∧
      let c := (1 + d ^ 2) * 15
      c ≠ 0 ∧ c ≠ d ∧ c ≠ -d ∧ (c * d) ^ 14 = 1 ∧
      HasRatio u (d ^ 2) ∧ v.fst = u.fst * c ∧ v.snd = u.fst * d := by
  let α : (ZMod 29)ˣ := Units.mk0 u.fst u.fst_ne_zero
  let u' := agmScaleAut α⁻¹ u
  let v' := agmScaleAut α⁻¹ v
  have huv' : (agmDigraph (ZMod 29)).Adj u' v' := (agmScaleAut α⁻¹).map_rel_iff.mpr huv
  have hu'1 : u'.fst = 1 := by simp [u', α]
  have hu'2 : u.snd = u'.snd * u.fst := by
    change u.snd = (u.fst)⁻¹ * u.snd * u.fst; field_simp [u.fst_ne_zero]
  rcases (agmDigraph_adj u' v').mp huv' with ⟨hvf, hvs⟩
  rw [hu'1] at hvf hvs; rw [one_mul] at hvs
  let d := v'.snd
  have hc_eq : v'.fst = (1 + d ^ 2) * 15 := by
    have h2 : (2 : ZMod 29) ≠ 0 := by decide
    have h2_15 : (2 : ZMod 29) * 15 = 1 := by decide
    rw [hvf, ← hvs]; field_simp [h2]; linear_combination -(1 + d ^ 2) * h2_15
  have hb_pair : IsAgmVertexPair ((1 : ZMod 29), d ^ 2) := by
    have hp := isAgmVertexPair_one_div u
    rwa [hu'2, ← hvs, mul_div_cancel_right₀ _ u.fst_ne_zero] at hp
  rw [isAgmVertexPair_iff] at hb_pair
  have hchar : ringChar (ZMod 29) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hv'_sq : (v'.fst * d) ^ 14 = 1 := by
    have hsq := v'.isSquare_mul
    rw [isSquare_iff_eq_zero_or_pow_div_two hchar, ZMod.card] at hsq
    exact hsq.resolve_left v'.mul_ne_zero'
  refine ⟨d, v'.snd_ne_zero, hb_pair.2.2.2.1.symm, fun h => hb_pair.2.2.2.2 (by rw [h]; ring), ?_⟩
  dsimp only; rw [← hc_eq]
  exact ⟨v'.fst_ne_zero, v'.fst_ne_snd, v'.fst_ne_neg_snd, hv'_sq,
    by rw [HasRatio, hvs, ← hu'2], by simp [v', α], by simp [d, v', α]⟩

private def step1Ratios29 : Finset (ZMod 29) := {5, 6, 9, 13, 16, 20, 23, 24}
private def step2Ratios29 : Finset (ZMod 29) := {6, 9, 20, 23}

private lemma norm_edge_step1_zmod29 : ∀ d : ZMod 29, d ≠ 0 → d ^ 2 ≠ 1 → d ^ 2 ≠ -1 →
    (1 + d ^ 2) * 15 ≠ 0 → (1 + d ^ 2) * 15 ≠ d → (1 + d ^ 2) * 15 ≠ -d →
    (((1 + d ^ 2) * 15) * d) ^ 14 = 1 → ∃ r ∈ step1Ratios29, d = r * ((1 + d ^ 2) * 15) := by decide

private lemma norm_edge_step2_zmod29 : ∀ d : ZMod 29, d ≠ 0 → d ^ 2 ∈ step1Ratios29 →
    (1 + d ^ 2) * 15 ≠ 0 → (1 + d ^ 2) * 15 ≠ d → (1 + d ^ 2) * 15 ≠ -d →
    (((1 + d ^ 2) * 15) * d) ^ 14 = 1 → ∃ r ∈ step2Ratios29, d = r * ((1 + d ^ 2) * 15) := by decide

private lemma norm_edge_step3_zmod29 : ∀ d : ZMod 29, d ≠ 0 → d ^ 2 ∈ step2Ratios29 →
    (1 + d ^ 2) * 15 ≠ 0 → (1 + d ^ 2) * 15 ≠ d → (1 + d ^ 2) * 15 ≠ -d →
    (((1 + d ^ 2) * 15) * d) ^ 14 = 1 → d ^ 2 = 6 ∨ d ^ 2 = 20 := by decide

private lemma norm_edge_cycle_forced_zmod29 : ∀ d : ZMod 29, d ≠ 0 → (d ^ 2 = 6 ∨ d ^ 2 = 20) →
    (1 + d ^ 2) * 15 ≠ 0 → (1 + d ^ 2) * 15 ≠ d → (1 + d ^ 2) * 15 ≠ -d →
    (((1 + d ^ 2) * 15) * d) ^ 14 = 1 →
    (d = 6 * ((1 + d ^ 2) * 15) ∨ d = 20 * ((1 + d ^ 2) * 15)) →
    (d ^ 2 = 6 ∧ (1 + d ^ 2) * 15 = 18 ∧ d = 21) ∨
      (d ^ 2 = 20 ∧ (1 + d ^ 2) * 15 = 25 ∧ d = 7) := by decide

private lemma cycle_vertex_ratio_zmod29 {n : ℕ} {C : DirectedCycle (agmDigraph (ZMod 29)) n}
    {v : AgmVertex (ZMod 29)} (hv : v ∈ C) : HasRatio v 6 ∨ HasRatio v 20 := by
  obtain ⟨u₁, hu₁C, h12⟩ := DirectedCycle.exists_mem_adj_left hv
  obtain ⟨u₀, _, h01⟩ := DirectedCycle.exists_mem_adj_left hu₁C
  obtain ⟨w, _, h23⟩ := DirectedCycle.exists_mem_adj_right hv
  obtain ⟨d₀, hd₀0, hd₀1, hd₀n1, hc₀0, hc₀d, hc₀nd, hsq₀, _, hu₁f, hu₁s⟩ :=
    exists_norm_edge_param_zmod29 h01
  obtain ⟨r₁, hr₁_mem, hdr₁⟩ := norm_edge_step1_zmod29 d₀ hd₀0 hd₀1 hd₀n1 hc₀0 hc₀d hc₀nd hsq₀
  have hu₁_rat : HasRatio u₁ r₁ := by rw [HasRatio, hu₁s, hu₁f]; linear_combination u₀.fst * hdr₁
  obtain ⟨d₁, hd₁0, _, _, hc₁0, hc₁d, hc₁nd, hsq₁, hu₁_d1, hvf, hvs⟩ :=
    exists_norm_edge_param_zmod29 h12
  obtain ⟨r₂, hr₂_mem, hdr₂⟩ := norm_edge_step2_zmod29 d₁ hd₁0
    (hasRatio_unique hu₁_rat hu₁_d1 ▸ hr₁_mem) hc₁0 hc₁d hc₁nd hsq₁
  have hv_rat : HasRatio v r₂ := by rw [HasRatio, hvs, hvf]; linear_combination u₁.fst * hdr₂
  obtain ⟨d₂, hd₂0, _, _, hc₂0, hc₂d, hc₂nd, hsq₂, hv_d2, _, _⟩ :=
    exists_norm_edge_param_zmod29 h23
  rcases norm_edge_step3_zmod29 d₂ hd₂0 (hasRatio_unique hv_rat hv_d2 ▸ hr₂_mem)
      hc₂0 hc₂d hc₂nd hsq₂ with h6 | h20
  · exact Or.inl (h6 ▸ hv_d2)
  · exact Or.inr (h20 ▸ hv_d2)

private def baseVert28_zmod29 : AgmVertex (ZMod 29) :=
  AgmVertex.mk' 1 6 (by decide) (by decide) ⟨8, by decide⟩ (by decide) (by decide)
private def unit18_zmod29 : (ZMod 29)ˣ := Units.mk0 18 (by decide)
private lemma orderOf_unit18_zmod29 : orderOf unit18_zmod29 = 28 :=
  orderOf_mk0_eq (by decide) (by decide) (by decide) (by decide)
private def rootedCycle28_zmod29 : RootedDirectedCycle (agmDigraph (ZMod 29)) 28 :=
  rootedCycleOfScaleStep baseVert28_zmod29 unit18_zmod29 (by decide) orderOf_unit18_zmod29
    (agmDigraph_adj_of_mul_two (by decide)
      (by simp only [baseVert28_zmod29, unit18_zmod29, fst_agmScaleAut, Units.val_mk0]; decide)
      (by simp only [baseVert28_zmod29, unit18_zmod29, snd_agmScaleAut, Units.val_mk0]; decide))

private def baseVert7_zmod29 : AgmVertex (ZMod 29) :=
  AgmVertex.mk' 1 20 (by decide) (by decide) ⟨7, by decide⟩ (by decide) (by decide)
private def unit25_zmod29 : (ZMod 29)ˣ := Units.mk0 25 (by decide)
private lemma orderOf_unit25_zmod29 : orderOf unit25_zmod29 = 7 :=
  orderOf_mk0_eq (by decide) (by decide) (by decide) (by decide)
private def rootedCycle7_zmod29 (g : (ZMod 29)ˣ) : RootedDirectedCycle (agmDigraph (ZMod 29)) 7 :=
  rootedCycleOfScaleStep (agmScaleAut g baseVert7_zmod29) unit25_zmod29 (by decide)
    orderOf_unit25_zmod29 (by
      rw [← agmScaleAut_mul, mul_comm, agmScaleAut_mul]
      exact (agmScaleAut g).map_rel_iff.mpr
        (agmDigraph_adj_of_mul_two (by decide)
          (by simp only [baseVert7_zmod29, unit25_zmod29, fst_agmScaleAut, Units.val_mk0]; decide)
          (by simp only [baseVert7_zmod29, unit25_zmod29, snd_agmScaleAut, Units.val_mk0]; decide)))

private lemma cycle_edge_forced_zmod29 {n : ℕ} (c : RootedDirectedCycle (agmDigraph (ZMod 29)) n)
    (i : ZMod n) :
    (HasRatio (c.toFun i) 6 ∧ c.toFun (i + 1) = agmScaleAut unit18_zmod29 (c.toFun i)) ∨
    (HasRatio (c.toFun i) 20 ∧ c.toFun (i + 1) = agmScaleAut unit25_zmod29 (c.toFun i)) := by
  have hri := cycle_vertex_ratio_zmod29 (C := DirectedCycle.mk c) (v := c.toFun i) ⟨i, rfl⟩
  have hri1 := cycle_vertex_ratio_zmod29 (C := DirectedCycle.mk c) (v := c.toFun (i + 1))
    ⟨i + 1, rfl⟩
  obtain ⟨d, hd0, _, _, hc0, hcd, hcnd, hsq, hb_eq, hvf, hvs⟩ :=
    exists_norm_edge_param_zmod29 (c.adj_succ i)
  have hd_in : d ^ 2 = 6 ∨ d ^ 2 = 20 := hri.imp (hasRatio_unique hb_eq) (hasRatio_unique hb_eq)
  have hd_next : d = 6 * ((1 + d ^ 2) * 15) ∨ d = 20 * ((1 + d ^ 2) * 15) :=
    hri1.imp
      (fun h6 => mul_left_cancel₀ (c.toFun i).fst_ne_zero
        (by rw [HasRatio, hvf, hvs] at h6; linear_combination h6))
      (fun h20 => mul_left_cancel₀ (c.toFun i).fst_ne_zero
        (by rw [HasRatio, hvf, hvs] at h20; linear_combination h20))
  rcases norm_edge_cycle_forced_zmod29 d hd0 hd_in hc0 hcd hcnd hsq hd_next with
    ⟨hd2, hc18, hd21⟩ | ⟨hd2, hc25, hd7⟩
  · left; refine ⟨hd2 ▸ hb_eq, AgmVertex.ext ?_ ?_⟩
    · rw [hvf, hc18, fst_agmScaleAut, unit18_zmod29, Units.val_mk0, mul_comm]
    · have hs : (c.toFun i).snd = 6 * (c.toFun i).fst := hd2 ▸ hb_eq
      rw [hvs, hd21, snd_agmScaleAut, unit18_zmod29, Units.val_mk0, hs,
        ← mul_assoc, show (18 : ZMod 29) * 6 = 21 by decide, mul_comm]
  · right; refine ⟨hd2 ▸ hb_eq, AgmVertex.ext ?_ ?_⟩
    · rw [hvf, hc25, fst_agmScaleAut, unit25_zmod29, Units.val_mk0, mul_comm]
    · have hs : (c.toFun i).snd = 20 * (c.toFun i).fst := hd2 ▸ hb_eq
      rw [hvs, hd7, snd_agmScaleAut, unit25_zmod29, Units.val_mk0, hs,
        ← mul_assoc, show (25 : ZMod 29) * 20 = 7 by decide, mul_comm]

private lemma rootedCycle_eq_scale_orbit_zmod29 {n : ℕ}
    (c : RootedDirectedCycle (agmDigraph (ZMod 29)) n) {b : ZMod 29} {r : (ZMod 29)ˣ}
    (hstep : ∀ i : ZMod n, HasRatio (c.toFun i) b → c.toFun (i + 1) = agmScaleAut r (c.toFun i))
    (h0 : HasRatio (c.toFun 0) b) :
    n = orderOf r ∧ ∀ k : ℕ, c.toFun (k : ZMod n) = agmScaleAut (r ^ k) (c.toFun 0) := by
  have : NeZero n := ⟨c.pos.ne'⟩
  have horbit : ∀ k : ℕ, c.toFun (k : ZMod n) = agmScaleAut (r ^ k) (c.toFun 0) ∧
      HasRatio (c.toFun (k : ZMod n)) b := by
    intro k; induction k with
    | zero => rw [Nat.cast_zero, pow_zero, agmScaleAut_one]; exact ⟨rfl, h0⟩
    | succ k ih =>
      push_cast; rw [hstep (k : ZMod n) ih.2, ih.1, ← agmScaleAut_mul, ← pow_succ']
      exact ⟨rfl, (hasRatio_scale _ _ _).mpr h0⟩
  have hret : c.toFun 0 = agmScaleAut (r ^ n) (c.toFun 0) := by simpa using (horbit n).1
  have hrn : r ^ n = 1 := Units.ext (mul_right_cancel₀ (c.toFun 0).fst_ne_zero
    (by simpa using (congrArg AgmVertex.fst hret).symm))
  have hle : orderOf r ≤ n := Nat.le_of_dvd c.pos (orderOf_dvd_of_pow_eq_one hrn)
  refine ⟨?_, fun k => (horbit k).1⟩
  by_contra hne
  have hlt : orderOf r < n := lt_of_le_of_ne hle (Ne.symm hne)
  have hcast_ne : ((orderOf r : ℕ) : ZMod n) ≠ 0 := fun h0_cast => by
    have := Nat.le_of_dvd (orderOf_pos r) ((ZMod.natCast_eq_zero_iff (orderOf r) n).mp h0_cast)
    omega
  exact hcast_ne (c.injective (by rw [(horbit (orderOf r)).1, pow_orderOf_eq_one, agmScaleAut_one]))

private lemma eq_rotate_of_orbit {n : ℕ} [NeZero n]
    (c base : RootedDirectedCycle (agmDigraph (ZMod 29)) n) {r : (ZMod 29)ˣ}
    {w : AgmVertex (ZMod 29)} (hord : orderOf r = n)
    (hbase : ∀ i : ZMod n, base.toFun i = agmScaleAut (r ^ i.val) w)
    (horbit : ∀ k : ℕ, c.toFun (k : ZMod n) = agmScaleAut (r ^ k) (c.toFun 0))
    {t : ℕ} (hc0 : c.toFun 0 = agmScaleAut (r ^ t) w) :
    c = base.rotate (t : ZMod n) := by
  apply RootedDirectedCycle.ext; intro i
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective i
  rw [horbit k, hc0, RootedDirectedCycle.rotate_toFun, hbase, ← agmScaleAut_mul, ← pow_add]
  have hdiv : k + t = n * ((k + t) / n) + ((k : ZMod n) + (t : ZMod n)).val := by
    rw [← Nat.cast_add, ZMod.val_natCast (n := n) (k + t)]; exact (Nat.div_add_mod (k + t) n).symm
  conv_lhs => rw [hdiv]
  rw [pow_add, pow_mul, ← hord, pow_orderOf_eq_one, one_pow, one_mul]

private lemma exists_pow_unit18_zmod29 (u : (ZMod 29)ˣ) : ∃ k < 28, unit18_zmod29 ^ k = u := by
  have hex : ∃ k ∈ Finset.range 28, (18 : ZMod 29) ^ k = (u : ZMod 29) := by
    have hu0 : (u : ZMod 29) ≠ 0 := u.ne_zero
    revert hu0; generalize (u : ZMod 29) = x; revert x; decide
  obtain ⟨k, hk, hpow⟩ := hex
  exact ⟨k, Finset.mem_range.mp hk, Units.ext (by simpa [unit18_zmod29] using hpow)⟩

private lemma exists_coset_unit25_zmod29 (u : (ZMod 29)ˣ) :
    ∃ g ∈ ({Units.mk0 1 (by decide), Units.mk0 2 (by decide),
      Units.mk0 4 (by decide), Units.mk0 8 (by decide)} : Finset (ZMod 29)ˣ),
      ∃ k < 7, g * unit25_zmod29 ^ k = u := by
  have hex : ∃ a ∈ ({(1 : ZMod 29), 2, 4, 8} : Finset (ZMod 29)),
      ∃ k ∈ Finset.range 7, a * (25 : ZMod 29) ^ k = (u : ZMod 29) := by
    have hu0 : (u : ZMod 29) ≠ 0 := u.ne_zero
    revert hu0; generalize (u : ZMod 29) = x; revert x; decide
  obtain ⟨a, ha, k, hk, hmul⟩ := hex
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨Units.mk0 1 (by decide), by simp, k, Finset.mem_range.mp hk,
      Units.ext (by simpa [unit25_zmod29] using hmul)⟩
  · exact ⟨Units.mk0 2 (by decide), by simp, k, Finset.mem_range.mp hk,
      Units.ext (by simpa [unit25_zmod29] using hmul)⟩
  · exact ⟨Units.mk0 4 (by decide), by simp, k, Finset.mem_range.mp hk,
      Units.ext (by simpa [unit25_zmod29] using hmul)⟩
  · exact ⟨Units.mk0 8 (by decide), by simp, k, Finset.mem_range.mp hk,
      Units.ext (by simpa [unit25_zmod29] using hmul)⟩

/-- Over `ZMod 29`, there is a unique oriented cycle of length `28`. -/
theorem numDirectedCycles_zmod_twenty_nine_twenty_eight :
    numDirectedCycles (ZMod 29) 28 = 1 := by
  rw [numDirectedCycles_def]
  have huniq : Unique (DirectedCycle (agmDigraph (ZMod 29)) 28) :=
    { default := DirectedCycle.mk rootedCycle28_zmod29
      uniq := DirectedCycle.ind fun c => by
        rcases cycle_vertex_ratio_zmod29 (C := DirectedCycle.mk c) (v := c.toFun 0) ⟨0, rfl⟩ with
          hr6 | hr20
        · obtain ⟨_, horbit⟩ := rootedCycle_eq_scale_orbit_zmod29 c
            (fun i hi => ((cycle_edge_forced_zmod29 c i).resolve_right
              (fun h => absurd (hasRatio_unique hi h.1) (by decide))).2) hr6
          obtain ⟨t, _, hpow⟩ := exists_pow_unit18_zmod29
            (Units.mk0 (c.toFun 0).fst (c.toFun 0).fst_ne_zero)
          have hc0_eq : c.toFun 0 = agmScaleAut (unit18_zmod29 ^ t) baseVert28_zmod29 := by
            rw [hpow]; refine AgmVertex.ext ?_ ?_
            · change (c.toFun 0).fst = (c.toFun 0).fst * 1; exact (mul_one _).symm
            · change (c.toFun 0).snd = (c.toFun 0).fst * 6; linear_combination hr6
          rw [eq_rotate_of_orbit c rootedCycle28_zmod29 orderOf_unit18_zmod29
            (fun _ => rfl) horbit hc0_eq, DirectedCycle.mk_rotate]
        · obtain ⟨hn7, _⟩ := rootedCycle_eq_scale_orbit_zmod29 c
            (fun i hi => ((cycle_edge_forced_zmod29 c i).resolve_left
              (fun h => absurd (hasRatio_unique hi h.1) (by decide))).2) hr20
          rw [orderOf_unit25_zmod29] at hn7; omega }
  exact Nat.card_unique

/-- Over `ZMod 29`, there are exactly `4` oriented cycles of length `7`. -/
theorem numDirectedCycles_zmod_twenty_nine_seven :
    numDirectedCycles (ZMod 29) 7 = 4 := by
  rw [numDirectedCycles_def]
  let g0 : (ZMod 29)ˣ := Units.mk0 1 (by decide)
  let g1 : (ZMod 29)ˣ := Units.mk0 2 (by decide)
  let g2 : (ZMod 29)ˣ := Units.mk0 4 (by decide)
  let g3 : (ZMod 29)ˣ := Units.mk0 8 (by decide)
  let f : Fin 4 → DirectedCycle (agmDigraph (ZMod 29)) 7 :=
    ![DirectedCycle.mk (rootedCycle7_zmod29 g0), DirectedCycle.mk (rootedCycle7_zmod29 g1),
      DirectedCycle.mk (rootedCycle7_zmod29 g2), DirectedCycle.mk (rootedCycle7_zmod29 g3)]
  have hinj_coset : ∀ {u v : (ZMod 29)ˣ},
      DirectedCycle.mk (rootedCycle7_zmod29 u) = DirectedCycle.mk (rootedCycle7_zmod29 v) →
      (u : ZMod 29) ^ 7 = (v : ZMod 29) ^ 7 := by
    intro u v heq
    obtain ⟨k, hk⟩ := DirectedCycle.mk_eq_mk_iff.mp heq
    have h0 := congrArg (fun x => (x.toFun 0).fst) hk
    simp only [RootedDirectedCycle.rotate_toFun, zero_add, rootedCycle7_zmod29,
      rootedCycleOfScaleStep, unit25_zmod29, fst_agmScaleAut, ZMod.val_zero, pow_zero,
      Units.val_one, one_mul, Units.val_pow_eq_pow_val, Units.val_mk0] at h0
    change (v : ZMod 29) * 1 = (25 : ZMod 29) ^ k.val * ((u : ZMod 29) * 1) at h0
    have hp7 := congrArg (fun x : ZMod 29 => x ^ 7) h0
    have h25_7 : ((25 : ZMod 29) ^ k.val) ^ 7 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, show (25 : ZMod 29) ^ 7 = 1 by decide, one_pow]
    simpa [mul_pow, h25_7] using hp7.symm
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij => ?_, DirectedCycle.ind fun c => ?_⟩
    · fin_cases i <;> fin_cases j
      all_goals
        first
        | rfl
        | (exfalso; have ht := hinj_coset hij
           simp only [g0, g1, g2, g3, Units.val_mk0] at ht; revert ht; decide)
    · rcases cycle_vertex_ratio_zmod29 (C := DirectedCycle.mk c) (v := c.toFun 0) ⟨0, rfl⟩ with
        hr6 | hr20
      · obtain ⟨hn28, _⟩ := rootedCycle_eq_scale_orbit_zmod29 c
          (fun i hi => ((cycle_edge_forced_zmod29 c i).resolve_right
            (fun h => absurd (hasRatio_unique hi h.1) (by decide))).2) hr6
        rw [orderOf_unit18_zmod29] at hn28; omega
      · obtain ⟨_, horbit⟩ := rootedCycle_eq_scale_orbit_zmod29 c
          (fun i hi => ((cycle_edge_forced_zmod29 c i).resolve_left
            (fun h => absurd (hasRatio_unique hi h.1) (by decide))).2) hr20
        obtain ⟨g, hg_mem, t, _, hgt⟩ := exists_coset_unit25_zmod29
          (Units.mk0 (c.toFun 0).fst (c.toFun 0).fst_ne_zero)
        have hc0_eq : c.toFun 0 =
            agmScaleAut (unit25_zmod29 ^ t) (agmScaleAut g baseVert7_zmod29) := by
          rw [← agmScaleAut_mul, mul_comm, hgt]; refine AgmVertex.ext ?_ ?_
          · change (c.toFun 0).fst = (c.toFun 0).fst * 1; exact (mul_one _).symm
          · change (c.toFun 0).snd = (c.toFun 0).fst * 20; linear_combination hr20
        have hmk : DirectedCycle.mk c = DirectedCycle.mk (rootedCycle7_zmod29 g) := by
          rw [eq_rotate_of_orbit c (rootedCycle7_zmod29 g) orderOf_unit25_zmod29
            (fun _ => rfl) horbit hc0_eq, DirectedCycle.mk_rotate]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg_mem
        rcases hg_mem with rfl | rfl | rfl | rfl
        · exact ⟨0, hmk.symm⟩
        · exact ⟨1, hmk.symm⟩
        · exact ⟨2, hmk.symm⟩
        · exact ⟨3, hmk.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

/-- Over `ZMod 29`, there are no oriented cycles of any length other than `7` or `28`. -/
theorem numDirectedCycles_zmod_twenty_nine_eq_zero_of_ne (n : ℕ) (hn7 : n ≠ 7) (hn28 : n ≠ 28) :
    numDirectedCycles (ZMod 29) n = 0 := by
  rw [numDirectedCycles_def]
  have hemp : IsEmpty (DirectedCycle (agmDigraph (ZMod 29)) n) :=
    ⟨DirectedCycle.ind fun c => by
      rcases cycle_vertex_ratio_zmod29 (C := DirectedCycle.mk c) (v := c.toFun 0) ⟨0, rfl⟩ with
        hr6 | hr20
      · obtain ⟨heq, _⟩ := rootedCycle_eq_scale_orbit_zmod29 c
          (fun i hi => ((cycle_edge_forced_zmod29 c i).resolve_right
            (fun h => absurd (hasRatio_unique hi h.1) (by decide))).2) hr6
        exact hn28 (heq.trans orderOf_unit18_zmod29)
      · obtain ⟨heq, _⟩ := rootedCycle_eq_scale_orbit_zmod29 c
          (fun i hi => ((cycle_edge_forced_zmod29 c i).resolve_left
            (fun h => absurd (hasRatio_unique hi h.1) (by decide))).2) hr20
        exact hn7 (heq.trans orderOf_unit25_zmod29)⟩
  exact @Nat.card_of_isEmpty _ hemp

private def compCoeff29 (a b : ZMod 29) : ZMod 29 :=
  if b = 4 * a ∨ b = 5 * a ∨ b = 6 * a ∨ b = 22 * a ∨ b = 23 * a ∨ b = 24 * a then 0
  else if b = 7 * a ∨ b = 25 * a then -1 else 1

private def compTag29 (v : AgmVertex (ZMod 29)) : ZMod 29 := v.fst ^ 7 * compCoeff29 v.fst v.snd

private lemma compCoeff29_mul (a b x : ZMod 29) (hx : x ≠ 0) :
    compCoeff29 (x * a) (x * b) = compCoeff29 a b := by
  have hcancel : ∀ r : ZMod 29, x * b = r * (x * a) ↔ b = r * a := fun r =>
    ⟨fun h => mul_left_cancel₀ hx (by linear_combination h), fun h => by linear_combination x * h⟩
  simp only [compCoeff29, hcancel]

private lemma compCoeff29_norm_edge :
    ∀ d : ZMod 29, d ≠ 0 → d ^ 2 ≠ 1 → d ^ 2 ≠ -1 →
      (1 + d ^ 2) * 15 ≠ 0 → (1 + d ^ 2) * 15 ≠ d → (1 + d ^ 2) * 15 ≠ -d →
      (((1 + d ^ 2) * 15) * d) ^ 14 = 1 →
      compCoeff29 1 (d ^ 2) =
        ((1 + d ^ 2) * 15) ^ 7 * compCoeff29 ((1 + d ^ 2) * 15) d := by decide

private lemma compTag29_eq_of_adj {u v : AgmVertex (ZMod 29)}
    (huv : (agmDigraph (ZMod 29)).Adj u v) : compTag29 u = compTag29 v := by
  obtain ⟨d, hd0, hd1, hdn1, hc0, hcd, hcnd, hsq, hb_eq, hvf, hvs⟩ :=
    exists_norm_edge_param_zmod29 huv
  have hnorm := compCoeff29_norm_edge d hd0 hd1 hdn1 hc0 hcd hcnd hsq
  have hus : u.snd = u.fst * d ^ 2 := by linear_combination hb_eq
  have hcu : compCoeff29 u.fst u.snd = compCoeff29 1 (d ^ 2) := by
    rw [hus]; simpa only [mul_one] using compCoeff29_mul 1 (d ^ 2) u.fst u.fst_ne_zero
  have hcv : compCoeff29 v.fst v.snd = compCoeff29 ((1 + d ^ 2) * 15) d := by
    rw [hvf, hvs]; exact compCoeff29_mul ((1 + d ^ 2) * 15) d u.fst u.fst_ne_zero
  rw [compTag29, compTag29, hcu, hcv, hvf, mul_pow, mul_assoc, hnorm]

private lemma compTag29_eq_of_walk {u v : AgmVertex (ZMod 29)}
    (p : (agmUnderlyingGraph (ZMod 29)).Walk u v) : compTag29 u = compTag29 v := by
  have hodd : Odd (Fintype.card (ZMod 29)) := by rw [ZMod.card]; decide
  induction p with
  | nil => rfl
  | cons hxy _ ih =>
    exact ((agmUnderlyingGraph_adj_of_odd_card hodd _ _).mp hxy).elim
      (fun h => (compTag29_eq_of_adj h).trans ih) (fun h => (compTag29_eq_of_adj h).symm.trans ih)

private lemma connectedComponentMk_eq_of_digraph_adj {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {u v : AgmVertex F} (huv : (agmDigraph F).Adj u v) :
    (agmUnderlyingGraph F).connectedComponentMk u =
      (agmUnderlyingGraph F).connectedComponentMk v :=
  SimpleGraph.ConnectedComponent.eq.mpr
    (SimpleGraph.Adj.reachable ((agmUnderlyingGraph_adj_of_odd_card hq u v).mpr (Or.inl huv)))

/-- Over `ZMod 29`, the AGM graph has exactly `5` connected components. -/
theorem numAgmComponents_zmod_twenty_nine : numAgmComponents (ZMod 29) = 5 := by
  rw [numAgmComponents_def]
  have hodd : Odd (Fintype.card (ZMod 29)) := by rw [ZMod.card]; decide
  let g0 : (ZMod 29)ˣ := Units.mk0 1 (by decide)
  let g1 : (ZMod 29)ˣ := Units.mk0 2 (by decide)
  let g2 : (ZMod 29)ˣ := Units.mk0 4 (by decide)
  let g3 : (ZMod 29)ˣ := Units.mk0 8 (by decide)
  let f : Fin 5 → (agmUnderlyingGraph (ZMod 29)).ConnectedComponent :=
    ![(agmUnderlyingGraph (ZMod 29)).connectedComponentMk baseVert28_zmod29,
      (agmUnderlyingGraph (ZMod 29)).connectedComponentMk (agmScaleAut g0 baseVert7_zmod29),
      (agmUnderlyingGraph (ZMod 29)).connectedComponentMk (agmScaleAut g1 baseVert7_zmod29),
      (agmUnderlyingGraph (ZMod 29)).connectedComponentMk (agmScaleAut g2 baseVert7_zmod29),
      (agmUnderlyingGraph (ZMod 29)).connectedComponentMk (agmScaleAut g3 baseVert7_zmod29)]
  let InRange (w : AgmVertex (ZMod 29)) : Prop :=
    ∃ i : Fin 5, f i = (agmUnderlyingGraph (ZMod 29)).connectedComponentMk w
  have horbit_comp : ∀ {n : ℕ} (c : RootedDirectedCycle (agmDigraph (ZMod 29)) n) (k : ℕ),
      (agmUnderlyingGraph (ZMod 29)).connectedComponentMk (c.toFun 0) =
      (agmUnderlyingGraph (ZMod 29)).connectedComponentMk (c.toFun (k : ZMod n)) := fun c k =>
    SimpleGraph.ConnectedComponent.eq.mpr
      (SimpleGraph.ConnectedComponent.reachable_of_mem_supp _
        SimpleGraph.ConnectedComponent.connectedComponentMk_mem
        (mem_same_component_of_rootedCycle hodd c ⟨(k : ZMod _), rfl⟩))
  have hscale28 : ∀ α : (ZMod 29)ˣ, InRange (agmScaleAut α baseVert28_zmod29) := by
    intro α; obtain ⟨k, hk28, hk⟩ := exists_pow_unit18_zmod29 α
    have hc := horbit_comp rootedCycle28_zmod29 k
    simp only [rootedCycle28_zmod29, rootedCycleOfScaleStep, ZMod.val_zero, pow_zero,
      agmScaleAut_one, ZMod.val_natCast_of_lt hk28, hk] at hc
    exact ⟨0, hc⟩
  have hscale7 : ∀ α : (ZMod 29)ˣ, InRange (agmScaleAut α baseVert7_zmod29) := by
    intro α; obtain ⟨g, hg_mem, k, hk7, hgk⟩ := exists_coset_unit25_zmod29 α
    have hc := horbit_comp (rootedCycle7_zmod29 g) k
    dsimp only [rootedCycle7_zmod29, rootedCycleOfScaleStep] at hc
    rw [ZMod.val_zero, pow_zero, agmScaleAut_one, ZMod.val_natCast_of_lt hk7,
      ← agmScaleAut_mul, mul_comm, hgk] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg_mem
    rcases hg_mem with rfl | rfl | rfl | rfl
    · exact ⟨1, hc⟩
    · exact ⟨2, hc⟩
    · exact ⟨3, hc⟩
    · exact ⟨4, hc⟩
  have hstep_fwd : ∀ (b : ZMod 29) (hb : IsAgmVertexPair (1, b)) (β : (ZMod 29)ˣ)
      (b' : ZMod 29) (hb' : IsAgmVertexPair (1, b')),
      2 * (β : ZMod 29) = 1 + b → ((β : ZMod 29) * b') ^ 2 = b →
      (∀ α, InRange (agmScaleAut α (agmVertexOfFstOne b' hb'))) →
      ∀ α, InRange (agmScaleAut α (agmVertexOfFstOne b hb)) := by
    intro b hb β b' hb' hf hs hin α
    have hadj := agmDigraph_adj_of_mul_two (by decide)
      (u := agmVertexOfFstOne b hb) (v := agmScaleAut β (agmVertexOfFstOne b' hb'))
      (by simpa using hf) (by simpa using hs)
    obtain ⟨i, hi⟩ := hin (α * β)
    refine ⟨i, hi.trans ?_⟩
    rw [agmScaleAut_mul]
    exact (connectedComponentMk_eq_of_digraph_adj hodd ((agmScaleAut α).map_rel_iff.mpr hadj)).symm
  have hstep_bwd : ∀ (b : ZMod 29) (hb : IsAgmVertexPair (1, b)) (β : (ZMod 29)ˣ)
      (b' : ZMod 29) (hb' : IsAgmVertexPair (1, b')),
      2 * (β : ZMod 29) = 1 + b' → ((β : ZMod 29) * b) ^ 2 = b' →
      (∀ α, InRange (agmScaleAut α (agmVertexOfFstOne b' hb'))) →
      ∀ α, InRange (agmScaleAut α (agmVertexOfFstOne b hb)) := by
    intro b hb β b' hb' hf hs hin α
    have hadj := agmDigraph_adj_of_mul_two (by decide)
      (u := agmVertexOfFstOne b' hb') (v := agmScaleAut β (agmVertexOfFstOne b hb))
      (by simpa using hf) (by simpa using hs)
    obtain ⟨i, hi⟩ := hin (α * β⁻¹)
    refine ⟨i, hi.trans ?_⟩
    have hm : agmScaleAut α (agmVertexOfFstOne b hb) =
        agmScaleAut (α * β⁻¹) (agmScaleAut β (agmVertexOfFstOne b hb)) := by
      rw [← agmScaleAut_mul, inv_mul_cancel_right]
    rw [hm]
    exact connectedComponentMk_eq_of_digraph_adj hodd
      ((agmScaleAut (α * β⁻¹)).map_rel_iff.mpr hadj)
  have hb6 : IsAgmVertexPair ((1 : ZMod 29), 6) := (mem_normRatios29_iff 6).mp (by decide)
  have hb5 : IsAgmVertexPair ((1 : ZMod 29), 5) := (mem_normRatios29_iff 5).mp (by decide)
  have hb4 : IsAgmVertexPair ((1 : ZMod 29), 4) := (mem_normRatios29_iff 4).mp (by decide)
  have hb20 : IsAgmVertexPair ((1 : ZMod 29), 20) := (mem_normRatios29_iff 20).mp (by decide)
  have hb16 : IsAgmVertexPair ((1 : ZMod 29), 16) := (mem_normRatios29_iff 16).mp (by decide)
  have hb7 : IsAgmVertexPair ((1 : ZMod 29), 7) := (mem_normRatios29_iff 7).mp (by decide)
  have hin6 : ∀ α, InRange (agmScaleAut α (agmVertexOfFstOne 6 hb6)) := fun α => by
    rw [show agmVertexOfFstOne 6 hb6 = baseVert28_zmod29 by ext <;> rfl]; exact hscale28 α
  have hin20 : ∀ α, InRange (agmScaleAut α (agmVertexOfFstOne 20 hb20)) := fun α => by
    rw [show agmVertexOfFstOne 20 hb20 = baseVert7_zmod29 by ext <;> rfl]; exact hscale7 α
  have hin5 := hstep_fwd 5 hb5 (Units.mk0 3 (by decide)) 6 hb6 (by decide) (by decide) hin6
  have hin4 := hstep_fwd 4 hb4 (Units.mk0 17 (by decide)) 5 hb5 (by decide) (by decide) hin5
  have hin16 := hstep_fwd 16 hb16 (Units.mk0 23 (by decide)) 20 hb20 (by decide) (by decide) hin20
  have hin7 := hstep_fwd 7 hb7 (Units.mk0 4 (by decide)) 16 hb16 (by decide) (by decide) hin16
  have hin_all : ∀ (b : ZMod 29) (hb : IsAgmVertexPair (1, b)) (α : (ZMod 29)ˣ),
      InRange (agmScaleAut α (agmVertexOfFstOne b hb)) := by
    intro b hb α
    have hmem : b ∈ normRatios29 := (mem_normRatios29_iff b).mpr hb
    simp only [normRatios29, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hin4 α
    · exact hin5 α
    · exact hin6 α
    · exact hin7 α
    · exact hstep_bwd 9 hb (Units.mk0 25 (by decide)) 20 hb20 (by decide) (by decide) hin20 α
    · exact hstep_bwd 13 hb (Units.mk0 4 (by decide)) 7 hb7 (by decide) (by decide) hin7 α
    · exact hin16 α
    · exact hin20 α
    · exact hstep_fwd 22 hb (Units.mk0 26 (by decide)) 5 hb5 (by decide) (by decide) hin5 α
    · exact hstep_bwd 23 hb (Units.mk0 18 (by decide)) 6 hb6 (by decide) (by decide) hin6 α
    · exact hstep_bwd 24 hb (Units.mk0 17 (by decide)) 4 hb4 (by decide) (by decide) hin4 α
    · exact hstep_fwd 25 hb (Units.mk0 13 (by decide)) 16 hb16 (by decide) (by decide) hin16 α
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij => ?_, SimpleGraph.ConnectedComponent.ind fun v => ?_⟩
    · fin_cases i <;> fin_cases j
      all_goals
        first
        | rfl
        | (exfalso; obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hij
           have ht := compTag29_eq_of_walk p
           simp only [compTag29, compCoeff29, baseVert28_zmod29, baseVert7_zmod29,
             g0, g1, g2, g3, fst_agmScaleAut, snd_agmScaleAut, Units.val_mk0] at ht
           revert ht; decide)
    · rw [((equivUnitsProdVertsWithFstOne (ZMod 29)).right_inv v).symm]
      exact hin_all (v.snd / v.fst) (isAgmVertexPair_one_div v) (Units.mk0 v.fst v.fst_ne_zero)
  rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]

/-! ### Challenge for $q \equiv 1 \pmod 8$ and obstruction for $q \equiv 9 \pmod{16}$ -/

/-- Every finite field `F` with `Fintype.card F % 8 = 1` contains a primitive eighth root of
unity. -/
theorem exists_isPrimitiveRoot_eight_of_mod_eight_eq_one {F : Type*} [Field F] [Fintype F]
    (hq : Fintype.card F % 8 = 1) : ∃ ζ : F, IsPrimitiveRoot ζ 8 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  let m := (Fintype.card F - 1) / 8
  have hm_pos : 0 < m := by omega
  have hm_mul : Fintype.card F - 1 = 8 * m := by omega
  have hord_pow : orderOf (g ^ m) = 8 := by
    rw [orderOf_pow' g hm_pos.ne', hord, hm_mul, Nat.gcd_mul_left_left,
      Nat.mul_div_cancel _ hm_pos]
  exact ⟨((g ^ m : Fˣ) : F), IsPrimitiveRoot.coe_units_iff.mpr
    (IsPrimitiveRoot.iff_orderOf.mpr hord_pow)⟩

/-- Over any finite field `F` with `Fintype.card F % 16 = 9`, no primitive eighth root of unity in
`F` is a square. -/
theorem not_isSquare_isPrimitiveRoot_eight_of_mod_sixteen_eq_nine
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F % 16 = 9)
    {ζ : F} (hζ : IsPrimitiveRoot ζ 8) : ¬IsSquare ζ := by
  rintro ⟨r, hr⟩
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by decide)
  have hr0 : r ≠ 0 := by rintro rfl; exact hζ0 (by simpa using hr)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Fintype.card F = 16 * k + 9 := ⟨Fintype.card F / 16, by omega⟩
  have hpow1 : ζ ^ (8 * k + 4) = 1 := by
    calc
      ζ ^ (8 * k + 4) = (r ^ 2) ^ (8 * k + 4) := by rw [hr, sq]
      _ = r ^ (2 * (8 * k + 4)) := (pow_mul r 2 (8 * k + 4)).symm
      _ = r ^ (Fintype.card F - 1) := by congr 1; omega
      _ = 1 := FiniteField.pow_card_sub_one_eq_one r hr0
  have hpow4 : ζ ^ (8 * k + 4) = ζ ^ 4 := by
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  exact hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide) (hpow4 ▸ hpow1)

/-- Over any finite field `F` with `Fintype.card F % 16 = 9`, `quadCharHom F` takes the value `-1`
on every primitive eighth root of unity in `F`. -/
theorem quadCharHom_isPrimitiveRoot_eight_of_mod_sixteen_eq_nine
    {F : Type*} [Field F] [Fintype F] (hq : Fintype.card F % 16 = 9)
    {ζ : F} (hζ : IsPrimitiveRoot ζ 8) :
    quadCharHom F (Units.mk0 ζ (hζ.ne_zero (by decide))) = -1 := by
  rw [quadCharHom_eq_neg_one_iff, Units.val_mk0]
  exact not_isSquare_isPrimitiveRoot_eight_of_mod_sixteen_eq_nine hq hζ

/-- For any AGM vertex `v` over a finite field of odd cardinality, the candidate next arithmetic
mean `(v.fst + v.snd) / 2` is nonzero. -/
theorem next_agm_fst_ne_zero {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) (v : AgmVertex F) : (v.fst + v.snd) / 2 ≠ 0 :=
  div_ne_zero (add_eq_zero_iff_eq_neg.not.mpr v.fst_ne_neg_snd) (two_ne_zero_of_odd_card hq)

private lemma isSquare_next_agm_fst_of_isSquareVertex {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {u v : AgmVertex F} (huv : (agmDigraph F).Adj u v)
    (hu : u.IsSquareVertex) : IsSquare ((v.fst + v.snd) / 2) := by
  rw [AgmVertex.isSquareVertex_def] at hu
  rcases hu with ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
  rw [agmDigraph_adj] at huv
  rcases huv with ⟨hvf, hvs⟩
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hq
  have hvs_sq : v.snd ^ 2 = (A * B) ^ 2 := by linear_combination hvs + u.snd * hA + A ^ 2 * hB
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hvs_sq with hAB | hAB
  · exact ⟨(A + B) / 2, by rw [hvf, hAB, hA, hB]; field_simp [h2]; ring⟩
  · exact ⟨(A - B) / 2, by rw [hvf, hAB, hA, hB]; field_simp [h2]; ring⟩

/-- Along any directed edge `u → v` in `agmDigraph F` over a finite field of odd cardinality, the
candidate next arithmetic mean `(v.fst + v.snd) / 2` has the same quadratic character as `u.fst`
(even when `(v.fst + v.snd) / 2` has no child in `AgmVertex F`). -/
theorem quadCharHom_next_agm_fst_eq {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {u v : AgmVertex F} (huv : (agmDigraph F).Adj u v) :
    quadCharHom F (Units.mk0 ((v.fst + v.snd) / 2) (next_agm_fst_ne_zero hq v)) =
      quadCharHom F (Units.mk0 u.fst u.fst_ne_zero) := by
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_odd_card hq
  by_cases hu : u.IsSquareVertex
  · rw [(quadCharHom_eq_one_iff _).mpr (isSquare_next_agm_fst_of_isSquareVertex hq huv hu),
      (quadCharHom_eq_one_iff _).mpr ((isSquareVertex_iff_isSquare_fst u).mp hu)]
  · obtain ⟨α₀, hα₀⟩ := FiniteField.exists_nonsquare hchar
    let α : Fˣ := Units.mk0 α₀ (by rintro rfl; exact hα₀ IsSquare.zero)
    have hα : ¬IsSquare (α : F) := hα₀
    have hsq_scaled := isSquare_next_agm_fst_of_isSquareVertex hq
      ((agmScaleAut α).map_rel_iff.mpr huv)
      ((isSquareVertex_agmScaleAut_of_not_isSquare hα u).mpr hu)
    have hnot_next : ¬IsSquare ((v.fst + v.snd) / 2) := by
      rintro ⟨r, hr⟩
      have hmul : ((agmScaleAut α v).fst + (agmScaleAut α v).snd) / 2 =
          (α : F) * ((v.fst + v.snd) / 2) := by simp [← mul_add, mul_div_assoc]
      have hr0 : r ≠ 0 := by rintro rfl; exact next_agm_fst_ne_zero hq v (by simpa using hr)
      rw [hmul, hr] at hsq_scaled
      obtain ⟨s, hs⟩ := hsq_scaled
      exact hα ⟨s / r, by field_simp [hr0]; linear_combination hs⟩
    rw [(quadCharHom_eq_neg_one_iff _).mpr hnot_next,
      (quadCharHom_eq_neg_one_iff _).mpr ((isSquareVertex_iff_isSquare_fst u).not.mp hu)]

/-- In any three-step AGM branching diagram `u₁ → u₂ → u₃` and `u₁ → u₂' → u₄` over a finite
field `F` of odd cardinality, for candidate third-step pairs `(a₅, b₄)` and `(a₇, b₅)` defined by
`a₅ = (u₃.fst + u₃.snd) / 2`, `b₄ ^ 2 = u₃.fst * u₃.snd`, `a₇ = (u₄.fst + u₄.snd) / 2`, and
`b₅ ^ 2 = u₄.fst * u₄.snd`, the arithmetic means `a₅` and `a₇` both have the same quadratic
character as `u₂.fst`, and $\phi_q(a_5 b_4 a_7 b_5) = \phi_q(b_4 b_5)$. -/
theorem quadCharHom_three_step_branch_prod {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) {u₁ u₂ u₂' u₃ u₄ : AgmVertex F}
    (h12 : (agmDigraph F).Adj u₁ u₂) (h12' : (agmDigraph F).Adj u₁ u₂')
    (h23 : (agmDigraph F).Adj u₂ u₃) (h24 : (agmDigraph F).Adj u₂' u₄)
    {b₄ b₅ : F} (hb₄ : b₄ ^ 2 = u₃.fst * u₃.snd) (hb₅ : b₅ ^ 2 = u₄.fst * u₄.snd) :
    let a₅ := (u₃.fst + u₃.snd) / 2
    let a₇ := (u₄.fst + u₄.snd) / 2
    have ha₅ : a₅ ≠ 0 := next_agm_fst_ne_zero hq u₃
    have ha₇ : a₇ ≠ 0 := next_agm_fst_ne_zero hq u₄
    have hb₄0 : b₄ ≠ 0 := fun h => u₃.mul_ne_zero' (by linear_combination -hb₄ + b₄ * h)
    have hb₅0 : b₅ ≠ 0 := fun h => u₄.mul_ne_zero' (by linear_combination -hb₅ + b₅ * h)
    quadCharHom F (Units.mk0 a₅ ha₅) = quadCharHom F (Units.mk0 u₂.fst u₂.fst_ne_zero) ∧
      quadCharHom F (Units.mk0 a₇ ha₇) = quadCharHom F (Units.mk0 u₂.fst u₂.fst_ne_zero) ∧
      quadCharHom F (Units.mk0 (a₅ * b₄ * a₇ * b₅)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero ha₅ hb₄0) ha₇) hb₅0)) =
        quadCharHom F (Units.mk0 (b₄ * b₅) (mul_ne_zero hb₄0 hb₅0)) := by
  intro a₅ a₇ ha₅ ha₇ hb₄0 hb₅0
  have hu2_fst : u₂'.fst = u₂.fst :=
    ((agmDigraph_adj u₁ u₂').mp h12').1.trans ((agmDigraph_adj u₁ u₂).mp h12).1.symm
  have hqa5 := quadCharHom_next_agm_fst_eq hq h23
  have hqa7 : quadCharHom F (Units.mk0 a₇ ha₇) =
      quadCharHom F (Units.mk0 u₂.fst u₂.fst_ne_zero) :=
    (quadCharHom_next_agm_fst_eq hq h24).trans (congrArg (quadCharHom F) (Units.ext hu2_fst))
  refine ⟨hqa5, hqa7, ?_⟩
  have hsplit : Units.mk0 (a₅ * b₄ * a₇ * b₅)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ha₅ hb₄0) ha₇) hb₅0) =
      (Units.mk0 a₅ ha₅ * Units.mk0 a₇ ha₇) * Units.mk0 (b₄ * b₅) (mul_ne_zero hb₄0 hb₅0) :=
    Units.ext (by simp; ring)
  rw [hsplit, map_mul, map_mul, hqa5, hqa7, ← sq, quadCharHom_sq, one_mul]

private lemma not_hasChild_zmod73_of_non_sq (u : AgmVertex (ZMod 73)) (c d : ZMod 73)
    (hc : 2 * c = u.fst + u.snd) (hd : u.fst * u.snd = d ^ 2)
    (h1 : ¬(c * d = 0 ∨ (c * d) ^ 36 = 1)) (h2 : ¬(c * (-d) = 0 ∨ (c * (-d)) ^ 36 = 1)) :
    ¬HasChild (agmDigraph (ZMod 73)) u := by
  have hchar : ringChar (ZMod 73) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  rw [hasChild_iff]
  rintro ⟨w, hw⟩
  rcases (agmDigraph_adj u w).mp hw with ⟨hwf, hws⟩
  have hwf_c : w.fst = c := by
    rw [hwf]; field_simp [show (2 : ZMod 73) ≠ 0 by decide]; linear_combination -hc
  have hsq := w.isSquare_mul
  rw [isSquare_iff_eq_zero_or_pow_div_two hchar, ZMod.card, hwf_c] at hsq
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hws.trans hd)).elim (fun hs => h1 (hs ▸ hsq))
    (fun hs => h2 (hs ▸ hsq))

/-- Explicit obstruction over `ZMod 73` (`73 % 16 = 9`): there exist a primitive eighth root of
unity `ζ₈ : ZMod 73`, a valid two-level AGM tree `u₁ → u₂ → u₃` and `u₁ → u₂' → u₄` with
`u₂' = (u₂.fst, -u₂.snd)` and `u₄.snd = ζ₈ ^ 2 * u₃.snd`, and third-step geometric means `b₄, b₅`
such that `IsSquare (b₄ * b₅)` holds (so `b₄ * b₅` is not of the form `s ^ 2 * ζ₈`) and neither
`u₃` nor `u₄` has any child in `agmDigraph (ZMod 73)`. -/
theorem exists_three_step_square_geom_prod_zmod_seventy_three :
    Fintype.card (ZMod 73) % 16 = 9 ∧
      ∃ (ζ₈ : ZMod 73), IsPrimitiveRoot ζ₈ 8 ∧
        ∃ (u₁ u₂ u₂' u₃ u₄ : AgmVertex (ZMod 73)) (b₄ b₅ : ZMod 73),
          (agmDigraph (ZMod 73)).Adj u₁ u₂ ∧ (agmDigraph (ZMod 73)).Adj u₁ u₂' ∧
          u₂'.fst = u₂.fst ∧ u₂'.snd = -u₂.snd ∧
          (agmDigraph (ZMod 73)).Adj u₂ u₃ ∧ (agmDigraph (ZMod 73)).Adj u₂' u₄ ∧
          u₄.snd = ζ₈ ^ 2 * u₃.snd ∧ b₄ ^ 2 = u₃.fst * u₃.snd ∧ b₅ ^ 2 = u₄.fst * u₄.snd ∧
          IsSquare (b₄ * b₅) ∧ (¬∃ s : ZMod 73, b₄ * b₅ = s ^ 2 * ζ₈) ∧
          ¬HasChild (agmDigraph (ZMod 73)) u₃ ∧ ¬HasChild (agmDigraph (ZMod 73)) u₄ := by
  have hζ10 : IsPrimitiveRoot (10 : ZMod 73) 8 := by
    rw [← Units.val_mk0 (a := (10 : ZMod 73)) (by decide), IsPrimitiveRoot.coe_units_iff,
      IsPrimitiveRoot.iff_orderOf]
    exact orderOf_mk0_eq (by decide) (by decide) (by decide) (by decide)
  let mk73 (a b r : ZMod 73) (ha : a ≠ 0) (hb : b ≠ 0) (hr : a * b = r * r)
      (hne : a ≠ b) (hneg : a ≠ -b) : AgmVertex (ZMod 73) :=
    AgmVertex.mk' a b ha hb ⟨r, hr⟩ hne hneg
  let u₁ := mk73 1 6 15 (by decide) (by decide) (by decide) (by decide) (by decide)
  let u₂ := mk73 40 15 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  let u₂' := mk73 40 58 35 (by decide) (by decide) (by decide) (by decide) (by decide)
  let u₃ := mk73 64 4 16 (by decide) (by decide) (by decide) (by decide) (by decide)
  let u₄ := mk73 49 35 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hnot_zeta : ¬∃ s : ZMod 73, (16 : ZMod 73) * 6 = s ^ 2 * 10 := by
    rintro ⟨s, hs⟩; have hs0 : s ≠ 0 := by rintro rfl; revert hs; decide
    have h10 : 10 * s ^ 2 = (60 : ZMod 73) ^ 2 := by rw [mul_comm, ← hs]; decide
    exact not_isSquare_isPrimitiveRoot_eight_of_mod_sixteen_eq_nine (by rw [ZMod.card]) hζ10
      ⟨60 / s, by field_simp [hs0]; linear_combination h10⟩
  exact ⟨by rw [ZMod.card], 10, hζ10, u₁, u₂, u₂', u₃, u₄, 16, 6,
    agmDigraph_adj_of_mul_two (by decide) (by decide) (by decide),
    agmDigraph_adj_of_mul_two (by decide) (by decide) (by decide), rfl, by decide,
    agmDigraph_adj_of_mul_two (by decide) (by decide) (by decide),
    agmDigraph_adj_of_mul_two (by decide) (by decide) (by decide),
    by decide, by decide, by decide, ⟨60, by decide⟩, hnot_zeta,
    not_hasChild_zmod73_of_non_sq u₃ 34 16 (by decide) (by decide) (by decide) (by decide),
    not_hasChild_zmod73_of_non_sq u₄ 42 6 (by decide) (by decide) (by decide) (by decide)⟩

end Papers.arxiv_2501_00577
