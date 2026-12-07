module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taizo Sadahiro, "A quotient-lifting
   approach to the Hamiltonicity of the cylindrical 5-puzzle graph", arXiv:2507.03926,
   https://arxiv.org/abs/2507.03926v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03926.QuotientLifting

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Symmetry Subgroups $K_0$ and $K_1$, Figure 2 Lifting, and Remark 1 (Section 5)

This module formalizes the concrete symmetry subgroups $K_0$ and $K_1$ of
$G = S_5 \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$, the $48$-vertex quotient
Hamiltonian cycle on $K_1 \backslash X$, its single-cycle lift to $\mathrm{puz}(\Gamma_{2,3})$
(Figure 2), and the $15$-cycle fiber monodromy explanation of Remark 1 from
Section 5 of Taizo Sadahiro's *"A quotient-lifting approach to the Hamiltonicity of the cylindrical
5-puzzle graph"* (`arXiv:2507.03926v3`, `hamiltonrevise.tex`,
lines 631–636, 673–703):

1. **Subgroup $K_0$ of order $30$ and index $24$ (`hamiltonrevise.tex` lines 631–636)**:
   `subK0 = ⟨(1,2,3,4,5)⟩ × ℤ/2ℤ × ℤ/3ℤ`, `card_subK0`, `card_quotientK0`, canonical coset
   invariant `canonK0 : PuzzleGroup → Perm5Tuple` (`canonK0_eq_iff`, `canonK0Lift_injective`),
   and looplessness of every move on $K_0 \backslash X$ (`canonK0_move_ne`).
2. **Subgroup $K_1$ of order $15$ and index $48$, Figure 2, and Remark 1
   (`hamiltonrevise.tex` lines 673–703)**:
   `subK1 = ⟨(1,2,3,4,5)⟩ × {0} × ℤ/3ℤ`, `card_subK1`, `card_quotientK1`, canonical coset
   invariant `canonK1` (`canonK1_eq_iff`, `canonK1Lift_injective`), the $48$-step Hamiltonian cycle
   `walkCInQuotientK1` in $K_1 \backslash X$ (`quotientK1_wordC_hamiltonianCycle`), proof that the
   fiber monodromy `monodromyK1` has order $15$ (`orderOf_monodromyK1`) and generates `subK1`
   (`zpowers_monodromyK1_eq_subK1`, Remark 1), and the single-cycle lift `walkC15FromBaseG1` /
   `fig_QLM_single_cycle_lift` derived from `isHamiltonianCycle_lift_of_monodromy_generates`
   together with its left-translation relation `support_walkC15FromBaseG1` to `walkC15InG`.

## Main declarations

- `Papers.arxiv_2507_03926.cycle12345`, `Papers.arxiv_2507_03926.orderOf_cycle12345`
- `Papers.arxiv_2507_03926.subK0`, `Papers.arxiv_2507_03926.card_subK0`,
  `Papers.arxiv_2507_03926.card_quotientK0`, `Papers.arxiv_2507_03926.canonK0`,
  `Papers.arxiv_2507_03926.canonK0_eq_iff`, `Papers.arxiv_2507_03926.canonK0_move_ne`
- `Papers.arxiv_2507_03926.subK1`, `Papers.arxiv_2507_03926.card_subK1`,
  `Papers.arxiv_2507_03926.card_quotientK1`, `Papers.arxiv_2507_03926.canonK1`,
  `Papers.arxiv_2507_03926.canonK1_eq_iff`
- `Papers.arxiv_2507_03926.baseG1`, `Papers.arxiv_2507_03926.monodromyK1`,
  `Papers.arxiv_2507_03926.orderOf_monodromyK1`,
  `Papers.arxiv_2507_03926.zpowers_monodromyK1_eq_subK1`
- `Papers.arxiv_2507_03926.walkCInQuotientK1`,
  `Papers.arxiv_2507_03926.quotientK1_wordC_hamiltonianCycle`,
  `Papers.arxiv_2507_03926.walkC15FromBaseG1`,
  `Papers.arxiv_2507_03926.walkC15FromBaseG1_isHamiltonianCycle`,
  `Papers.arxiv_2507_03926.fig_QLM_single_cycle_lift`

## Source correspondence

- `hamiltonrevise.tex` lines 631–636 (Section 5, subgroup $K_0$ and
  $|K_0 \backslash X| = 24$): `subK0`, `card_subK0`, `card_quotientK0`, `canonK0`, `canonK0_eq_iff`.
- `hamiltonrevise.tex` lines 673–703 (Section 5, subgroup $K_1$,
  $|K_1 \backslash X| = 48$, Figure 2 `\label{fig:QLM}`, Remark 1): `subK1`, `card_subK1`,
  `card_quotientK1`, `walkCInQuotientK1`, `quotientK1_wordC_hamiltonianCycle`, `monodromyK1`,
  `orderOf_monodromyK1`, `zpowers_monodromyK1_eq_subK1`, `walkC15FromBaseG1_isHamiltonianCycle`,
  `fig_QLM_single_cycle_lift`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_03926

/-! ### Subgroup $K_0$ of Order $30$ and Index $24$ -/

/-- The $5$-cycle $(1,2,3,4,5) \in S_5$ (`0`-indexed `c[0, 1, 2, 3, 4]`). -/
def cycle12345 : Equiv.Perm (Fin 5) :=
  c[(0 : Fin 5), 1, 2, 3, 4]

lemma cycle12345_def : cycle12345 = c[(0 : Fin 5), 1, 2, 3, 4] := rfl

/-- One-line tuple coordinates of `cycle12345`. -/
theorem permToTuple_cycle12345 : permToTuple cycle12345 = (1, 2, 3, 4, 0) := by
  decide

/-- Fifth power identity `cycle12345 ^ 5 = 1`. -/
theorem cycle12345_pow_five : cycle12345 ^ 5 = 1 := by
  apply permToTuple_injective
  rw [permToTuple_pow, permToTuple_cycle12345, permToTuple_one]
  decide

private lemma cycle12345_pow_inj {k₁ k₂ : ℕ} (hk₁ : k₁ < 5) (hk₂ : k₂ < 5)
    (heq : cycle12345 ^ k₁ = cycle12345 ^ k₂) : k₁ = k₂ := by
  have ht := congrArg permToTuple heq
  rw [permToTuple_pow, permToTuple_pow, permToTuple_cycle12345] at ht
  interval_cases k₁ <;> interval_cases k₂ <;> first | rfl | exact absurd ht (by decide)

/-- `cycle12345` has exact order $5$ in $S_5$. -/
theorem orderOf_cycle12345 : orderOf cycle12345 = 5 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨cycle12345_pow_five, fun m hm hpos hpow ↦ ?_⟩
  have h0 : cycle12345 ^ m = cycle12345 ^ 0 := by simpa using hpow
  exact absurd (cycle12345_pow_inj hm (by decide) h0) (Nat.ne_of_gt hpos)

lemma zpow_mod_periodic {G : Type*} [Group G] (g : G) (n : ℕ) (hn : 0 < n)
    (hpow : g ^ n = 1) (z : ℤ) :
    g ^ z = g ^ (z % (n : ℤ)).toNat := by
  have hmod_nonneg : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by omega)
  have hdiv : (n : ℤ) * (z / (n : ℤ)) + ((z % (n : ℤ)).toNat : ℤ) = z := by
    rw [Int.toNat_of_nonneg hmod_nonneg]
    exact Int.mul_ediv_add_emod z (n : ℤ)
  have hpowZ : g ^ (n : ℤ) = 1 := by
    rw [zpow_natCast, hpow]
  conv_lhs =>
    rw [← hdiv, zpow_add, zpow_mul, hpowZ, one_zpow, one_mul, zpow_natCast]

/-- The subgroup $K_0 = \langle (1,2,3,4,5) \rangle \times \mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/3\mathbb{Z} \subset G$. -/
def subK0 : Subgroup PuzzleGroup :=
  (Subgroup.zpowers cycle12345).prod ⊤

lemma subK0_def : subK0 = (Subgroup.zpowers cycle12345).prod ⊤ := rfl

/-- Cardinality of the cyclic subgroup generated by `cycle12345`. -/
theorem natCard_zpowers_cycle12345 : Nat.card (Subgroup.zpowers cycle12345) = 5 := by
  have hbij : Function.Bijective (fun i : Fin 5 ↦ (⟨cycle12345 ^ i.val,
      (Subgroup.zpowers cycle12345).pow_mem (Subgroup.mem_zpowers cycle12345) i.val⟩ :
      Subgroup.zpowers cycle12345)) := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      ext
      exact cycle12345_pow_inj i.2 j.2 (congrArg Subtype.val hij)
    · rintro ⟨x, hx⟩
      rw [Subgroup.mem_zpowers_iff] at hx
      rcases hx with ⟨k, rfl⟩
      let r : ℕ := (k % 5).toNat
      have hr : r < 5 := by
        dsimp only [r]
        have hlt : k % 5 < 5 := Int.emod_lt_of_pos k (by decide)
        have hge : 0 ≤ k % 5 := Int.emod_nonneg k (by decide)
        omega
      refine ⟨⟨r, hr⟩, Subtype.ext ?_⟩
      exact (zpow_mod_periodic cycle12345 5 (by decide) cycle12345_pow_five k).symm
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]

/-- The subgroup `subK0` has cardinality $30$. -/
theorem card_subK0 : Nat.card subK0 = 30 := by
  change Nat.card ((Subgroup.zpowers cycle12345).prod
    (⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 3)))) = 30
  rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
    natCard_zpowers_cycle12345]
  have htop : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 3))) = 6 := by
    rw [Subgroup.card_top, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, Fintype.card_multiplicative, ZMod.card, ZMod.card]
  rw [htop]

/-- The right-coset space `RightCoset subK0` ($K_0 \backslash X$) has $24$ vertices. -/
theorem card_quotientK0 : Nat.card (RightCoset subK0) = 24 := by
  have h : Nat.card PuzzleGroup = Nat.card subK0 * Nat.card (RightCoset subK0) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (subgroupProdRightCosetEquiv subK0).symm
  rw [Nat.card_eq_fintype_card, card_puzzleGroup, card_subK0] at h
  omega

/-- Canonical $K_0$-coset normal form `(t 0 - t 0, t 1 - t 0, t 2 - t 0, t 3 - t 0, t 4 - t 0)`
in `Perm5Tuple`. -/
def canonK0Tuple (t : Perm5Tuple) : Perm5Tuple :=
  let s := t.1
  (t.1 - s, t.2.1 - s, t.2.2.1 - s, t.2.2.2.1 - s, t.2.2.2.2 - s)

lemma canonK0Tuple_def (t : Perm5Tuple) :
    canonK0Tuple t = (t.1 - t.1, t.2.1 - t.1, t.2.2.1 - t.1, t.2.2.2.1 - t.1, t.2.2.2.2 - t.1) :=
  rfl

/-- Canonical $K_0$-coset normal form on `PuzzleGroup`. -/
def canonK0 (g : PuzzleGroup) : Perm5Tuple :=
  canonK0Tuple (permToTuple g.1)

lemma canonK0_def (g : PuzzleGroup) : canonK0 g = canonK0Tuple (permToTuple g.1) := rfl

private lemma canonK0Tuple_cycle12345_pow (k : ℕ) (hk : k < 5) (t : Perm5Tuple) :
    canonK0Tuple (permTupleMul (permTuplePow (1, 2, 3, 4, 0) k) t) = canonK0Tuple t := by
  have h_eval : ∀ i : Fin 5, permTupleEval (permTuplePow (1, 2, 3, 4, 0) k) i = i + ⟨k, hk⟩ := by
    intro i; interval_cases k <;> fin_cases i <;> rfl
  rcases t with ⟨a, b, c, d, e⟩
  change canonK0Tuple (permTupleEval _ a, permTupleEval _ b, permTupleEval _ c,
    permTupleEval _ d, permTupleEval _ e) = canonK0Tuple (a, b, c, d, e)
  rw [h_eval a, h_eval b, h_eval c, h_eval d, h_eval e]
  dsimp only [canonK0Tuple]
  simp [add_sub_add_right_eq_sub]

private lemma cycle12345_pow_apply (k : ℕ) (hk : k < 5) (i : Fin 5) :
    (cycle12345 ^ k) i = i + ⟨k, hk⟩ := by
  have h_all : ∀ k : Fin 5, ∀ i : Fin 5, (cycle12345 ^ k.val) i = i + k := by decide
  exact h_all ⟨k, hk⟩ i

/-- Two elements of `PuzzleGroup` have the same `canonK0` normal form iff they project to the same
right coset in `RightCoset subK0`. -/
theorem canonK0_eq_iff (g₁ g₂ : PuzzleGroup) :
    canonK0 g₁ = canonK0 g₂ ↔ quotientProj subK0 g₁ = quotientProj subK0 g₂ := by
  rw [quotientProj_eq_iff]
  constructor
  · intro h
    let d : Fin 5 := g₂.1 0 - g₁.1 0
    have hperm : cycle12345 ^ d.val * g₁.1 = g₂.1 := by
      ext i
      rw [Equiv.Perm.mul_apply, cycle12345_pow_apply d.val d.2 (g₁.1 i)]
      have hi : g₁.1 i - g₁.1 0 = g₂.1 i - g₂.1 0 := by
        fin_cases i
        · exact congrArg (fun u : Perm5Tuple ↦ u.1) h
        · exact congrArg (fun u : Perm5Tuple ↦ u.2.1) h
        · exact congrArg (fun u : Perm5Tuple ↦ u.2.2.1) h
        · exact congrArg (fun u : Perm5Tuple ↦ u.2.2.2.1) h
        · exact congrArg (fun u : Perm5Tuple ↦ u.2.2.2.2) h
      have heq_fin : g₁.1 i + d = g₂.1 i := by
        dsimp only [d]
        calc g₁.1 i + (g₂.1 0 - g₁.1 0) = (g₁.1 i - g₁.1 0) + g₂.1 0 := by abel
          _ = (g₂.1 i - g₂.1 0) + g₂.1 0 := by rw [hi]
          _ = g₂.1 i := sub_add_cancel _ _
      rw [heq_fin]
    refine ⟨⟨(cycle12345 ^ d.val, g₂.2.1 * g₁.2.1⁻¹, g₂.2.2 * g₁.2.2⁻¹),
      ⟨(Subgroup.zpowers cycle12345).pow_mem (Subgroup.mem_zpowers cycle12345) d.val,
       trivial⟩⟩, ?_⟩
    apply Prod.ext
    · exact hperm
    · apply Prod.ext <;> simp
  · rintro ⟨⟨⟨σ, x, y⟩, hmem⟩, hmul⟩
    have hσ : σ ∈ Subgroup.zpowers cycle12345 := hmem.1
    have h1 : σ * g₁.1 = g₂.1 := congrArg Prod.fst hmul
    rw [Subgroup.mem_zpowers_iff] at hσ
    rcases hσ with ⟨z, rfl⟩
    rw [zpow_mod_periodic cycle12345 5 (by decide) cycle12345_pow_five z] at h1
    let r := (z % 5).toNat
    have hr : r < 5 := by
      dsimp only [r]
      have hlt : z % 5 < 5 := Int.emod_lt_of_pos z (by decide)
      have hge : 0 ≤ z % 5 := Int.emod_nonneg z (by decide)
      omega
    have ht := congrArg permToTuple h1
    rw [permToTuple_mul, permToTuple_pow, permToTuple_cycle12345] at ht
    dsimp only [canonK0]
    rw [← ht]
    exact (canonK0Tuple_cycle12345_pow r hr (permToTuple g₁.1)).symm

/-- Normal-form map descended to `RightCoset subK0`. -/
def canonK0Lift : RightCoset subK0 → Perm5Tuple :=
  Quotient.lift canonK0 fun a b hab ↦ (canonK0_eq_iff a b).mpr (Quotient.sound hab)

/-- `canonK0Lift` is injective on `RightCoset subK0`. -/
theorem canonK0Lift_injective : Function.Injective canonK0Lift := by
  intro q₁ q₂ h
  rcases Quotient.exists_rep q₁ with ⟨g₁, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨g₂, rfl⟩
  exact (canonK0_eq_iff g₁ g₂).mp h

/-- Scoped decidable equality on `RightCoset subK0` via `canonK0Lift`. -/
scoped instance instDecidableEqRightCosetSubK0 : DecidableEq (RightCoset subK0) :=
  canonK0Lift_injective.decidableEq

lemma nodup_map_of_eq_iff {α β γ : Type*} (f : α → β) (g : α → γ)
    (hiff : ∀ x y, f x = f y ↔ g x = g y) :
    ∀ {l : List α}, (l.map f).Nodup → (l.map g).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hnd => by
    rw [List.map_cons, List.nodup_cons, List.mem_map] at hnd ⊢
    refine ⟨?_, nodup_map_of_eq_iff f g hiff hnd.2⟩
    rintro ⟨x, hx, hgx⟩
    exact hnd.1 ⟨x, hx, (hiff x a).mpr hgx⟩

/-- Every single move `m : Move` changes the $K_0$-coset. -/
theorem canonK0_move_ne (x : PuzzleGroup) (m : Move) :
    canonK0 (x * m.toGen) ≠ canonK0 x := by
  have h1 : (x * m.toGen).1 = x.1 * m.toPerm := by cases m <;> rfl
  intro heq
  have hproj : quotientProj subK0 (x * m.toGen) = quotientProj subK0 x :=
    (canonK0_eq_iff _ _).mp heq
  rcases (quotientProj_eq_iff subK0 _ _).mp hproj with ⟨⟨⟨σ, a, b⟩, hmem⟩, hmul⟩
  have hσ : σ ∈ Subgroup.zpowers cycle12345 := hmem.1
  have hperm : σ * (x.1 * m.toPerm) = x.1 := by
    have hp : σ * (x * m.toGen).1 = x.1 := congrArg Prod.fst hmul
    rw [h1] at hp; exact hp
  rw [Subgroup.mem_zpowers_iff] at hσ
  rcases hσ with ⟨z, rfl⟩
  rw [zpow_mod_periodic cycle12345 5 (by decide) cycle12345_pow_five z] at hperm
  let r := (z % (5 : ℕ)).toNat
  have hm_eq : x.1⁻¹ * cycle12345 ^ r * (x.1⁻¹)⁻¹ = m.toPerm⁻¹ := by
    simp only [inv_inv]
    calc x.1⁻¹ * cycle12345 ^ r * x.1
        = x.1⁻¹ * ((cycle12345 ^ r * (x.1 * m.toPerm)) * m.toPerm⁻¹) := by group
      _ = x.1⁻¹ * (x.1 * m.toPerm⁻¹) := by rw [hperm]
      _ = m.toPerm⁻¹ := inv_mul_cancel_left _ _
  have hp5 : (m.toPerm⁻¹) ^ 5 = 1 := by
    rw [← hm_eq, conj_pow_eq (x.1⁻¹) (cycle12345 ^ r) 5, ← pow_mul, mul_comm r 5, pow_mul,
      cycle12345_pow_five, one_pow, mul_one, mul_inv_cancel]
  have hm_ne : m.toPerm ^ 5 ≠ 1 := by
    intro h5
    have ht := congrArg permToTuple h5
    rw [permToTuple_pow, permToTuple_move_toPerm, permToTuple_one] at ht
    cases m <;> exact absurd ht (by decide)
  exact hm_ne (inv_eq_one.mp (by rw [← inv_pow]; exact hp5))

/-! ### Subgroup $K_1$ of Order $15$ and Index $48$, Figure 2 Lifting, and Remark 1 -/

/-- The subgroup $K_1 = \langle (1,2,3,4,5) \rangle \times \{0\} \times \mathbb{Z}/3\mathbb{Z}
\subset G$. -/
def subK1 : Subgroup PuzzleGroup :=
  (Subgroup.zpowers cycle12345).prod
    ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod ⊤)

lemma subK1_def :
    subK1 = (Subgroup.zpowers cycle12345).prod
      ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod ⊤) := rfl

/-- The subgroup `subK1` has cardinality $15$. -/
theorem card_subK1 : Nat.card subK1 = 15 := by
  change Nat.card ((Subgroup.zpowers cycle12345).prod
    ((⊥ : Subgroup (Multiplicative (ZMod 2))).prod
      (⊤ : Subgroup (Multiplicative (ZMod 3))))) = 15
  rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
    natCard_zpowers_cycle12345, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,
    Nat.card_prod, Subgroup.card_bot, Subgroup.card_top, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

/-- The right-coset space `RightCoset subK1` ($K_1 \backslash X$) has $48$ vertices. -/
theorem card_quotientK1 : Nat.card (RightCoset subK1) = 48 := by
  have h : Nat.card PuzzleGroup = Nat.card subK1 * Nat.card (RightCoset subK1) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr (subgroupProdRightCosetEquiv subK1).symm
  rw [Nat.card_eq_fintype_card, card_puzzleGroup, card_subK1] at h
  omega

/-- Canonical $K_1$-coset normal form `(canonK0 g, toAdd g.2.1)` in `Perm5Tuple × ZMod 2`. -/
def canonK1 (g : PuzzleGroup) : Perm5Tuple × ZMod 2 :=
  (canonK0 g, Multiplicative.toAdd g.2.1)

/-- Two elements of `PuzzleGroup` have the same `canonK1` normal form iff they project to the same
right coset in `RightCoset subK1`. -/
theorem canonK1_eq_iff (g₁ g₂ : PuzzleGroup) :
    canonK1 g₁ = canonK1 g₂ ↔ quotientProj subK1 g₁ = quotientProj subK1 g₂ := by
  rw [quotientProj_eq_iff]
  constructor
  · intro h
    have hk0 : canonK0 g₁ = canonK0 g₂ := congrArg Prod.fst h
    have hx : Multiplicative.toAdd g₁.2.1 = Multiplicative.toAdd g₂.2.1 := congrArg Prod.snd h
    have hx_eq : g₁.2.1 = g₂.2.1 := Multiplicative.toAdd.injective hx
    rcases (quotientProj_eq_iff subK0 g₁ g₂).mp ((canonK0_eq_iff g₁ g₂).mp hk0) with
      ⟨⟨k, hkmem⟩, hmul⟩
    have hperm : k.1 * g₁.1 = g₂.1 := congrArg Prod.fst hmul
    refine ⟨⟨(k.1, 1, g₂.2.2 * g₁.2.2⁻¹), ⟨hkmem.1, Subgroup.mem_bot.mpr rfl, trivial⟩⟩, ?_⟩
    apply Prod.ext
    · exact hperm
    · apply Prod.ext <;> simp [hx_eq]
  · rintro ⟨⟨⟨σ, x, y⟩, hmem⟩, hmul⟩
    have hσ : σ ∈ Subgroup.zpowers cycle12345 := hmem.1
    have hx_bot : x ∈ (⊥ : Subgroup (Multiplicative (ZMod 2))) := hmem.2.1
    rw [Subgroup.mem_bot] at hx_bot
    subst hx_bot
    have hk0 : quotientProj subK0 g₁ = quotientProj subK0 g₂ :=
      (quotientProj_eq_iff subK0 g₁ g₂).mpr ⟨⟨(σ, 1, y), ⟨hσ, trivial⟩⟩, hmul⟩
    have hx_eq : (1 : Multiplicative (ZMod 2)) * g₁.2.1 = g₂.2.1 :=
      congrArg (fun p : PuzzleGroup ↦ p.2.1) hmul
    rw [one_mul] at hx_eq
    exact Prod.ext ((canonK0_eq_iff g₁ g₂).mpr hk0) (congrArg Multiplicative.toAdd hx_eq)

/-- Normal-form map descended to `RightCoset subK1`. -/
def canonK1Lift : RightCoset subK1 → Perm5Tuple × ZMod 2 :=
  Quotient.lift canonK1 fun a b hab ↦ (canonK1_eq_iff a b).mpr (Quotient.sound hab)

/-- `canonK1Lift` is injective on `RightCoset subK1`. -/
theorem canonK1Lift_injective : Function.Injective canonK1Lift := by
  intro q₁ q₂ h
  rcases Quotient.exists_rep q₁ with ⟨g₁, rfl⟩
  rcases Quotient.exists_rep q₂ with ⟨g₂, rfl⟩
  exact (canonK1_eq_iff g₁ g₂).mp h

/-- Scoped decidable equality on `RightCoset subK1` via `canonK1Lift`. -/
scoped instance instDecidableEqRightCosetSubK1 : DecidableEq (RightCoset subK1) :=
  canonK1Lift_injective.decidableEq

/-- Base vertex `baseG1 = ((3, 4), 0, 0)` (`0`-indexed `(Equiv.swap 2 3, 1, 1)`) at whose coset
`quotientProj subK1 baseG1` the 48-move word `wordC` traces a Hamiltonian cycle in
$K_1 \backslash X$. -/
def baseG1 : PuzzleGroup :=
  (Equiv.swap (2 : Fin 5) 3, Multiplicative.ofAdd 0, Multiplicative.ofAdd 0)

/-- Tuple coordinates of `baseG1`. -/
theorem puzzleToTuple_baseG1 : puzzleToTuple baseG1 = ((0, 1, 3, 2, 4), 0, 0) := by
  decide

/-- `baseG1` is an involution (`baseG1⁻¹ = baseG1`). -/
theorem baseG1_inv : baseG1⁻¹ = baseG1 := by
  have hmul : puzzleToTuple (baseG1 * baseG1) = puzzleToTuple 1 := by
    rw [puzzleToTuple_mul, puzzleToTuple_baseG1, puzzleToTuple_one]
    decide
  exact inv_eq_of_mul_eq_one_right (puzzleToTuple_injective hmul)

/-- Fiber monodromy `monodromyK1 = baseG1 * g48Gen * baseG1⁻¹ = ((1,2,3,4,5)^3, 0, 1) ∈ subK1`
induced by lifting `wordC` from `quotientProj subK1 baseG1`. -/
def monodromyK1 : PuzzleGroup :=
  baseG1 * g48Gen * baseG1⁻¹

lemma monodromyK1_def : monodromyK1 = baseG1 * g48Gen * baseG1⁻¹ := rfl

/-- Tuple coordinates of `monodromyK1`. -/
theorem puzzleToTuple_monodromyK1 :
    puzzleToTuple monodromyK1 = ((3, 4, 0, 1, 2), 0, 1) := by
  rw [monodromyK1, baseG1_inv, puzzleToTuple_mul, puzzleToTuple_mul, puzzleToTuple_baseG1,
    puzzleToTuple_g48Gen]
  decide

/-- Explicit cycle-power form of `monodromyK1`. -/
theorem monodromyK1_eq :
    monodromyK1 = (cycle12345 ^ 3, Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) := by
  apply puzzleToTuple_injective
  rw [puzzleToTuple_monodromyK1]
  change ((3, 4, 0, 1, 2), (0 : ZMod 2), (1 : ZMod 3)) =
    (permToTuple (cycle12345 ^ 3), 0, 1)
  rw [permToTuple_pow, permToTuple_cycle12345]
  decide

/-- `monodromyK1` belongs to the fiber subgroup `subK1`. -/
theorem monodromyK1_mem_subK1 : monodromyK1 ∈ subK1 := by
  rw [monodromyK1_eq]
  exact ⟨(Subgroup.zpowers cycle12345).pow_mem (Subgroup.mem_zpowers cycle12345) 3,
    Subgroup.mem_bot.mpr rfl, trivial⟩

private lemma monodromyK1_pow_fifteen : monodromyK1 ^ 15 = 1 := by
  rw [monodromyK1, conj_pow_eq, g48Gen_pow_fifteen, mul_one, mul_inv_cancel]

private lemma monodromyK1_pow_inj {k₁ k₂ : ℕ} (hk₁ : k₁ < 15) (hk₂ : k₂ < 15)
    (heq : monodromyK1 ^ k₁ = monodromyK1 ^ k₂) : k₁ = k₂ := by
  have ht := congrArg puzzleToTuple heq
  rw [puzzleToTuple_pow, puzzleToTuple_pow, puzzleToTuple_monodromyK1] at ht
  interval_cases k₁ <;> interval_cases k₂ <;> first | rfl | exact absurd ht (by decide)

/-- `monodromyK1` has exact order $15$ in `PuzzleGroup`. -/
theorem orderOf_monodromyK1 : orderOf monodromyK1 = 15 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨monodromyK1_pow_fifteen, fun m hm hpos hpow ↦ ?_⟩
  have h0 : monodromyK1 ^ m = monodromyK1 ^ 0 := by simpa using hpow
  exact absurd (monodromyK1_pow_inj hm (by decide) h0) (Nat.ne_of_gt hpos)

/-- The fiber monodromy `monodromyK1` generates the $15$-element fiber subgroup `subK1`, acting as a
single $15$-cycle on the fiber. -/
theorem zpowers_monodromyK1_eq_subK1 : Subgroup.zpowers monodromyK1 = subK1 := by
  apply Subgroup.eq_of_le_of_card_ge
  · exact Subgroup.zpowers_le.mpr monodromyK1_mem_subK1
  · rw [card_subK1]
    have hbij : Function.Bijective (fun i : Fin 15 ↦ (⟨monodromyK1 ^ i.val,
        (Subgroup.zpowers monodromyK1).pow_mem (Subgroup.mem_zpowers monodromyK1) i.val⟩ :
        Subgroup.zpowers monodromyK1)) := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        ext
        exact monodromyK1_pow_inj i.2 j.2 (congrArg Subtype.val hij)
      · rintro ⟨x, hx⟩
        rw [Subgroup.mem_zpowers_iff] at hx
        rcases hx with ⟨k, rfl⟩
        let r : ℕ := (k % 15).toNat
        have hr : r < 15 := by
          dsimp only [r]
          have hlt : k % 15 < 15 := Int.emod_lt_of_pos k (by decide)
          have hge : 0 ≤ k % 15 := Int.emod_nonneg k (by decide)
          omega
        refine ⟨⟨r, hr⟩, Subtype.ext ?_⟩
        exact (zpow_mod_periodic monodromyK1 15 (by decide) monodromyK1_pow_fifteen k).symm
    rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]

private def canonK1Code (p : Perm5Tuple × ZMod 2) : UInt32 :=
  (((((p.1.1.val.toUInt32 * 5 + p.1.2.1.val.toUInt32) * 5 + p.1.2.2.1.val.toUInt32) * 5 +
    p.1.2.2.2.1.val.toUInt32) * 5 + p.1.2.2.2.2.val.toUInt32) * 2 + p.2.val.toUInt32)

private def nodupUInt32BoolK1 : List UInt32 → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupUInt32BoolK1 xs

private lemma nodup_of_nodupUInt32BoolK1 {l : List UInt32} (h : nodupUInt32BoolK1 l = true) :
    l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupUInt32BoolK1, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩

private lemma nodup_wordC_quotientK1 :
    ((wordPrefixes wordCGens).dropLast.map (fun y ↦ quotientProj subK1 (baseG1 * y))).Nodup := by
  refine nodup_map_of_eq_iff (fun y ↦ canonK1 (baseG1 * y))
    (fun y ↦ quotientProj subK1 (baseG1 * y)) (fun _ _ ↦ canonK1_eq_iff _ _) ?_
  have hmap : (wordPrefixes wordCGens).dropLast.map (fun y ↦ canonK1 (baseG1 * y)) =
      block48Tuples.map (fun t : PuzzleTuple ↦
        let bt := puzzleTupleMul ((0, 1, 3, 2, 4), 0, 0) t
        (canonK0Tuple bt.1, bt.2.1)) := by
    have hblk : (wordPrefixes wordCGens).dropLast = block48Prefixes := by
      rw [wordPrefixes_eq_prefixList, block48Prefixes_def]
    rw [hblk, ← map_puzzleToTuple_block48Prefixes, List.map_map]
    refine congrArg (List.map · block48Prefixes) ?_
    funext y
    dsimp only [Function.comp_apply, canonK1, canonK0]
    have hbt : puzzleToTuple (baseG1 * y) =
        puzzleTupleMul ((0, 1, 3, 2, 4), 0, 0) (puzzleToTuple y) := by
      rw [puzzleToTuple_mul, puzzleToTuple_baseG1]
    have hp : permToTuple (baseG1 * y).1 =
        (puzzleTupleMul ((0, 1, 3, 2, 4), 0, 0) (puzzleToTuple y)).1 :=
      congrArg Prod.fst hbt
    have hx : Multiplicative.toAdd (baseG1 * y).2.1 =
        (puzzleTupleMul ((0, 1, 3, 2, 4), 0, 0) (puzzleToTuple y)).2.1 :=
      congrArg (fun u : PuzzleTuple ↦ u.2.1) hbt
    rw [hp, hx]
  rw [hmap]
  exact List.Nodup.of_map canonK1Code (nodup_of_nodupUInt32BoolK1 rfl)

lemma wordCGens_step_ne_quotientK1 (p : List PuzzleGroup) (a : PuzzleGroup)
    (q : List PuzzleGroup) (hpq : wordCGens = p ++ a :: q) :
    quotientProj subK1 (baseG1 * wordProd p) ≠
      quotientProj subK1 (baseG1 * wordProd p * a) := by
  have ha_mem : a ∈ wordCGens := by rw [hpq]; simp
  rw [wordCGens_def, List.mem_map] at ha_mem
  rcases ha_mem with ⟨m, _, rfl⟩
  intro heq
  have hc1 := congrArg Prod.fst ((canonK1_eq_iff _ _).mpr heq)
  exact canonK0_move_ne (baseG1 * wordProd p) m hc1.symm

lemma quotientProj_baseG1_mul_wordProd_wordCGens :
    quotientProj subK1 (baseG1 * wordProd wordCGens) = quotientProj subK1 baseG1 := by
  have hmul : baseG1 * wordProd wordCGens = monodromyK1 * baseG1 := by
    rw [monodromyK1, ← g48Gen_def, inv_mul_cancel_right]
  rw [hmul]
  exact quotientProj_mul_left subK1 ⟨monodromyK1, monodromyK1_mem_subK1⟩ baseG1

/-- The closed 48-step walk traced by `wordC` from `quotientProj subK1 baseG1` in
`quotientMulCayley subK1 genSetG` ($K_1 \backslash X$). -/
def walkCInQuotientK1 :
    (quotientMulCayley subK1 genSetG).Walk (quotientProj subK1 baseG1)
      (quotientProj subK1 baseG1) :=
  (quotientMulCayleyWalkOfWord subK1 baseG1 wordCGens
    (fun a ha ↦ (map_toGen_mem_genSetG wordC a (by rwa [← wordCGens_def])).1)
    wordCGens_step_ne_quotientK1).copy rfl quotientProj_baseG1_mul_wordProd_wordCGens

private lemma walk_length_eq_zero_of_nil {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (h : p.Nil) : p.length = 0 := by
  cases h
  rfl

/-- `walkCInQuotientK1` is a Hamiltonian cycle of length $48$ in the $48$-vertex quotient graph
`quotientMulCayley subK1 genSetG` ($K_1 \backslash X$). -/
theorem quotientK1_wordC_hamiltonianCycle : walkCInQuotientK1.IsHamiltonianCycle := by
  let fQ : Fintype (RightCoset subK1) := Fintype.ofFinite (RightCoset subK1)
  have hcard48 : @Fintype.card (RightCoset subK1) fQ = 48 := by
    rw [← @Nat.card_eq_fintype_card (RightCoset subK1) fQ, card_quotientK1]
  rw [@SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq _ _ _ _ walkCInQuotientK1 fQ]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ (by
        intro hnil
        have h0 := walk_length_eq_zero_of_nil hnil
        rw [walkCInQuotientK1, SimpleGraph.Walk.length_copy, length_quotientMulCayleyWalkOfWord,
          length_wordCGens] at h0
        omega)]
      rw [walkCInQuotientK1, SimpleGraph.Walk.support_copy, support_quotientMulCayleyWalkOfWord]
      have hperm_tail :
          ((wordPrefixes wordCGens).map (fun y ↦ quotientProj subK1 (baseG1 * y))).tail.Perm
          ((wordPrefixes wordCGens).dropLast.map (fun y ↦ quotientProj subK1 (baseG1 * y))) := by
        rw [← List.map_tail]
        have hp_eq : wordPrefixes wordCGens = (wordPrefixes wordCGens).dropLast ++ [g48Gen] := by
          have hlast : (wordPrefixes wordCGens).getLast? = some g48Gen := by
            rw [wordPrefixes_getLast?, g48Gen_def]
          have hne' : wordPrefixes wordCGens ≠ [] := by intro h; simp [h] at hlast
          have hdl := List.dropLast_append_getLast hne'
          have hget : (wordPrefixes wordCGens).getLast hne' = g48Gen :=
            Option.some.inj ((List.getLast?_eq_some_getLast hne').symm.trans hlast)
          rw [hget] at hdl
          exact hdl.symm
        cases hp_dl : (wordPrefixes wordCGens).dropLast with
        | nil =>
          have hlen1 := length_wordPrefixes wordCGens
          rw [hp_eq, hp_dl, length_wordCGens] at hlen1
          simp at hlen1
        | cons x xs =>
          have hx1 : x = 1 := by
            have h0 : (wordPrefixes wordCGens).head? = some 1 := by
              have hw : wordCGens = Move.R.toGen :: wordC.tail.map Move.toGen := by
                rw [wordCGens_def, wordC_def]; rfl
              rw [hw, wordPrefixes_cons, List.head?_cons]
            rw [hp_eq, hp_dl] at h0
            simpa using h0
          subst hx1
          have hend' : quotientProj subK1 (baseG1 * g48Gen) = quotientProj subK1 (baseG1 * 1) := by
            rw [mul_one, g48Gen_def]
            exact quotientProj_baseG1_mul_wordProd_wordCGens
          rw [hp_eq, hp_dl, List.cons_append, List.tail_cons, List.map_append, List.map_cons,
            List.map_nil, hend']
          exact List.perm_append_singleton (quotientProj subK1 (baseG1 * 1))
            (xs.map (fun y ↦ quotientProj subK1 (baseG1 * y)))
      exact hperm_tail.nodup_iff.mpr nodup_wordC_quotientK1
    · rw [walkCInQuotientK1, SimpleGraph.Walk.length_copy, length_quotientMulCayleyWalkOfWord,
        length_wordCGens]
      omega
  · rw [walkCInQuotientK1, SimpleGraph.Walk.length_copy, length_quotientMulCayleyWalkOfWord,
      length_wordCGens, hcard48]

/-- The 720-step closed walk in `SimpleGraph.mulCayley genSetG` obtained by lifting the 15-fold
repetition `wordC15` of `walkCInQuotientK1` from `baseG1`. -/
def walkC15FromBaseG1 : (SimpleGraph.mulCayley genSetG).Walk baseG1 baseG1 :=
  (mulCayleyWalkOfWord baseG1 wordC15Gens wordC15Gens_mem_genSetG).copy rfl
    (by rw [wordProd_wordC15Gens, mul_one])

/-- Support of `walkC15FromBaseG1` is the left translate by `baseG1` of `walkC15InG.support`. -/
theorem support_walkC15FromBaseG1 :
    walkC15FromBaseG1.support = walkC15InG.support.map (baseG1 * ·) := by
  rw [walkC15FromBaseG1, SimpleGraph.Walk.support_copy, support_mulCayleyWalkOfWord,
    support_walkC15InG]

private lemma mulCayleyWalkOfWord_flatten_eq {x : PuzzleGroup} {u v : List PuzzleGroup}
    (hu : ∀ a ∈ u, a ∈ genSetG ∧ a ≠ 1) (hv : ∀ a ∈ v, a ∈ genSetG ∧ a ≠ 1)
    (hpu : wordProd u = 1) (hpv : wordProd v = 1) (huv : u = v) :
    (mulCayleyWalkOfWord x u hu).copy rfl (by rw [hpu, mul_one]) =
      (mulCayleyWalkOfWord x v hv).copy rfl (by rw [hpv, mul_one]) := by
  subst huv
  rfl

/-- Applying the general single-cycle quotient-lifting theorem
`isHamiltonianCycle_lift_of_monodromy_generates` to `walkCInQuotientK1` proves that
`walkC15FromBaseG1` is a Hamiltonian cycle of length $720$ in `SimpleGraph.mulCayley genSetG`. -/
theorem walkC15FromBaseG1_isHamiltonianCycle : walkC15FromBaseG1.IsHamiltonianCycle := by
  let fK : Fintype subK1 := Fintype.ofFinite subK1
  let fQ : Fintype (RightCoset subK1) := Fintype.ofFinite (RightCoset subK1)
  have hcard15 : @Fintype.card subK1 fK = 15 := by
    rw [← @Nat.card_eq_fintype_card subK1 fK, card_subK1]
  have hcard48 : @Fintype.card (RightCoset subK1) fQ = 48 := by
    rw [← @Nat.card_eq_fintype_card (RightCoset subK1) fQ, card_quotientK1]
  have hc15_eq :
      (List.replicate (@Fintype.card subK1 fK) wordCGens).flatten = wordC15Gens := by
    rw [hcard15, wordC15Gens_eq_replicate15]
  have hmem_rep : ∀ a ∈ (List.replicate (@Fintype.card subK1 fK) wordCGens).flatten,
      a ∈ genSetG ∧ a ≠ 1 := by
    rw [hc15_eq]; exact wordC15Gens_mem_genSetG
  have hprod_rep :
      wordProd ((List.replicate (@Fintype.card subK1 fK) wordCGens).flatten) = 1 := by
    rw [hc15_eq]; exact wordProd_wordC15Gens
  have hlift := @isHamiltonianCycle_lift_of_monodromy_generates PuzzleGroup _ _ subK1 fK fQ
    (by omega) genSetG baseG1 wordCGens (by rw [length_wordCGens, hcard48])
    nodup_wordC_quotientK1 (by rw [← g48Gen_def]; exact monodromyK1_mem_subK1)
    (by rw [hcard15, ← g48Gen_def]; exact g48Gen_pow_fifteen)
    (by rw [hcard15, ← g48Gen_def]; exact fun _ h₁ _ h₂ ↦ g48Gen_pow_inj h₁ h₂)
    hmem_rep hprod_rep
  dsimp only at hlift
  rw [mulCayleyWalkOfWord_flatten_eq hmem_rep wordC15Gens_mem_genSetG hprod_rep
    wordProd_wordC15Gens hc15_eq] at hlift
  exact hlift

/-- Lifting the $48$-step Hamiltonian cycle `walkCInQuotientK1` of $K_1 \backslash X$ yields a
single $720$-step Hamiltonian cycle in the cylindrical $5$-puzzle state graph
`puzGraph cylindricalGrid2x3 0`. -/
theorem fig_QLM_single_cycle_lift :
    (walkC15FromBaseG1.map puzGraphIsoMulCayley.symm.toHom).IsHamiltonianCycle :=
  walkC15FromBaseG1_isHamiltonianCycle.map puzGraphIsoMulCayley.symm.bijective

end Papers.arxiv_2507_03926
