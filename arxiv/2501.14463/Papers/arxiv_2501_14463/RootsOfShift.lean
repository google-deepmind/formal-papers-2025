module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barbieri, Nicanor
   Carrasco-Vargas, Paola Rivera-Burgos, "The automorphism group of a strongly irreducible
   subshift on a group", arXiv:2501.14463, https://arxiv.org/abs/2501.14463. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14463.Ryan

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Roots of the Shift and Distinguishing Full-Shift Automorphism Groups

This module formalizes Section 5.1 (Theorem B / Theorem 5.4 and Lemma 5.6, lines 1377–1438)
of Barbieri, Carrasco-Vargas, and Rivera-Burgos, *"The automorphism group of a strongly irreducible
subshift on a group"* (`arXiv:2501.14463v2`), under standard Lean axioms (proving Lind's
root-of-shift lemma directly via periodic-point trace identities on the interleaved SFT transition
matrix over `ℂ`, with zero external axioms).

## Main declarations

* Common central root index set `rootIndexSet X` (`\mathcal{R}(X)`) and isomorphism invariance
  `rootIndexSet_eq_of_autMulEquiv`.
* Slow-shift root lemma: `lem_roots`.
* Algebraic characterization of shift roots: `lem_algebraic_roots`.
* Main Theorem B: `thm_roots_of_shift_in_groups`.

## Formalization Notes

None in lines 1377–1438.
-/

public section

namespace Papers.arxiv_2501_14463

open Function Set SymbolicDynamics.FullShift
open scoped Pointwise

/-! ### 1. Common central root index set `\mathcal{R}(X)` and isomorphism invariance -/

section RootIndexSet

/-- Image of an element of `Subgroup.center G` in `G ⧸ fixSubgroup X` lies in
`Subgroup.center (G ⧸ fixSubgroup X)`. -/
theorem mem_center_quotient_of_mem_center {G A : Type*} [Group G] [TopologicalSpace A]
    (X : MulSubshift A G) {g : G} (hg : g ∈ Subgroup.center G) :
    (QuotientGroup.mk' (fixSubgroup X)) g ∈ Subgroup.center (G ⧸ fixSubgroup X) := by
  rw [Subgroup.mem_center_iff]
  intro q
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
  change (QuotientGroup.mk' (fixSubgroup X)) (s * g) =
    (QuotientGroup.mk' (fixSubgroup X)) (g * s)
  rw [Subgroup.mem_center_iff.mp hg s]

/-- Set `\mathcal{R}(X)` (`main.tex:1383`) of positive integers `k ≥ 1` such that every central
shift `τ_g` (`g ∈ Z(G)`) admits a `k`-th root in `AutSubshift X`. -/
@[nolint defsWithUnderscore]
def rootIndexSet {A G : Type*} [TopologicalSpace A] [Group G] (X : MulSubshift A G) : Set ℕ :=
  {k : ℕ | 1 ≤ k ∧ ∀ g : Subgroup.center G,
    ∃ φ : AutSubshift X,
      φ ^ k = centralRightShiftAut X g.1 (mem_center_quotient_of_mem_center X g.2)}

/-- Membership characterization for `rootIndexSet X`. -/
@[simp]
theorem mem_rootIndexSet_iff {A G : Type*} [TopologicalSpace A] [Group G]
    {X : MulSubshift A G} {k : ℕ} :
    k ∈ rootIndexSet X ↔
      1 ≤ k ∧ ∀ g : Subgroup.center G,
        ∃ φ : AutSubshift X,
          φ ^ k = centralRightShiftAut X g.1 (mem_center_quotient_of_mem_center X g.2) := Iff.rfl

/-- By Ryan's theorem, for a faithful strongly irreducible subshift `X` on an infinite group `G`,
`rootIndexSet X` coincides with the purely group-theoretic set of `k ≥ 1` for which every element
of `Subgroup.center (AutSubshift X)` is a `k`-th power in `AutSubshift X`. -/
theorem mem_rootIndexSet_iff_center_aut {G A : Type*} [Group G] [Infinite G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : MulSubshift A G} (hfaith : IsFaithful X) (hSI : IsStronglyIrreducible X) {k : ℕ} :
    k ∈ rootIndexSet X ↔
      1 ≤ k ∧ ∀ ψ ∈ Subgroup.center (AutSubshift X), ∃ φ : AutSubshift X, φ ^ k = ψ := by
  rw [mem_rootIndexSet_iff]
  refine and_congr_right fun _ ↦ ⟨fun hR ψ hψc ↦ ?_, fun hZ g ↦ ?_⟩
  · have hne : (X : Set (G → A)).Nonempty := (isNonTrivialSubshift_of_isFaithful hfaith).nonempty
    obtain ⟨g, hg_qcenter, hψ_eq⟩ := exists_centralRightShiftAut_of_admitsCompleteEggMarkers
      hne (lem_existence_egg_markers_general X hne hSI) hψc
    let π := QuotientGroup.mk' (fixSubgroup X)
    have hf_bot : fixSubgroup X = ⊥ := by rwa [← isFaithful_def]
    have hg_center : g ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro s
      have hcomm : π (s * g) = π (g * s) := by
        rw [map_mul, map_mul, Subgroup.mem_center_iff.mp hg_qcenter (π s)]
      have hmem : (s * g)⁻¹ * (g * s) ∈ fixSubgroup X := QuotientGroup.eq.mp hcomm
      rw [hf_bot, Subgroup.mem_bot] at hmem
      exact inv_mul_eq_one.mp hmem
    obtain ⟨φ, hφ⟩ := hR ⟨g, hg_center⟩
    refine ⟨φ, ?_⟩
    rw [hψ_eq, hφ]
  · exact hZ _ (centralRightShiftAut_mem_center X g.1 _).1

/-- Isomorphism invariance of `\mathcal{R}(X)` (`main.tex:1385`): if `X` and `Y` are faithful
strongly irreducible subshifts on infinite groups `G` and `H` with `Aut(X) ≃* Aut(Y)`, then
`rootIndexSet X = rootIndexSet Y`. -/
theorem rootIndexSet_eq_of_autMulEquiv {G H A B : Type*} [Group G] [Infinite G]
    [Group H] [Infinite H]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {X : MulSubshift A G} {Y : MulSubshift B H}
    (hfaithX : IsFaithful X) (hSIX : IsStronglyIrreducible X)
    (hfaithY : IsFaithful Y) (hSIY : IsStronglyIrreducible Y)
    (e : AutSubshift X ≃* AutSubshift Y) :
    rootIndexSet X = rootIndexSet Y := by
  ext k
  rw [mem_rootIndexSet_iff_center_aut hfaithX hSIX, mem_rootIndexSet_iff_center_aut hfaithY hSIY]
  refine and_congr_right fun _ ↦ ⟨fun hX ψY hψYc ↦ ?_, fun hY ψX hψXc ↦ ?_⟩
  · have hsymm_c : e.symm ψY ∈ Subgroup.center (AutSubshift X) := by
      rw [Subgroup.mem_center_iff]
      intro α
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply, Subgroup.mem_center_iff.mp hψYc (e α)]
    obtain ⟨φX, hφX⟩ := hX (e.symm ψY) hsymm_c
    refine ⟨e φX, ?_⟩
    rw [← map_pow, hφX, e.apply_symm_apply]
  · have he_c : e ψX ∈ Subgroup.center (AutSubshift Y) := by
      rw [Subgroup.mem_center_iff]
      intro β
      apply e.symm.injective
      rw [map_mul, map_mul, e.symm_apply_apply, Subgroup.mem_center_iff.mp hψXc (e.symm β)]
    obtain ⟨φY, hφY⟩ := hY (e ψX) he_c
    refine ⟨e.symm φY, ?_⟩
    rw [← map_pow, hφY, e.symm_apply_apply]

end RootIndexSet

/-! ### 2. Slow-shift root construction -/

section SlowShift

private def alphabetConjAutEquiv {G A B : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B]
    (e : A ≃ B) :
    AutSubshift (⊤ : MulSubshift A G) ≃* AutSubshift (⊤ : MulSubshift B G) :=
  let c : (⊤ : MulSubshift A G) ≃ₜ (⊤ : MulSubshift B G) :=
    { toFun := fun x ↦ ⟨fun g ↦ e (x.1 g), MulSubshift.mem_top _⟩
      invFun := fun y ↦ ⟨fun g ↦ e.symm (y.1 g), MulSubshift.mem_top _⟩
      left_inv := fun x ↦ Subtype.ext (funext fun g ↦ e.symm_apply_apply (x.1 g))
      right_inv := fun y ↦ Subtype.ext (funext fun g ↦ e.apply_symm_apply (y.1 g))
      continuous_toFun :=
        (continuous_pi fun g ↦ continuous_of_discreteTopology.comp
          ((continuous_apply g).comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        (continuous_pi fun g ↦ continuous_of_discreteTopology.comp
          ((continuous_apply g).comp continuous_subtype_val)).subtype_mk _ }
  { toFun := fun φ ↦ AutSubshift.mkOfHomeomorph (c.symm.trans (φ.1.trans c)) (fun s y ↦ by
      have hsh : c.symm (restrictLeftShift ⊤ s y) = restrictLeftShift ⊤ s (c.symm y) :=
        Subtype.ext (funext fun g ↦ by simp [c, coe_restrictLeftShift, leftShift_apply])
      simp only [Homeomorph.trans_apply, hsh, φ.map_restrictLeftShift]
      exact Subtype.ext (funext fun g ↦ by simp [c, coe_restrictLeftShift, leftShift_apply]))
    invFun := fun ψ ↦ AutSubshift.mkOfHomeomorph (c.trans (ψ.1.trans c.symm)) (fun s x ↦ by
      have hsh : c (restrictLeftShift ⊤ s x) = restrictLeftShift ⊤ s (c x) :=
        Subtype.ext (funext fun g ↦ by simp [c, coe_restrictLeftShift, leftShift_apply])
      simp only [Homeomorph.trans_apply, hsh, ψ.map_restrictLeftShift]
      exact Subtype.ext (funext fun g ↦ by simp [c, coe_restrictLeftShift, leftShift_apply]))
    left_inv := fun φ ↦ AutSubshift.ext fun x ↦ by
      simp [AutSubshift.coe_mkOfHomeomorph]
    right_inv := fun ψ ↦ AutSubshift.ext fun y ↦ by
      simp [AutSubshift.coe_mkOfHomeomorph]
    map_mul' := fun φ₁ φ₂ ↦ AutSubshift.ext fun y ↦ by
      simp [AutSubshift.coe_mkOfHomeomorph] }

/-- **Lemma 5.5**: if `|A| = n ^ k` for some integer `n` and `k ≥ 1`, then
`k ∈ rootIndexSet (⊤ : MulSubshift A G)`. -/
theorem lem_roots {G A : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {n k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card A = n ^ k) :
    k ∈ rootIndexSet (⊤ : MulSubshift A G) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rw [mem_rootIndexSet_iff]
  refine ⟨hk, fun h_c ↦ ?_⟩
  let B := Fin k → Fin n
  have hcard_eq : Fintype.card A = Fintype.card B := by
    rw [← Nat.card_eq_fintype_card, hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  let eAB : A ≃ B := Fintype.equivOfCardEq hcard_eq
  let conj := alphabetConjAutEquiv (G := G) eAB
  -- Construct slowShift on ⊤ : MulSubshift B G
  let slowFun : (G → B) → (G → B) := fun x g i ↦
    if hi : i.1 = 0 then x (g * h_c.1) ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩
    else x g ⟨i.1 - 1, by omega⟩
  let slowInv : (G → B) → (G → B) := fun x g i ↦
    if hi : i.1 + 1 < k then x g ⟨i.1 + 1, hi⟩
    else x (g * h_c.1⁻¹) ⟨0, hk⟩
  have hleft : Function.LeftInverse slowInv slowFun := fun x ↦ funext fun g ↦ funext fun i ↦ by
    dsimp [slowInv, slowFun]
    by_cases hi : i.1 + 1 < k
    · simp only [hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte]
      rw [inv_mul_cancel_right]
      exact congrArg (x g) (Fin.ext (by dsimp; have := i.2; omega))
  have hright : Function.RightInverse slowInv slowFun := fun x ↦ funext fun g ↦ funext fun i ↦ by
    dsimp [slowInv, slowFun]
    by_cases hi0 : i.1 = 0
    · have hnot_lt : ¬ (k - 1 + 1 < k) := by omega
      simp only [hi0, hnot_lt, ↓reduceIte, ↓reduceDIte]
      rw [mul_inv_cancel_right]
      exact congrArg (x g) (Fin.ext (by dsimp; omega))
    · have hlt : i.1 - 1 + 1 < k := by omega
      simp only [hi0, hlt, ↓reduceIte, ↓reduceDIte]
      exact congrArg (x g) (Fin.ext (by dsimp; omega))
  have hcont_fun : Continuous slowFun := by
    refine continuous_pi fun g ↦ continuous_pi fun i ↦ ?_
    dsimp [slowFun]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte]
      exact (continuous_apply _).comp (continuous_apply (g * h_c.1))
    · simp only [hi0, ↓reduceIte]
      exact (continuous_apply _).comp (continuous_apply g)
  have hcont_inv : Continuous slowInv := by
    refine continuous_pi fun g ↦ continuous_pi fun i ↦ ?_
    dsimp [slowInv]
    by_cases hi : i.1 + 1 < k
    · simp only [hi, ↓reduceDIte]
      exact (continuous_apply _).comp (continuous_apply g)
    · simp only [hi, ↓reduceDIte]
      exact (continuous_apply _).comp (continuous_apply (g * h_c.1⁻¹))
  let φB : AutSubshift (⊤ : MulSubshift B G) :=
    AutSubshift.mkOfHomeomorph
      { toFun := fun x ↦ ⟨slowFun x.1, MulSubshift.mem_top _⟩
        invFun := fun x ↦ ⟨slowInv x.1, MulSubshift.mem_top _⟩
        left_inv := fun x ↦ Subtype.ext (hleft x.1)
        right_inv := fun x ↦ Subtype.ext (hright x.1)
        continuous_toFun := (hcont_fun.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (hcont_inv.comp continuous_subtype_val).subtype_mk _ }
      (fun s x ↦ Subtype.ext (funext fun g ↦ funext fun i ↦ by
        rw [coe_restrictLeftShift]
        change slowFun ((restrictLeftShift ⊤ s x : (⊤ : MulSubshift B G)) : G → B) g i =
          leftShift s (slowFun x.1) g i
        rw [coe_restrictLeftShift, leftShift_apply]
        dsimp [slowFun]
        by_cases hi0 : i.1 = 0 <;> simp [hi0, leftShift_apply, mul_assoc]))
  have hiter : ∀ (r : ℕ) (hr : r ≤ k) (x : (⊤ : MulSubshift B G)) (g : G) (i : Fin k),
      (((φB ^ r).1 x).1 g i) =
        if hil : i.1 < r then x.1 (g * h_c.1) ⟨k - r + i.1, by omega⟩
        else x.1 g ⟨i.1 - r, by omega⟩ := by
    intro r
    induction r with
    | zero =>
      intro _ x g i
      simp
    | succ r ih =>
      intro hr1 x g i
      rw [pow_succ', AutSubshift.mul_apply]
      have hcoe : ∀ y : (⊤ : MulSubshift B G), (φB.1 y).1 = slowFun y.1 := fun y ↦ by
        dsimp only [φB]; rw [AutSubshift.coe_mkOfHomeomorph]; rfl
      rw [hcoe ((φB ^ r).1 x)]
      dsimp only [slowFun]
      by_cases hi0 : i.1 = 0
      · have hnot_lt : ¬ (k - 1 < r) := by omega
        have hpos : i.1 < r + 1 := by omega
        rw [dite_eq_left hi0, ih (by omega), dite_eq_right hnot_lt, dite_eq_left hpos]
        exact congrArg (x.1 (g * h_c.1)) (Fin.ext (by dsimp; omega))
      · rw [dite_eq_right hi0, ih (by omega)]
        by_cases hil : i.1 < r + 1
        · have hil' : i.1 - 1 < r := by omega
          rw [dite_eq_left hil', dite_eq_left hil]
          exact congrArg (x.1 (g * h_c.1)) (Fin.ext (by dsimp; omega))
        · have hil' : ¬ (i.1 - 1 < r) := by omega
          rw [dite_eq_right hil', dite_eq_right hil]
          exact congrArg (x.1 g) (Fin.ext (by dsimp; omega))
  have hφB_pow : φB ^ k =
      centralRightShiftAut (⊤ : MulSubshift B G) h_c.1
        (mem_center_quotient_of_mem_center _ h_c.2) := by
    apply AutSubshift.ext
    intro x
    apply Subtype.ext
    funext g
    funext i
    rw [hiter k le_rfl x g i, dite_eq_left i.2]
    have hidx : (⟨k - k + i.1, by omega⟩ : Fin k) = i := Fin.ext (by simp)
    rw [hidx, coe_centralRightShiftAut, leftShift_apply, inv_inv]
    have hcomm : h_c.1 * g = g * h_c.1 := (Subgroup.mem_center_iff.mp h_c.2 g).symm
    rw [hcomm]
  refine ⟨conj.symm φB, ?_⟩
  rw [← map_pow, hφB_pow]
  apply AutSubshift.ext
  intro x
  apply Subtype.ext
  funext g
  simp [conj, alphabetConjAutEquiv, AutSubshift.coe_mkOfHomeomorph,
    coe_centralRightShiftAut, leftShift_apply]

end SlowShift

/-! ### 3. Walk-trace identities and complex characteristic-root lemma -/

section MatrixTraceRoots

private theorem adjMatrix_pow_apply_eq_card_walks {V : Type*} [Fintype V] [DecidableEq V]
    (Adj : V → V → Prop) [DecidableRel Adj] :
    let M : Matrix V V ℕ := Matrix.of fun u v ↦ if Adj u v then 1 else 0
    ∀ (m : ℕ) (u₀ u_m : V),
      (M ^ m) u₀ u_m = Fintype.card
        {w : Fin (m + 1) → V // w 0 = u₀ ∧ w ⟨m, Nat.lt_succ_self m⟩ = u_m ∧
          ∀ j : Fin m, Adj (w j.castSucc) (w j.succ)} := by
  intro M m
  let Walk (m' : ℕ) (a b : V) :=
    {w : Fin (m' + 1) → V // w 0 = a ∧ w ⟨m', Nat.lt_succ_self m'⟩ = b ∧
      ∀ j : Fin m', Adj (w j.castSucc) (w j.succ)}
  induction m with
  | zero =>
    intro u₀ u_0
    simp only [pow_zero, Matrix.one_apply]
    by_cases heq : u₀ = u_0
    · subst heq
      simp only [↓reduceIte]
      symm
      refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ u₀, rfl, rfl, fun j ↦ Fin.elim0 j⟩, ?_⟩
      rintro ⟨w, hw0, _, _⟩
      apply Subtype.ext; funext i
      obtain rfl : i = 0 := Fin.ext (by have := i.2; omega)
      exact hw0
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq]
      symm
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨w, hw0, hw1, _⟩ ↦ heq ?_⟩
      exact hw0.symm.trans hw1
  | succ m ih =>
    intro u₀ u_m1
    rw [pow_succ, Matrix.mul_apply]
    change ∑ v : V, (M ^ m) u₀ v * M v u_m1 = Fintype.card (Walk (m + 1) u₀ u_m1)
    let penult : Walk (m + 1) u₀ u_m1 → V := fun w ↦ w.1 ⟨m, by omega⟩
    have hpart : Fintype.card (Walk (m + 1) u₀ u_m1) =
        ∑ v : V, ((Finset.univ : Finset (Walk (m + 1) u₀ u_m1)).filter
          (fun w ↦ penult w = v)).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
    rw [hpart]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [ih u₀ v]
    change Fintype.card (Walk m u₀ v) * (if Adj v u_m1 then 1 else 0) = _
    by_cases hadj : Adj v u_m1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h, mul_one]
      let Fib := {w : Walk (m + 1) u₀ u_m1 // penult w = v}
      have hcard_fib :
          ((Finset.univ : Finset (Walk (m + 1) u₀ u_m1)).filter (fun w ↦ penult w = v)).card =
            Fintype.card Fib :=
        (Fintype.card_subtype (fun w : Walk (m + 1) u₀ u_m1 ↦ penult w = v)).symm
      rw [hcard_fib]
      refine Fintype.card_congr
        { toFun := fun ⟨w₀, hw0, hwm, hadj₀⟩ ↦
            ⟨⟨fun i ↦ if hi : i.1 ≤ m then w₀ ⟨i.1, Nat.lt_succ_of_le hi⟩ else u_m1,
              by simp [hw0],
              by simp,
              fun j ↦ by
                by_cases hjm : j.1 < m
                · have h1 : j.castSucc.1 ≤ m := by simp; omega
                  have h2 : j.succ.1 ≤ m := by simp; omega
                  simp only [h1, h2, ↓reduceDIte]
                  exact hadj₀ ⟨j.1, hjm⟩
                · have hjeq : j.1 = m := by omega
                  have h1 : j.castSucc.1 ≤ m := by simp; omega
                  have h2 : ¬ (j.succ.1 ≤ m) := by simp; omega
                  simp only [h1, h2, ↓reduceDIte]
                  have hweq : w₀ ⟨j.castSucc.1, Nat.lt_succ_of_le h1⟩ = v := by
                    rw [← hwm]; congr 1; exact Fin.ext hjeq
                  rwa [hweq]⟩,
              by dsimp [penult]; simp [hwm]⟩
          invFun := fun ⟨⟨w, hw0, _, hadj_w⟩, hpen⟩ ↦
            ⟨fun i ↦ w i.castSucc, hw0, hpen, fun j ↦ hadj_w j.castSucc⟩
          left_inv := fun ⟨w₀, _, _, _⟩ ↦ Subtype.ext (funext fun i ↦ by
            have hi : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
            simp [hi])
          right_inv := fun ⟨⟨w, _, hwm1, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
            by_cases hi : i.1 ≤ m
            · simp [hi]
            · have hi2 := i.2
              have hieq : i = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext (by dsimp; omega)
              subst hieq; simp [hwm1])) }
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj, mul_zero]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hpen
      have hlast := w.2.2.2 ⟨m, Nat.lt_succ_self m⟩
      have h1 : w.1 (Fin.castSucc ⟨m, Nat.lt_succ_self m⟩) = v := hpen
      have h2 : w.1 (Fin.succ ⟨m, Nat.lt_succ_self m⟩) = u_m1 := w.2.2.1
      rw [h1, h2] at hlast
      exact hadj hlast

private theorem adjMatrix_pow_trace_eq_card_cycles {V : Type*} [Fintype V] [DecidableEq V]
    (Adj : V → V → Prop) [DecidableRel Adj] {m : ℕ} (hm : 1 ≤ m) :
    let _ : NeZero m := ⟨by omega⟩
    let M : Matrix V V ℕ := Matrix.of fun u v ↦ if Adj u v then 1 else 0
    (M ^ m).trace = Fintype.card {c : ZMod m → V // ∀ t : ZMod m, Adj (c t) (c (t + 1))} := by
  intro _ M
  dsimp [Matrix.trace]
  let Cycle := {c : ZMod m → V // ∀ t : ZMod m, Adj (c t) (c (t + 1))}
  let startV : Cycle → V := fun c ↦ c.1 0
  have hpart : Fintype.card Cycle =
      ∑ u₀ : V, ((Finset.univ : Finset Cycle).filter (fun c ↦ startV c = u₀)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  rw [hpart]
  refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
  rw [adjMatrix_pow_apply_eq_card_walks Adj m u₀ u₀]
  let Fib := {c : Cycle // startV c = u₀}
  have hcard_fib :
      ((Finset.univ : Finset Cycle).filter (fun c ↦ startV c = u₀)).card = Fintype.card Fib :=
    (Fintype.card_subtype (fun c : Cycle ↦ startV c = u₀)).symm
  rw [hcard_fib]
  refine Fintype.card_congr
    { toFun := fun ⟨w, hw0, hwm, hadj⟩ ↦
        ⟨⟨fun t ↦ w ⟨t.val, Nat.lt_succ_of_lt t.val_lt⟩, fun t ↦ by
          have ht_lt : t.val < m := t.val_lt
          have hstep := hadj ⟨t.val, ht_lt⟩
          simp only [Fin.castSucc_mk, Fin.succ_mk] at hstep
          have ht1_cast : t + 1 = ((t.val + 1 : ℕ) : ZMod m) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          by_cases hlt1 : t.val + 1 < m
          · have hval1 : (t + 1).val = t.val + 1 := by
              rw [ht1_cast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
            simpa [hval1] using hstep
          · have hteq : t.val + 1 = m := by omega
            have ht1_zero : t + 1 = 0 := by rw [ht1_cast, hteq, ZMod.natCast_self]
            rw [ht1_zero]
            dsimp only
            have h0_eq : (⟨(0 : ZMod m).val, Nat.lt_succ_of_lt (0 : ZMod m).val_lt⟩ :
                Fin (m + 1)) = 0 := Fin.ext ZMod.val_zero
            rw [h0_eq, hw0]
            have hwm' : w ⟨t.val + 1, by omega⟩ = u₀ := by
              rw [← hwm]; congr 1; exact Fin.ext (by dsimp; omega)
            rwa [hwm'] at hstep⟩,
          by dsimp [startV]; simp [hw0]⟩
      invFun := fun ⟨⟨c, hc⟩, hc0⟩ ↦
        ⟨fun i ↦ c (i.1 : ZMod m), by simp only [Fin.val_zero, Nat.cast_zero]; exact hc0,
          by simp only [ZMod.natCast_self]; exact hc0,
          fun j ↦ by
            simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
            exact hc (j.1 : ZMod m)⟩
      left_inv := fun ⟨w, hw0, hwm, _⟩ ↦ Subtype.ext (funext fun i ↦ by
        by_cases him : i.1 < m
        · have hval : ((i.1 : ℕ) : ZMod m).val = i.1 := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt him]
          exact congrArg w (Fin.ext hval)
        · have hi2 := i.2
          have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
          subst hieq
          simp [ZMod.val_zero, hw0, hwm])
      right_inv := fun ⟨⟨c, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (funext fun t ↦ by
        simp)) }

private theorem multiset_map_sum_eq_count_mul {α : Type*} [DecidableEq α] (L : Multiset α)
    (f : α → ℂ) (a : α) (hz : ∀ x ∈ L, x ≠ a → f x = 0) :
    (L.map f).sum = (L.count a : ℂ) * f a := by
  induction L using Multiset.induction with
  | empty => simp
  | @cons x s ih =>
    have hs : ∀ y ∈ s, y ≠ a → f y = 0 := fun y hy ↦ hz y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.map_cons, Multiset.sum_cons, ih hs, Multiset.count_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      push_cast
      ring
    · rw [hz x (Multiset.mem_cons_self x s) hxa, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hxa]
      simp

private theorem pow_trace_eq_of_pow_mul_trace {V : Type*} [Fintype V] [DecidableEq V]
    (M_nat : Matrix V V ℕ) {c k : ℕ} (hc : 1 ≤ c) (_hk : 1 ≤ k)
    (htr : ∀ r : ℕ, 1 ≤ r → (M_nat ^ (k * r)).trace = c ^ r) :
    M_nat.trace ^ k = c := by
  classical
  let φ_cast : Matrix V V ℕ →+* Matrix V V ℂ := RingHom.mapMatrix (Nat.castRingHom ℂ)
  let M : Matrix V V ℂ := φ_cast M_nat
  have hM_tr : M.trace = (M_nat.trace : ℂ) := by
    dsimp [M, φ_cast, RingHom.mapMatrix, Matrix.trace]
    push_cast; rfl
  have hMk_tr : ∀ r : ℕ, 1 ≤ r → ((M ^ k) ^ r).trace = (c : ℂ) ^ r := by
    intro r hr
    rw [← pow_mul, ← map_pow]
    have h1 : (φ_cast (M_nat ^ (k * r))).trace = ((M_nat ^ (k * r)).trace : ℂ) := by
      dsimp [φ_cast, RingHom.mapMatrix, Matrix.trace]
      push_cast; rfl
    rw [h1, htr r hr, Nat.cast_pow]
  let L₀ : Multiset ℂ := M.charpoly.roots
  let R : Multiset ℂ := L₀.map (· ^ k)
  have hpoly_sum : ∀ Q : Polynomial ℂ, Q.eval 0 = 0 → (R.map Q.eval).sum = Q.eval (c : ℂ) := by
    intro Q hQ0
    let P : Polynomial ℂ := Q.comp (Polynomial.X ^ k)
    have hsplit : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
    have h1 := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hsplit P
    have hmap_eq : L₀.map P.eval = R.map Q.eval := by
      rw [Multiset.map_map]
      congr 1; funext z
      simp [P, Polynomial.eval_comp]
    rw [hmap_eq] at h1
    have haeval_eq : Polynomial.aeval M P = Polynomial.aeval (M ^ k) Q := by
      dsimp [P]
      rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
    rw [haeval_eq] at h1
    have htr_aeval : (Polynomial.aeval (M ^ k) Q).trace = Q.eval (c : ℂ) := by
      change (Polynomial.aeval (M ^ k) Q).trace = Polynomial.evalRingHom (c : ℂ) Q
      conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
      conv_rhs => rw [Q.as_sum_support_C_mul_X_pow]
      rw [map_sum, Matrix.trace_sum, map_sum]
      refine Finset.sum_congr rfl fun r hr_supp ↦ ?_
      have hr_ne0 : r ≠ 0 := by
        intro hr0
        subst hr0
        have hcoeff0 : Q.coeff 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero Q).trans hQ0
        exact (Polynomial.mem_support_iff.mp hr_supp) hcoeff0
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr_ne0
      simp only [Polynomial.coe_evalRingHom, map_mul, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one, map_pow, Polynomial.aeval_X, smul_mul_assoc, one_mul,
        Matrix.trace_smul, smul_eq_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [hMk_tr r hr1]
    exact h1.symm.trans htr_aeval
  have hR_dichot : ∀ μ ∈ R, μ = 0 ∨ μ = (c : ℂ) := by
    intro μ hμR
    by_contra hnot
    rw [not_or] at hnot
    rcases hnot with ⟨hμ0, hμc⟩
    let S : Finset ℂ := (insert (c : ℂ) R.toFinset).erase μ
    let Q : Polynomial ℂ := Polynomial.X * ∏ ν ∈ S, (Polynomial.X - Polynomial.C ν)
    have hQ0 : Q.eval 0 = 0 := by simp [Q]
    have hQc : Q.eval (c : ℂ) = 0 := by
      have hcS : (c : ℂ) ∈ S :=
        Finset.mem_erase.mpr ⟨fun h ↦ hμc h.symm, Finset.mem_insert_self _ _⟩
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hcS (by simp))
    have hz_other : ∀ x ∈ R, x ≠ μ → Q.eval x = 0 := by
      intro x hxR hxμ
      have hxS : x ∈ S := Finset.mem_erase.mpr
        ⟨hxμ, Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr hxR)⟩
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_prod]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hxS (by simp))
    have hsum := hpoly_sum Q hQ0
    rw [multiset_map_sum_eq_count_mul R Q.eval μ hz_other, hQc] at hsum
    have hcnt_pos : (R.count μ : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Multiset.count_pos.mpr hμR))
    have hQμ_ne0 : Q.eval μ ≠ 0 := by
      simp only [Q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod]
      refine mul_ne_zero hμ0 ?_
      rw [Finset.prod_ne_zero_iff]
      intro ν hνS
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact (Finset.mem_erase.mp hνS).1.symm
    exact mul_ne_zero hcnt_pos hQμ_ne0 hsum
  have hc_ne0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hR_count_c : R.count (c : ℂ) = 1 := by
    have hsumX := hpoly_sum Polynomial.X Polynomial.eval_X
    simp only [Polynomial.eval_X] at hsumX
    have hz_c : ∀ x ∈ R, x ≠ (c : ℂ) → (id : ℂ → ℂ) x = 0 := fun x hx hxc ↦
      (hR_dichot x hx).resolve_right hxc
    have h1 := multiset_map_sum_eq_count_mul R id (c : ℂ) hz_c
    simp only [Multiset.map_id', id_eq] at hsumX h1
    have hmul : (R.count (c : ℂ) : ℂ) * (c : ℂ) = 1 * (c : ℂ) := by
      rw [one_mul, ← h1, hsumX]
    have hcast_eq : (R.count (c : ℂ) : ℂ) = (1 : ℕ) := by
      simpa using mul_right_cancel₀ hc_ne0 hmul
    exact Nat.cast_injective hcast_eq
  have hc_mem_R : (c : ℂ) ∈ R := Multiset.count_pos.mp (by omega)
  obtain ⟨z₀, hz₀_mem, hz₀_pow⟩ := Multiset.mem_map.mp hc_mem_R
  obtain ⟨L₁, hL₀_cons⟩ := Multiset.exists_cons_of_mem hz₀_mem
  have hR_cons : R = (c : ℂ) ::ₘ L₁.map (· ^ k) := by
    dsimp [R]; rw [hL₀_cons, Multiset.map_cons, hz₀_pow]
  have hL₁_count_c : (L₁.map (· ^ k)).count (c : ℂ) = 0 := by
    have hc_tot := hR_count_c
    rw [hR_cons, Multiset.count_cons_self] at hc_tot
    omega
  have hL₁_zero : ∀ z ∈ L₁, z = 0 := by
    intro z hzL₁
    by_contra hz0
    have hzk_ne0 : z ^ k ≠ 0 := pow_ne_zero k hz0
    have hzk_R : z ^ k ∈ R := by
      rw [hR_cons]
      exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hzL₁)
    have hzk_eq_c : z ^ k = (c : ℂ) := (hR_dichot (z ^ k) hzk_R).resolve_left hzk_ne0
    have hmem_L₁c : (c : ℂ) ∈ L₁.map (· ^ k) := hzk_eq_c ▸ Multiset.mem_map_of_mem _ hzL₁
    have hpos := Multiset.count_pos.mpr hmem_L₁c
    omega
  have hL₁_sum : L₁.sum = 0 := Multiset.sum_eq_zero hL₁_zero
  have hL₀_sum : L₀.sum = z₀ := by
    rw [hL₀_cons, Multiset.sum_cons, hL₁_sum, add_zero]
  have htr_eq_z₀ : (M_nat.trace : ℂ) = z₀ := by
    rw [← hM_tr, Matrix.trace_eq_sum_roots_charpoly]
    exact hL₀_sum
  have hcast_pow : ((M_nat.trace ^ k : ℕ) : ℂ) = (c : ℂ) := by
    rw [Nat.cast_pow, htr_eq_z₀, hz₀_pow]
  exact Nat.cast_injective hcast_pow

end MatrixTraceRoots

/-! ### 4. Lemma 5.6 (`lem_algebraic_roots`) and Main Theorem B (`thm_roots_of_shift_in_groups`) -/

section AlgebraicRootsAndMain

/-- **Lemma 5.6**: if `G` admits a homomorphism
`ψ : G →* Multiplicative ℤ` mapping `Z(G)` onto `ℤ`, then for every finite discrete alphabet `A`
and every `k ≥ 1`, `k ∈ rootIndexSet (⊤ : MulSubshift A G)` if and only if `|A|` is a `k`-th power.
-/
theorem lem_algebraic_roots {G A : Type*} [Group G]
    (ψ : G →* Multiplicative ℤ) (hψ : ∀ m : Multiplicative ℤ, ∃ g ∈ Subgroup.center G, ψ g = m)
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {k : ℕ} (hk : 1 ≤ k) :
    k ∈ rootIndexSet (⊤ : MulSubshift A G) ↔ ∃ m : ℕ, Nat.card A = m ^ k := by
  classical
  constructor
  · intro hk_root
    by_cases hA_emp : IsEmpty A
    · refine ⟨0, ?_⟩
      let _ : Fintype A := Fintype.ofIsEmpty
      simp [Nat.card_eq_fintype_card, zero_pow (by omega : k ≠ 0)]
    have _ : Nonempty A := not_isEmpty_iff.mp hA_emp
    let _ : Fintype A := Fintype.ofFinite A
    have hcardA_pos : 1 ≤ Nat.card A := Nat.succ_le_of_lt Nat.card_pos
    obtain ⟨g₀, hg₀c, hψg₀⟩ := hψ (Multiplicative.ofAdd 1)
    obtain ⟨φ, hφ_pow⟩ := (mem_rootIndexSet_iff.mp hk_root).2 ⟨g₀, hg₀c⟩
    let ξ : (ℤ → A) → (G → A) := fun x h ↦ x (Multiplicative.toAdd (ψ h))
    have hξ_inj : Function.Injective ξ := fun x₁ x₂ heq ↦ funext fun n ↦ by
      have hv := congrFun heq (g₀ ^ n)
      have hψ_pow : Multiplicative.toAdd (ψ (g₀ ^ n)) = n := by
        rw [map_zpow, hψg₀, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]
      dsimp [ξ] at hv
      rwa [hψ_pow] at hv
    have hξ_cont : Continuous ξ :=
      continuous_pi fun h ↦ continuous_apply (Multiplicative.toAdd (ψ h))
    have hker_fix : ∀ (x : ℤ → A) (e : AutSubshift (⊤ : MulSubshift A G)) (h₁ h₂ : G),
        ψ h₁ = ψ h₂ →
        (e.1 ⟨ξ x, MulSubshift.mem_top _⟩).1 h₁ = (e.1 ⟨ξ x, MulSubshift.mem_top _⟩).1 h₂ := by
      intro x e h₁ h₂ hψ12
      let u : G := h₂ * h₁⁻¹
      have hψu : ψ u = 1 := by simp [u, hψ12]
      have hu_ξ : restrictLeftShift (⊤ : MulSubshift A G) u ⟨ξ x, MulSubshift.mem_top _⟩ =
          ⟨ξ x, MulSubshift.mem_top _⟩ := by
        apply Subtype.ext; funext h
        simp only [coe_restrictLeftShift, leftShift_apply, ξ]
        have hψ_uh : ψ (u⁻¹ * h) = ψ h := by simp [hψu]
        rw [hψ_uh]
      have heq_e := e.map_restrictLeftShift u ⟨ξ x, MulSubshift.mem_top _⟩
      rw [hu_ξ] at heq_e
      have hv := congrFun (congrArg Subtype.val heq_e.symm) h₂
      simp only [coe_restrictLeftShift, leftShift_apply] at hv
      have uh₂ : u⁻¹ * h₂ = h₁ := by dsimp [u]; group
      rwa [uh₂] at hv
    let T : (ℤ → A) → (ℤ → A) := fun x n ↦ (φ.1 ⟨ξ x, MulSubshift.mem_top _⟩).1 (g₀ ^ n)
    have hξ_T : ∀ x : ℤ → A, ξ (T x) = (φ.1 ⟨ξ x, MulSubshift.mem_top _⟩).1 := fun x ↦
      funext fun h ↦ hker_fix x φ (g₀ ^ Multiplicative.toAdd (ψ h)) h (by
        rw [map_zpow, hψg₀]
        apply Multiplicative.toAdd.injective
        rw [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one])
    have hξ_iter : ∀ (r : ℕ) (x : ℤ → A),
        ξ (T^[r] x) = (((φ ^ r).1 ⟨ξ x, MulSubshift.mem_top _⟩).1) := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r ih =>
        intro x
        rw [Function.iterate_succ_apply', hξ_T, pow_succ', AutSubshift.mul_apply]
        have hsub : (⟨ξ (T^[r] x), MulSubshift.mem_top _⟩ : (⊤ : MulSubshift A G)) =
            (φ ^ r).1 ⟨ξ x, MulSubshift.mem_top _⟩ := Subtype.ext (ih x)
        rw [hsub]
    let σZ : (ℤ → A) → (ℤ → A) := fun x n ↦ x (n + 1)
    have hξ_σZ : ∀ x : ℤ → A, ξ (σZ x) = leftShift g₀⁻¹ (ξ x) := fun x ↦ funext fun h ↦ by
      simp only [ξ, σZ, leftShift_apply, inv_inv, map_mul, hψg₀, toAdd_mul, toAdd_ofAdd]
      ring_nf
    have hT_comm : ∀ x : ℤ → A, T (σZ x) = σZ (T x) := fun x ↦ hξ_inj (by
      have hsub : (⟨ξ (σZ x), MulSubshift.mem_top _⟩ : (⊤ : MulSubshift A G)) =
          restrictLeftShift ⊤ g₀⁻¹ ⟨ξ x, MulSubshift.mem_top _⟩ := by
        apply Subtype.ext
        rw [coe_restrictLeftShift]
        exact hξ_σZ x
      rw [hξ_T, hsub, φ.map_restrictLeftShift, coe_restrictLeftShift, ← hξ_T, ← hξ_σZ])
    have hTk_eq_σZ : ∀ x : ℤ → A, T^[k] x = σZ x := fun x ↦ hξ_inj (by
      rw [hξ_iter k x, hφ_pow, coe_centralRightShiftAut, hξ_σZ])
    have hT_cont : Continuous T :=
      continuous_pi fun n ↦ (continuous_apply (g₀ ^ n)).comp
        (continuous_subtype_val.comp (φ.1.continuous.comp
          (hξ_cont.subtype_mk fun _ ↦ MulSubshift.mem_top _)))
    have hex_local_T : ∃ (R : ℕ) (_ : 1 ≤ R) (μT : (Fin (2 * R + 1) → A) → A),
        ∀ (x : ℤ → A) (n : ℤ),
          T x n = μT (fun j : Fin (2 * R + 1) ↦ x (n - (R : ℤ) + (j.1 : ℤ))) := by
      let ev0 : (ℤ → A) → A := fun x ↦ T x 0
      have hcont0 : Continuous ev0 := (continuous_apply 0).comp hT_cont
      have hex_Fx : ∀ x : ℤ → A, ∃ Fx : Finset ℤ,
          ∀ y : ℤ → A, (∀ t ∈ Fx, y t = x t) → ev0 y = ev0 x := by
        intro x
        have hopen : IsOpen (ev0 ⁻¹' {ev0 x}) := (isOpen_discrete {ev0 x}).preimage hcont0
        obtain ⟨Fx, u, hu, hpi⟩ := isOpen_pi_iff.mp hopen x rfl
        refine ⟨Fx, fun y hy ↦ Set.mem_singleton_iff.mp (hpi fun t ht ↦ ?_)⟩
        rw [hy t (Finset.mem_coe.mp ht)]
        exact (hu t (Finset.mem_coe.mp ht)).2
      let Fx : (ℤ → A) → Finset ℤ := fun x ↦ (hex_Fx x).choose
      let Ux : (ℤ → A) → Set (ℤ → A) := fun x ↦ {y | ∀ t ∈ Fx x, y t = x t}
      have hUx_open : ∀ x : ℤ → A, IsOpen (Ux x) := fun x ↦ by
        have heq : Ux x = (Fx x : Set ℤ).pi (fun t ↦ {x t}) := by ext y; simp [Ux]
        rw [heq]
        exact isOpen_set_pi (Fx x).finite_toSet fun _ _ ↦ isOpen_discrete _
      obtain ⟨I, hI_cov⟩ := isCompact_univ.elim_finite_subcover Ux hUx_open
        (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, fun _ _ ↦ rfl⟩)
      let F_all : Finset ℤ := I.biUnion Fx
      let R : ℕ := max 1 (F_all.sup Int.natAbs)
      have hR1 : 1 ≤ R := le_max_left _ _
      have hdet0 : ∀ x y : ℤ → A,
          (∀ j : Fin (2 * R + 1), x (-(R : ℤ) + (j.1 : ℤ)) = y (-(R : ℤ) + (j.1 : ℤ))) →
          ev0 x = ev0 y := by
        intro x y hwin
        have hx_cov := hI_cov (Set.mem_univ x)
        rw [Set.mem_iUnion] at hx_cov
        rcases hx_cov with ⟨x₀, hx₀⟩
        rw [Set.mem_iUnion] at hx₀
        rcases hx₀ with ⟨hx₀I, hx_in⟩
        have hy_in : ∀ t ∈ Fx x₀, y t = x₀ t := by
          intro t ht
          have htF : t ∈ F_all := Finset.mem_biUnion.mpr ⟨x₀, hx₀I, ht⟩
          have htabs : t.natAbs ≤ R :=
            le_trans (Finset.le_sup (f := Int.natAbs) htF) (le_max_right _ _)
          have _ : -(R : ℤ) ≤ t ∧ t ≤ (R : ℤ) := by
            have := Int.abs_eq_natAbs t
            omega
          let j_nat : ℕ := (t + (R : ℤ)).toNat
          have hj_lt : j_nat < 2 * R + 1 := by omega
          have hj_eq : -(R : ℤ) + (j_nat : ℤ) = t := by omega
          have hw := hwin ⟨j_nat, hj_lt⟩
          dsimp at hw
          rw [hj_eq] at hw
          exact hw.symm.trans (hx_in t ht)
        exact ((hex_Fx x₀).choose_spec x hx_in).trans ((hex_Fx x₀).choose_spec y hy_in).symm
      let a₀ : A := Classical.arbitrary A
      let extPat : (Fin (2 * R + 1) → A) → (ℤ → A) := fun w t ↦
        if ht : 0 ≤ t + (R : ℤ) ∧ (t + (R : ℤ)).toNat < 2 * R + 1
        then w ⟨(t + (R : ℤ)).toNat, ht.2⟩ else a₀
      let μT : (Fin (2 * R + 1) → A) → A := fun w ↦ ev0 (extPat w)
      have hgen_pos : ∀ (p : ℕ) (z : ℤ → A) (s : ℤ),
          T (fun t ↦ z (t + (p : ℤ))) s = T z (s + (p : ℤ)) := by
        intro p
        induction p with
        | zero => intro z s; simp
        | succ p ihp =>
          intro z s
          have hs1 : (fun t ↦ z (t + ↑(p + 1))) =
              σZ (fun t ↦ z (t + (p : ℤ))) := by funext t; dsimp [σZ]; congr 1; omega
          rw [hs1, congrFun (hT_comm (fun t ↦ z (t + (p : ℤ)))) s]
          change T (fun t ↦ z (t + (p : ℤ))) (s + 1) = _
          rw [ihp z (s + 1)]
          congr 1; push_cast; ring
      have hT_shift_iter : ∀ (n : ℤ) (x : ℤ → A), T x n = ev0 (fun t ↦ x (t + n)) := by
        intro n x
        induction n using Int.induction_on with
        | zero => simp [ev0]
        | succ m _ => simpa [ev0] using (hgen_pos (m + 1) x 0).symm
        | pred m _ =>
          have heq := hgen_pos (m + 1) (fun t ↦ x (t + (-(m : ℤ) - 1))) (-(m : ℤ) - 1)
          have hcancel : (fun t ↦ x (t + ↑(m + 1) + (-(m : ℤ) - 1))) = x := by
            funext t; congr 1; push_cast; ring
          have h0 : -(m : ℤ) - 1 + ↑(m + 1) = 0 := by push_cast; ring
          rw [hcancel, h0] at heq
          exact heq
      refine ⟨R, hR1, μT, fun x n ↦ ?_⟩
      rw [hT_shift_iter n x]
      refine hdet0 (fun t ↦ x (t + n)) (extPat (fun j ↦ x (n - (R : ℤ) + (j.1 : ℤ)))) fun j ↦ ?_
      dsimp [extPat]
      have hj1 : 0 ≤ -(R : ℤ) + (j.1 : ℤ) + (R : ℤ) ∧
          (-(R : ℤ) + (j.1 : ℤ) + (R : ℤ)).toNat < 2 * R + 1 := by
        have := j.2; omega
      split_ifs
      congr 1; omega
    obtain ⟨R, hR1, μT, hμT⟩ := hex_local_T
    let L : ℕ := 2 * R * k + 1
    have hRk1 : R * k + 1 < L := by dsimp [L]; nlinarith
    let IsValidWord : (Fin L → A) → Prop := fun u ↦
      u ⟨R * k + 1, hRk1⟩ =
        μT (fun j : Fin (2 * R + 1) ↦ u ⟨j.1 * k, by dsimp [L]; have := j.2; nlinarith⟩)
    let V := {u : Fin L → A // IsValidWord u}
    let Adj : V → V → Prop := fun u v ↦
      ∀ i : Fin (L - 1), u.1 i.succ = v.1 i.castSucc
    let M_nat : Matrix V V ℕ := Matrix.of fun u v ↦ if Adj u v then 1 else 0
    let γ : (ℤ → A) → (ℤ → A) := fun x t ↦
      (T^[(t % (k : ℤ)).toNat] x) (t / (k : ℤ))
    have hk_pos_Z : (0 : ℤ) < (k : ℤ) := by omega
    have hγ_eval : ∀ (x : ℤ → A) (q : ℤ) (r : ℕ), r < k →
        γ x (q * (k : ℤ) + (r : ℤ)) = (T^[r] x) q := by
      intro x q r hrk
      dsimp [γ]
      have hmod : (q * (k : ℤ) + (r : ℤ)) % (k : ℤ) = (r : ℤ) := by
        rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      have hdiv : (q * (k : ℤ) + (r : ℤ)) / (k : ℤ) = q := by
        rw [add_comm, Int.add_mul_ediv_right _ _ (by omega),
          Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
      rw [hmod, hdiv, Int.toNat_natCast]
    have hγ_step : ∀ (x : ℤ → A) (t : ℤ), γ x (t + 1) = γ (T x) t := by
      intro x t
      let q : ℤ := t / (k : ℤ)
      let r : ℕ := (t % (k : ℤ)).toNat
      have hmod_nonneg : 0 ≤ t % (k : ℤ) := Int.emod_nonneg t (by omega)
      have _ : t % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos t hk_pos_Z
      have hr_lt : r < k := by dsimp [r]; omega
      have ht_eq : t = q * (k : ℤ) + (r : ℤ) := by
        have hdiv_mod := Int.emod_add_ediv_mul t (k : ℤ)
        have hrZ : ((t % (k : ℤ)).toNat : ℤ) = t % (k : ℤ) := Int.toNat_of_nonneg hmod_nonneg
        dsimp [q, r]; linarith
      rw [ht_eq, hγ_eval (T x) q r hr_lt]
      by_cases hr1 : r + 1 < k
      · have h1 : q * (k : ℤ) + (r : ℤ) + 1 = q * (k : ℤ) + ((r + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [h1, hγ_eval x q (r + 1) hr1, Function.iterate_succ_apply]
      · have hreq : r + 1 = k := by omega
        have h1 : q * (k : ℤ) + (r : ℤ) + 1 = (q + 1) * (k : ℤ) + ((0 : ℕ) : ℤ) := by
          have hkZ : (r : ℤ) + 1 = (k : ℤ) := by exact_mod_cast hreq
          calc q * (k : ℤ) + (r : ℤ) + 1 = q * (k : ℤ) + ((r : ℤ) + 1) := by ring
            _ = q * (k : ℤ) + (k : ℤ) := by rw [hkZ]
            _ = (q + 1) * (k : ℤ) + ((0 : ℕ) : ℤ) := by push_cast; ring
        rw [h1, hγ_eval x (q + 1) 0 (by omega), Function.iterate_zero_apply]
        have hTk := congrFun (hTk_eq_σZ x) q
        dsimp [σZ] at hTk
        rw [← hTk, ← hreq, Function.iterate_succ_apply]
    have hγ_iter : ∀ (m : ℕ) (x : ℤ → A) (t : ℤ), γ (T^[m] x) t = γ x (t + (m : ℤ)) := by
      intro m
      induction m with
      | zero => intro x t; simp
      | succ m ih =>
        intro x t
        rw [Function.iterate_succ_apply', ← hγ_step, ih]
        congr 1; push_cast; ring
    have hrange_γ : ∀ y : ℤ → A,
        (∃ x : ℤ → A, γ x = y) ↔ ∀ s : ℤ, IsValidWord (fun i : Fin L ↦ y (s + (i.1 : ℤ))) := by
      intro y
      constructor
      · rintro ⟨x, rfl⟩ s
        dsimp [IsValidWord]
        have hs1 : s + ((R : ℤ) * (k : ℤ) + 1) = (s + (R : ℤ) * (k : ℤ)) + 1 := by ring
        rw [hs1, hγ_step x (s + (R : ℤ) * (k : ℤ))]
        let t : ℤ := s + (R : ℤ) * (k : ℤ)
        let q : ℤ := t / (k : ℤ)
        let r : ℕ := (t % (k : ℤ)).toNat
        have hmod_nonneg : 0 ≤ t % (k : ℤ) := Int.emod_nonneg t (by omega)
        have _ : t % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos t hk_pos_Z
        have hr_lt : r < k := by dsimp [r]; omega
        have ht_eq : t = q * (k : ℤ) + (r : ℤ) := by
          have hdiv_mod := Int.emod_add_ediv_mul t (k : ℤ)
          have hrZ : ((t % (k : ℤ)).toNat : ℤ) = t % (k : ℤ) := Int.toNat_of_nonneg hmod_nonneg
          dsimp [q, r]; linarith
        change γ (T x) t = _
        rw [ht_eq, hγ_eval (T x) q r hr_lt, ← Function.iterate_succ_apply,
          Function.iterate_succ_apply', hμT (T^[r] x) q]
        congr 1; funext j
        have hsj : s + (j.1 : ℤ) * (k : ℤ) =
            (q - (R : ℤ) + (j.1 : ℤ)) * (k : ℤ) + (r : ℤ) := by
          have ht_def : s + (R : ℤ) * (k : ℤ) = q * (k : ℤ) + (r : ℤ) := ht_eq
          calc s + (j.1 : ℤ) * (k : ℤ)
              = (s + (R : ℤ) * (k : ℤ)) - (R : ℤ) * (k : ℤ) + (j.1 : ℤ) * (k : ℤ) := by ring
            _ = (q * (k : ℤ) + (r : ℤ)) - (R : ℤ) * (k : ℤ) + (j.1 : ℤ) * (k : ℤ) := by
                rw [ht_def]
            _ = (q - (R : ℤ) + (j.1 : ℤ)) * (k : ℤ) + (r : ℤ) := by ring
        rw [hsj, hγ_eval x (q - (R : ℤ) + (j.1 : ℤ)) r hr_lt]
      · intro hvalid
        let x : ℤ → A := fun q ↦ y (q * (k : ℤ))
        have hind : ∀ (r : ℕ), r < k → ∀ q : ℤ, y (q * (k : ℤ) + (r : ℤ)) = (T^[r] x) q := by
          intro r
          induction r with
          | zero => intro _ q; simp [x]
          | succ r ih =>
            intro hr1 q
            have hr_lt : r < k := by omega
            have hv := hvalid ((q - (R : ℤ)) * (k : ℤ) + (r : ℤ))
            dsimp [IsValidWord] at hv
            have hL : (q - (R : ℤ)) * (k : ℤ) + (r : ℤ) + ((R : ℤ) * (k : ℤ) + 1) =
                q * (k : ℤ) + ↑(r + 1) := by push_cast; ring
            rw [hL] at hv
            rw [hv, Function.iterate_succ_apply', hμT (T^[r] x) q]
            congr 1; funext j
            have hR_idx : (q - (R : ℤ)) * (k : ℤ) + (r : ℤ) + (j.1 : ℤ) * (k : ℤ) =
                (q - (R : ℤ) + (j.1 : ℤ)) * (k : ℤ) + (r : ℤ) := by ring
            rw [hR_idx, ih hr_lt]
        refine ⟨x, funext fun t ↦ ?_⟩
        let q : ℤ := t / (k : ℤ)
        let r : ℕ := (t % (k : ℤ)).toNat
        have hmod_nonneg : 0 ≤ t % (k : ℤ) := Int.emod_nonneg t (by omega)
        have _ : t % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos t hk_pos_Z
        have hr_lt : r < k := by dsimp [r]; omega
        have ht_eq : t = q * (k : ℤ) + (r : ℤ) := by
          have hdiv_mod := Int.emod_add_ediv_mul t (k : ℤ)
          have hrZ : ((t % (k : ℤ)).toNat : ℤ) = t % (k : ℤ) := Int.toNat_of_nonneg hmod_nonneg
          dsimp [q, r]; linarith
        rw [ht_eq, hγ_eval x q r hr_lt, hind r hr_lt q]
    have hγ_inj : Function.Injective γ := fun x₁ x₂ heq ↦ funext fun q ↦ by
      have hv := congrFun heq (q * (k : ℤ) + ((0 : ℕ) : ℤ))
      rwa [hγ_eval x₁ q 0 hk, hγ_eval x₂ q 0 hk] at hv
    have htrace_km : ∀ r : ℕ, 1 ≤ r → (M_nat ^ (k * r)).trace = (Nat.card A) ^ r := by
      intro r hr
      let m : ℕ := k * r
      have hm1 : 1 ≤ m := Nat.mul_pos hk hr
      have _ : NeZero m := ⟨by omega⟩
      have _ : NeZero r := ⟨by omega⟩
      rw [adjMatrix_pow_trace_eq_card_cycles Adj hm1]
      let Cycle := {c : ZMod m → V // ∀ t : ZMod m, Adj (c t) (c (t + 1))}
      have hc_shift : ∀ (c : Cycle) (s : ℤ) (i : Fin L),
          (c.1 (s : ZMod m)).1 i =
            (c.1 ((s + (i.1 : ℤ) : ℤ) : ZMod m)).1 ⟨0, by dsimp [L]; omega⟩ := by
        intro c s i
        obtain ⟨idx, hidx⟩ := i
        induction idx generalizing s with
        | zero => simp
        | succ d ih =>
          have hd_lt : d < L - 1 := by dsimp [L] at hidx ⊢; omega
          have hstep := c.2 (s : ZMod m) ⟨d, hd_lt⟩
          simp only [Fin.succ_mk, Fin.castSucc_mk] at hstep
          have hcast : (s : ZMod m) + 1 = ((s + 1 : ℤ) : ZMod m) := by push_cast; rfl
          rw [hstep, hcast, ih (s + 1) (by omega)]
          have hadd : s + 1 + (d : ℤ) = s + ↑(d + 1) := by push_cast; ring
          rw [hadd]
      have hTm_iff : ∀ x : ℤ → A, T^[m] x = x ↔ ∀ q : ℤ, x (q + (r : ℤ)) = x q := by
        have hiter_kr : ∀ r' : ℕ, T^[k * r'] = σZ^[r'] := by
          intro r'
          induction r' with
          | zero => simp
          | succ r' ihr =>
            rw [Nat.mul_succ, add_comm, Function.iterate_add, ihr]
            funext x
            rw [Function.comp_apply, hTk_eq_σZ (σZ^[r'] x),
              ← Function.iterate_succ_apply' σZ r' x]
        have hσZ_iter : ∀ (r' : ℕ) (x : ℤ → A) (q : ℤ), (σZ^[r'] x) q = x (q + (r' : ℤ)) := by
          intro r'
          induction r' with
          | zero => intro x q; simp
          | succ r' ihr =>
            intro x q
            rw [Function.iterate_succ_apply']
            dsimp [σZ]
            rw [ihr x (q + 1)]
            congr 1; ring
        intro x
        rw [show m = k * r from rfl, hiter_kr r, funext_iff]
        refine forall_congr' fun q ↦ ?_
        rw [hσZ_iter r x q]
      let toPerX : (ZMod r → A) → (ℤ → A) := fun f q ↦ f (q : ZMod r)
      have htoPerX_per : ∀ f : ZMod r → A, T^[m] (toPerX f) = toPerX f := fun f ↦
        (hTm_iff (toPerX f)).mpr fun q ↦ by
          dsimp [toPerX]
          have : ((q + (r : ℤ) : ℤ) : ZMod r) = (q : ZMod r) := by
            push_cast; simp
          rw [this]
      have hγ_per : ∀ f : ZMod r → A, ∀ s : ℤ, γ (toPerX f) (s + (m : ℤ)) = γ (toPerX f) s := by
        intro f s
        rw [← hγ_iter m (toPerX f) s, htoPerX_per f]
      have hγ_zmod : ∀ (f : ZMod r → A) (s₁ s₂ : ℤ),
          (s₁ : ZMod m) = (s₂ : ZMod m) → γ (toPerX f) s₁ = γ (toPerX f) s₂ := by
        intro f s₁ s₂ hmod_eq
        have hdvd : (m : ℤ) ∣ (s₁ - s₂) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub s₂ s₁ m).mp hmod_eq.symm
        rcases hdvd with ⟨d, hd⟩
        have hs₁ : s₁ = s₂ + d * (m : ℤ) := by linarith
        subst hs₁
        clear hmod_eq hd
        induction d using Int.induction_on with
        | zero => simp
        | succ p ihp =>
          have : s₂ + ((p : ℤ) + 1) * (m : ℤ) = (s₂ + (p : ℤ) * (m : ℤ)) + (m : ℤ) := by ring
          rw [this, hγ_per, ihp]
        | pred p ihp =>
          have h1 := hγ_per f (s₂ + (-((p : ℕ) : ℤ) - 1) * (m : ℤ))
          have h2 : s₂ + (-((p : ℕ) : ℤ) - 1) * (m : ℤ) + (m : ℤ) =
              s₂ + (-((p : ℕ) : ℤ)) * (m : ℤ) := by ring
          rw [h2] at h1
          exact h1.symm.trans ihp
      let equivCycleFun : (ZMod r → A) ≃ Cycle :=
        { toFun := fun f ↦
            ⟨fun t ↦ ⟨fun i ↦ γ (toPerX f) ((t.val : ℤ) + (i.1 : ℤ)),
              (hrange_γ (γ (toPerX f))).mp ⟨toPerX f, rfl⟩ (t.val : ℤ)⟩,
              fun t i ↦ by
                dsimp
                apply hγ_zmod f
                push_cast
                simp only [ZMod.natCast_zmod_val]
                ring⟩
          invFun := fun c t ↦ (c.1 (((t.val * k : ℕ) : ZMod m))).1 ⟨0, by dsimp [L]; omega⟩
          left_inv := fun f ↦ funext fun t ↦ by
            dsimp
            have h1 := hγ_zmod f (((((t.val * k : ℕ) : ZMod m).val : ℤ) + 0))
              ((t.val : ℤ) * (k : ℤ) + ((0 : ℕ) : ℤ)) (by push_cast; simp)
            rw [h1, hγ_eval (toPerX f) (t.val : ℤ) 0 hk]
            simp [toPerX]
          right_inv := fun c ↦ Subtype.ext (funext fun t ↦ Subtype.ext (funext fun i ↦ by
            let y : ℤ → A := fun s ↦ (c.1 (s : ZMod m)).1 ⟨0, by dsimp [L]; omega⟩
            have hy_valid : ∀ s : ℤ, IsValidWord (fun j : Fin L ↦ y (s + (j.1 : ℤ))) := by
              intro s
              have hword : (fun j : Fin L ↦ y (s + (j.1 : ℤ))) = (c.1 (s : ZMod m)).1 :=
                funext fun j ↦ (hc_shift c s j).symm
              rw [hword]
              exact (c.1 (s : ZMod m)).2
            obtain ⟨x, hx_γ⟩ := (hrange_γ y).mpr hy_valid
            have hy_per : ∀ s : ℤ, y (s + (m : ℤ)) = y s := fun s ↦ by
              dsimp [y]
              have : ((s + (m : ℤ) : ℤ) : ZMod m) = (s : ZMod m) := by push_cast; simp
              rw [this]
            have hx_Tm : T^[m] x = x := hγ_inj (funext fun s ↦ by
              rw [hγ_iter m x s, hx_γ, hy_per s])
            have hx_r : ∀ q : ℤ, x (q + (r : ℤ)) = x q := (hTm_iff x).mp hx_Tm
            let f : ZMod r → A := fun u ↦ x (u.val : ℤ)
            have hx_eq_f : x = toPerX f := funext fun q ↦ by
              dsimp [toPerX, f]
              have hdvd : (r : ℤ) ∣ (q - ((q : ZMod r).val : ℤ)) :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub ((q : ZMod r).val : ℤ) q r).mp (by simp)
              rcases hdvd with ⟨d, hd⟩
              have hq_eq : q = ((q : ZMod r).val : ℤ) + d * (r : ℤ) := by linarith
              let base := ((q : ZMod r).val : ℤ)
              change x q = x base
              rw [hq_eq]
              change x (base + d * (r : ℤ)) = x base
              clear hd hq_eq
              induction d using Int.induction_on with
              | zero => simp
              | succ p ihp =>
                have : base + ((p : ℤ) + 1) * (r : ℤ) =
                    (base + (p : ℤ) * (r : ℤ)) + (r : ℤ) := by ring
                rw [this, hx_r, ihp]
              | pred p ihp =>
                have h1 := hx_r (base + (-((p : ℕ) : ℤ) - 1) * (r : ℤ))
                have h2 : base + (-((p : ℕ) : ℤ) - 1) * (r : ℤ) + (r : ℤ) =
                    base + (-((p : ℕ) : ℤ)) * (r : ℤ) := by ring
                rw [h2] at h1
                exact h1.symm.trans ihp
            have hf_eq : (fun u : ZMod r ↦ (c.1 (((u.val * k : ℕ) : ZMod m))).1
                ⟨0, by dsimp [L]; omega⟩) = f := funext fun u ↦ by
              dsimp [f]
              have hy_uk : y ((u.val : ℤ) * (k : ℤ) + ((0 : ℕ) : ℤ)) = x (u.val : ℤ) := by
                rw [← hx_γ, hγ_eval x (u.val : ℤ) 0 hk]; rfl
              dsimp [y] at hy_uk
              have hcast_uk : ((((u.val : ℤ) * (k : ℤ) + 0) : ℤ) : ZMod m) =
                  ((u.val * k : ℕ) : ZMod m) := by push_cast; ring
              rwa [hcast_uk] at hy_uk
            change γ (toPerX (fun u ↦ (c.1 (((u.val * k : ℕ) : ZMod m))).1
                ⟨0, by dsimp [L]; omega⟩)) ((t.val : ℤ) + (i.1 : ℤ)) = (c.1 t).1 i
            rw [hf_eq, ← hx_eq_f, hx_γ]
            change (c.1 (((t.val : ℤ) + (i.1 : ℤ) : ℤ) : ZMod m)).1 ⟨0, by dsimp [L]; omega⟩ =
              (c.1 t).1 i
            rw [← hc_shift c (t.val : ℤ) i]
            simp)) }
      rw [← Fintype.card_congr equivCycleFun, Fintype.card_fun, ZMod.card,
        Nat.card_eq_fintype_card]
    have hpow := pow_trace_eq_of_pow_mul_trace M_nat hcardA_pos hk htrace_km
    exact ⟨M_nat.trace, hpow.symm⟩
  · rintro ⟨m, hcard⟩
    exact lem_roots hk hcard

/-- **Main Theorem B**: if `G` is a group admitting a homomorphism `ψ : G →* Multiplicative ℤ`
such that `ψ(Z(G)) = ℤ` (which implies `Infinite G`), then for every integer `n ≥ 2` and positive
integers `k, ℓ ≥ 1`, `Aut({1, ..., n^k}^G) ≃* Aut({1, ..., n^ℓ}^G)` if and only if `k = ℓ`. -/
theorem thm_roots_of_shift_in_groups {G : Type*} [Group G]
    (ψ : G →* Multiplicative ℤ) (hψ : ∀ m : Multiplicative ℤ, ∃ g ∈ Subgroup.center G, ψ g = m)
    {n k ℓ : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    Nonempty (AutSubshift (⊤ : MulSubshift (Fin (n ^ k)) G) ≃*
        AutSubshift (⊤ : MulSubshift (Fin (n ^ ℓ)) G)) ↔ k = ℓ := by
  refine ⟨fun ⟨eAut⟩ ↦ ?_, fun heq ↦ by subst heq; exact ⟨MulEquiv.refl _⟩⟩
  have _ : Infinite G := Infinite.of_surjective ψ fun m ↦ let ⟨g, _, hg⟩ := hψ m; ⟨g, hg⟩
  have hnk_ge2 : 2 ≤ n ^ k := le_trans hn (Nat.le_self_pow (by omega) n)
  have hnℓ_ge2 : 2 ≤ n ^ ℓ := le_trans hn (Nat.le_self_pow (by omega) n)
  have _ : Nontrivial (Fin (n ^ k)) := Fin.nontrivial_iff_two_le.mpr hnk_ge2
  have _ : Nontrivial (Fin (n ^ ℓ)) := Fin.nontrivial_iff_two_le.mpr hnℓ_ge2
  let _ : Inhabited (Fin (n ^ k)) := ⟨⟨0, by omega⟩⟩
  let _ : Inhabited (Fin (n ^ ℓ)) := ⟨⟨0, by omega⟩⟩
  have hR_eq : rootIndexSet (⊤ : MulSubshift (Fin (n ^ k)) G) =
      rootIndexSet (⊤ : MulSubshift (Fin (n ^ ℓ)) G) :=
    rootIndexSet_eq_of_autMulEquiv isFaithful_top isStronglyIrreducible_fullShift
      isFaithful_top isStronglyIrreducible_fullShift eAut
  let d : ℕ := n.primeFactors.gcd (fun p ↦ n.factorization p)
  obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hp₀_mem : p₀ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀_dvd, by omega⟩
  have hd_pos : 1 ≤ d := by
    have hd_dvd : d ∣ n.factorization p₀ := Finset.gcd_dvd hp₀_mem
    have hfac_pos : 1 ≤ n.factorization p₀ :=
      hp₀_prime.dvd_iff_one_le_factorization (by omega) |>.mp hp₀_dvd
    exact Nat.pos_of_ne_zero fun hd0 ↦ by rw [hd0, zero_dvd_iff] at hd_dvd; omega
  let m₀ : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / d)
  have hm₀_pow : m₀ ^ d = n := by
    dsimp [m₀]
    rw [← Finset.prod_pow]
    have hprod : (∏ p ∈ n.primeFactors, (p ^ (n.factorization p / d)) ^ d) =
        ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [← pow_mul, Nat.div_mul_cancel (Finset.gcd_dvd hp)]
    rw [hprod, ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
  have hdvd_of_R : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b →
      rootIndexSet (⊤ : MulSubshift (Fin (n ^ a)) G) =
        rootIndexSet (⊤ : MulSubshift (Fin (n ^ b)) G) → a ∣ b := by
    intro a b ha _ hRab
    have hda_pos : 1 ≤ d * a := Nat.mul_pos hd_pos ha
    have hcard_a : Nat.card (Fin (n ^ a)) = m₀ ^ (d * a) := by
      rw [Nat.card_fin, ← hm₀_pow, pow_mul]
    have hmem_a : d * a ∈ rootIndexSet (⊤ : MulSubshift (Fin (n ^ a)) G) :=
      lem_roots hda_pos hcard_a
    rw [hRab, lem_algebraic_roots ψ hψ hda_pos] at hmem_a
    obtain ⟨m, hm_eq⟩ := hmem_a
    rw [Nat.card_fin] at hm_eq
    have hdvd_each : ∀ p ∈ n.primeFactors, d * a ∣ b * n.factorization p := by
      intro p _
      have hf := congrArg (fun x : ℕ ↦ x.factorization p) hm_eq
      rw [Nat.factorization_pow, Nat.factorization_pow] at hf
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hf
      exact ⟨m.factorization p, hf⟩
    have hdvd_gcd : d * a ∣ n.primeFactors.gcd (fun p ↦ b * n.factorization p) :=
      Finset.dvd_gcd hdvd_each
    have hdvd_bd : d * a ∣ b * d :=
      hdvd_gcd.trans (Finset.gcd_mul_left' n.primeFactors n.factorization b).dvd
    have hdvd_db : d * a ∣ d * b := by rwa [mul_comm d b]
    exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hdvd_db
  exact Nat.dvd_antisymm (hdvd_of_R hk hℓ hR_eq) (hdvd_of_R hℓ hk hR_eq.symm)

end AlgebraicRootsAndMain

end Papers.arxiv_2501_14463
end
