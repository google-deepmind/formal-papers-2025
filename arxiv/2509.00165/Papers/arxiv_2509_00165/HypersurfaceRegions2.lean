module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Türkü Özlüm Çelik, Pierre A. Haas,
   Georgy Scholten, Kexin Wang, Giulio Zucal, "Strata of Ecological Coexistence via
   Grassmannians", arXiv:2509.00165, https://arxiv.org/abs/2509.00165. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00165.SamplePoints

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Section 6: Exact `n = 2` Hypersurface Arrangement Region Classification (`Table 1`)

Formalization of the `n = 2` hypersurface arrangement complement `Arrangement2` from Section 6
(`main_update.tex` L1129–1170) defined by `a₁, a₂, b₁₂, b₂₁ ≠ 0` and the four
feasibility/stability polynomials `F₁, F₂, T, D ≠ 0` (`b₁₁ = b₂₂ = 1`):

- **Exact topological decomposition**: `isOpen_arrangement2`, `isPathConnected_regionFiber2`
  (path-connected convex log-linear fibers), and `connectedComponentsArrangement2Equiv`.
- **Exact region counts (`L1129–1139`)**: `card_connectedComponents_arrangement2` (`72`),
  `card_connectedComponents_arrangement2_feasibleStable` (`8`),
  `card_connectedComponents_arrangement2_allNeg` (`2`),
  `card_connectedComponents_arrangement2_realizablePat_fail` (`32`), and `table1_exact_counts2`.
-/

public section

namespace Papers.arxiv_2509_00165

section HypersurfaceRegionsFinTwo

/-- First feasibility polynomial `F₁(a₁, a₂, b₁₂, b₂₁) = a₁ - a₂ b₁₂` (for `b₁₁ = b₂₂ = 1`). -/
@[expose] def regF1 (p : ℝ × ℝ × ℝ × ℝ) : ℝ := p.1 - p.2.1 * p.2.2.1

/-- Second feasibility polynomial `F₂(a₁, a₂, b₁₂, b₂₁) = a₂ - a₁ b₂₁` (for `b₁₁ = b₂₂ = 1`). -/
@[expose] def regF2 (p : ℝ × ℝ × ℝ × ℝ) : ℝ := p.2.1 - p.1 * p.2.2.2

/-- Trace stability polynomial `T(a₁, a₂, b₁₂, b₂₁) = a₁ + a₂ - a₁ b₂₁ - a₂ b₁₂`. -/
@[expose] def regT (p : ℝ × ℝ × ℝ × ℝ) : ℝ := p.1 + p.2.1 - p.1 * p.2.2.2 - p.2.1 * p.2.2.1

/-- Determinant stability polynomial `D(b₁₂, b₂₁) = 1 - b₁₂ b₂₁`. -/
@[expose] def regD (p : ℝ × ℝ × ℝ × ℝ) : ℝ := 1 - p.2.2.1 * p.2.2.2

/-- Complement of the 8-hypersurface arrangement in `ℝ⁴` defined by the 4 coordinate hyperplanes
`a₁, a₂, b₁₂, b₂₁ = 0` and the 4 feasibility/stability polynomials `F₁, F₂, T, D = 0`. -/
@[expose] def Arrangement2 : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0 ∧
    regF1 p ≠ 0 ∧ regF2 p ≠ 0 ∧ regT p ≠ 0 ∧ regD p ≠ 0}

/-- Sign tuple `(sa₁, sa₂, sb₁₂, sb₂₁)` encoded as booleans (`true` = `> 0`, `false` = `< 0`). -/
abbrev SignPat2 := Bool × Bool × Bool × Bool

/-- Full 8-sign vector `((sa₁, sa₂, sb₁₂, sb₂₁), (sF₁, sF₂, sT, sD))` on `Arrangement2`. -/
abbrev RegionSign2 := SignPat2 × SignPat2

/-- Boolean feasibility predicate `F₁ > 0 ∧ F₂ > 0` on a `RegionSign2`. -/
@[expose] def isFeasibleSign2 (v : RegionSign2) : Bool := v.2.1 && v.2.2.1

/-- Boolean stability-polynomial predicate `T > 0 ∧ D > 0` on a `RegionSign2`. -/
@[expose] def isStablePolySign2 (v : RegionSign2) : Bool := v.2.2.2.1 && v.2.2.2.2

/-- Sign vector `regionSign2 p` recording positivity (`true`) vs. negativity (`false`) of all
8 arrangement polynomials at `p ∈ Arrangement2`. -/
@[expose] noncomputable def regionSign2 (p : Arrangement2) : RegionSign2 :=
  ((decide (0 < p.1.1), decide (0 < p.1.2.1), decide (0 < p.1.2.2.1), decide (0 < p.1.2.2.2)),
   (decide (0 < regF1 p.1), decide (0 < regF2 p.1), decide (0 < regT p.1), decide (0 < regD p.1)))

/-- Decidable necessary-and-sufficient realizability predicate for a sign chamber `v : RegionSign2`
in `Arrangement2`. -/
@[expose] def isRealizableSign2 (v : RegionSign2) : Bool :=
  let ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) := v
  let rD := if sb12 != sb21 then sD else true
  let rT := if sF1 == sF2 then (sT == sF1) else true
  let ra1 := if (sb12 == sF2) == sF1 then ((sD == sa1) == sF1) else true
  let ra2 := if (sb21 == sF1) == sF2 then ((sD == sa2) == sF2) else true
  let cx : Int := if (sb12 == sF2) != sF1 then (if (sD == sa1) == sF1 then -1 else 1) else 0
  let cy : Int := if (sb21 == sF1) != sF2 then (if (sD == sa2) == sF2 then -1 else 1) else 0
  let cz : Int := if sb12 == sb21 then (if sD then -1 else 1) else 0
  rD && rT && ra1 && ra2 && !(cx == 1 && cy == 1 && cz == -1) &&
    !(cx == -1 && cy == -1 && cz == 1)

theorem mem_arrangement2_iff (p : ℝ × ℝ × ℝ × ℝ) :
    p ∈ Arrangement2 ↔ p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0 ∧
      regF1 p ≠ 0 ∧ regF2 p ≠ 0 ∧ regT p ≠ 0 ∧ regD p ≠ 0 :=
  Iff.rfl

theorem regF1_eq (p : ℝ × ℝ × ℝ × ℝ) : regF1 p = p.1 - p.2.1 * p.2.2.1 := rfl
theorem regF2_eq (p : ℝ × ℝ × ℝ × ℝ) : regF2 p = p.2.1 - p.1 * p.2.2.2 := rfl
theorem regT_eq (p : ℝ × ℝ × ℝ × ℝ) :
    regT p = p.1 + p.2.1 - p.1 * p.2.2.2 - p.2.1 * p.2.2.1 := rfl
theorem regD_eq (p : ℝ × ℝ × ℝ × ℝ) : regD p = 1 - p.2.2.1 * p.2.2.2 := rfl
theorem isFeasibleSign2_eq (v : RegionSign2) : isFeasibleSign2 v = (v.2.1 && v.2.2.1) := rfl
theorem isStablePolySign2_eq (v : RegionSign2) :
    isStablePolySign2 v = (v.2.2.2.1 && v.2.2.2.2) := rfl
theorem regionSign2_eq (p : Arrangement2) :
    regionSign2 p =
      ((decide (0 < p.1.1), decide (0 < p.1.2.1), decide (0 < p.1.2.2.1), decide (0 < p.1.2.2.2)),
       (decide (0 < regF1 p.1), decide (0 < regF2 p.1), decide (0 < regT p.1),
        decide (0 < regD p.1))) :=
  rfl

private lemma regF1_continuous : Continuous regF1 :=
  continuous_fst.sub ((continuous_fst.comp continuous_snd).mul
    (continuous_fst.comp (continuous_snd.comp continuous_snd)))

private lemma regF2_continuous : Continuous regF2 :=
  (continuous_fst.comp continuous_snd).sub
    (continuous_fst.mul (continuous_snd.comp (continuous_snd.comp continuous_snd)))

private lemma regT_continuous : Continuous regT :=
  ((continuous_fst.add (continuous_fst.comp continuous_snd)).sub
    (continuous_fst.mul (continuous_snd.comp (continuous_snd.comp continuous_snd)))).sub
    ((continuous_fst.comp continuous_snd).mul
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))

private lemma regD_continuous : Continuous regD :=
  continuous_const.sub ((continuous_fst.comp (continuous_snd.comp continuous_snd)).mul
    (continuous_snd.comp (continuous_snd.comp continuous_snd)))

/-- `Arrangement2` is an open subset of `ℝ⁴`. -/
theorem isOpen_arrangement2 : IsOpen Arrangement2 := by
  have h1 : IsOpen {p : ℝ × ℝ × ℝ × ℝ | p.1 ≠ 0} := isOpen_ne.preimage continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ × ℝ × ℝ | p.2.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.comp continuous_snd)
  have h3 : IsOpen {p : ℝ × ℝ × ℝ × ℝ | p.2.2.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have h4 : IsOpen {p : ℝ × ℝ × ℝ × ℝ | p.2.2.2 ≠ 0} :=
    isOpen_ne.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have h5 : IsOpen {p : ℝ × ℝ × ℝ × ℝ | regF1 p ≠ 0} := isOpen_ne.preimage regF1_continuous
  have h6 : IsOpen {p : ℝ × ℝ × ℝ × ℝ | regF2 p ≠ 0} := isOpen_ne.preimage regF2_continuous
  have h7 : IsOpen {p : ℝ × ℝ × ℝ × ℝ | regT p ≠ 0} := isOpen_ne.preimage regT_continuous
  have h8 : IsOpen {p : ℝ × ℝ × ℝ × ℝ | regD p ≠ 0} := isOpen_ne.preimage regD_continuous
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))

private lemma isOpen_decide_pos {g : ℝ × ℝ × ℝ × ℝ → ℝ} (hg : Continuous g)
    (hnonzero : ∀ p : Arrangement2, g p.1 ≠ 0) (b : Bool) :
    IsOpen {p : Arrangement2 | decide (0 < g p.1) = b} := by
  cases b
  · have hEq : {p : Arrangement2 | decide (0 < g p.1) = false} =
        {p : Arrangement2 | g p.1 < 0} := by
      ext ⟨p, hp⟩
      simp only [Set.mem_ofPred_eq, decide_eq_false_iff_not, not_lt]
      exact ⟨fun h ↦ lt_of_le_of_ne h (hnonzero ⟨p, hp⟩), fun h ↦ h.le⟩
    rw [hEq]
    exact isOpen_lt (hg.comp continuous_subtype_val) continuous_const
  · have hEq : {p : Arrangement2 | decide (0 < g p.1) = true} =
        {p : Arrangement2 | 0 < g p.1} := by
      ext p; simp
    rw [hEq]
    exact isOpen_lt continuous_const (hg.comp continuous_subtype_val)

private lemma isOpen_regionSign2_fiber (v : RegionSign2) :
    IsOpen {p : Arrangement2 | regionSign2 p = v} := by
  rcases v with ⟨⟨sa1, sa2, sb12, sb21⟩, ⟨sF1, sF2, sT, sD⟩⟩
  have h1 := isOpen_decide_pos continuous_fst (fun p ↦ p.2.1) sa1
  have h2 := isOpen_decide_pos (continuous_fst.comp continuous_snd) (fun p ↦ p.2.2.1) sa2
  have h3 := isOpen_decide_pos (continuous_fst.comp (continuous_snd.comp continuous_snd))
    (fun p ↦ p.2.2.2.1) sb12
  have h4 := isOpen_decide_pos (continuous_snd.comp (continuous_snd.comp continuous_snd))
    (fun p ↦ p.2.2.2.2.1) sb21
  have h5 := isOpen_decide_pos regF1_continuous (fun p ↦ p.2.2.2.2.2.1) sF1
  have h6 := isOpen_decide_pos regF2_continuous (fun p ↦ p.2.2.2.2.2.2.1) sF2
  have h7 := isOpen_decide_pos regT_continuous (fun p ↦ p.2.2.2.2.2.2.2.1) sT
  have h8 := isOpen_decide_pos regD_continuous (fun p ↦ p.2.2.2.2.2.2.2.2) sD
  have hEq : {p : Arrangement2 | regionSign2 p =
        ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD))} =
      {p : Arrangement2 | decide (0 < p.1.1) = sa1} ∩
      ({p : Arrangement2 | decide (0 < p.1.2.1) = sa2} ∩
      ({p : Arrangement2 | decide (0 < p.1.2.2.1) = sb12} ∩
      ({p : Arrangement2 | decide (0 < p.1.2.2.2) = sb21} ∩
      ({p : Arrangement2 | decide (0 < regF1 p.1) = sF1} ∩
      ({p : Arrangement2 | decide (0 < regF2 p.1) = sF2} ∩
      ({p : Arrangement2 | decide (0 < regT p.1) = sT} ∩
       {p : Arrangement2 | decide (0 < regD p.1) = sD})))))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, regionSign2, Prod.mk.injEq, and_assoc]
  rw [hEq]
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))

private lemma isOpen_regionSign2_fiber_compl (v : RegionSign2) :
    IsOpen {p : Arrangement2 | regionSign2 p ≠ v} := by
  have hEq : {p : Arrangement2 | regionSign2 p ≠ v} =
      ⋃ w ∈ (Finset.univ.erase v), {p : Arrangement2 | regionSign2 p = w} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      exists_prop]
    exact ⟨fun h ↦ ⟨regionSign2 p, h, rfl⟩, fun ⟨w, hw, hp⟩ ↦ hp ▸ hw⟩
  rw [hEq]
  exact isOpen_biUnion fun w _ ↦ isOpen_regionSign2_fiber w

private noncomputable def boolSgn (b : Bool) : ℝ := if b then 1 else -1

private lemma boolSgn_true : boolSgn true = 1 := rfl

private lemma boolSgn_false : boolSgn false = -1 := rfl

private lemma boolSgn_sq (b : Bool) : boolSgn b * boolSgn b = 1 := by
  cases b <;> norm_num [boolSgn]

private lemma boolSgn_pos_iff {r : ℝ} (hr : r ≠ 0) (b : Bool) :
    0 < boolSgn b * r ↔ decide (0 < r) = b := by
  cases b
  · rw [boolSgn_false, decide_eq_false_iff_not, not_lt]
    exact ⟨fun h ↦ by linarith, fun h ↦ by have : r < 0 := lt_of_le_of_ne h hr; linarith⟩
  · rw [boolSgn_true, one_mul, decide_eq_true_eq]

private lemma boolSgn_mul (b₁ b₂ : Bool) :
    boolSgn b₁ * boolSgn b₂ = boolSgn (b₁ == b₂) := by
  cases b₁ <;> cases b₂ <;> norm_num [boolSgn]

private lemma boolSgn_mul_pos {x y : ℝ} {bx byy : Bool}
    (hx : 0 < boolSgn bx * x) (hy : 0 < boolSgn byy * y) :
    0 < boolSgn (bx == byy) * (x * y) := by
  rw [← boolSgn_mul, show boolSgn bx * boolSgn byy * (x * y) =
    (boolSgn bx * x) * (boolSgn byy * y) by ring]
  exact mul_pos hx hy

private lemma eq_boolSgn_mul_abs {r : ℝ} {b : Bool} (h : 0 < boolSgn b * r) :
    r = boolSgn b * |r| := by
  cases b
  · rw [boolSgn_false] at h ⊢
    rw [abs_of_neg (by linarith)]
    ring
  · rw [boolSgn_true] at h ⊢
    rw [one_mul] at h
    rw [abs_of_pos h, one_mul]

private lemma bne_eq_true_of_ne {a b : Bool} (h : a ≠ b) : (a != b) = true := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

private lemma beq_eq_false_of_ne {a b : Bool} (h : a ≠ b) : (a == b) = false := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

private lemma bne_of_beq_false {a b : Bool} (h : (a == b) = false) : (a != b) = true := by
  cases a <;> cases b <;> revert h <;> decide

private lemma bne_comm {a b : Bool} (h : (a != b) = true) : (b != a) = true := by
  cases a <;> cases b <;> revert h <;> decide

private lemma boolSgn_add_of_gt {p₁ p₂ : ℝ} {s₁ s₂ sₚ : Bool}
    (hs : s₁ ≠ s₂) (hsp : sₚ = s₁) (hlt : p₂ < p₁) :
    0 < boolSgn sₚ * (boolSgn s₁ * p₁ + boolSgn s₂ * p₂) := by
  rw [hsp]
  cases s₁ <;> cases s₂
  · exact absurd rfl hs
  · rw [boolSgn_false, boolSgn_true]; linarith
  · rw [boolSgn_true, boolSgn_false]; linarith
  · exact absurd rfl hs

private lemma boolSgn_add_of_lt {p₁ p₂ : ℝ} {s₁ s₂ sₚ : Bool}
    (hs : s₁ ≠ s₂) (hsp : sₚ ≠ s₁) (hlt : p₁ < p₂) :
    0 < boolSgn sₚ * (boolSgn s₁ * p₁ + boolSgn s₂ * p₂) := by
  cases s₁ <;> cases s₂ <;> cases sₚ
  · exact absurd rfl hs
  · exact absurd rfl hs
  · exact absurd rfl hsp
  · rw [boolSgn_false, boolSgn_true]; linarith
  · rw [boolSgn_true, boolSgn_false]; linarith
  · exact absurd rfl hsp
  · exact absurd rfl hs
  · exact absurd rfl hs

private lemma bool_eq_true_of_not_bang {b : Bool} (h : (!b) ≠ true) : b = true := by
  cases b <;> first | rfl | exact absurd rfl h

private lemma abs_lt_mul_abs_of_opp {f g p : ℝ} {sf sg sp : Bool}
    (hf : 0 < boolSgn sf * f) (hg : 0 < boolSgn sg * g) (hp : 0 < boolSgn sp * p)
    (heq : p = f + g) (hs1 : (sg != sf) = true) (hs2 : (sp != sf) = true) : |f| < |g| := by
  have h1 := eq_boolSgn_mul_abs hf
  have h2 := eq_boolSgn_mul_abs hg
  have h3 := eq_boolSgn_mul_abs hp
  have hp0 : 0 < |p| := abs_pos.mpr (by intro hz; rw [hz, mul_zero] at hp; linarith)
  rw [h1, h2, h3] at heq
  cases sf <;> cases sg <;> cases sp <;>
    first
    | exact absurd hs1 (by decide)
    | exact absurd hs2 (by decide)
    | (rw [boolSgn_false, boolSgn_true] at heq; linarith)

private lemma mul_abs_lt_abs_of_same {f g p : ℝ} {sf sg sp : Bool}
    (hf : 0 < boolSgn sf * f) (hg : 0 < boolSgn sg * g) (hp : 0 < boolSgn sp * p)
    (heq : p = f + g) (hs1 : (sg != sf) = true) (hs2 : (sp == sf) = true) : |g| < |f| := by
  have h1 := eq_boolSgn_mul_abs hf
  have h2 := eq_boolSgn_mul_abs hg
  have h3 := eq_boolSgn_mul_abs hp
  have hp0 : 0 < |p| := abs_pos.mpr (by intro hz; rw [hz, mul_zero] at hp; linarith)
  rw [h1, h2, h3] at heq
  cases sf <;> cases sg <;> cases sp <;>
    first
    | exact absurd hs1 (by decide)
    | exact absurd hs2 (by decide)
    | (rw [boolSgn_false, boolSgn_true] at heq; linarith)

private lemma ite_int_eq_one_iff (b c : Bool) :
    (if b then (if c then (-1 : Int) else 1) else 0) = 1 ↔ b = true ∧ c = false := by
  cases b <;> cases c <;> decide

private lemma ite_int_eq_neg_one_iff (b c : Bool) :
    (if b then (if c then (-1 : Int) else 1) else 0) = -1 ↔ b = true ∧ c = true := by
  cases b <;> cases c <;> decide

/-- Every point of `Arrangement2` realizes a sign vector satisfying `isRealizableSign2`. -/
theorem isRealizableSign2_regionSign2 (p : Arrangement2) :
    isRealizableSign2 (regionSign2 p) = true := by
  rcases p with ⟨⟨a1, a2, b12, b21⟩, hp⟩
  have ⟨ha1, ha2, hb12, hb21, hF1, hF2, hT, hD⟩ := hp
  dsimp only at ha1 ha2 hb12 hb21
  dsimp only [regF1, regF2, regT, regD] at hF1 hF2 hT hD
  set sa1 := decide (0 < a1)
  set sa2 := decide (0 < a2)
  set sb12 := decide (0 < b12)
  set sb21 := decide (0 < b21)
  set F1 := a1 - a2 * b12
  set F2 := a2 - a1 * b21
  set T := a1 + a2 - a1 * b21 - a2 * b12
  set D := 1 - b12 * b21
  set sF1 := decide (0 < F1)
  set sF2 := decide (0 < F2)
  set sT := decide (0 < T)
  set sD := decide (0 < D)
  have hT_eq : T = F1 + F2 := by dsimp [T, F1, F2]; ring
  have hDa1 : D * a1 = F1 + b12 * F2 := by dsimp [D, F1, F2]; ring
  have hDa2 : D * a2 = b21 * F1 + F2 := by dsimp [D, F1, F2]; ring
  have hba1 : 0 < boolSgn sa1 * a1 := (boolSgn_pos_iff ha1 sa1).mpr rfl
  have hba2 : 0 < boolSgn sa2 * a2 := (boolSgn_pos_iff ha2 sa2).mpr rfl
  have hbb12 : 0 < boolSgn sb12 * b12 := (boolSgn_pos_iff hb12 sb12).mpr rfl
  have hbb21 : 0 < boolSgn sb21 * b21 := (boolSgn_pos_iff hb21 sb21).mpr rfl
  have hbF1 : 0 < boolSgn sF1 * F1 := (boolSgn_pos_iff hF1 sF1).mpr rfl
  have hbF2 : 0 < boolSgn sF2 * F2 := (boolSgn_pos_iff hF2 sF2).mpr rfl
  have hbT : 0 < boolSgn sT * T := (boolSgn_pos_iff hT sT).mpr rfl
  have hbD : 0 < boolSgn sD * D := (boolSgn_pos_iff hD sD).mpr rfl
  have hbDa1 := boolSgn_mul_pos hbD hba1
  have hbDa2 := boolSgn_mul_pos hbD hba2
  have hb12F2 := boolSgn_mul_pos hbb12 hbF2
  have hb21F1 := boolSgn_mul_pos hbb21 hbF1
  have hb1221 := boolSgn_mul_pos hbb12 hbb21
  have hrD : (if sb12 != sb21 then sD else true) = true := by
    by_cases h : sb12 = sb21
    · have hne : (sb12 != sb21) = false := by
        revert h; cases sb12 <;> cases sb21 <;> decide
      simp [hne]
    · have hne : (sb12 != sb21) = true := bne_eq_true_of_ne h
      have hf : (sb12 == sb21) = false := beq_eq_false_of_ne h
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hne hn)]
      rw [hf, boolSgn_false] at hb1221
      have hDp : 0 < D := by dsimp [D]; linarith
      cases hs : sD
      · rw [hs, boolSgn_false] at hbD; linarith
      · rfl
  have hrT : (if sF1 == sF2 then (sT == sF1) else true) = true := by
    by_cases h : sF1 = sF2
    · have hb : (sF1 == sF2) = true := beq_iff_eq.mpr h
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hb hn)]
      rw [← h] at hbF2
      have hTp : 0 < boolSgn sF1 * T := by rw [hT_eq, mul_add]; exact add_pos hbF1 hbF2
      cases hs1 : sF1 <;> cases hsT : sT
      · rfl
      · rw [hs1, boolSgn_false] at hTp; rw [hsT, boolSgn_true] at hbT; linarith
      · rw [hs1, boolSgn_true] at hTp; rw [hsT, boolSgn_false] at hbT; linarith
      · rfl
    · have hf : (sF1 == sF2) = false := beq_eq_false_of_ne h
      simp [hf]
  have hra1 : (if (sb12 == sF2) == sF1 then ((sD == sa1) == sF1) else true) = true := by
    by_cases h : (sb12 == sF2) = sF1
    · have hb : ((sb12 == sF2) == sF1) = true := beq_iff_eq.mpr h
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hb hn)]
      rw [h] at hb12F2
      have hpos : 0 < boolSgn sF1 * (D * a1) := by rw [hDa1, mul_add]; exact add_pos hbF1 hb12F2
      cases hs1 : sF1 <;> cases hsD : (sD == sa1)
      · rfl
      · rw [hs1, boolSgn_false] at hpos; rw [hsD, boolSgn_true] at hbDa1; linarith
      · rw [hs1, boolSgn_true] at hpos; rw [hsD, boolSgn_false] at hbDa1; linarith
      · rfl
    · have hf : ((sb12 == sF2) == sF1) = false := beq_eq_false_of_ne h
      simp [hf]
  have hra2 : (if (sb21 == sF1) == sF2 then ((sD == sa2) == sF2) else true) = true := by
    by_cases h : (sb21 == sF1) = sF2
    · have hb : ((sb21 == sF1) == sF2) = true := beq_iff_eq.mpr h
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hb hn)]
      rw [h] at hb21F1
      have hpos : 0 < boolSgn sF2 * (D * a2) := by
        rw [hDa2, mul_add]; exact add_pos hb21F1 hbF2
      cases hs2 : sF2 <;> cases hsD : (sD == sa2)
      · rfl
      · rw [hs2, boolSgn_false] at hpos; rw [hsD, boolSgn_true] at hbDa2; linarith
      · rw [hs2, boolSgn_true] at hpos; rw [hsD, boolSgn_false] at hbDa2; linarith
      · rfl
    · have hf : ((sb21 == sF1) == sF2) = false := beq_eq_false_of_ne h
      simp [hf]
  have hb12pos : 0 < |b12| := abs_pos.mpr hb12
  let cx : Int := if (sb12 == sF2) != sF1 then (if (sD == sa1) == sF1 then -1 else 1) else 0
  let cy : Int := if (sb21 == sF1) != sF2 then (if (sD == sa2) == sF2 then -1 else 1) else 0
  let cz : Int := if sb12 == sb21 then (if sD then -1 else 1) else 0
  have hc1 : Bool.not (cx == 1 && cy == 1 && cz == -1) = true := by
    by_contra hcon
    have hcon1 : (cx == 1 && cy == 1 && cz == -1) = true := by
      revert hcon; cases (cx == 1 && cy == 1 && cz == -1) <;> decide
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at hcon1
    rcases hcon1 with ⟨⟨hx, hy⟩, hz⟩
    obtain ⟨hx1, hx2'⟩ := (ite_int_eq_one_iff _ _).mp hx
    obtain ⟨hy1, hy2'⟩ := (ite_int_eq_one_iff _ _).mp hy
    obtain ⟨hz1, hz2⟩ := (ite_int_eq_neg_one_iff _ _).mp hz
    have hlt1 : |F1| < |b12| * |F2| := by
      rw [← abs_mul]
      exact abs_lt_mul_abs_of_opp hbF1 hb12F2 hbDa1 hDa1 hx1 (bne_of_beq_false hx2')
    have hlt2 : |F2| < |b21| * |F1| := by
      rw [← abs_mul]
      exact abs_lt_mul_abs_of_opp hbF2 hb21F1 hbDa2 (by rw [hDa2, add_comm]) hy1
        (bne_of_beq_false hy2')
    have hprod_lt : |b12| * |b21| < 1 := by
      rw [hz1, boolSgn_true, one_mul] at hb1221
      rw [hz2, boolSgn_true, one_mul] at hbD
      rw [← abs_mul, abs_of_pos hb1221]
      dsimp [D] at hbD; linarith
    have hF1pos : 0 < |F1| := abs_pos.mpr hF1
    have h1 : |F1| < |b12| * (|b21| * |F1|) :=
      lt_trans hlt1 (mul_lt_mul_of_pos_left hlt2 hb12pos)
    have h2 : |b12| * |b21| * |F1| < 1 * |F1| := mul_lt_mul_of_pos_right hprod_lt hF1pos
    rw [mul_assoc, one_mul] at h2
    linarith
  have hc2 : Bool.not (cx == -1 && cy == -1 && cz == 1) = true := by
    by_contra hcon
    have hcon1 : (cx == -1 && cy == -1 && cz == 1) = true := by
      revert hcon; cases (cx == -1 && cy == -1 && cz == 1) <;> decide
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at hcon1
    rcases hcon1 with ⟨⟨hx, hy⟩, hz⟩
    obtain ⟨hx1, hx2⟩ := (ite_int_eq_neg_one_iff _ _).mp hx
    obtain ⟨hy1, hy2⟩ := (ite_int_eq_neg_one_iff _ _).mp hy
    obtain ⟨hz1, hz2⟩ := (ite_int_eq_one_iff _ _).mp hz
    have hlt1 : |b12| * |F2| < |F1| := by
      rw [← abs_mul]
      exact mul_abs_lt_abs_of_same hbF1 hb12F2 hbDa1 hDa1 hx1 hx2
    have hlt2 : |b21| * |F1| < |F2| := by
      rw [← abs_mul]
      exact mul_abs_lt_abs_of_same hbF2 hb21F1 hbDa2 (by rw [hDa2, add_comm]) hy1 hy2
    have hprod_gt : 1 < |b12| * |b21| := by
      rw [hz1, boolSgn_true, one_mul] at hb1221
      rw [hz2, boolSgn_false] at hbD
      rw [← abs_mul, abs_of_pos hb1221]
      dsimp [D] at hbD; linarith
    have hF1pos : 0 < |F1| := abs_pos.mpr hF1
    have h1 : |b12| * (|b21| * |F1|) < |F1| :=
      lt_trans (mul_lt_mul_of_pos_left hlt2 hb12pos) hlt1
    have h2 : 1 * |F1| < |b12| * |b21| * |F1| := mul_lt_mul_of_pos_right hprod_gt hF1pos
    rw [mul_assoc, one_mul] at h2
    linarith
  have hgoal : isRealizableSign2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) = true := by
    dsimp only [isRealizableSign2]
    change (if sb12 != sb21 then sD else true) &&
        (if sF1 == sF2 then sT == sF1 else true) &&
        (if (sb12 == sF2) == sF1 then (sD == sa1) == sF1 else true) &&
        (if (sb21 == sF1) == sF2 then (sD == sa2) == sF2 else true) &&
        Bool.not (cx == 1 && cy == 1 && cz == -1) &&
        Bool.not (cx == -1 && cy == -1 && cz == 1) = true
    rw [hrD, hrT, hra1, hra2, hc1, hc2]
    rfl
  exact hgoal

private def cX2 (v : RegionSign2) : Int :=
  let ((sa1, _, sb12, _), (sF1, sF2, _, sD)) := v
  if (sb12 == sF2) != sF1 then (if (sD == sa1) == sF1 then -1 else 1) else 0

private def cY2 (v : RegionSign2) : Int :=
  let ((_, sa2, _, sb21), (sF1, sF2, _, sD)) := v
  if (sb21 == sF1) != sF2 then (if (sD == sa2) == sF2 then -1 else 1) else 0

private def cZ2 (v : RegionSign2) : Int :=
  let ((_, _, sb12, sb21), (_, _, _, sD)) := v
  if sb12 == sb21 then (if sD then -1 else 1) else 0

private def cW2 (v : RegionSign2) : Int :=
  let (_, (sF1, sF2, sT, _)) := v
  if sF1 != sF2 then (if sT == sF1 then -1 else 1) else 0

private def Polytope2 (v : RegionSign2) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | 0 < q.1 ∧
    (cX2 v = 1 → 0 < q.2.1) ∧ (cX2 v = -1 → q.2.1 < 0) ∧
    (cY2 v = 1 → 0 < q.2.2.1) ∧ (cY2 v = -1 → q.2.2.1 < 0) ∧
    (cZ2 v = 1 → 0 < q.2.1 + q.2.2.1) ∧ (cZ2 v = -1 → q.2.1 + q.2.2.1 < 0) ∧
    (cW2 v = 1 → 0 < q.2.2.2) ∧ (cW2 v = -1 → q.2.2.2 < 0)}

private lemma convex_combo_pos {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < a * x + b * y := by
  by_cases ha0 : a = 0
  · subst ha0; simp_all
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : 0 < a * x := mul_pos hap hx
    have h2 : 0 ≤ b * y := mul_nonneg hb hy.le
    linarith

private lemma convex_combo_neg {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < 0) (hy : y < 0) : a * x + b * y < 0 := by
  have h := convex_combo_pos ha hb hab (neg_pos.mpr hx) (neg_pos.mpr hy)
  linarith

private lemma convex_polytope2 (v : RegionSign2) : Convex ℝ (Polytope2 v) := by
  rintro ⟨t₁, x₁, y₁, w₁⟩ h1 ⟨t₂, x₂, y₂, w₂⟩ h2 a b ha hb hab
  rcases h1 with ⟨ht1, hx1p, hx1n, hy1p, hy1n, hz1p, hz1n, hw1p, hw1n⟩
  rcases h2 with ⟨ht2, hx2p, hx2n, hy2p, hy2n, hz2p, hz2n, hw2p, hw2n⟩
  dsimp only [Polytope2, Set.mem_ofPred_eq, Prod.smul_mk, Prod.fst_add, Prod.snd_add,
    smul_eq_mul]
  refine ⟨convex_combo_pos ha hb hab ht1 ht2,
    fun h ↦ convex_combo_pos ha hb hab (hx1p h) (hx2p h),
    fun h ↦ convex_combo_neg ha hb hab (hx1n h) (hx2n h),
    fun h ↦ convex_combo_pos ha hb hab (hy1p h) (hy2p h),
    fun h ↦ convex_combo_neg ha hb hab (hy1n h) (hy2n h),
    fun h ↦ ?_, fun h ↦ ?_,
    fun h ↦ convex_combo_pos ha hb hab (hw1p h) (hw2p h),
    fun h ↦ convex_combo_neg ha hb hab (hw1n h) (hw2n h)⟩
  · have hsum := convex_combo_pos ha hb hab (hz1p h) (hz2p h)
    linarith
  · have hsum := convex_combo_neg ha hb hab (hz1n h) (hz2n h)
    linarith

private def sampleCoord2 (c cz : Int) : ℝ :=
  if c = 1 then (if cz = -1 then 1 else 3)
  else if c = -1 then (if cz = 1 then -1 else -3)
  else (if cz = 1 then 2 else -2)

private lemma cX2_cases (v : RegionSign2) : cX2 v = -1 ∨ cX2 v = 0 ∨ cX2 v = 1 := by
  dsimp [cX2]; split_ifs <;> simp

private lemma cY2_cases (v : RegionSign2) : cY2 v = -1 ∨ cY2 v = 0 ∨ cY2 v = 1 := by
  dsimp [cY2]; split_ifs <;> simp

private lemma isRealizableSign2_c1 {v : RegionSign2} (hv : isRealizableSign2 v = true) :
    ¬ (cX2 v = 1 ∧ cY2 v = 1 ∧ cZ2 v = -1) := by
  rcases v with ⟨⟨sa1, sa2, sb12, sb21⟩, ⟨sF1, sF2, sT, sD⟩⟩
  dsimp only [isRealizableSign2] at hv
  rw [Bool.and_eq_true, Bool.and_eq_true] at hv
  have h := hv.1.2
  rintro ⟨hx, hy, hz⟩
  change cX2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) = 1 at hx
  change cY2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) = 1 at hy
  change cZ2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) = -1 at hz
  dsimp only [cX2, cY2, cZ2] at hx hy hz
  rw [hx, hy, hz] at h
  exact absurd h (by decide)

private lemma isRealizableSign2_c2 {v : RegionSign2} (hv : isRealizableSign2 v = true) :
    ¬ (cX2 v = -1 ∧ cY2 v = -1 ∧ cZ2 v = 1) := by
  rcases v with ⟨⟨sa1, sa2, sb12, sb21⟩, ⟨sF1, sF2, sT, sD⟩⟩
  dsimp only [isRealizableSign2] at hv
  rw [Bool.and_eq_true, Bool.and_eq_true] at hv
  have h := hv.2
  rintro ⟨hx, hy, hz⟩
  change cX2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) = -1 at hx
  change cY2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) = -1 at hy
  change cZ2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) = 1 at hz
  dsimp only [cX2, cY2, cZ2] at hx hy hz
  rw [hx, hy, hz] at h
  exact absurd h (by decide)

private lemma nonempty_polytope2 {v : RegionSign2} (hv : isRealizableSign2 v = true) :
    (Polytope2 v).Nonempty := by
  have hc1 := isRealizableSign2_c1 hv
  have hc2 := isRealizableSign2_c2 hv
  refine ⟨(1, sampleCoord2 (cX2 v) (cZ2 v), sampleCoord2 (cY2 v) (cZ2 v),
    if cW2 v = 1 then 1 else -1), ?_⟩
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h]; dsimp [sampleCoord2]; split_ifs <;> norm_num
  · intro h; rw [h]; dsimp [sampleCoord2]; split_ifs <;> norm_num
  · intro h; rw [h]; dsimp [sampleCoord2]; split_ifs <;> norm_num
  · intro h; rw [h]; dsimp [sampleCoord2]; split_ifs <;> norm_num
  · intro hz
    rcases cX2_cases v with hx | hx | hx <;> rcases cY2_cases v with hy | hy | hy
    · exact absurd ⟨hx, hy, hz⟩ hc2
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
  · intro hz
    rcases cX2_cases v with hx | hx | hx <;> rcases cY2_cases v with hy | hy | hy
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · rw [hx, hy, hz]; norm_num [sampleCoord2]
    · exact absurd ⟨hx, hy, hz⟩ hc1
  · intro hw; rw [hw]; norm_num
  · intro hw; rw [hw]; norm_num

private noncomputable def decode2 (v : RegionSign2) (q : ℝ × ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ × ℝ :=
  let ((_, _, sb12, sb21), (sF1, sF2, _, _)) := v
  let (t, x, y, w) := q
  let f1 := boolSgn sF1 * t
  let f2 := boolSgn sF2 * t * Real.exp w
  let b12 := boolSgn sb12 * Real.exp (x - w)
  let b21 := boolSgn sb21 * Real.exp (y + w)
  let d := 1 - b12 * b21
  ((f1 + b12 * f2) / d, (b21 * f1 + f2) / d, b12, b21)

private lemma decode2_denom_pos {v : RegionSign2} (hv : isRealizableSign2 v = true)
    {q : ℝ × ℝ × ℝ × ℝ} (hq : q ∈ Polytope2 v) :
    let ((_, _, sb12, sb21), (_, _, _, sD)) := v
    let (_, x, y, w) := q
    let b12 := boolSgn sb12 * Real.exp (x - w)
    let b21 := boolSgn sb21 * Real.exp (y + w)
    0 < boolSgn sD * (1 - b12 * b21) := by
  rcases v with ⟨⟨sa1, sa2, sb12, sb21⟩, ⟨sF1, sF2, sT, sD⟩⟩
  rcases q with ⟨t, x, y, w⟩
  rcases hq with ⟨_, _, _, _, _, hz1, hz2, _, _⟩
  have hrD : (if sb12 != sb21 then sD else true) = true := by
    simp only [isRealizableSign2, Bool.and_eq_true] at hv; exact hv.1.1.1.1.1
  have hprod : boolSgn sb12 * Real.exp (x - w) * (boolSgn sb21 * Real.exp (y + w)) =
      boolSgn (sb12 == sb21) * Real.exp (x + y) := by
    rw [show boolSgn sb12 * Real.exp (x - w) * (boolSgn sb21 * Real.exp (y + w)) =
      (boolSgn sb12 * boolSgn sb21) * (Real.exp (x - w) * Real.exp (y + w)) by ring,
      boolSgn_mul, ← Real.exp_add]
    ring_nf
  dsimp only
  rw [hprod]
  by_cases hs : sb12 = sb21
  · have hb : (sb12 == sb21) = true := beq_iff_eq.mpr hs
    rw [hb, boolSgn_true, one_mul]
    cases hsD : sD
    · have hcz : cZ2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, false)) = 1 := by
        simp [cZ2, hb]
      have hxy : 0 < x + y := hz1 (by simpa [hsD] using hcz)
      have hexp : 1 < Real.exp (x + y) := Real.one_lt_exp_iff.mpr hxy
      rw [boolSgn_false]; linarith
    · have hcz : cZ2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, true)) = -1 := by
        simp [cZ2, hb]
      have hxy : x + y < 0 := hz2 (by simpa [hsD] using hcz)
      have hexp : Real.exp (x + y) < 1 := Real.exp_lt_one_iff.mpr hxy
      rw [boolSgn_true]; linarith
  · have hne : (sb12 != sb21) = true := bne_eq_true_of_ne hs
    have hf : (sb12 == sb21) = false := beq_eq_false_of_ne hs
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hne hn)] at hrD
    rw [hf, hrD, boolSgn_true, boolSgn_false]
    have hexp : 0 < Real.exp (x + y) := Real.exp_pos _
    linarith

private lemma decode2_mem_fiber {v : RegionSign2} (hv : isRealizableSign2 v = true)
    {q : ℝ × ℝ × ℝ × ℝ} (hq : q ∈ Polytope2 v) :
    ∃ h : decode2 v q ∈ Arrangement2, regionSign2 ⟨decode2 v q, h⟩ = v := by
  have hd_pos := decode2_denom_pos hv hq
  dsimp only at hd_pos
  rcases v with ⟨⟨sa1, sa2, sb12, sb21⟩, ⟨sF1, sF2, sT, sD⟩⟩
  rcases q with ⟨t, x, y, w⟩
  rcases hq with ⟨ht, hx1, hx2, hy1, hy2, hz1, hz2, hw1, hw2⟩
  dsimp only at ht hx1 hx2 hy1 hy2 hz1 hz2 hw1 hw2
  have hv' := hv
  simp only [isRealizableSign2, Bool.and_eq_true] at hv'
  rcases hv' with ⟨⟨⟨⟨⟨hrD, hrT⟩, hra1⟩, hra2⟩, _⟩, _⟩
  set f1 := boolSgn sF1 * t
  set f2 := boolSgn sF2 * t * Real.exp w
  set b12 := boolSgn sb12 * Real.exp (x - w)
  set b21 := boolSgn sb21 * Real.exp (y + w)
  set d := 1 - b12 * b21
  set a1 := (f1 + b12 * f2) / d
  set a2 := (b21 * f1 + f2) / d
  have hd_ne : d ≠ 0 := fun hz ↦ by
    change 0 < boolSgn sD * d at hd_pos
    rw [hz, mul_zero] at hd_pos; linarith
  have hd_ne' : 1 - b12 * b21 ≠ 0 := hd_ne
  have hb12 : 0 < boolSgn sb12 * b12 := by
    dsimp [b12]; rw [← mul_assoc, boolSgn_sq, one_mul]; exact Real.exp_pos _
  have hb21 : 0 < boolSgn sb21 * b21 := by
    dsimp [b21]; rw [← mul_assoc, boolSgn_sq, one_mul]; exact Real.exp_pos _
  have hf1 : 0 < boolSgn sF1 * f1 := by
    dsimp [f1]; rw [← mul_assoc, boolSgn_sq, one_mul]; exact ht
  have hf2 : 0 < boolSgn sF2 * f2 := by
    dsimp [f2]
    rw [show boolSgn sF2 * (boolSgn sF2 * t * Real.exp w) =
      (boolSgn sF2 * boolSgn sF2) * (t * Real.exp w) by ring, boolSgn_sq, one_mul]
    exact mul_pos ht (Real.exp_pos _)
  have hT_pos : 0 < boolSgn sT * (f1 + f2) := by
    dsimp [f1, f2]
    by_cases h : sF1 = sF2
    · have hb : (sF1 == sF2) = true := beq_iff_eq.mpr h
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hb hn)] at hrT
      have hsT : sT = sF1 := beq_iff_eq.mp hrT
      rw [← h, hsT]
      have hexp : 0 < Real.exp w := Real.exp_pos _
      rw [show boolSgn sF1 * (boolSgn sF1 * t + boolSgn sF1 * t * Real.exp w) =
        (boolSgn sF1 * boolSgn sF1) * (t + t * Real.exp w) by ring, boolSgn_sq, one_mul]
      linarith [mul_pos ht hexp]
    · have hne : (sF1 != sF2) = true := bne_eq_true_of_ne h
      by_cases hst : sT = sF1
      · have hb : (sT == sF1) = true := beq_iff_eq.mpr hst
        have hcw : cW2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) = -1 := by
          simp [cW2, hne, hb]
        have hexp : Real.exp w < 1 := Real.exp_lt_one_iff.mpr (hw2 hcw)
        rw [show boolSgn sF2 * t * Real.exp w = boolSgn sF2 * (t * Real.exp w) by ring]
        exact boolSgn_add_of_gt h hst (mul_lt_of_lt_one_right ht hexp)
      · have hf : (sT == sF1) = false := beq_eq_false_of_ne hst
        have hcw : cW2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) = 1 := by
          simp [cW2, hne, hf]
        have hexp : 1 < Real.exp w := Real.one_lt_exp_iff.mpr (hw1 hcw)
        rw [show boolSgn sF2 * t * Real.exp w = boolSgn sF2 * (t * Real.exp w) by ring]
        exact boolSgn_add_of_lt h hst (lt_mul_of_one_lt_right ht hexp)
  have hDa1_pos : 0 < boolSgn (sD == sa1) * (f1 + b12 * f2) := by
    have hprod : b12 * f2 = boolSgn (sb12 == sF2) * (t * Real.exp x) := by
      dsimp [b12, f2]
      rw [show boolSgn sb12 * Real.exp (x - w) * (boolSgn sF2 * t * Real.exp w) =
        (boolSgn sb12 * boolSgn sF2) * (t * (Real.exp (x - w) * Real.exp w)) by ring,
        boolSgn_mul, ← Real.exp_add]
      ring_nf
    rw [hprod]
    dsimp [f1]
    by_cases h : (sb12 == sF2) = sF1
    · have hb : ((sb12 == sF2) == sF1) = true := beq_iff_eq.mpr h
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hb hn)] at hra1
      have hsa : (sD == sa1) = sF1 := beq_iff_eq.mp hra1
      rw [h, hsa]
      have hexp : 0 < Real.exp x := Real.exp_pos _
      rw [show boolSgn sF1 * (boolSgn sF1 * t + boolSgn sF1 * (t * Real.exp x)) =
        (boolSgn sF1 * boolSgn sF1) * (t + t * Real.exp x) by ring, boolSgn_sq, one_mul]
      linarith [mul_pos ht hexp]
    · have hne : ((sb12 == sF2) != sF1) = true := bne_eq_true_of_ne h
      by_cases hsa : (sD == sa1) = sF1
      · have hb : ((sD == sa1) == sF1) = true := beq_iff_eq.mpr hsa
        have hcx : cX2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) = -1 := by
          simp [cX2, hne, hb]
        have hexp : Real.exp x < 1 := Real.exp_lt_one_iff.mpr (hx2 hcx)
        exact boolSgn_add_of_gt (Ne.symm h) hsa (mul_lt_of_lt_one_right ht hexp)
      · have hf : ((sD == sa1) == sF1) = false := beq_eq_false_of_ne hsa
        have hcx : cX2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) = 1 := by
          simp [cX2, hne, hf]
        have hexp : 1 < Real.exp x := Real.one_lt_exp_iff.mpr (hx1 hcx)
        exact boolSgn_add_of_lt (Ne.symm h) hsa (lt_mul_of_one_lt_right ht hexp)
  have hDa2_pos : 0 < boolSgn (sD == sa2) * (b21 * f1 + f2) := by
    have hprod : b21 * f1 = boolSgn (sb21 == sF1) * (t * Real.exp w * Real.exp y) := by
      dsimp [b21, f1]
      rw [show boolSgn sb21 * Real.exp (y + w) * (boolSgn sF1 * t) =
        (boolSgn sb21 * boolSgn sF1) * (t * Real.exp (y + w)) by ring,
        boolSgn_mul, Real.exp_add]
      ring
    rw [hprod]
    dsimp [f2]
    have htw : 0 < t * Real.exp w := mul_pos ht (Real.exp_pos _)
    by_cases h : (sb21 == sF1) = sF2
    · have hb : ((sb21 == sF1) == sF2) = true := beq_iff_eq.mpr h
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hb hn)] at hra2
      have hsa : (sD == sa2) = sF2 := beq_iff_eq.mp hra2
      rw [h, hsa]
      have hexp : 0 < Real.exp y := Real.exp_pos _
      rw [show boolSgn sF2 * (boolSgn sF2 * (t * Real.exp w * Real.exp y) +
          boolSgn sF2 * t * Real.exp w) =
        (boolSgn sF2 * boolSgn sF2) * ((t * Real.exp w) * Real.exp y + t * Real.exp w) by ring,
        boolSgn_sq, one_mul]
      linarith [mul_pos htw hexp]
    · have hne : ((sb21 == sF1) != sF2) = true := bne_eq_true_of_ne h
      by_cases hsa : (sD == sa2) = sF2
      · have hb : ((sD == sa2) == sF2) = true := beq_iff_eq.mpr hsa
        have hcy : cY2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) = -1 := by
          simp [cY2, hne, hb]
        have hexp : Real.exp y < 1 := Real.exp_lt_one_iff.mpr (hy2 hcy)
        rw [add_comm, show boolSgn sF2 * t * Real.exp w = boolSgn sF2 * (t * Real.exp w) by ring,
          show t * Real.exp w * Real.exp y = (t * Real.exp w) * Real.exp y by ring]
        exact boolSgn_add_of_gt (Ne.symm h) hsa (mul_lt_of_lt_one_right htw hexp)
      · have hf : ((sD == sa2) == sF2) = false := beq_eq_false_of_ne hsa
        have hcy : cY2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) = 1 := by
          simp [cY2, hne, hf]
        have hexp : 1 < Real.exp y := Real.one_lt_exp_iff.mpr (hy1 hcy)
        rw [add_comm, show boolSgn sF2 * t * Real.exp w = boolSgn sF2 * (t * Real.exp w) by ring,
          show t * Real.exp w * Real.exp y = (t * Real.exp w) * Real.exp y by ring]
        exact boolSgn_add_of_lt (Ne.symm h) hsa (lt_mul_of_one_lt_right htw hexp)
  have ha1 : 0 < boolSgn sa1 * a1 := by
    have hmul : (boolSgn sD * d) * (boolSgn sa1 * a1) =
        boolSgn (sD == sa1) * (f1 + b12 * f2) := by
      dsimp [a1]; field_simp [hd_ne']; rw [← boolSgn_mul]; ring
    exact pos_of_mul_pos_right (hmul ▸ hDa1_pos) hd_pos.le
  have ha2 : 0 < boolSgn sa2 * a2 := by
    have hmul : (boolSgn sD * d) * (boolSgn sa2 * a2) =
        boolSgn (sD == sa2) * (b21 * f1 + f2) := by
      dsimp [a2]; field_simp [hd_ne']; rw [← boolSgn_mul]; ring
    exact pos_of_mul_pos_right (hmul ▸ hDa2_pos) hd_pos.le
  have hd2 : 1 - b21 * b12 ≠ 0 := by rw [mul_comm]; exact hd_ne'
  have hF1_eq : regF1 (a1, a2, b12, b21) = f1 := by
    dsimp [regF1, a1, a2, d]; field_simp [hd_ne', hd2]; ring
  have hF2_eq : regF2 (a1, a2, b12, b21) = f2 := by
    dsimp [regF2, a1, a2, d]; field_simp [hd_ne', hd2]; ring
  have hT_eq : regT (a1, a2, b12, b21) = f1 + f2 := by
    dsimp [regT, a1, a2, d]; field_simp [hd_ne', hd2]; ring
  have hD_eq : regD (a1, a2, b12, b21) = d := rfl
  have ne_of_pos : ∀ {b : Bool} {r : ℝ}, 0 < boolSgn b * r → r ≠ 0 := fun h hr ↦ by
    rw [hr, mul_zero] at h; linarith
  have hmem : decode2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD)) (t, x, y, w) ∈ Arrangement2 := by
    change (a1, a2, b12, b21) ∈ Arrangement2
    refine ⟨ne_of_pos ha1, ne_of_pos ha2, ne_of_pos hb12, ne_of_pos hb21, ?_, ?_, ?_, hd_ne⟩
    · rw [hF1_eq]; exact ne_of_pos hf1
    · rw [hF2_eq]; exact ne_of_pos hf2
    · rw [hT_eq]; exact ne_of_pos hT_pos
  refine ⟨hmem, ?_⟩
  change ((decide (0 < a1), decide (0 < a2), decide (0 < b12), decide (0 < b21)),
    (decide (0 < regF1 (a1, a2, b12, b21)), decide (0 < regF2 (a1, a2, b12, b21)),
      decide (0 < regT (a1, a2, b12, b21)), decide (0 < regD (a1, a2, b12, b21)))) =
    ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD))
  rw [hF1_eq, hF2_eq, hT_eq, hD_eq]
  rw [(boolSgn_pos_iff (ne_of_pos ha1) sa1).mp ha1,
    (boolSgn_pos_iff (ne_of_pos ha2) sa2).mp ha2,
    (boolSgn_pos_iff (ne_of_pos hb12) sb12).mp hb12,
    (boolSgn_pos_iff (ne_of_pos hb21) sb21).mp hb21,
    (boolSgn_pos_iff (ne_of_pos hf1) sF1).mp hf1,
    (boolSgn_pos_iff (ne_of_pos hf2) sF2).mp hf2,
    (boolSgn_pos_iff (ne_of_pos hT_pos) sT).mp hT_pos,
    (boolSgn_pos_iff hd_ne sD).mp hd_pos]

private lemma continuous_decode2 {v : RegionSign2} (hv : isRealizableSign2 v = true) :
    Continuous (fun q : Polytope2 v ↦ decode2 v q.1) := by
  rcases v with ⟨⟨sa1, sa2, sb12, sb21⟩, ⟨sF1, sF2, sT, sD⟩⟩
  let P := Polytope2 ((sa1, sa2, sb12, sb21), (sF1, sF2, sT, sD))
  let qf1 : P → ℝ := fun q ↦ boolSgn sF1 * q.1.1
  let qf2 : P → ℝ := fun q ↦ boolSgn sF2 * q.1.1 * Real.exp q.1.2.2.2
  let qb12 : P → ℝ := fun q ↦ boolSgn sb12 * Real.exp (q.1.2.1 - q.1.2.2.2)
  let qb21 : P → ℝ := fun q ↦ boolSgn sb21 * Real.exp (q.1.2.2.1 + q.1.2.2.2)
  let qd : P → ℝ := fun q ↦ 1 - qb12 q * qb21 q
  have ct : Continuous fun q : P ↦ q.1.1 := continuous_fst.comp continuous_subtype_val
  have cx : Continuous fun q : P ↦ q.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have cy : Continuous fun q : P ↦ q.1.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have cw : Continuous fun q : P ↦ q.1.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have cf1 : Continuous qf1 := continuous_const.mul ct
  have cf2 : Continuous qf2 := (continuous_const.mul ct).mul (Real.continuous_exp.comp cw)
  have cb12 : Continuous qb12 := continuous_const.mul (Real.continuous_exp.comp (cx.sub cw))
  have cb21 : Continuous qb21 := continuous_const.mul (Real.continuous_exp.comp (cy.add cw))
  have cd : Continuous qd := continuous_const.sub (cb12.mul cb21)
  have hd_ne : ∀ q, qd q ≠ 0 := fun q ↦ by
    have hpos := decode2_denom_pos hv q.2
    dsimp only at hpos
    intro hz
    dsimp only [qd, qb12, qb21] at hz
    rw [hz, mul_zero] at hpos
    linarith
  exact ((cf1.add (cb12.mul cf2)).div cd hd_ne).prodMk
    (((cb21.mul cf1).add cf2).div cd hd_ne |>.prodMk (cb12.prodMk cb21))

private noncomputable def encode2 (p : Arrangement2) : ℝ × ℝ × ℝ × ℝ :=
  let (_, _, b12, b21) := p.1
  let f1 := regF1 p.1
  let f2 := regF2 p.1
  let w := Real.log (|f2| / |f1|)
  let x := Real.log (|b12| * |f2| / |f1|)
  let y := Real.log (|b21| * |f1| / |f2|)
  (|f1|, x, y, w)

private lemma decode2_encode2 (p : Arrangement2) :
    decode2 (regionSign2 p) (encode2 p) = p.1 := by
  rcases p with ⟨⟨a1, a2, b12, b21⟩, hp⟩
  have hb12 : b12 ≠ 0 := hp.2.2.1
  have hb21 : b21 ≠ 0 := hp.2.2.2.1
  have hF1 : regF1 (a1, a2, b12, b21) ≠ 0 := hp.2.2.2.2.1
  have hF2 : regF2 (a1, a2, b12, b21) ≠ 0 := hp.2.2.2.2.2.1
  have hD : 1 - b12 * b21 ≠ 0 := hp.2.2.2.2.2.2.2
  dsimp only [encode2, decode2]
  set F1 := regF1 (a1, a2, b12, b21)
  set F2 := regF2 (a1, a2, b12, b21)
  have hF1_pos : 0 < |F1| := abs_pos.mpr hF1
  have hF2_pos : 0 < |F2| := abs_pos.mpr hF2
  have hb12_pos : 0 < |b12| := abs_pos.mpr hb12
  have hb21_pos : 0 < |b21| := abs_pos.mpr hb21
  have h_w : Real.exp (Real.log (|F2| / |F1|)) = |F2| / |F1| :=
    Real.exp_log (div_pos hF2_pos hF1_pos)
  have h_xw : Real.exp (Real.log (|b12| * |F2| / |F1|) - Real.log (|F2| / |F1|)) = |b12| := by
    rw [Real.exp_sub, Real.exp_log (div_pos (mul_pos hb12_pos hF2_pos) hF1_pos), h_w]
    field_simp
  have h_yw : Real.exp (Real.log (|b21| * |F1| / |F2|) + Real.log (|F2| / |F1|)) = |b21| := by
    rw [Real.exp_add, Real.exp_log (div_pos (mul_pos hb21_pos hF1_pos) hF2_pos), h_w]
    field_simp
  have eqF1 : boolSgn (regionSign2 ⟨(a1, a2, b12, b21), hp⟩).2.1 * |F1| = F1 := by
    rw [regionSign2_eq]
    exact (eq_boolSgn_mul_abs ((boolSgn_pos_iff hF1 _).mpr rfl)).symm
  have eqF2 :
      boolSgn (regionSign2 ⟨(a1, a2, b12, b21), hp⟩).2.2.1 * |F1| * (|F2| / |F1|) = F2 := by
    rw [mul_assoc, mul_div_cancel₀ _ hF1_pos.ne', regionSign2_eq]
    exact (eq_boolSgn_mul_abs ((boolSgn_pos_iff hF2 _).mpr rfl)).symm
  have eqb12 : boolSgn (regionSign2 ⟨(a1, a2, b12, b21), hp⟩).1.2.2.1 * |b12| = b12 := by
    rw [regionSign2_eq]
    exact (eq_boolSgn_mul_abs ((boolSgn_pos_iff hb12 _).mpr rfl)).symm
  have eqb21 : boolSgn (regionSign2 ⟨(a1, a2, b12, b21), hp⟩).1.2.2.2 * |b21| = b21 := by
    rw [regionSign2_eq]
    exact (eq_boolSgn_mul_abs ((boolSgn_pos_iff hb21 _).mpr rfl)).symm
  rw [h_w, h_xw, h_yw, eqF1, eqF2, eqb12, eqb21]
  dsimp only [F1, F2, regF1, regF2]
  have hD' : 1 - b12 * b21 ≠ 0 := hD
  have hD'' : 1 - b21 * b12 ≠ 0 := by rw [mul_comm]; exact hD
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl rfl))
  · field_simp [hD', hD'']; ring
  · field_simp [hD', hD'']; ring

private lemma encode2_mem_polytope2 (p : Arrangement2) :
    encode2 p ∈ Polytope2 (regionSign2 p) := by
  rcases p with ⟨⟨a1, a2, b12, b21⟩, hp⟩
  have ⟨ha1, ha2, hb12, hb21, hF1, hF2, hT, hD⟩ := hp
  dsimp only at ha1 ha2 hb12 hb21
  dsimp only [regF1, regF2, regT, regD] at hF1 hF2 hT hD
  dsimp only [encode2, Polytope2, Set.mem_ofPred_eq, regionSign2, regF1, regF2, regT, regD]
  set sa1 := decide (0 < a1); set sa2 := decide (0 < a2)
  set sb12 := decide (0 < b12); set sb21 := decide (0 < b21)
  set F1 := a1 - a2 * b12; set F2 := a2 - a1 * b21
  set T := a1 + a2 - a1 * b21 - a2 * b12; set D := 1 - b12 * b21
  set sF1 := decide (0 < F1); set sF2 := decide (0 < F2)
  set sT := decide (0 < T); set sD := decide (0 < D)
  have hT_eq : T = F1 + F2 := by dsimp [T, F1, F2]; ring
  have hDa1 : D * a1 = F1 + b12 * F2 := by dsimp [D, F1, F2]; ring
  have hDa2 : D * a2 = b21 * F1 + F2 := by dsimp [D, F1, F2]; ring
  have hba1 : 0 < boolSgn sa1 * a1 := (boolSgn_pos_iff ha1 sa1).mpr rfl
  have hba2 : 0 < boolSgn sa2 * a2 := (boolSgn_pos_iff ha2 sa2).mpr rfl
  have hbb12 : 0 < boolSgn sb12 * b12 := (boolSgn_pos_iff hb12 sb12).mpr rfl
  have hbb21 : 0 < boolSgn sb21 * b21 := (boolSgn_pos_iff hb21 sb21).mpr rfl
  have hbF1 : 0 < boolSgn sF1 * F1 := (boolSgn_pos_iff hF1 sF1).mpr rfl
  have hbF2 : 0 < boolSgn sF2 * F2 := (boolSgn_pos_iff hF2 sF2).mpr rfl
  have hbT : 0 < boolSgn sT * T := (boolSgn_pos_iff hT sT).mpr rfl
  have hbD : 0 < boolSgn sD * D := (boolSgn_pos_iff hD sD).mpr rfl
  have hbDa1 := boolSgn_mul_pos hbD hba1
  have hbDa2 := boolSgn_mul_pos hbD hba2
  have hb12F2 := boolSgn_mul_pos hbb12 hbF2
  have hb21F1 := boolSgn_mul_pos hbb21 hbF1
  have hb1221 := boolSgn_mul_pos hbb12 hbb21
  have hF1_pos : 0 < |F1| := abs_pos.mpr hF1
  have hF2_pos : 0 < |F2| := abs_pos.mpr hF2
  have hb12_pos : 0 < |b12| := abs_pos.mpr hb12
  have hb21_pos : 0 < |b21| := abs_pos.mpr hb21
  refine ⟨hF1_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hx
    obtain ⟨hx1, hx2'⟩ := (ite_int_eq_one_iff _ _).mp hx
    have hlt := abs_lt_mul_abs_of_opp hbF1 hb12F2 hbDa1 hDa1 hx1 (bne_of_beq_false hx2')
    rw [abs_mul] at hlt
    exact Real.log_pos ((one_lt_div hF1_pos).mpr hlt)
  · intro hx
    obtain ⟨hx1, hx2⟩ := (ite_int_eq_neg_one_iff _ _).mp hx
    have hlt := mul_abs_lt_abs_of_same hbF1 hb12F2 hbDa1 hDa1 hx1 hx2
    rw [abs_mul] at hlt
    exact Real.log_neg (div_pos (mul_pos hb12_pos hF2_pos) hF1_pos)
      ((div_lt_one hF1_pos).mpr hlt)
  · intro hy
    obtain ⟨hy1, hy2'⟩ := (ite_int_eq_one_iff _ _).mp hy
    have hlt := abs_lt_mul_abs_of_opp hbF2 hb21F1 hbDa2 (by rw [hDa2, add_comm]) hy1
      (bne_of_beq_false hy2')
    rw [abs_mul] at hlt
    exact Real.log_pos ((one_lt_div hF2_pos).mpr hlt)
  · intro hy
    obtain ⟨hy1, hy2⟩ := (ite_int_eq_neg_one_iff _ _).mp hy
    have hlt := mul_abs_lt_abs_of_same hbF2 hb21F1 hbDa2 (by rw [hDa2, add_comm]) hy1 hy2
    rw [abs_mul] at hlt
    exact Real.log_neg (div_pos (mul_pos hb21_pos hF1_pos) hF2_pos)
      ((div_lt_one hF2_pos).mpr hlt)
  · intro hz
    obtain ⟨hz1, hz2⟩ := (ite_int_eq_one_iff _ _).mp hz
    rw [← Real.log_mul (div_pos (mul_pos hb12_pos hF2_pos) hF1_pos).ne'
      (div_pos (mul_pos hb21_pos hF1_pos) hF2_pos).ne']
    have heq : |b12| * |F2| / |F1| * (|b21| * |F1| / |F2|) = |b12| * |b21| := by field_simp
    rw [heq]
    rw [hz1, boolSgn_true, one_mul] at hb1221
    have hsD : sD = false := hz2
    rw [hsD, boolSgn_false] at hbD
    have hlt : 1 < |b12| * |b21| := by
      rw [← abs_mul, abs_of_pos hb1221]; dsimp only [D] at hbD; linarith
    exact Real.log_pos hlt
  · intro hz
    obtain ⟨hz1, hz2⟩ := (ite_int_eq_neg_one_iff _ _).mp hz
    rw [← Real.log_mul (div_pos (mul_pos hb12_pos hF2_pos) hF1_pos).ne'
      (div_pos (mul_pos hb21_pos hF1_pos) hF2_pos).ne']
    have heq : |b12| * |F2| / |F1| * (|b21| * |F1| / |F2|) = |b12| * |b21| := by field_simp
    rw [heq]
    rw [hz1, boolSgn_true, one_mul] at hb1221
    have hsD : sD = true := hz2
    rw [hsD, boolSgn_true, one_mul] at hbD
    have hlt : |b12| * |b21| < 1 := by
      rw [← abs_mul, abs_of_pos hb1221]; dsimp only [D] at hbD; linarith
    exact Real.log_neg (mul_pos hb12_pos hb21_pos) hlt
  · intro hw
    obtain ⟨hw1, hw2'⟩ := (ite_int_eq_one_iff _ _).mp hw
    have hlt := abs_lt_mul_abs_of_opp hbF1 hbF2 hbT hT_eq (bne_comm hw1) (bne_of_beq_false hw2')
    exact Real.log_pos ((one_lt_div hF1_pos).mpr hlt)
  · intro hw
    obtain ⟨hw1, hw2⟩ := (ite_int_eq_neg_one_iff _ _).mp hw
    have hlt := mul_abs_lt_abs_of_same hbF1 hbF2 hbT hT_eq (bne_comm hw1) hw2
    exact Real.log_neg (div_pos hF2_pos hF1_pos) ((div_lt_one hF1_pos).mpr hlt)

/-- Each realizable 8-sign chamber `{p : Arrangement2 | regionSign2 p = v}` is path-connected. -/
theorem isPathConnected_regionFiber2 {v : RegionSign2} (hv : isRealizableSign2 v = true) :
    IsPathConnected {p : Arrangement2 | regionSign2 p = v} := by
  obtain ⟨q₀, hq₀⟩ := nonempty_polytope2 hv
  let f : Polytope2 v → Arrangement2 := fun q ↦ ⟨decode2 v q.1, (decode2_mem_fiber hv q.2).1⟩
  have hf_cont : Continuous f := Continuous.subtype_mk (continuous_decode2 hv) _
  let p₀ : Arrangement2 := f ⟨q₀, hq₀⟩
  refine ⟨p₀, (decode2_mem_fiber hv hq₀).2, fun p hp ↦ ?_⟩
  have hq₁ : encode2 p ∈ Polytope2 v := hp ▸ encode2_mem_polytope2 p
  let seg : unitInterval → Polytope2 v := fun t ↦
    ⟨(1 - (t : ℝ)) • q₀ + (t : ℝ) • encode2 p,
      convex_polytope2 v hq₀ hq₁ (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩
  have hseg_cont : Continuous seg := Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)) _
  let γ : Path p₀ p :=
    ⟨⟨fun t ↦ f (seg t), hf_cont.comp hseg_cont⟩,
      by ext : 1; simp [f, seg, p₀],
      by
        ext : 1
        dsimp [f, seg]
        simp only [sub_self, zero_smul, one_smul, zero_add]
        have hde := decode2_encode2 p
        rwa [hp] at hde⟩
  exact ⟨γ, fun t ↦ (decode2_mem_fiber hv (seg t).2).2⟩

private lemma regionSign2_eq_of_mem_connectedComponent {p₁ p₂ : Arrangement2}
    (h : p₂ ∈ connectedComponent p₁) : regionSign2 p₂ = regionSign2 p₁ := by
  by_contra hne
  let v := regionSign2 p₁
  let U := {p : Arrangement2 | regionSign2 p = v}
  let V := {p : Arrangement2 | regionSign2 p ≠ v}
  have hU : IsOpen U := isOpen_regionSign2_fiber v
  have hV : IsOpen V := isOpen_regionSign2_fiber_compl v
  have hsub : connectedComponent p₁ ⊆ U ∪ V := fun p _ ↦ em (regionSign2 p = v)
  have hneU : (connectedComponent p₁ ∩ U).Nonempty := ⟨p₁, mem_connectedComponent, rfl⟩
  have hneV : (connectedComponent p₁ ∩ V).Nonempty := ⟨p₂, h, hne⟩
  obtain ⟨p, _, hpU, hpV⟩ :=
    isPreconnected_connectedComponent U V hU hV hsub hneU hneV
  exact hpV hpU

private lemma mem_connectedComponent_of_regionSign2_eq {p₁ p₂ : Arrangement2}
    (h : regionSign2 p₁ = regionSign2 p₂) : p₂ ∈ connectedComponent p₁ := by
  have hconn := (isPathConnected_regionFiber2 (isRealizableSign2_regionSign2 p₁)).isConnected
  exact hconn.subset_connectedComponent rfl h.symm

/-- Canonical sign vector attached to each connected component of `Arrangement2`. -/
noncomputable def regionSignCC2 (c : ConnectedComponents Arrangement2) : RegionSign2 :=
  Quotient.lift (s := connectedComponentSetoid Arrangement2) regionSign2
    (fun _ _ h ↦ regionSign2_eq_of_mem_connectedComponent (connectedComponent_eq_iff_mem.mp h)) c

@[simp] theorem regionSignCC2_mk (p : Arrangement2) :
    regionSignCC2 (ConnectedComponents.mk p) = regionSign2 p := by
  delta regionSignCC2; rfl

theorem isRealizableSign2_regionSignCC2 (c : ConnectedComponents Arrangement2) :
    isRealizableSign2 (regionSignCC2 c) = true := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  exact isRealizableSign2_regionSign2 p

/-- Bijection between connected components of `Arrangement2` and realizable 8-sign chambers. -/
noncomputable def connectedComponentsArrangement2Equiv :
    ConnectedComponents Arrangement2 ≃ {v : RegionSign2 // isRealizableSign2 v = true} := by
  refine Equiv.ofBijective (fun c ↦ ⟨regionSignCC2 c, isRealizableSign2_regionSignCC2 c⟩)
    ⟨?_, ?_⟩
  · intro c₁ c₂ h
    obtain ⟨p₁, rfl⟩ := ConnectedComponents.surjective_coe c₁
    obtain ⟨p₂, rfl⟩ := ConnectedComponents.surjective_coe c₂
    have heq : regionSign2 p₁ = regionSign2 p₂ := Subtype.ext_iff.mp h
    exact ConnectedComponents.coe_eq_coe.mpr
      (connectedComponent_eq_iff_mem.mpr (mem_connectedComponent_of_regionSign2_eq heq.symm))
  · rintro ⟨v, hv⟩
    obtain ⟨p, hp⟩ := (isPathConnected_regionFiber2 hv).nonempty
    exact ⟨ConnectedComponents.mk p, Subtype.ext hp⟩

private lemma mkUnitDiag2_zero_zero (b01 b10 : ℝ) : mkUnitDiag2 b01 b10 0 0 = 1 := rfl
private lemma mkUnitDiag2_zero_one (b01 b10 : ℝ) : mkUnitDiag2 b01 b10 0 1 = b01 := rfl
private lemma mkUnitDiag2_one_zero (b01 b10 : ℝ) : mkUnitDiag2 b01 b10 1 0 = b10 := rfl
private lemma mkUnitDiag2_one_one (b01 b10 : ℝ) : mkUnitDiag2 b01 b10 1 1 = 1 := rfl

/-- Bridge between `isFeasibleSign2` and adjugate equilibrium feasibility on `Arrangement2`. -/
theorem isFeasibleSign2_iff_adjSteadyState (p : Arrangement2) :
    isFeasibleSign2 (regionSign2 p) = true ↔
      IsFeasible (adjSteadyState ![p.1.1, p.1.2.1] (mkUnitDiag2 p.1.2.2.1 p.1.2.2.2)) := by
  simp only [isFeasibleSign2, Bool.and_eq_true, regionSign2, regF1, regF2]
  constructor
  · rintro ⟨h1, h2⟩ i
    have h1' := of_decide_eq_true h1
    have h2' := of_decide_eq_true h2
    rw [adjSteadyState_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.adjugate_fin_two]
    fin_cases i
    · change 0 < 1 * p.1.1 + (-p.1.2.2.1) * p.1.2.1; linarith
    · change 0 < (-p.1.2.2.2) * p.1.1 + 1 * p.1.2.1; linarith
  · intro h
    have h0 := h 0
    have h1 := h 1
    rw [adjSteadyState_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.adjugate_fin_two] at h0 h1
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h0 h1
    rw [mkUnitDiag2_one_one, mkUnitDiag2_zero_one] at h0
    rw [mkUnitDiag2_one_zero, mkUnitDiag2_zero_zero] at h1
    exact ⟨decide_eq_true (by linarith), decide_eq_true (by linarith)⟩

/-- Bridge between `isFeasibleSign2 ∧ isStablePolySign2` and full Lotka–Volterra feasibility and
Hurwitz stability on `Arrangement2`. -/
theorem isFeasibleStableSign2_iff (p : Arrangement2) :
    (isFeasibleSign2 (regionSign2 p) = true ∧ isStablePolySign2 (regionSign2 p) = true) ↔
      (IsFeasible (adjSteadyState ![p.1.1, p.1.2.1] (mkUnitDiag2 p.1.2.2.1 p.1.2.2.2)) ∧
        (adjJacobian ![p.1.1, p.1.2.1] (mkUnitDiag2 p.1.2.2.1 p.1.2.2.2)).IsHurwitzStable) := by
  rw [feasibleStable_fin_two_unitDiag_iff _ _ (mkUnitDiag2_zero_zero _ _)
    (mkUnitDiag2_one_one _ _)]
  rw [mkUnitDiag2_zero_one, mkUnitDiag2_one_zero]
  simp only [isFeasibleSign2, isStablePolySign2, Bool.and_eq_true, regionSign2,
    regF1, regF2, regT, regD, Matrix.cons_val_zero, Matrix.cons_val_one, and_assoc]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦
    ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦
    ⟨decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, decide_eq_true h4⟩⟩

/-- Filtered `Nat.card` identity transferring region counts on `ConnectedComponents Arrangement2`
to decidable `Finset.filter` counts on `RegionSign2`. -/
theorem natCard_arrangement2_filter (P : RegionSign2 → Bool) :
    Nat.card {c : ConnectedComponents Arrangement2 // P (regionSignCC2 c) = true} =
      (Finset.univ.filter (fun v : RegionSign2 ↦ isRealizableSign2 v && P v)).card := by
  let e : {c : ConnectedComponents Arrangement2 // P (regionSignCC2 c) = true} ≃
      {v : RegionSign2 // (isRealizableSign2 v && P v) = true} :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨regionSignCC2 c, Bool.and_eq_true_iff.mpr
        ⟨isRealizableSign2_regionSignCC2 c, hc⟩⟩
      invFun := fun ⟨v, hv⟩ ↦
        ⟨connectedComponentsArrangement2Equiv.symm ⟨v, (Bool.and_eq_true_iff.mp hv).1⟩, by
          have hv1 := (Bool.and_eq_true_iff.mp hv).1
          have hv2 := (Bool.and_eq_true_iff.mp hv).2
          have h := Subtype.ext_iff.mp
            (connectedComponentsArrangement2Equiv.apply_symm_apply ⟨v, hv1⟩)
          change regionSignCC2 (connectedComponentsArrangement2Equiv.symm ⟨v, hv1⟩) = v at h
          rw [h]
          exact hv2⟩
      left_inv := fun ⟨c, hc⟩ ↦ Subtype.ext
        (connectedComponentsArrangement2Equiv.symm_apply_apply c)
      right_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (by
        have h := Subtype.ext_iff.mp
          (connectedComponentsArrangement2Equiv.apply_symm_apply
            ⟨v, (Bool.and_eq_true_iff.mp hv).1⟩)
        change regionSignCC2
          (connectedComponentsArrangement2Equiv.symm ⟨v, (Bool.and_eq_true_iff.mp hv).1⟩) =
          v at h
        exact h) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `Arrangement2` has **exactly 72** connected (path-connected) regions (Section 6, L1129). -/
theorem card_connectedComponents_arrangement2 :
    Nat.card (ConnectedComponents Arrangement2) = 72 := by
  rw [Nat.card_congr connectedComponentsArrangement2Equiv, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  decide

/-- Exactly **8** regions satisfy both feasibility `F` and stability `S` (L1132). -/
theorem card_connectedComponents_arrangement2_feasibleStable :
    Nat.card {c : ConnectedComponents Arrangement2 //
      (isFeasibleSign2 (regionSignCC2 c) && isStablePolySign2 (regionSignCC2 c)) = true} = 8 := by
  rw [natCard_arrangement2_filter (fun v ↦ isFeasibleSign2 v && isStablePolySign2 v)]
  decide

/-- Exactly **2** regions lie in the obligate-mutualism quadrant `[-, -, -, -]` (L1139). -/
theorem card_connectedComponents_arrangement2_allNeg :
    Nat.card {c : ConnectedComponents Arrangement2 //
      ((regionSignCC2 c).1 == (false, false, false, false)) = true} = 2 := by
  rw [natCard_arrangement2_filter (fun v ↦ v.1 == (false, false, false, false))]
  decide

/-- The 8 `(a₁, a₂, b₁₂, b₂₁)` boolean sign patterns admitting a feasible–stable region. -/
@[expose] def realizableSignPats2 : Finset SignPat2 :=
  {(true, true, true, true), (false, true, false, false), (true, true, false, false),
   (true, true, true, false), (true, false, false, false), (false, true, false, true),
   (true, false, true, false), (true, true, false, true)}

/-- Exactly **32** regions have one of the 8 realizable sign patterns while failing `F ∧ S`
(L1139). -/
theorem card_connectedComponents_arrangement2_realizablePat_fail :
    Nat.card {c : ConnectedComponents Arrangement2 //
      ((regionSignCC2 c).1 ∈ realizableSignPats2 &&
        !(isFeasibleSign2 (regionSignCC2 c) && isStablePolySign2 (regionSignCC2 c))) = true} =
      32 := by
  rw [natCard_arrangement2_filter
    (fun v ↦ v.1 ∈ realizableSignPats2 && !(isFeasibleSign2 v && isStablePolySign2 v))]
  decide

/-- Exact `(F∧S, F∧¬S, ¬F∧S, ¬F∧¬S)` region count 4-tuple for a `n = 2` sign pattern
`pat = (sa₁, sa₂, sb₁₂, sb₂₁)` in `Arrangement2`. -/
@[expose] def regionClassCounts2 (pat : SignPat2) : ℕ × ℕ × ℕ × ℕ :=
  let reg := Finset.univ.filter (fun v : RegionSign2 ↦ isRealizableSign2 v && (v.1 == pat))
  ((reg.filter fun v ↦ isFeasibleSign2 v && isStablePolySign2 v).card,
   (reg.filter fun v ↦ isFeasibleSign2 v && !isStablePolySign2 v).card,
   (reg.filter fun v ↦ !isFeasibleSign2 v && isStablePolySign2 v).card,
   (reg.filter fun v ↦ !isFeasibleSign2 v && !isStablePolySign2 v).card)

/-- Each `(F∧S, F∧¬S, ¬F∧S, ¬F∧¬S)` entry of `regionClassCounts2 pat` equals the `Nat.card` of
matching connected components of `Arrangement2`. -/
theorem natCard_regions_by_class2 (pat : SignPat2) :
    (Nat.card {c : ConnectedComponents Arrangement2 //
        ((regionSignCC2 c).1 == pat && isFeasibleSign2 (regionSignCC2 c) &&
          isStablePolySign2 (regionSignCC2 c)) = true},
     Nat.card {c : ConnectedComponents Arrangement2 //
        ((regionSignCC2 c).1 == pat && isFeasibleSign2 (regionSignCC2 c) &&
          !isStablePolySign2 (regionSignCC2 c)) = true},
     Nat.card {c : ConnectedComponents Arrangement2 //
        ((regionSignCC2 c).1 == pat && !isFeasibleSign2 (regionSignCC2 c) &&
          isStablePolySign2 (regionSignCC2 c)) = true},
     Nat.card {c : ConnectedComponents Arrangement2 //
        ((regionSignCC2 c).1 == pat && !isFeasibleSign2 (regionSignCC2 c) &&
          !isStablePolySign2 (regionSignCC2 c)) = true}) =
      regionClassCounts2 pat := by
  rw [natCard_arrangement2_filter
      (fun v ↦ v.1 == pat && isFeasibleSign2 v && isStablePolySign2 v),
    natCard_arrangement2_filter
      (fun v ↦ v.1 == pat && isFeasibleSign2 v && !isStablePolySign2 v),
    natCard_arrangement2_filter
      (fun v ↦ v.1 == pat && !isFeasibleSign2 v && isStablePolySign2 v),
    natCard_arrangement2_filter
      (fun v ↦ v.1 == pat && !isFeasibleSign2 v && !isStablePolySign2 v)]
  simp only [regionClassCounts2, Finset.filter_filter]
  simp only [Bool.and_eq_true, and_assoc]

/-- Exact Table 1 region-count classification across all 16 `n = 2` sign patterns
(`main_update.tex` L1147–1165, using polynomial `F` and `S` from L1129): row totals
`10, 2, 3, 3, 8, 2, 4, 3, 10, 3` match Table 1, while the 5 asymmetric/mutualist inner columns
use the true polynomial counts (see `Errata.lean` Discrepancy 5). -/
theorem table1_exact_counts2 :
    regionClassCounts2 (true, true, true, true) = (1, 0, 2, 7) ∧
    regionClassCounts2 (true, true, false, false) = (1, 1, 0, 0) ∧
    regionClassCounts2 (true, true, true, false) = (1, 0, 1, 1) ∧
    regionClassCounts2 (true, true, false, true) = (1, 0, 1, 1) ∧
    regionClassCounts2 (true, false, true, false) = (1, 0, 1, 1) ∧
    regionClassCounts2 (false, true, false, true) = (1, 0, 1, 1) ∧
    regionClassCounts2 (true, false, false, false) = (1, 1, 1, 5) ∧
    regionClassCounts2 (false, true, false, false) = (1, 1, 1, 5) ∧
    regionClassCounts2 (false, false, false, false) = (0, 0, 0, 2) ∧
    regionClassCounts2 (true, false, true, true) = (0, 0, 1, 3) ∧
    regionClassCounts2 (false, true, true, true) = (0, 0, 1, 3) ∧
    regionClassCounts2 (true, false, false, true) = (0, 0, 1, 2) ∧
    regionClassCounts2 (false, true, true, false) = (0, 0, 1, 2) ∧
    regionClassCounts2 (false, false, true, true) = (0, 1, 2, 7) ∧
    regionClassCounts2 (false, false, true, false) = (0, 0, 1, 2) ∧
    regionClassCounts2 (false, false, false, true) = (0, 0, 1, 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end HypersurfaceRegionsFinTwo

end Papers.arxiv_2509_00165
