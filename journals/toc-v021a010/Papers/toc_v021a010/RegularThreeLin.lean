module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v021a010.Defs
public import Papers.toc_v021a010.RegularThreeLinSoundness

import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PolyTime.CSP.DistinctVars
import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import CslibFrontier.Computability.PolyTime.CSP.Vars
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 3): 5-Regular Padding and NP-Hardness of Regular 3-Lin (Theorem 3.1)

This module completes Theorem 3.1 of Khot–Minzer–Safra (Theory of Computing 2025, `toc-v021a010`):
Stage 2 (`padToFiveRegular`) takes 5 disjoint copies of any linear 3-Lin system of maximum variable
degree `≤ 4` and pads every variable of degree `d ≤ 4` to exact degree `5` using `5 - d` fresh
copies of the 5-regular linear 3-uniform hypergraph `h5Block` on `3 × 7 = 21` vertices (`35`
homogeneous equations over `ZMod 7`). Composing with Stage 1 (`expanderRegularize`) and Håstad's
`GapExactThreeLin_npHard` proves NP-hardness of `GapRegularThreeLin 5 (1 - ε) s*`.

## Main definitions

* `Papers.«toc-v021a010».h5Block`: 35-equation 5-regular linear 3-uniform hypergraph block.
* `Papers.«toc-v021a010».padToFiveRegular`: exact 5-regular linear 3-Lin padding transformation.
* `Papers.«toc-v021a010».regularizeThreeLin`: composite polynomial-time reduction.
* `Papers.«toc-v021a010».regularThreeLinSoundnessConst`: explicit soundness constant `s*`.

## Main results

* `Papers.«toc-v021a010».computableInPolyTime_regularizeThreeLin`.
* `Papers.«toc-v021a010».isRegularThreeLin_padToFiveRegular`.
* `Papers.«toc-v021a010».regularThreeLin_npHard` (**Theorem 3.1**).
-/

public section

namespace Papers.toc_v021a010

open Finset Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### Stage 2: 5-regular linear 3-uniform hypergraph block `h5Block` -/

/-- The 35-equation homogeneous 3-Lin block on `3 × 7 = 21` vertices `(col, i) ∈ Fin 3 × Fin 7`:
equations `{(0, i), (1, (i + s) % 7), (2, (i + 2 * s) % 7)}` for `i < 7, s < 5`, with vertex
`(0, 0)` split across the five port variables `p 0, ..., p 4`. -/
def h5Block (p : ℕ → ℕ) (fresh : ℕ → ℕ → ℕ) : CSP Bool ℕ :=
  (List.range 7).flatMap fun i =>
    (List.range 5).map fun s =>
      ⟨false, [if i == 0 then p s else fresh 0 i,
        fresh 1 ((i + s) % 7), fresh 2 ((i + 2 * s) % 7)]⟩

/-- Variable encoding in Stage 2: copy `c < 5` of Stage-1 variable `w`. -/
def copyVar (c w : ℕ) : ℕ :=
  Nat.pair 0 (Nat.pair c w)

/-- Variable encoding in Stage 2: padding hypergraph vertex `(col, i)` for `(w, r)`. -/
def padVar (w r col i : ℕ) : ℕ :=
  Nat.pair 1 (Nat.pair w (Nat.pair r (Nat.pair col i)))

/-- Standalone 5-regular linear 3-Lin instance on 21 variables (35 homogeneous equations), used as
the nonempty fallback when padding an empty system. -/
def h5Fallback : CSP Bool ℕ :=
  h5Block (fun _ => padVar 0 0 0 0) (fun col i => padVar 0 0 col i)

/-- Stage 2 padding: 5 disjoint copies of `F` plus `5 - deg(w)` fresh `h5Block` gadgets per
distinct occurring variable `w` of `F`. -/
def padToFiveRegular (F : CSP Bool ℕ) : CSP Bool ℕ :=
  if F.isEmpty then h5Fallback
  else
    ((List.range 5).flatMap fun c => F.relabel fun w => copyVar c w) ++
    (F.distinctVars.flatMap fun w =>
      (List.range (5 - F.vars.count w)).flatMap fun r =>
        h5Block (fun c => copyVar c w) (fun col i => padVar w r col i))

/-- `padToFiveRegular` maps the empty CSP to `h5Fallback`. -/
theorem padToFiveRegular_nil : padToFiveRegular [] = h5Fallback := by
  simp [padToFiveRegular]

/-- `h5Fallback` consists of `35` equations. -/
theorem h5Fallback_length : h5Fallback.length = 35 := by
  simp [h5Fallback, h5Block, List.length_flatMap]

/-- Full polynomial-time regularization reduction for Theorem 3.1. -/
noncomputable def regularizeThreeLin (F : CSP Bool ℕ) : CSP Bool ℕ :=
  padToFiveRegular (expanderRegularize F)

private theorem copyVar_inj {c₁ w₁ c₂ w₂ : ℕ} (h : copyVar c₁ w₁ = copyVar c₂ w₂) :
    c₁ = c₂ ∧ w₁ = w₂ :=
  Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 h).2

private theorem padVar_inj {w₁ r₁ col₁ i₁ w₂ r₂ col₂ i₂ : ℕ}
    (h : padVar w₁ r₁ col₁ i₁ = padVar w₂ r₂ col₂ i₂) :
    w₁ = w₂ ∧ r₁ = r₂ ∧ col₁ = col₂ ∧ i₁ = i₂ := by
  have h1 := Nat.pair_eq_pair.1 (Nat.pair_eq_pair.1 h).2
  have h2 := Nat.pair_eq_pair.1 h1.2
  have h3 := Nat.pair_eq_pair.1 h2.2
  exact ⟨h1.1, h2.1, h3.1, h3.2⟩

private theorem copyVar_ne_padVar (c w w' r col i : ℕ) :
    copyVar c w ≠ padVar w' r col i := fun h => by
  have := (Nat.pair_eq_pair.1 h).1; omega

/-! #### Properties of `h5Block` -/

@[simp]
private theorem h5Block_length (p : ℕ → ℕ) (fresh : ℕ → ℕ → ℕ) :
    (h5Block p fresh).length = 35 := by
  simp [h5Block, List.length_flatMap]

private theorem h5Block_scopes {p : ℕ → ℕ} {fresh : ℕ → ℕ → ℕ}
    (hdisj : ∀ s < 5, ∀ col i, p s ≠ fresh col i)
    (hinj : ∀ c₁ i₁ c₂ i₂, c₁ < 3 → i₁ < 7 → c₂ < 3 → i₂ < 7 →
      fresh c₁ i₁ = fresh c₂ i₂ → c₁ = c₂ ∧ i₁ = i₂) :
    ∀ e ∈ h5Block p fresh, e.scope.length = 3 ∧ e.scope.Nodup := by
  intro e he
  simp only [h5Block, List.mem_flatMap, List.mem_map, List.mem_range] at he
  obtain ⟨i, hi, s, hs, rfl⟩ := he
  refine ⟨by simp, ?_⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · split_ifs
    · exact hdisj s hs 1 _
    · intro h; have := (hinj 0 i 1 _ (by omega) hi (by omega) (Nat.mod_lt _ (by omega)) h).1; omega
  · split_ifs
    · exact hdisj s hs 2 _
    · intro h; have := (hinj 0 i 2 _ (by omega) hi (by omega) (Nat.mod_lt _ (by omega)) h).1; omega
  · intro h
    have := (hinj 1 _ 2 _ (by omega) (Nat.mod_lt _ (by omega)) (by omega)
      (Nat.mod_lt _ (by omega)) h).1
    omega

private theorem h5Block_count_port {p : ℕ → ℕ} {fresh : ℕ → ℕ → ℕ}
    (hpinj : ∀ s₁ < 5, ∀ s₂ < 5, p s₁ = p s₂ → s₁ = s₂)
    (hdisj : ∀ s < 5, ∀ col i, p s ≠ fresh col i) {c : ℕ} (hc : c < 5) :
    (h5Block p fresh).vars.count (p c) = 1 := by
  have h1 : (h5Block p fresh).vars = (List.range 7).flatMap fun i =>
      (List.range 5).flatMap fun s =>
        [if i == 0 then p s else fresh 0 i,
          fresh 1 ((i + s) % 7), fresh 2 ((i + 2 * s) % 7)] := by
    unfold h5Block CSP.vars
    rw [List.flatMap_assoc]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.flatMap_map]
  rw [h1, count_flatMap]
  have hrow (i : ℕ) (hi : i < 7) :
      ((List.range 5).flatMap fun s =>
        [if i == 0 then p s else fresh 0 i,
          fresh 1 ((i + s) % 7), fresh 2 ((i + 2 * s) % 7)]).count (p c) =
        if i = 0 then 1 else 0 := by
    rw [count_flatMap]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [BEq.rfl, ↓reduceIte]
      have hterm (s : ℕ) (hs : s < 5) :
          ([p s, fresh 1 ((0 + s) % 7), fresh 2 ((0 + 2 * s) % 7)] : List ℕ).count (p c) =
            if s = c then 1 else 0 := by
        have hne1 : fresh 1 (s % 7) ≠ p c := (hdisj c hc 1 _).symm
        have hne2 : fresh 2 (2 * s % 7) ≠ p c := (hdisj c hc 2 _).symm
        simp only [Nat.zero_add, List.count_cons, List.count_nil, beq_iff_eq, hne1, hne2,
          ↓reduceIte, Nat.add_zero]
        by_cases h1 : p s = p c <;> by_cases h2 : s = c
        · simp [h2]
        · exact absurd (hpinj s hs c hc h1) h2
        · exact absurd (by rw [h2]) h1
        · simp [h1, h2]
      have hmap : ((List.range 5).map fun s =>
          ([p s, fresh 1 ((0 + s) % 7), fresh 2 ((0 + 2 * s) % 7)] : List ℕ).count (p c)) =
          (List.range 5).map fun s => if s = c then 1 else 0 :=
        List.map_congr_left fun s hs => hterm s (List.mem_range.1 hs)
      rw [hmap]
      interval_cases c <;> decide
    · simp only [hi0, ↓reduceIte, beq_iff_eq]
      rw [List.sum_eq_zero_iff]
      intro n hn; obtain ⟨s, _, rfl⟩ := List.mem_map.1 hn
      have hne0 : fresh 0 i ≠ p c := (hdisj c hc 0 _).symm
      have hne1 : fresh 1 ((i + s) % 7) ≠ p c := (hdisj c hc 1 _).symm
      have hne2 : fresh 2 ((i + 2 * s) % 7) ≠ p c := (hdisj c hc 2 _).symm
      simp [hne0, hne1, hne2]
  have hmap : ((List.range 7).map fun i =>
      ((List.range 5).flatMap fun s =>
        [if i == 0 then p s else fresh 0 i,
          fresh 1 ((i + s) % 7), fresh 2 ((i + 2 * s) % 7)]).count (p c)) =
      (List.range 7).map fun i => if i = 0 then 1 else 0 :=
    List.map_congr_left fun i hi => hrow i (List.mem_range.1 hi)
  rw [hmap]; decide

private theorem h5Block_count_fresh {p : ℕ → ℕ} {fresh : ℕ → ℕ → ℕ}
    (hdisj : ∀ s < 5, ∀ col i, p s ≠ fresh col i)
    (hinj : ∀ c₁ i₁ c₂ i₂, c₁ < 3 → i₁ < 7 → c₂ < 3 → i₂ < 7 →
      fresh c₁ i₁ = fresh c₂ i₂ → c₁ = c₂ ∧ i₁ = i₂)
    {col j : ℕ} (hcol : col < 3) (hj : j < 7) (hne00 : ¬ (col = 0 ∧ j = 0)) :
    (h5Block p fresh).vars.count (fresh col j) = 5 := by
  have h1 : (h5Block p fresh).vars = (List.range 7).flatMap fun i =>
      (List.range 5).flatMap fun s =>
        [if i == 0 then p s else fresh 0 i,
          fresh 1 ((i + s) % 7), fresh 2 ((i + 2 * s) % 7)] := by
    unfold h5Block CSP.vars
    rw [List.flatMap_assoc]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.flatMap_map]
  rw [h1, count_flatMap]
  have hterm (i : ℕ) (hi : i < 7) (s : ℕ) (hs : s < 5) :
      ([if i == 0 then p s else fresh 0 i,
        fresh 1 ((i + s) % 7), fresh 2 ((i + 2 * s) % 7)] : List ℕ).count (fresh col j) =
        (if col = 0 ∧ i = j ∧ i ≠ 0 then 1 else 0) +
        (if col = 1 ∧ (i + s) % 7 = j then 1 else 0) +
        (if col = 2 ∧ (i + 2 * s) % 7 = j then 1 else 0) := by
    simp only [List.count_cons, List.count_nil, beq_iff_eq, Nat.zero_add]
    have ha : (if (if i = 0 then p s else fresh 0 i) = fresh col j then 1 else 0) =
        if col = 0 ∧ i = j ∧ i ≠ 0 then 1 else 0 := by
      by_cases hi0 : i = 0
      · subst hi0; simp [hdisj s hs col j]
      · simp only [hi0, ↓reduceIte]
        by_cases heq : fresh 0 i = fresh col j
        · obtain ⟨hc0, hij⟩ := hinj 0 i col j (by omega) hi hcol hj heq
          simp [hc0.symm, hij, hij ▸ hi0]
        · have hnot : ¬ (col = 0 ∧ i = j ∧ i ≠ 0) := fun ⟨hc0, hij, _⟩ =>
            heq (by rw [hc0, hij])
          simp [heq, hnot]
    have hb : (if fresh 1 ((i + s) % 7) = fresh col j then 1 else 0) =
        if col = 1 ∧ (i + s) % 7 = j then 1 else 0 := by
      by_cases heq : fresh 1 ((i + s) % 7) = fresh col j
      · obtain ⟨hc1, hij⟩ := hinj 1 _ col j (by omega) (Nat.mod_lt _ (by omega)) hcol hj heq
        simp [hc1.symm, hij]
      · have hnot : ¬ (col = 1 ∧ (i + s) % 7 = j) := fun ⟨hc1, hij⟩ => heq (by rw [hc1, hij])
        simp [heq, hnot]
    have hc : (if fresh 2 ((i + 2 * s) % 7) = fresh col j then 1 else 0) =
        if col = 2 ∧ (i + 2 * s) % 7 = j then 1 else 0 := by
      by_cases heq : fresh 2 ((i + 2 * s) % 7) = fresh col j
      · obtain ⟨hc2, hij⟩ := hinj 2 _ col j (by omega) (Nat.mod_lt _ (by omega)) hcol hj heq
        simp [hc2.symm, hij]
      · have hnot : ¬ (col = 2 ∧ (i + 2 * s) % 7 = j) := fun ⟨hc2, hij⟩ => heq (by rw [hc2, hij])
        simp [heq, hnot]
    have hsum : (if (if i == 0 then p s else fresh 0 i) = fresh col j then 1 else 0) +
        (if fresh 1 ((i + s) % 7) = fresh col j then 1 else 0) +
        (if fresh 2 ((i + 2 * s) % 7) = fresh col j then 1 else 0) =
        (if col = 0 ∧ i = j ∧ i ≠ 0 then 1 else 0) +
        (if col = 1 ∧ (i + s) % 7 = j then 1 else 0) +
        (if col = 2 ∧ (i + 2 * s) % 7 = j then 1 else 0) := by
      have ha' : (if (if i == 0 then p s else fresh 0 i) = fresh col j then 1 else 0) =
          (if (if i = 0 then p s else fresh 0 i) = fresh col j then 1 else 0) := by
        simp [beq_iff_eq]
      rw [ha', ha, hb, hc]
    omega
  have hmap : ((List.range 7).map fun i =>
      ((List.range 5).flatMap fun s =>
        [if i == 0 then p s else fresh 0 i,
          fresh 1 ((i + s) % 7), fresh 2 ((i + 2 * s) % 7)]).count (fresh col j)) =
      (List.range 7).map fun i =>
        ((List.range 5).map fun s =>
          (if col = 0 ∧ i = j ∧ i ≠ 0 then 1 else 0) +
          (if col = 1 ∧ (i + s) % 7 = j then 1 else 0) +
          (if col = 2 ∧ (i + 2 * s) % 7 = j then 1 else 0)).sum := by
    refine List.map_congr_left fun i hi => ?_
    rw [count_flatMap]
    congr 1
    exact List.map_congr_left fun s hs => hterm i (List.mem_range.1 hi) s (List.mem_range.1 hs)
  rw [hmap]
  interval_cases col <;> interval_cases j
  · exact absurd ⟨rfl, rfl⟩ hne00
  all_goals decide

private theorem h5Block_count_zero {p : ℕ → ℕ} {fresh : ℕ → ℕ → ℕ} {w : ℕ}
    (hp : ∀ s < 5, p s ≠ w) (hf : ∀ col < 3, ∀ i < 7, fresh col i ≠ w) :
    (h5Block p fresh).vars.count w = 0 := by
  rw [List.count_eq_zero]
  intro hw
  simp only [h5Block, CSP.vars, List.mem_flatMap, List.mem_map, List.mem_range] at hw
  obtain ⟨_, ⟨i, hi, s, hs, rfl⟩, hmem⟩ := hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h
  · split_ifs at h
    · exact hp s hs h.symm
    · exact hf 0 (by omega) i hi h.symm
  · exact hf 1 (by omega) _ (Nat.mod_lt _ (by omega)) h.symm
  · exact hf 2 (by omega) _ (Nat.mod_lt _ (by omega)) h.symm

private theorem h5Block_inter_le_one {p : ℕ → ℕ} {fresh : ℕ → ℕ → ℕ}
    (hpinj : ∀ s₁ < 5, ∀ s₂ < 5, p s₁ = p s₂ → s₁ = s₂)
    (hdisj : ∀ s < 5, ∀ col i, p s ≠ fresh col i)
    (hinj : ∀ c₁ i₁ c₂ i₂, c₁ < 3 → i₁ < 7 → c₂ < 3 → i₂ < 7 →
      fresh c₁ i₁ = fresh c₂ i₂ → c₁ = c₂ ∧ i₁ = i₂) :
    ∀ a b : Fin (h5Block p fresh).length, a ≠ b →
      (((h5Block p fresh).get a).scope.toFinset ∩
        ((h5Block p fresh).get b).scope.toFinset).card ≤ 1 := by
  -- Every index `a < 35` corresponds to `(i = a / 5, s = a % 5)` with `i < 7, s < 5`!
  have hget (a : ℕ) (ha : a < (h5Block p fresh).length) :
      (h5Block p fresh)[a]'ha =
        ⟨false, [if a / 5 == 0 then p (a % 5) else fresh 0 (a / 5),
          fresh 1 ((a / 5 + a % 5) % 7), fresh 2 ((a / 5 + 2 * (a % 5)) % 7)]⟩ := by
    have ha35 : a < 35 := by simpa using ha
    have hsplit (f : ℕ → ℕ → Constraint Bool ℕ) :
        ((List.range 7).flatMap fun i => (List.range 5).map fun s => f i s)[a]'(by
          simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
            List.reduceReplicate, List.sum_cons, List.sum_nil, add_zero, Nat.reduceAdd]
          exact ha35) = f (a / 5) (a % 5) := by
      have hgen (m : ℕ) (k : ℕ) (hk : k < m * 5) :
          ((List.range m).flatMap fun i => (List.range 5).map fun s => f i s)[k]'(by
            simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
              List.sum_replicate, smul_eq_mul]
            exact hk) = f (k / 5) (k % 5) := by
        induction m generalizing k with
        | zero => omega
        | succ m ih =>
          have hlist : ((List.range (m + 1)).flatMap fun i => (List.range 5).map fun s => f i s) =
              ((List.range m).flatMap fun i => (List.range 5).map fun s => f i s) ++
                (List.range 5).map fun s => f m s := by
            rw [List.range_succ (n := m), List.flatMap_append, List.flatMap_singleton]
          rw [List.getElem_of_eq hlist]
          by_cases hkm : k < m * 5
          · rw [List.getElem_append_left (by
              simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
                List.sum_replicate, smul_eq_mul]
              exact hkm)]
            exact ih k hkm
          · rw [List.getElem_append_right (by simp [List.length_flatMap]; omega)]
            simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
              List.sum_replicate, smul_eq_mul, List.getElem_map, List.getElem_range]
            have hq : k / 5 = m := by omega
            have hr : k % 5 = k - m * 5 := by omega
            rw [hq, hr]
      exact hgen 7 a (by omega)
    exact hsplit _
  intro a b hab
  have ha35 : a.1 < 35 := by simpa using a.2
  have hb35 : b.1 < 35 := by simpa using b.2
  have hga := hget a.1 a.2
  have hgb := hget b.1 b.2
  simp only [List.get_eq_getElem, hga, hgb]
  set i₁ := a.1 / 5; set s₁ := a.1 % 5
  set i₂ := b.1 / 5; set s₂ := b.1 % 5
  have hi1 : i₁ < 7 := by omega
  have hs1 : s₁ < 5 := by omega
  have hi2 : i₂ < 7 := by omega
  have hs2 : s₂ < 5 := by omega
  have hne_is : ¬ (i₁ = i₂ ∧ s₁ = s₂) := fun ⟨h1, h2⟩ =>
    hab (Fin.ext (by omega))
  set x₁ := if i₁ == 0 then p s₁ else fresh 0 i₁
  set y₁ := fresh 1 ((i₁ + s₁) % 7)
  set z₁ := fresh 2 ((i₁ + 2 * s₁) % 7)
  set x₂ := if i₂ == 0 then p s₂ else fresh 0 i₂
  set y₂ := fresh 1 ((i₂ + s₂) % 7)
  set z₂ := fresh 2 ((i₂ + 2 * s₂) % 7)
  -- Check that `x, y, z` lie in 3 disjoint column classes!
  have hxy : x₁ ≠ y₂ := by
    dsimp only [x₁, y₂]; split_ifs
    · exact hdisj s₁ hs1 1 _
    · intro h; have :=
      (hinj 0 i₁ 1 _ (by omega) hi1 (by omega) (Nat.mod_lt _ (by omega)) h).1; omega
  have hxz : x₁ ≠ z₂ := by
    dsimp only [x₁, z₂]; split_ifs
    · exact hdisj s₁ hs1 2 _
    · intro h; have :=
      (hinj 0 i₁ 2 _ (by omega) hi1 (by omega) (Nat.mod_lt _ (by omega)) h).1; omega
  have hyx : y₁ ≠ x₂ := by
    dsimp only [y₁, x₂]; split_ifs
    · exact (hdisj s₂ hs2 1 _).symm
    · intro h; have :=
      (hinj 1 _ 0 i₂ (by omega) (Nat.mod_lt _ (by omega)) (by omega) hi2 h).1; omega
  have hyz : y₁ ≠ z₂ := by
    intro h; have := (hinj 1 _ 2 _ (by omega) (Nat.mod_lt _ (by omega)) (by omega)
      (Nat.mod_lt _ (by omega)) h).1; omega
  have hzx : z₁ ≠ x₂ := by
    dsimp only [z₁, x₂]; split_ifs
    · exact (hdisj s₂ hs2 2 _).symm
    · intro h; have :=
      (hinj 2 _ 0 i₂ (by omega) (Nat.mod_lt _ (by omega)) (by omega) hi2 h).1; omega
  have hzy : z₁ ≠ y₂ := by
    intro h; have := (hinj 2 _ 1 _ (by omega) (Nat.mod_lt _ (by omega)) (by omega)
      (Nat.mod_lt _ (by omega)) h).1; omega
  -- Cannot have 2 matching columns:
  have hno_xy : ¬ (x₁ = x₂ ∧ y₁ = y₂) := by
    rintro ⟨hx, hy⟩
    have hy' : (i₁ + s₁) % 7 = (i₂ + s₂) % 7 :=
      (hinj 1 _ 1 _ (by omega) (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega)) hy).2
    dsimp only [x₁, x₂] at hx
    by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
    · simp only [h1, h2, BEq.rfl, ↓reduceIte] at hx
      exact hne_is ⟨by omega, hpinj s₁ hs1 s₂ hs2 hx⟩
    · simp only [h1, BEq.rfl, ↓reduceIte, beq_eq_false_iff_ne.2 h2, Bool.false_eq_true] at hx
      exact hdisj s₁ hs1 0 i₂ hx
    · simp only [h2, BEq.rfl, ↓reduceIte, beq_eq_false_iff_ne.2 h1, Bool.false_eq_true] at hx
      exact (hdisj s₂ hs2 0 i₁).symm hx
    · simp only [beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2, Bool.false_eq_true,
      ↓reduceIte] at hx
      have hi_eq := (hinj 0 i₁ 0 i₂ (by omega) hi1 (by omega) hi2 hx).2
      exact hne_is ⟨hi_eq, by omega⟩
  have hno_xz : ¬ (x₁ = x₂ ∧ z₁ = z₂) := by
    rintro ⟨hx, hz⟩
    have hz' : (i₁ + 2 * s₁) % 7 = (i₂ + 2 * s₂) % 7 :=
      (hinj 2 _ 2 _ (by omega) (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega)) hz).2
    dsimp only [x₁, x₂] at hx
    by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
    · simp only [h1, h2, BEq.rfl, ↓reduceIte] at hx
      exact hne_is ⟨by omega, hpinj s₁ hs1 s₂ hs2 hx⟩
    · simp only [h1, BEq.rfl, ↓reduceIte, beq_eq_false_iff_ne.2 h2, Bool.false_eq_true] at hx
      exact hdisj s₁ hs1 0 i₂ hx
    · simp only [h2, BEq.rfl, ↓reduceIte, beq_eq_false_iff_ne.2 h1, Bool.false_eq_true] at hx
      exact (hdisj s₂ hs2 0 i₁).symm hx
    · simp only [beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2, Bool.false_eq_true,
      ↓reduceIte] at hx
      have hi_eq := (hinj 0 i₁ 0 i₂ (by omega) hi1 (by omega) hi2 hx).2
      exact hne_is ⟨hi_eq, by omega⟩
  have hno_yz : ¬ (y₁ = y₂ ∧ z₁ = z₂) := by
    rintro ⟨hy, hz⟩
    have hy' : (i₁ + s₁) % 7 = (i₂ + s₂) % 7 :=
      (hinj 1 _ 1 _ (by omega) (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega)) hy).2
    have hz' : (i₁ + 2 * s₁) % 7 = (i₂ + 2 * s₂) % 7 :=
      (hinj 2 _ 2 _ (by omega) (Nat.mod_lt _ (by omega)) (by omega) (Nat.mod_lt _ (by omega)) hz).2
    exact hne_is ⟨by omega, by omega⟩
  -- Hence the intersection has at most 1 element!
  have hsub1 (w : ℕ) (h : ∀ v ∈ ({x₁, y₁, z₁} : Finset ℕ) ∩ {x₂, y₂, z₂}, v = w) :
      (({x₁, y₁, z₁} : Finset ℕ) ∩ {x₂, y₂, z₂}).card ≤ 1 :=
    (Finset.card_le_card fun v hv => Finset.mem_singleton.2 (h v hv)).trans (by simp)
  have hto1 : ([x₁, y₁, z₁] : List ℕ).toFinset = {x₁, y₁, z₁} := by ext v; simp
  have hto2 : ([x₂, y₂, z₂] : List ℕ).toFinset = {x₂, y₂, z₂} := by ext v; simp
  change ([x₁, y₁, z₁].toFinset ∩ [x₂, y₂, z₂].toFinset).card ≤ 1
  rw [hto1, hto2]
  by_cases hx : x₁ = x₂
  · apply hsub1 x₁; intro v hv
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv.1 with rfl | rfl | rfl <;> rcases hv.2 with h | h | h
    · rfl
    · exact absurd h hxy
    · exact absurd h hxz
    · exact absurd h hyx
    · exact absurd ⟨hx, h⟩ hno_xy
    · exact absurd h hyz
    · exact absurd h hzx
    · exact absurd h hzy
    · exact absurd ⟨hx, h⟩ hno_xz
  · by_cases hy : y₁ = y₂
    · apply hsub1 y₁; intro v hv
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv.1 with rfl | rfl | rfl <;> rcases hv.2 with h | h | h
      · exact absurd h hx
      · exact absurd h hxy
      · exact absurd h hxz
      · exact absurd h hyx
      · rfl
      · exact absurd h hyz
      · exact absurd h hzx
      · exact absurd h hzy
      · exact absurd ⟨hy, h⟩ hno_yz
    · apply hsub1 z₁; intro v hv
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv.1 with rfl | rfl | rfl <;> rcases hv.2 with h | h | h
      · exact absurd h hx
      · exact absurd h hxy
      · exact absurd h hxz
      · exact absurd h hyx
      · exact absurd h hy
      · exact absurd h hyz
      · exact absurd h hzx
      · exact absurd h hzy
      · rfl

private theorem h5Block_countUnsat_eq_zero {p : ℕ → ℕ} {fresh : ℕ → ℕ → ℕ} {σ : ℕ → Bool}
    {b : Bool}
    (hp : ∀ s < 5, σ (p s) = b)
    (hf0 : ∀ i < 7, σ (fresh 0 i) = b)
    (hf1 : ∀ j < 7, σ (fresh 1 j) = b)
    (hf2 : ∀ j < 7, σ (fresh 2 j) = false) :
    (h5Block p fresh).countP (fun e => !Constraint.eval CSP.paritySem σ e) = 0 := by
  rw [List.countP_eq_zero]
  intro e he
  simp only [h5Block, List.mem_flatMap, List.mem_map, List.mem_range] at he
  obtain ⟨i, hi, s, hs, rfl⟩ := he
  simp only [Constraint.eval, List.map_cons, List.map_nil, CSP.paritySem_three,
    hf1 _ (Nat.mod_lt _ (by omega)), hf2 _ (Nat.mod_lt _ (by omega))]
  split_ifs
  · rw [hp s hs]; cases b <;> decide
  · rw [hf0 i hi]; cases b <;> decide

/-- `h5Fallback` is completely satisfiable (the all-`false` assignment satisfies every equation). -/
theorem h5Fallback_unsatVal_eq_zero : h5Fallback.unsatVal CSP.paritySem = 0 := by
  rw [CSP.unsatVal_eq_zero_iff]
  refine ⟨fun _ => false, ?_⟩
  rw [CSP.eval, List.all_eq_true]
  intro e he
  have hmem := (List.countP_eq_zero.1 (h5Block_countUnsat_eq_zero
    (p := fun _ => padVar 0 0 0 0) (fresh := fun col i => padVar 0 0 col i)
    (σ := fun _ => false) (b := false)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl))) e he
  simpa using hmem

/-! #### Stage 2 polynomial-time computability -/

private theorem polytime_copyVar :
    ComputableInPolyTime (fun p : ℕ × ℕ => copyVar p.1 p.2)
      (encPair encNat encNat) encNat := by
  unfold copyVar
  exact ComputableInPolyTime.binary_pair.comp
    ((ComputableInPolyTime.const 0).prod ComputableInPolyTime.binary_pair)

private theorem polytime_padVar (col i : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => padVar p.1 p.2 col i)
      (encPair encNat encNat) encNat := by
  unfold padVar
  have hci : ComputableInPolyTime (fun _ : ℕ × ℕ => Nat.pair col i)
      (encPair encNat encNat) encNat := ComputableInPolyTime.const _
  have hr := ComputableInPolyTime.binary_pair.comp
    ((ComputableInPolyTime.snd encNat encNat).prod hci)
  have hw := ComputableInPolyTime.binary_pair.comp
    ((ComputableInPolyTime.fst encNat encNat).prod hr)
  exact ComputableInPolyTime.binary_pair.comp ((ComputableInPolyTime.const 1).prod hw)

private theorem polytime_h5Block_elem {γ : Type} {encIn : γ ↪ List Bool}
    {w r : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encNat)
    (hr : ComputableInPolyTime r encIn encNat) (i s : ℕ) :
    ComputableInPolyTime
      (fun q => (⟨false, [if i == 0 then copyVar s (w q) else padVar (w q) (r q) 0 i,
        padVar (w q) (r q) 1 ((i + s) % 7),
        padVar (w q) (r q) 2 ((i + 2 * s) % 7)]⟩ : Constraint Bool ℕ))
      encIn (encConstraint encBool encNat) := by
  have hv0 : ComputableInPolyTime
      (fun q => if i == 0 then copyVar s (w q) else padVar (w q) (r q) 0 i) encIn encNat := by
    by_cases hi0 : i == 0
    · simp only [hi0, ↓reduceIte]
      have hs : ComputableInPolyTime (fun _ : γ => s) encIn encNat := ComputableInPolyTime.const s
      exact (polytime_copyVar.comp (hs.prod hw)).of_enc_eq fun _ => congrArg encNat rfl
    · simp only [hi0, Bool.false_eq_true, ↓reduceIte]
      exact ((polytime_padVar 0 i).comp (hw.prod hr)).of_enc_eq fun _ => congrArg encNat rfl
  have hv1 : ComputableInPolyTime
      (fun q => padVar (w q) (r q) 1 ((i + s) % 7)) encIn encNat :=
    ((polytime_padVar 1 ((i + s) % 7)).comp (hw.prod hr)).of_enc_eq fun _ => congrArg encNat rfl
  have hv2 : ComputableInPolyTime
      (fun q => padVar (w q) (r q) 2 ((i + 2 * s) % 7)) encIn encNat :=
    ((polytime_padVar 2 ((i + 2 * s) % 7)).comp (hw.prod hr)).of_enc_eq fun _ => congrArg encNat rfl
  exact polytime_mkConstraint (ComputableInPolyTime.const false) hv0 hv1 hv2

/-- `padToFiveRegular` is computable in polynomial time. -/
theorem computableInPolyTime_padToFiveRegular :
    ComputableInPolyTime padToFiveRegular (encCSP encBool encNat) (encCSP encBool encNat) := by
  unfold padToFiveRegular
  have hempty : ComputableInPolyTime (fun F : CSP Bool ℕ => F.isEmpty)
      (encCSP encBool encNat) encBool :=
    ComputableInPolyTime.listIsEmpty' (encConstraint encBool encNat)
  have hcopies : ComputableInPolyTime
      (fun F : CSP Bool ℕ => (List.range 5).flatMap fun c => F.relabel fun w => copyVar c w)
      (encCSP encBool encNat) (encCSP encBool encNat) := by
    refine ComputableInPolyTime.flatMapConst (List.range 5) fun c _ => ?_
    have hvar : ComputableInPolyTime (fun w : ℕ => copyVar c w) encNat encNat :=
      (polytime_copyVar.comp
        ((ComputableInPolyTime.const c).prod ComputableInPolyTime.id')).of_enc_eq fun _ =>
          congrArg encNat rfl
    unfold CSP.relabel Constraint.relabel
    have hcon : ComputableInPolyTime
        (fun e : Constraint Bool ℕ => (⟨e.rel, e.scope.map (copyVar c)⟩ : Constraint Bool ℕ))
        (encConstraint encBool encNat) (encConstraint encBool encNat) :=
      encConstraint_mk_polyTime
        (encConstraint_rel_polyTime ComputableInPolyTime.id')
        ((ComputableInPolyTime.map hvar).comp
          (encConstraint_scope_polyTime ComputableInPolyTime.id'))
    exact ComputableInPolyTime.map hcon
  have hpad : ComputableInPolyTime
      (fun F : CSP Bool ℕ => F.distinctVars.flatMap fun w =>
        (List.range (5 - F.vars.count w)).flatMap fun r =>
          h5Block (fun c => copyVar c w) (fun col i => padVar w r col i))
      (encCSP encBool encNat) (encCSP encBool encNat) := by
    refine ComputableInPolyTime.flatMapWithInput
      (CSP.computableInPolyTime_distinctVars encBool encNat) ?_
    have hcnt : ComputableInPolyTime (fun p : CSP Bool ℕ × ℕ => p.1.vars.count p.2)
        (encPair (encCSP encBool encNat) encNat) encUnary :=
      ComputableInPolyTime.countWithInput
        ((CSP.computableInPolyTime_vars encBool encNat).comp
          (ComputableInPolyTime.fst (encCSP encBool encNat) encNat))
        (ComputableInPolyTime.snd (encCSP encBool encNat) encNat)
    have hrange : ComputableInPolyTime (fun p : CSP Bool ℕ × ℕ => List.range (5 -
      p.1.vars.count p.2))
        (encPair (encCSP encBool encNat) encNat) (encList encUnary) :=
      ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_sub.comp ((ComputableInPolyTime.const 5).prod hcnt))
    refine ComputableInPolyTime.flatMapWithInput hrange ?_
    unfold h5Block
    refine ComputableInPolyTime.flatMapConst (List.range 7) fun i _ => ?_
    refine ComputableInPolyTime.mapConst (List.range 5) fun s _ => ?_
    let encQ := encPair (encPair (encCSP encBool encNat) encNat) encUnary
    have hw : ComputableInPolyTime (fun q : (CSP Bool ℕ × ℕ) × ℕ => q.1.2) encQ encNat :=
      (ComputableInPolyTime.snd (encCSP encBool encNat) encNat).comp
        (ComputableInPolyTime.fst (encPair (encCSP encBool encNat) encNat) encUnary)
    have hr : ComputableInPolyTime (fun q : (CSP Bool ℕ × ℕ) × ℕ => q.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd (encPair (encCSP encBool encNat) encNat) encUnary)
    exact polytime_h5Block_elem hw hr i s
  exact ComputableInPolyTime.ite hempty (ComputableInPolyTime.const h5Fallback)
    ((ComputableInPolyTime.listAppend _).comp (hcopies.prod hpad))

/-- `regularizeThreeLin` is computable in polynomial time. -/
theorem computableInPolyTime_regularizeThreeLin :
    ComputableInPolyTime regularizeThreeLin (encCSP encBool encNat) (encCSP encBool encNat) :=
  computableInPolyTime_padToFiveRegular.comp computableInPolyTime_expanderRegularize

/-! #### Stage 2 regularity, length, completeness, and soundness -/

private theorem h5Fallback_regular : h5Fallback ≠ [] ∧ IsRegularThreeLin 5 h5Fallback := by
  have hlen : h5Fallback.length = 35 := h5Block_length _ _
  refine ⟨by intro h; simp [h] at hlen, ?_, ?_, ?_⟩
  · -- Scopes of length 3 and Nodup:
    intro e he
    simp only [h5Fallback, h5Block, List.mem_flatMap, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, s, hs, rfl⟩ := he
    refine ⟨by simp, ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · split_ifs <;> intro h <;> have := (padVar_inj h).2.2.1 <;> omega
    · split_ifs <;> intro h <;> have := (padVar_inj h).2.2.1 <;> omega
    · intro h; have := (padVar_inj h).2.2.1; omega
  · -- Every occurring variable has exact count 5!
    intro v hv
    simp only [h5Fallback, h5Block, CSP.vars, List.mem_flatMap, List.mem_map, List.mem_range] at hv
    obtain ⟨_, ⟨i, hi, s, hs, rfl⟩, hmem⟩ := hv
    have hcnt (col j : ℕ) (hcol : col < 3) (hj : j < 7) :
        h5Fallback.vars.count (padVar 0 0 col j) = 5 := by
      have h1 : h5Fallback.vars = (List.range 7).flatMap fun a =>
          (List.range 5).flatMap fun b =>
            [padVar 0 0 0 a, padVar 0 0 1 ((a + b) % 7), padVar 0 0 2 ((a + 2 * b) % 7)] := by
        unfold h5Fallback h5Block CSP.vars
        rw [List.flatMap_assoc]
        refine List.flatMap_congr fun a _ => ?_
        rw [List.flatMap_map]
        refine List.flatMap_congr fun b _ => ?_
        by_cases ha0 : a = 0 <;> simp [ha0]
      rw [h1, count_flatMap]
      have hmap : ((List.range 7).map fun a =>
          ((List.range 5).flatMap fun b =>
            [padVar 0 0 0 a, padVar 0 0 1 ((a + b) % 7),
              padVar 0 0 2 ((a + 2 * b) % 7)]).count (padVar 0 0 col j)) =
          (List.range 7).map fun a => ((List.range 5).map fun b =>
            (if col = 0 ∧ a = j then 1 else 0) +
            (if col = 1 ∧ (a + b) % 7 = j then 1 else 0) +
            (if col = 2 ∧ (a + 2 * b) % 7 = j then 1 else 0)).sum := by
        refine List.map_congr_left fun a ha => ?_
        rw [count_flatMap]; congr 1
        refine List.map_congr_left fun b hb => ?_
        simp only [List.count_cons, List.count_nil, beq_iff_eq, Nat.zero_add]
        have hEq (c' k' : ℕ) : (padVar 0 0 c' k' = padVar 0 0 col j) ↔ (col = c' ∧ k' = j) :=
          ⟨fun h => let ⟨_, _, hc, hk⟩ := padVar_inj h; ⟨hc.symm, hk⟩,
           fun ⟨hc, hk⟩ => by rw [hc, hk]⟩
        simp only [hEq]; omega
      rw [hmap]
      interval_cases col <;> interval_cases j <;> decide
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · split_ifs
      · exact hcnt 0 0 (by omega) (by omega)
      · exact hcnt 0 i (by omega) hi
    · exact hcnt 1 _ (by omega) (Nat.mod_lt _ (by omega))
    · exact hcnt 2 _ (by omega) (Nat.mod_lt _ (by omega))
  · -- Pairwise intersection ≤ 1!
    intro a b hab
    have ha35 : a.1 < 35 := by simpa [h5Fallback] using a.2
    have hb35 : b.1 < 35 := by simpa [h5Fallback] using b.2
    have hget (k : ℕ) (hk : k < h5Fallback.length) :
        h5Fallback[k]'hk = ⟨false, [padVar 0 0 0 (k / 5),
          padVar 0 0 1 ((k / 5 + k % 5) % 7), padVar 0 0 2 ((k / 5 + 2 * (k % 5)) % 7)]⟩ := by
      have hk35 : k < 35 := by simpa [h5Fallback] using hk
      have hgen (m : ℕ) (f : ℕ → ℕ → Constraint Bool ℕ) (j : ℕ) (hj : j < m * 5) :
          ((List.range m).flatMap fun i => (List.range 5).map fun s => f i s)[j]'(by
            simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
              List.sum_replicate, smul_eq_mul]
            exact hj) = f (j / 5) (j % 5) := by
        induction m generalizing j with
        | zero => omega
        | succ m ih =>
          have hlist : ((List.range (m + 1)).flatMap fun i => (List.range 5).map fun s => f i s) =
              ((List.range m).flatMap fun i => (List.range 5).map fun s => f i s) ++
                (List.range 5).map fun s => f m s := by
            rw [List.range_succ (n := m), List.flatMap_append, List.flatMap_singleton]
          rw [List.getElem_of_eq hlist]
          by_cases hjm : j < m * 5
          · rw [List.getElem_append_left (by
              simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
                List.sum_replicate, smul_eq_mul]
              exact hjm)]
            exact ih j hjm
          · rw [List.getElem_append_right (by simp [List.length_flatMap]; omega)]
            simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
              List.sum_replicate, smul_eq_mul, List.getElem_map, List.getElem_range]
            have hq : j / 5 = m := by omega
            have hr : j % 5 = j - m * 5 := by omega
            rw [hq, hr]
      have h1 := hgen 7 (fun i s => ⟨false, [if i == 0 then padVar 0 0 0 0 else padVar 0 0 0 i,
        padVar 0 0 1 ((i + s) % 7), padVar 0 0 2 ((i + 2 * s) % 7)]⟩) k (by omega)
      have h1' : h5Fallback[k]'hk =
          ⟨false, [if k / 5 == 0 then padVar 0 0 0 0 else padVar 0 0 0 (k / 5),
            padVar 0 0 1 ((k / 5 + k % 5) % 7), padVar 0 0 2 ((k / 5 + 2 * (k % 5)) % 7)]⟩ := h1
      rw [h1']
      by_cases h0 : k / 5 = 0 <;> simp [h0]
    simp only [List.get_eq_getElem, hget a.1 a.2, hget b.1 b.2]
    set i₁ := a.1 / 5; set s₁ := a.1 % 5
    set i₂ := b.1 / 5; set s₂ := b.1 % 5
    have hne : ¬ (i₁ = i₂ ∧ s₁ = s₂) := fun ⟨h1, h2⟩ => hab (Fin.ext (by omega))
    have hto (x y z : ℕ) : ([x, y, z] : List ℕ).toFinset = {x, y, z} := by ext v; simp
    rw [hto, hto]
    have hsub1 (w : ℕ) (h : ∀ v ∈ ({padVar 0 0 0 i₁, padVar 0 0 1 ((i₁ + s₁) % 7),
        padVar 0 0 2 ((i₁ + 2 * s₁) % 7)} : Finset ℕ) ∩
        {padVar 0 0 0 i₂, padVar 0 0 1 ((i₂ + s₂) % 7),
        padVar 0 0 2 ((i₂ + 2 * s₂) % 7)}, v = w) :
        (({padVar 0 0 0 i₁, padVar 0 0 1 ((i₁ + s₁) % 7),
        padVar 0 0 2 ((i₁ + 2 * s₁) % 7)} : Finset ℕ) ∩
        {padVar 0 0 0 i₂, padVar 0 0 1 ((i₂ + s₂) % 7),
        padVar 0 0 2 ((i₂ + 2 * s₂) % 7)}).card ≤ 1 :=
      (Finset.card_le_card fun v hv => Finset.mem_singleton.2 (h v hv)).trans (by simp)
    by_cases h0 : i₁ = i₂
    · apply hsub1 (padVar 0 0 0 i₁); intro v hv
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv.1 with rfl | rfl | rfl <;> rcases hv.2 with h | h | h
      · rfl
      · have := (padVar_inj h).2.2.1; omega
      · have := (padVar_inj h).2.2.1; omega
      · have := (padVar_inj h).2.2.1; omega
      · have := (padVar_inj h).2.2.2; exact absurd ⟨h0, by omega⟩ hne
      · have := (padVar_inj h).2.2.1; omega
      · have := (padVar_inj h).2.2.1; omega
      · have := (padVar_inj h).2.2.1; omega
      · have := (padVar_inj h).2.2.2; exact absurd ⟨h0, by omega⟩ hne
    · by_cases h1 : (i₁ + s₁) % 7 = (i₂ + s₂) % 7
      · apply hsub1 (padVar 0 0 1 ((i₁ + s₁) % 7)); intro v hv
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.1 with rfl | rfl | rfl <;> rcases hv.2 with h | h | h
        · exact absurd (padVar_inj h).2.2.2 h0
        · have := (padVar_inj h).2.2.1; omega
        · have := (padVar_inj h).2.2.1; omega
        · have := (padVar_inj h).2.2.1; omega
        · rfl
        · have := (padVar_inj h).2.2.1; omega
        · have := (padVar_inj h).2.2.1; omega
        · have := (padVar_inj h).2.2.1; omega
        · have := (padVar_inj h).2.2.2; exact absurd ⟨by omega, by omega⟩ hne
      · apply hsub1 (padVar 0 0 2 ((i₁ + 2 * s₁) % 7)); intro v hv
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv.1 with rfl | rfl | rfl <;> rcases hv.2 with h | h | h
        · exact absurd (padVar_inj h).2.2.2 h0
        · have := (padVar_inj h).2.2.1; omega
        · have := (padVar_inj h).2.2.1; omega
        · have := (padVar_inj h).2.2.1; omega
        · exact absurd (padVar_inj h).2.2.2 h1
        · have := (padVar_inj h).2.2.1; omega
        · have := (padVar_inj h).2.2.1; omega
        · have := (padVar_inj h).2.2.1; omega
        · rfl

/-- If `F` has 3 distinct variables per equation, degree `≤ 4`, and pairwise intersection `≤ 1`,
then `padToFiveRegular F` is nonempty and `5`-regular (`IsRegularThreeLin 5`). -/
theorem isRegularThreeLin_padToFiveRegular {F : CSP Bool ℕ}
    (h3 : ∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup)
    (hdeg : ∀ w, F.vars.count w ≤ 4)
    (hinter : ∀ i j : Fin F.length, i ≠ j →
      ((F.get i).scope.toFinset ∩ (F.get j).scope.toFinset).card ≤ 1) :
    padToFiveRegular F ≠ [] ∧ IsRegularThreeLin 5 (padToFiveRegular F) := by
  by_cases hnil : F.isEmpty = true
  · simp only [padToFiveRegular, hnil, ↓reduceIte]; exact h5Fallback_regular
  · have hne : F ≠ [] := by cases F <;> simp_all
    simp only [padToFiveRegular, hnil, Bool.false_eq_true, ↓reduceIte]
    set copies := (List.range 5).flatMap fun c => F.relabel fun w => copyVar c w
    set pads := F.distinctVars.flatMap fun w =>
      (List.range (5 - F.vars.count w)).flatMap fun r =>
        h5Block (fun c => copyVar c w) (fun col i => padVar w r col i)
    have hcopies_len : copies.length = 5 * F.length := by
      simp [copies, List.length_flatMap, CSP.relabel, List.map_const']; omega
    have hne_out : copies ++ pads ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_append, hcopies_len, List.length_nil] at this
      have hpos : 0 < F.length := List.length_pos_of_ne_nil hne
      omega
    refine ⟨hne_out, ?_, ?_, ?_⟩
    · -- 1. Every equation has 3 distinct variables.
      intro e he
      rw [List.mem_append] at he
      rcases he with he | he
      · simp only [copies, List.mem_flatMap, List.mem_range, CSP.relabel, List.mem_map] at he
        obtain ⟨c, _, e₀, he₀, rfl⟩ := he
        obtain ⟨hlen, hnod⟩ := h3 e₀ he₀
        refine ⟨by simp [Constraint.relabel, hlen], ?_⟩
        exact hnod.map fun _ _ h => (copyVar_inj h).2
      · simp only [pads, List.mem_flatMap, List.mem_range] at he
        obtain ⟨w, _, r, _, he⟩ := he
        exact h5Block_scopes (fun _ _ _ _ => copyVar_ne_padVar _ _ _ _ _ _)
          (fun _ _ _ _ _ _ _ _ h => ⟨(padVar_inj h).2.2.1, (padVar_inj h).2.2.2⟩) e he
    · -- 2. Every occurring variable appears exactly 5 times.
      have hsum_single {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
          (g : α → ℕ) (a₀ : α) (ha₀ : a₀ ∈ l) (hzero : ∀ a ∈ l, a ≠ a₀ → g a = 0) :
          (l.map g).sum = g a₀ := by
        induction l with
        | nil => cases ha₀
        | cons a t ih =>
          rw [List.nodup_cons] at hl
          simp only [List.map_cons, List.sum_cons]
          by_cases ha : a = a₀
          · subst ha
            have htail : (t.map g).sum = 0 := by
              rw [List.sum_eq_zero_iff]; intro n hn; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
              exact hzero b (List.mem_cons_of_mem _ hb) fun h => hl.1 (h ▸ hb)
            omega
          · rw [hzero a (List.mem_cons_self ..) ha, Nat.zero_add]
            exact ih hl.2 (by simpa [Ne.symm ha] using ha₀)
              fun b hb => hzero b (List.mem_cons_of_mem _ hb)
      intro x hx
      have hvars_eq : CSP.vars (copies ++ pads) = CSP.vars copies ++ CSP.vars pads := by
        simp [CSP.vars, List.flatMap_append]
      rw [hvars_eq, List.count_append]
      rw [hvars_eq, List.mem_append] at hx
      -- Dispatch on whether `x = copyVar c w` or `x = padVar w r col i`!
      have hmem_cases : (∃ c < 5, ∃ w ∈ F.distinctVars, x = copyVar c w) ∨
          (∃ w ∈ F.distinctVars, ∃ r < 5 - F.vars.count w, ∃ col < 3, ∃ j < 7,
            ¬ (col = 0 ∧ j = 0) ∧ x = padVar w r col j) := by
        rcases hx with hx | hx
        · simp only [copies, vars_flatMap, List.mem_flatMap, List.mem_range, CSP.vars_relabel,
            List.mem_map] at hx
          obtain ⟨c, hc, w, hw, rfl⟩ := hx
          exact Or.inl ⟨c, hc, w, CSP.mem_distinctVars.2 hw, rfl⟩
        · simp only [pads, vars_flatMap, List.mem_flatMap, List.mem_range] at hx
          obtain ⟨w, hw, r, hr, hx'⟩ := hx
          simp only [h5Block, CSP.vars, List.mem_flatMap, List.mem_map, List.mem_range] at hx'
          obtain ⟨_, ⟨i, hi, s, hs, rfl⟩, hm⟩ := hx'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · by_cases hi0 : i = 0
            · subst hi0; left; exact ⟨s, hs, w, hw, by simp⟩
            · right; exact ⟨w, hw, r, hr, 0, by omega, i, hi, by omega, by simp [hi0]⟩
          · right; exact ⟨w, hw, r, hr, 1, by omega, (i + s) % 7, Nat.mod_lt _ (by omega),
              by omega, rfl⟩
          · right; exact ⟨w, hw, r, hr, 2, by omega, (i + 2 * s) % 7, Nat.mod_lt _ (by omega),
              by omega, rfl⟩
      rcases hmem_cases with ⟨c, hc, w, hw, rfl⟩ | ⟨w, hw, r, hr, col, hcol, j, hj, hne00, rfl⟩
      · -- `x = copyVar c w`: count in `copies` is `F.vars.count w`, in `pads` is
        -- `5 - F.vars.count w`.
        have hc1 : (CSP.vars copies).count (copyVar c w) = F.vars.count w := by
          simp only [copies, vars_flatMap, count_flatMap, CSP.vars_relabel]
          rw [hsum_single (List.range 5) List.nodup_range _ c (List.mem_range.2 hc) (by
            intro c' _ hne
            rw [List.count_eq_zero]; intro hm
            obtain ⟨w', _, heq⟩ := List.mem_map.1 hm
            exact hne (copyVar_inj heq).1)]
          rw [List.count_map_of_injective _ _ fun _ _ h => (copyVar_inj h).2]
        have hc2 : (CSP.vars pads).count (copyVar c w) = 5 - F.vars.count w := by
          simp only [pads, vars_flatMap, count_flatMap]
          rw [hsum_single F.distinctVars (distinctVars_nodup F) _ w hw (by
            intro w' _ hne
            rw [List.sum_eq_zero_iff]; intro n hn; obtain ⟨r, _, rfl⟩ := List.mem_map.1 hn
            exact h5Block_count_zero (fun s _ h => hne (copyVar_inj h).2)
              (fun _ _ _ _ => (copyVar_ne_padVar _ _ _ _ _ _).symm))]
          have hconst : ((List.range (5 - F.vars.count w)).map fun r =>
              (h5Block (fun c' => copyVar c' w) (fun col i => padVar w r col i)).vars.count
                (copyVar c w)) = (List.range (5 - F.vars.count w)).map fun _ => 1 :=
            List.map_congr_left fun r _ =>
              h5Block_count_port (fun _ _ _ _ h => (copyVar_inj h).1)
                (fun _ _ _ _ => copyVar_ne_padVar _ _ _ _ _ _) hc
          rw [hconst, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range, mul_one]
        have hle := hdeg w
        omega
      · -- `x = padVar w r col j`: count in `copies` is `0`, count in `pads` is `5`!
        have hc1 : (CSP.vars copies).count (padVar w r col j) = 0 := by
          rw [List.count_eq_zero]; intro hm
          simp only [copies, vars_flatMap, List.mem_flatMap, CSP.vars_relabel, List.mem_map] at hm
          obtain ⟨_, _, _, _, heq⟩ := hm
          exact copyVar_ne_padVar _ _ _ _ _ _ heq
        have hc2 : (CSP.vars pads).count (padVar w r col j) = 5 := by
          simp only [pads, vars_flatMap, count_flatMap]
          rw [hsum_single F.distinctVars (distinctVars_nodup F) _ w hw (by
            intro w' _ hne
            rw [List.sum_eq_zero_iff]; intro n hn; obtain ⟨r', _, rfl⟩ := List.mem_map.1 hn
            exact h5Block_count_zero (fun _ _ => copyVar_ne_padVar _ _ _ _ _ _)
              (fun _ _ _ _ h => hne (padVar_inj h).1))]
          rw [hsum_single (List.range (5 - F.vars.count w)) List.nodup_range _ r
            (List.mem_range.2 hr) (by
              intro r' _ hne
              exact h5Block_count_zero (fun _ _ => copyVar_ne_padVar _ _ _ _ _ _)
                (fun _ _ _ _ h => hne (padVar_inj h).2.1))]
          exact h5Block_count_fresh (fun _ _ _ _ => copyVar_ne_padVar _ _ _ _ _ _)
            (fun _ _ _ _ _ _ _ _ h => ⟨(padVar_inj h).2.2.1, (padVar_inj h).2.2.2⟩)
            hcol hj hne00
        omega
    · -- 3. Pairwise intersection ≤ 1!
      -- Tag each equation with `(0, c, i)` (for copies) or `(1, w, r, idx)` (for pads).
      let tagList : List (Constraint Bool ℕ × (ℕ × ℕ × ℕ × ℕ)) :=
        ((List.range 5).flatMap fun c =>
          (F.relabel fun w => copyVar c w).zipIdx.map fun p => (p.1, (0, c, p.2, 0))) ++
        (F.distinctVars.flatMap fun w =>
          (List.range (5 - F.vars.count w)).flatMap fun r =>
            (h5Block (fun c => copyVar c w) (fun col i => padVar w r col i)).zipIdx.map
              fun p => (p.1, (1, w, r, p.2)))
      have hzip_fst {α : Type} (l : List α) : l.zipIdx.map Prod.fst = l := by
        have : ∀ (l : List α) (n : ℕ), (l.zipIdx n).map Prod.fst = l := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a t ih => intro n; simp [List.zipIdx_cons, ih]
        exact this l 0
      have hmap_fst : tagList.map Prod.fst = copies ++ pads := by
        simp [tagList, copies, pads, List.map_append, List.map_flatMap, List.map_map,
          Function.comp_def, hzip_fst]
      have hnod_snd : (tagList.map Prod.snd).Nodup := by
        simp only [tagList, List.map_append, List.map_flatMap, List.map_map, Function.comp_def]
        rw [List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_flatMap]
          refine ⟨fun c _ => ?_, List.nodup_range.imp fun {c₁ c₂} hne x h1 h2 => by
            simp only [List.mem_map] at h1 h2
            obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
            exact hne (congrArg (fun p => p.2.1) heq).symm⟩
          rw [List.nodup_map_iff_inj_on (nodup_zipIdx _)]
          intro ⟨a₁, i₁⟩ h1 ⟨a₂, i₂⟩ h2 heq
          have hi : i₁ = i₂ := congrArg (fun p => p.2.2.1) heq
          subst hi
          obtain ⟨_, rfl⟩ := mem_zipIdx_iff.1 h1; obtain ⟨_, rfl⟩ := mem_zipIdx_iff.1 h2; rfl
        · rw [List.nodup_flatMap]
          refine ⟨fun w _ => ?_, (distinctVars_nodup F).imp fun {w₁ w₂} hne x h1 h2 => by
            simp only [List.mem_flatMap, List.mem_map] at h1 h2
            obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, heq⟩ := h2
            exact hne (congrArg (fun p => p.2.1) heq).symm⟩
          rw [List.nodup_flatMap]
          refine ⟨fun r _ => ?_, List.nodup_range.imp fun {r₁ r₂} hne x h1 h2 => by
            simp only [List.mem_map] at h1 h2
            obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
            exact hne (congrArg (fun p => p.2.2.1) heq).symm⟩
          rw [List.nodup_map_iff_inj_on (nodup_zipIdx _)]
          intro ⟨a₁, i₁⟩ h1 ⟨a₂, i₂⟩ h2 heq
          have hi : i₁ = i₂ := congrArg (fun p => p.2.2.2) heq
          subst hi
          obtain ⟨_, rfl⟩ := mem_zipIdx_iff.1 h1; obtain ⟨_, rfl⟩ := mem_zipIdx_iff.1 h2; rfl
        · intro x hx1 y hy1 hxy; subst hxy
          simp only [List.mem_flatMap, List.mem_map] at hx1 hy1
          obtain ⟨_, _, _, _, rfl⟩ := hx1; obtain ⟨_, _, _, _, _, _, heq⟩ := hy1
          cases congrArg Prod.fst heq
      -- Every pad equation has AT MOST ONE `copyVar` (tag-0) variable!
      have hpad_copy_le1 (e : Constraint Bool ℕ) (w r idx : ℕ)
          (hm : (e, (1, w, r, idx)) ∈ tagList) :
          (e.scope.toFinset.filter fun x => (Nat.unpair x).1 = 0).card ≤ 1 := by
        simp only [tagList, List.mem_append, List.mem_flatMap, List.mem_map] at hm
        rcases hm with ⟨_, _, _, _, h⟩ | ⟨w', _, r', _, ⟨c', k'⟩, hk', heq⟩
        · cases congrArg (fun x => x.2.1) h
        · obtain ⟨rfl, -⟩ := Prod.mk.inj heq
          have hcm : c' ∈ h5Block (fun c => copyVar c w') (fun col i => padVar w' r' col i) :=
            (mem_zipIdx_iff.1 hk').2 ▸ List.getElem_mem (mem_zipIdx_iff.1 hk').1
          simp only [h5Block, List.mem_flatMap, List.mem_map, List.mem_range] at hcm
          obtain ⟨i, _, s, _, rfl⟩ := hcm
          by_cases hi0 : i = 0 <;>
            simp [hi0, copyVar, padVar, Finset.filter_insert, Finset.filter_singleton]
      intro a b hab
      have hlen : tagList.length = (copies ++ pads).length := by rw [← hmap_fst, List.length_map]
      set p₁ := tagList[a.1]'(hlen.symm ▸ a.2)
      set p₂ := tagList[b.1]'(hlen.symm ▸ b.2)
      have he1 : (copies ++ pads).get a = p₁.1 := by
        have := List.getElem_map (f := Prod.fst) (l := tagList) (i := a.1)
          (h := by rw [List.length_map, hlen]; exact a.2)
        simpa [hmap_fst] using this
      have he2 : (copies ++ pads).get b = p₂.1 := by
        have := List.getElem_map (f := Prod.fst) (l := tagList) (i := b.1)
          (h := by rw [List.length_map, hlen]; exact b.2)
        simpa [hmap_fst] using this
      rw [he1, he2]
      have hp1 : p₁ ∈ tagList := List.getElem_mem _
      have hp2 : p₂ ∈ tagList := List.getElem_mem _
      have htag_ne : p₁.2 ≠ p₂.2 := by
        intro h
        have hinj := List.nodup_iff_injective_getElem.1 hnod_snd
        have hidx : (⟨a.1, by rw [List.length_map, hlen]; exact a.2⟩ :
            Fin (tagList.map Prod.snd).length) =
            ⟨b.1, by rw [List.length_map, hlen]; exact b.2⟩ := hinj (by simpa [p₁, p₂] using h)
        exact hab (Fin.ext (Fin.mk.inj hidx))
      rcases p₁ with ⟨e₁, ⟨s₁, a₁, b₁, d₁⟩⟩
      rcases p₂ with ⟨e₂, ⟨s₂, a₂, b₂, d₂⟩⟩
      -- Dispatch on `(s₁, s₂) ∈ {0, 1}²`!
      have hmem_s (e : Constraint Bool ℕ) (sec x y z : ℕ) (hm : (e, (sec, x, y, z)) ∈ tagList) :
          sec = 0 ∨ sec = 1 := by
        simp only [tagList, List.mem_append, List.mem_flatMap, List.mem_map] at hm
        rcases hm with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩
        · left; exact (congrArg (fun p => p.2.1) h).symm
        · right; exact (congrArg (fun p => p.2.1) h).symm
      rcases hmem_s _ _ _ _ _ hp1 with rfl | rfl <;> rcases hmem_s _ _ _ _ _ hp2 with rfl | rfl
      · -- Both in `copies`: different copies (disjoint) or same copy (relabel preserves `hinter`).
        simp only [tagList, List.mem_append, List.mem_flatMap, List.mem_map] at hp1 hp2
        rcases hp1 with ⟨c₁, _, ⟨e₁', i₁⟩, hi1, heq1⟩ | ⟨_, _, _, _, _, _, h⟩
        · rcases hp2 with ⟨c₂, _, ⟨e₂', i₂⟩, hi2, heq2⟩ | ⟨_, _, _, _, _, _, h⟩
          · obtain ⟨rfl, h1⟩ := Prod.mk.inj heq1
            obtain ⟨rfl, h2⟩ := Prod.mk.inj heq2
            obtain ⟨-, rfl, rfl, rfl⟩ : 0 = 0 ∧ c₁ = a₁ ∧ i₁ = b₁ ∧ 0 = d₁ := by
              simpa [Prod.mk.injEq] using h1
            obtain ⟨-, rfl, rfl, rfl⟩ : 0 = 0 ∧ c₂ = a₂ ∧ i₂ = b₂ ∧ 0 = d₂ := by
              simpa [Prod.mk.injEq] using h2
            obtain ⟨hl1, he1'⟩ := mem_zipIdx_iff.1 hi1
            obtain ⟨hl2, he2'⟩ := mem_zipIdx_iff.1 hi2
            have hl1' : i₁ < F.length := by simpa [CSP.relabel] using hl1
            have hl2' : i₂ < F.length := by simpa [CSP.relabel] using hl2
            have he1_eq : e₁' = (F.get ⟨i₁, hl1'⟩).relabel (copyVar c₁) := by
              rw [← he1']; simp [CSP.relabel]
            have he2_eq : e₂' = (F.get ⟨i₂, hl2'⟩).relabel (copyVar c₂) := by
              rw [← he2']; simp [CSP.relabel]
            rw [he1_eq, he2_eq]
            by_cases hc : c₁ = c₂
            · subst hc
              have hi_ne : (⟨i₁, hl1'⟩ : Fin F.length) ≠ ⟨i₂, hl2'⟩ := fun h => by
                have := Fin.mk.inj h; exact htag_ne (by simp [this])
              have hcard := hinter ⟨i₁, hl1'⟩ ⟨i₂, hl2'⟩ hi_ne
              have himg : ((F.get ⟨i₁, hl1'⟩).relabel (copyVar c₁)).scope.toFinset ∩
                  ((F.get ⟨i₂, hl2'⟩).relabel (copyVar c₁)).scope.toFinset =
                  ((F.get ⟨i₁, hl1'⟩).scope.toFinset ∩ (F.get ⟨i₂, hl2'⟩).scope.toFinset).image
                    (copyVar c₁) := by
                ext v
                simp only [Constraint.relabel, Finset.mem_inter, Finset.mem_image,
                  List.mem_toFinset, List.mem_map]
                constructor
                · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
                  have hxy := (copyVar_inj hyx).2
                  exact ⟨x, ⟨hx, hxy ▸ hy⟩, rfl⟩
                · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
                  exact ⟨⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
              rw [himg, Finset.card_image_of_injective _ fun _ _ h => (copyVar_inj h).2]
              exact hcard
            · have hemp : ((F.get ⟨i₁, hl1'⟩).relabel (copyVar c₁)).scope.toFinset ∩
                  ((F.get ⟨i₂, hl2'⟩).relabel (copyVar c₂)).scope.toFinset = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
                simp only [Constraint.relabel, Finset.mem_inter, List.mem_toFinset,
                  List.mem_map] at hv
                obtain ⟨⟨_, _, rfl⟩, ⟨_, _, heq⟩⟩ := hv
                exact hc (copyVar_inj heq).1.symm
              rw [hemp]; simp
          · cases congrArg (fun p => p.2.1) h
        · cases congrArg (fun p => p.2.1) h
      · -- `e₁` in `copies` (only tag-0 vars!), `e₂` in `pads` (`≤ 1` tag-0 var!):
        have hsub : e₁.scope.toFinset ∩ e₂.scope.toFinset ⊆
            e₂.scope.toFinset.filter fun x => (Nat.unpair x).1 = 0 := by
          intro x hx
          refine Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hx).2, ?_⟩
          have hx1 := List.mem_toFinset.1 (Finset.mem_inter.1 hx).1
          simp only [tagList, List.mem_append, List.mem_flatMap, List.mem_map] at hp1
          rcases hp1 with ⟨c₁, _, ⟨e₁', i₁⟩, hi1, heq1⟩ | ⟨_, _, _, _, _, _, h⟩
          · obtain ⟨rfl, -⟩ := Prod.mk.inj heq1
            have hm := (mem_zipIdx_iff.1 hi1).2 ▸ List.getElem_mem (mem_zipIdx_iff.1 hi1).1
            simp only [CSP.relabel, List.mem_map] at hm
            obtain ⟨e₀, _, rfl⟩ := hm
            simp only [Constraint.relabel, List.mem_map] at hx1
            obtain ⟨_, _, rfl⟩ := hx1
            simp [copyVar]
          · cases congrArg (fun p => p.2.1) h
        exact (Finset.card_le_card hsub).trans (hpad_copy_le1 e₂ a₂ b₂ d₂ hp2)
      · -- `e₁` in `pads`, `e₂` in `copies`: symmetric!
        have hsub : e₁.scope.toFinset ∩ e₂.scope.toFinset ⊆
            e₁.scope.toFinset.filter fun x => (Nat.unpair x).1 = 0 := by
          intro x hx
          refine Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hx).1, ?_⟩
          have hx2 := List.mem_toFinset.1 (Finset.mem_inter.1 hx).2
          simp only [tagList, List.mem_append, List.mem_flatMap, List.mem_map] at hp2
          rcases hp2 with ⟨c₂, _, ⟨e₂', i₂⟩, hi2, heq2⟩ | ⟨_, _, _, _, _, _, h⟩
          · obtain ⟨rfl, -⟩ := Prod.mk.inj heq2
            have hm := (mem_zipIdx_iff.1 hi2).2 ▸ List.getElem_mem (mem_zipIdx_iff.1 hi2).1
            simp only [CSP.relabel, List.mem_map] at hm
            obtain ⟨e₀, _, rfl⟩ := hm
            simp only [Constraint.relabel, List.mem_map] at hx2
            obtain ⟨_, _, rfl⟩ := hx2
            simp [copyVar]
          · cases congrArg (fun p => p.2.1) h
        exact (Finset.card_le_card hsub).trans (hpad_copy_le1 e₁ a₁ b₁ d₁ hp1)
      · -- Both in `pads`: either same `(w, r)` block (`h5Block_inter_le_one`) or different `(w, r)`
        -- (disjoint fresh `padVar`s, so every shared var has tag `0` → `≤ 1`!).
        by_cases hsame : a₁ = a₂ ∧ b₁ = b₂
        · obtain ⟨rfl, rfl⟩ := hsame
          simp only [tagList, List.mem_append, List.mem_flatMap, List.mem_map] at hp1 hp2
          rcases hp1 with ⟨_, _, _, _, h⟩ | ⟨w₁, _, r₁, _, ⟨c₁, k₁⟩, hk1, heq1⟩
          · cases congrArg (fun p => p.2.1) h
          · rcases hp2 with ⟨_, _, _, _, h⟩ | ⟨w₂, _, r₂, _, ⟨c₂, k₂⟩, hk2, heq2⟩
            · cases congrArg (fun p => p.2.1) h
            · obtain ⟨rfl, h1⟩ := Prod.mk.inj heq1
              obtain ⟨rfl, h2⟩ := Prod.mk.inj heq2
              obtain ⟨-, hw1, hr1, hk1'⟩ : 1 = 1 ∧ w₁ = a₁ ∧ r₁ = b₁ ∧ k₁ = d₁ := by
                simpa [Prod.mk.injEq] using h1
              obtain ⟨-, hw2, hr2, hk2'⟩ : 1 = 1 ∧ w₂ = a₁ ∧ r₂ = b₁ ∧ k₂ = d₂ := by
                simpa [Prod.mk.injEq] using h2
              rw [hw1, hr1, hk1'] at hk1
              rw [hw2, hr2, hk2'] at hk2
              obtain ⟨hl1, rfl⟩ := mem_zipIdx_iff.1 hk1
              obtain ⟨hl2, rfl⟩ := mem_zipIdx_iff.1 hk2
              have hne_k : (⟨d₁, hl1⟩ : Fin _) ≠ ⟨d₂, hl2⟩ := fun h => by
                have := Fin.mk.inj h; exact htag_ne (by simp [this])
              exact h5Block_inter_le_one (fun _ _ _ _ h => (copyVar_inj h).1)
                (fun _ _ _ _ => copyVar_ne_padVar _ _ _ _ _ _)
                (fun _ _ _ _ _ _ _ _ h => ⟨(padVar_inj h).2.2.1, (padVar_inj h).2.2.2⟩)
                ⟨d₁, hl1⟩ ⟨d₂, hl2⟩ hne_k
        · -- Different `(w, r)` blocks: no shared `padVar`, so every shared var has tag `0`!
          have hsub : e₁.scope.toFinset ∩ e₂.scope.toFinset ⊆
              e₁.scope.toFinset.filter fun x => (Nat.unpair x).1 = 0 := by
            intro x hx
            refine Finset.mem_filter.2 ⟨(Finset.mem_inter.1 hx).1, ?_⟩
            by_contra hne0
            have hx1 := List.mem_toFinset.1 (Finset.mem_inter.1 hx).1
            have hx2 := List.mem_toFinset.1 (Finset.mem_inter.1 hx).2
            have hpad_wr (e : Constraint Bool ℕ) (w r idx : ℕ)
                (hm : (e, (1, w, r, idx)) ∈ tagList) (hx' : x ∈ e.scope) :
                (Nat.unpair (Nat.unpair x).2).1 = w ∧
                  (Nat.unpair (Nat.unpair (Nat.unpair x).2).2).1 = r := by
              simp only [tagList, List.mem_append, List.mem_flatMap, List.mem_map] at hm
              rcases hm with ⟨_, _, _, _, h⟩ | ⟨w', _, r', _, ⟨c', k'⟩, hk', heq⟩
              · cases congrArg (fun p => p.2.1) h
              · obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
                obtain ⟨-, rfl, rfl, -⟩ : 1 = 1 ∧ w' = w ∧ r' = r ∧ k' = idx := by
                  simpa [Prod.mk.injEq] using h2
                have hcm := (mem_zipIdx_iff.1 hk').2 ▸ List.getElem_mem (mem_zipIdx_iff.1 hk').1
                simp only [h5Block, List.mem_flatMap, List.mem_map, List.mem_range] at hcm
                obtain ⟨i, _, s, _, rfl⟩ := hcm
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
                rcases hx' with rfl | rfl | rfl
                · split_ifs at hne0 ⊢
                  · simp [copyVar] at hne0
                  · simp [padVar]
                · simp [padVar]
                · simp [padVar]
            have h1 := hpad_wr e₁ a₁ b₁ d₁ hp1 hx1
            have h2 := hpad_wr e₂ a₂ b₂ d₂ hp2 hx2
            exact hsame ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
          exact (Finset.card_le_card hsub).trans (hpad_copy_le1 e₁ a₁ b₁ d₁ hp1)

private theorem length_padToFiveRegular_bounds {F : CSP Bool ℕ} (hne : F ≠ [])
    (h3 : ∀ e ∈ F, e.scope.length = 3) :
    5 * F.length ≤ (padToFiveRegular F).length ∧
      (padToFiveRegular F).length ≤ 425 * F.length := by
  have hne_b : F.isEmpty = false := by cases F <;> simp_all
  simp only [padToFiveRegular, hne_b, Bool.false_eq_true, ↓reduceIte, List.length_append]
  have h1 : ((List.range 5).flatMap fun c => F.relabel fun w => copyVar c w).length =
    5 * F.length := by
    simp [List.length_flatMap, CSP.relabel, List.map_const']; omega
  have h2 : (F.distinctVars.flatMap fun w =>
      (List.range (5 - F.vars.count w)).flatMap fun r =>
        h5Block (fun c => copyVar c w) (fun col i => padVar w r col i)).length ≤
      F.distinctVars.length * (4 * 35) := by
    rw [List.length_flatMap]
    have hsum_le {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
        (l.map f).sum ≤ (l.map g).sum := by
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (h a (List.mem_cons_self ..))
          (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
    calc _ ≤ (F.distinctVars.map fun _ => 4 * 35).sum :=
            hsum_le F.distinctVars _ _ fun w hw => by
              rw [List.length_flatMap]
              simp only [h5Block_length, List.map_const', List.sum_replicate, smul_eq_mul,
                List.length_range]
              have hpos : 1 ≤ F.vars.count w :=
                List.count_pos_iff.2 (CSP.mem_distinctVars.1 hw)
              omega
      _ = F.distinctVars.length * (4 * 35) := by simp [List.map_const']
  have hdv : F.distinctVars.length ≤ F.vars.length := by
    have hnod := distinctVars_nodup F
    have hsub : F.distinctVars.toFinset = F.vars.toFinset := by
      ext w; simp [CSP.mem_distinctVars]
    calc F.distinctVars.length = F.distinctVars.toFinset.card :=
      (List.toFinset_card_of_nodup hnod).symm
      _ = F.vars.toFinset.card := by rw [hsub]
      _ ≤ F.vars.length := List.toFinset_card_le _
  have hv := vars_length_of_three h3
  omega

private theorem padToFiveRegular_completeness {F : CSP Bool ℕ} (hne : F ≠ []) (σ : ℕ → Bool) :
    ∃ τ : ℕ → Bool,
      (padToFiveRegular F).countP (fun e => !Constraint.eval CSP.paritySem τ e) =
        5 * F.countP (fun e => !Constraint.eval CSP.paritySem σ e) := by
  have hne_b : F.isEmpty = false := by cases F <;> simp_all
  let τ : ℕ → Bool := fun x =>
    let tag := (Nat.unpair x).1
    if tag = 0 then
      σ (Nat.unpair (Nat.unpair x).2).2
    else if tag = 1 then
      let w := (Nat.unpair (Nat.unpair x).2).1
      let col := (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair x).2).2).2).1
      if col = 2 then false else σ w
    else false
  have hτ_copy (c w : ℕ) : τ (copyVar c w) = σ w := by simp [τ, copyVar]
  have hτ_pad (w r col i : ℕ) :
      τ (padVar w r col i) = if col = 2 then false else σ w := by simp [τ, padVar]
  refine ⟨τ, ?_⟩
  simp only [padToFiveRegular, hne_b, Bool.false_eq_true, ↓reduceIte, List.countP_append]
  have h1 : ((List.range 5).flatMap fun c => F.relabel fun w => copyVar c w).countP
      (fun e => !Constraint.eval CSP.paritySem τ e) =
      5 * F.countP (fun e => !Constraint.eval CSP.paritySem σ e) := by
    rw [countP_flatMap]
    have hcopy (c : ℕ) : (F.relabel fun w => copyVar c w).countP
        (fun e => !Constraint.eval CSP.paritySem τ e) =
        F.countP (fun e => !Constraint.eval CSP.paritySem σ e) := by
      unfold CSP.relabel
      rw [List.countP_map]
      refine List.countP_congr fun e _ => ?_
      simp only [Function.comp_apply, Constraint.eval_relabel]
      have : τ ∘ copyVar c = σ := funext fun w => hτ_copy c w
      rw [this]
    simp [hcopy, List.map_const']; omega
  have h2 : (F.distinctVars.flatMap fun w =>
      (List.range (5 - F.vars.count w)).flatMap fun r =>
        h5Block (fun c => copyVar c w) (fun col i => padVar w r col i)).countP
      (fun e => !Constraint.eval CSP.paritySem τ e) = 0 := by
    rw [List.countP_eq_zero]
    intro e he
    simp only [List.mem_flatMap] at he
    obtain ⟨w, _, r, _, he⟩ := he
    refine (List.countP_eq_zero.1 (h5Block_countUnsat_eq_zero (σ := τ) (b := σ w)
      (hp := fun s _ => hτ_copy s w)
      (hf0 := fun i _ => by simp [hτ_pad])
      (hf1 := fun j _ => by simp [hτ_pad])
      (hf2 := fun j _ => by simp [hτ_pad]))) e he
  omega

private theorem padToFiveRegular_soundness {F : CSP Bool ℕ} (hne : F ≠ []) (τ : ℕ → Bool) :
    ∃ σ : ℕ → Bool,
      5 * F.countP (fun e => !Constraint.eval CSP.paritySem σ e) ≤
        (padToFiveRegular F).countP (fun e => !Constraint.eval CSP.paritySem τ e) := by
  have hne_b : F.isEmpty = false := by cases F <;> simp_all
  -- Take `σ := fun w => τ (copyVar c* w)` minimizing unsat over `c ∈ Fin 5`!
  let u (c : Fin 5) : ℕ :=
    F.countP (fun e => !Constraint.eval CSP.paritySem (fun w => τ (copyVar c.1 w)) e)
  obtain ⟨c₀, _, hc₀⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin 5)) u Finset.univ_nonempty
  refine ⟨fun w => τ (copyVar c₀.1 w), ?_⟩
  simp only [padToFiveRegular, hne_b, Bool.false_eq_true, ↓reduceIte, List.countP_append]
  have h1 : ((List.range 5).flatMap fun c => F.relabel fun w => copyVar c w).countP
      (fun e => !Constraint.eval CSP.paritySem τ e) = ∑ c : Fin 5, u c := by
    rw [countP_flatMap, Fin.sum_univ_def]
    exact congrArg List.sum <| List.ext_getElem (by simp) fun k hk1 hk2 => by
      simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, u, CSP.relabel,
        List.countP_map]
      refine List.countP_congr fun e _ => ?_
      simp [Constraint.eval_relabel, Function.comp_def]
  have h2 : 5 * u c₀ ≤ ∑ c : Fin 5, u c := by
    calc 5 * u c₀ = ∑ _c : Fin 5, u c₀ := by simp
      _ ≤ ∑ c : Fin 5, u c := Finset.sum_le_sum fun c _ => hc₀ c (Finset.mem_univ c)
  change 5 * u c₀ ≤ _ + _
  omega

/-! ### Theorem 3.1: NP-Hardness of 5-Regular Linear 3-Lin -/

/-- Explicit absolute soundness constant `s* ∈ (3 / 4, 1)` for Theorem 3.1. -/
noncomputable def regularThreeLinSoundnessConst : ℝ :=
  1 - expSpectralGap / (680 * (1 + 24 * (expDegree : ℝ)))

theorem regularThreeLinSoundnessConst_gt_three_fourths :
    (3 : ℝ) / 4 < regularThreeLinSoundnessConst := by
  unfold regularThreeLinSoundnessConst
  have hgap : expSpectralGap ≤ 1 := expSpectralGap_le_one
  have hD : (2 : ℝ) ≤ (expDegree : ℝ) := by exact_mod_cast two_le_expDegree
  have hden : (4 : ℝ) < 680 * (1 + 24 * (expDegree : ℝ)) := by linarith
  have hdiv : expSpectralGap / (680 * (1 + 24 * (expDegree : ℝ))) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

theorem regularThreeLinSoundnessConst_lt_one :
    regularThreeLinSoundnessConst < 1 := by
  unfold regularThreeLinSoundnessConst
  have hgap : 0 < expSpectralGap := expSpectralGap_pos
  have hden : 0 < 680 * (1 + 24 * (expDegree : ℝ)) := by positivity
  have : 0 < expSpectralGap / (680 * (1 + 24 * (expDegree : ℝ))) := div_pos hgap hden
  linarith

/-- **Theorem 3.1**: There exists an absolute constant `s* ∈ (1 / 2, 1)` such that for every
`ε > 0` with `ε < 1 - s*`, `GapRegularThreeLin 5 (1 - ε) s*` is NP-hard. -/
theorem regularThreeLin_npHard :
    ∃ s_star : ℝ, (1 : ℝ) / 2 < s_star ∧ s_star < 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 - s_star →
        PromiseProblem.NPHard (encCSP encBool encNat)
          (GapRegularThreeLin 5 (1 - ε) s_star) := by
  refine ⟨regularThreeLinSoundnessConst,
    by linarith [regularThreeLinSoundnessConst_gt_three_fourths],
    regularThreeLinSoundnessConst_lt_one, fun ε hε hε_lt => ?_⟩
  have hgap34 : (1 : ℝ) / 2 + 1 / 4 < 1 - ε := by
    linarith [regularThreeLinSoundnessConst_gt_three_fourths]
  have hhard := GapExactThreeLin_npHard hε (by norm_num : (0 : ℝ) < 1 / 4) hgap34
  refine hhard.trans ⟨regularizeThreeLin, computableInPolyTime_regularizeThreeLin,
    fun F hF => ?_, fun F hF => ?_⟩
  · -- YES case: `F ∈ (GapExactThreeLin (1 - ε) (3 / 4)).yes`
    rw [mem_yes_GapExactThreeLin] at hF
    rw [mem_yes_GapRegularThreeLin]
    obtain ⟨h3, hval⟩ := hF
    have hreg := isRegularThreeLin_padToFiveRegular (F := expanderRegularize F)
      (scopes_expanderRegularize h3) (count_vars_expanderRegularize_le_four F)
      (inter_le_one_expanderRegularize F)
    refine ⟨hreg.1, hreg.2, ?_⟩
    by_cases hnil : F = []
    · subst hnil
      -- `expanderRegularize [] = []`, so `regularizeThreeLin [] = h5Fallback`, which is
      -- satisfiable!
      have hmid : expanderRegularize [] = [] := by
        have hlen := (length_expanderRegularize_bounds (F := []) (fun _ h => by cases h)).2
        exact List.eq_nil_of_length_eq_zero (by simpa using hlen)
      have hout : regularizeThreeLin [] = h5Fallback := by
        simp [regularizeThreeLin, hmid, padToFiveRegular]
      rw [hout, h5Fallback_unsatVal_eq_zero]; linarith
    · -- Nonempty `F`: completeness transfers with zero loss!
      obtain ⟨σ, hσ⟩ := CSP.exists_countUnsat_div_eq_unsatVal CSP.paritySem F
      have hmid_bounds := length_expanderRegularize_bounds (fun e he => (h3 e he).1)
      have hmid_ne : expanderRegularize F ≠ [] := by
        intro h; have hlen := congrArg List.length h; rw [List.length_nil] at hlen
        have hpos := List.length_pos_of_ne_nil hnil; have hle := hmid_bounds.1; omega
      have hout_bounds := length_padToFiveRegular_bounds hmid_ne
        (fun e he => (scopes_expanderRegularize h3 e he).1)
      obtain ⟨τ₁, hτ₁⟩ := expanderRegularize_completeness (F := F) σ
      obtain ⟨τ₂, hτ₂⟩ := padToFiveRegular_completeness hmid_ne τ₁
      have hu_le := CSP.unsatVal_le CSP.paritySem (regularizeThreeLin F) τ₂
      have hFpos : (0 : ℝ) < F.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hnil)
      have hlen_ge : 5 * (F.length : ℝ) ≤ ((regularizeThreeLin F).length : ℝ) := by
        have : 5 * F.length ≤ (regularizeThreeLin F).length :=
          le_trans (Nat.mul_le_mul_left 5 hmid_bounds.1) hout_bounds.1
        exact_mod_cast this
      have hout_pos : (0 : ℝ) < (regularizeThreeLin F).length := by linarith
      have hunsat_eq : ((regularizeThreeLin F).countP
          (fun e => !Constraint.eval CSP.paritySem τ₂ e) : ℝ) =
          5 * (F.countP (fun e => !Constraint.eval CSP.paritySem σ e) : ℝ) := by
        change ((padToFiveRegular (expanderRegularize F)).countP _ : ℝ) = _
        rw [hτ₂, hτ₁]; push_cast; rfl
      have hdiv_le : ((regularizeThreeLin F).countP
          (fun e => !Constraint.eval CSP.paritySem τ₂ e) : ℝ) / (regularizeThreeLin F).length ≤
          (F.countP (fun e => !Constraint.eval CSP.paritySem σ e) : ℝ) / F.length := by
        rw [hunsat_eq, div_le_div_iff₀ hout_pos hFpos]
        have hnonneg : (0 : ℝ) ≤ F.countP (fun e => !Constraint.eval CSP.paritySem σ e) :=
          Nat.cast_nonneg _
        nlinarith
      linarith [hu_le.trans (hdiv_le.trans_eq hσ)]
  · -- NO case: `F ∈ (GapExactThreeLin (1 - ε) (3 / 4)).no`
    rw [mem_no_GapExactThreeLin hgap34] at hF
    rw [mem_no_GapRegularThreeLin (by linarith : regularThreeLinSoundnessConst < 1 - ε)]
    obtain ⟨h3, hval⟩ := hF
    have hreg := isRegularThreeLin_padToFiveRegular (F := expanderRegularize F)
      (scopes_expanderRegularize h3) (count_vars_expanderRegularize_le_four F)
      (inter_le_one_expanderRegularize F)
    refine ⟨hreg.1, hreg.2, ?_⟩
    have hnil : F ≠ [] := by
      intro h; subst h
      rw [CSP.unsatVal_nil] at hval; linarith
    have hmid_bounds := length_expanderRegularize_bounds (fun e he => (h3 e he).1)
    have hmid_ne : expanderRegularize F ≠ [] := by
      intro h; have hlen := congrArg List.length h; rw [List.length_nil] at hlen
      have hpos := List.length_pos_of_ne_nil hnil; have hle := hmid_bounds.1; omega
    have hout_bounds := length_padToFiveRegular_bounds hmid_ne
      (fun e he => (scopes_expanderRegularize h3 e he).1)
    refine sub_le_comm.mp ((CSP.le_unsatVal_iff _ _).2 fun τ₂ => ?_)
    obtain ⟨τ₁, hτ₁⟩ := padToFiveRegular_soundness hmid_ne τ₂
    obtain ⟨σ, hσ⟩ := expanderRegularize_soundness (F := F) τ₁
    have hFpos : (0 : ℝ) < F.length := Nat.cast_pos.2 (List.length_pos_of_ne_nil hnil)
    have hF_unsat : (1 : ℝ) / 4 * (F.length : ℝ) ≤
        (F.countP (fun e => !Constraint.eval CSP.paritySem σ e) : ℝ) := by
      have hle := CSP.unsatVal_le CSP.paritySem F σ
      have h14 : (1 : ℝ) / 4 ≤ F.unsatVal CSP.paritySem := by linarith
      have := (le_div_iff₀ hFpos).1 (h14.trans hle)
      linarith
    have hout_le : ((regularizeThreeLin F).length : ℝ) ≤
        425 * (1 + 24 * (expDegree : ℝ)) * (F.length : ℝ) := by
      have : (regularizeThreeLin F).length ≤ 425 * ((1 + 24 * expDegree) * F.length) :=
        hout_bounds.2.trans (Nat.mul_le_mul_left 425 hmid_bounds.2)
      have hcast : ((regularizeThreeLin F).length : ℝ) ≤
          (425 * ((1 + 24 * expDegree) * F.length) : ℕ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hout_pos : (0 : ℝ) < (regularizeThreeLin F).length :=
      Nat.cast_pos.2 (List.length_pos_of_ne_nil hreg.1)
    have hU_ge : 5 * (expSpectralGap / 2) * ((1 : ℝ) / 4 * (F.length : ℝ)) ≤
        ((regularizeThreeLin F).countP (fun e => !Constraint.eval CSP.paritySem τ₂ e) : ℝ) := by
      have h1 : (5 : ℝ) * ((expanderRegularize F).countP
          (fun e => !Constraint.eval CSP.paritySem τ₁ e) : ℝ) ≤
          ((regularizeThreeLin F).countP (fun e => !Constraint.eval CSP.paritySem τ₂ e) : ℝ) := by
        exact_mod_cast hτ₁
      have h2 : (expSpectralGap / 2) * ((1 : ℝ) / 4 * (F.length : ℝ)) ≤
          ((expanderRegularize F).countP (fun e => !Constraint.eval CSP.paritySem τ₁ e) : ℝ) :=
        (mul_le_mul_of_nonneg_left hF_unsat (by linarith [expSpectralGap_pos])).trans hσ
      nlinarith
    rw [regularThreeLinSoundnessConst, sub_sub_cancel, le_div_iff₀ hout_pos]
    have hden_pos : (0 : ℝ) < 680 * (1 + 24 * (expDegree : ℝ)) := by positivity
    have hcoef : expSpectralGap / (680 * (1 + 24 * (expDegree : ℝ))) *
        (425 * (1 + 24 * (expDegree : ℝ)) * (F.length : ℝ)) =
        5 * (expSpectralGap / 2) * ((1 : ℝ) / 4 * (F.length : ℝ)) := by
      have hne1 : (1 + 24 * (expDegree : ℝ)) ≠ 0 := by positivity
      field_simp [hne1]
      ring
    have hmul := mul_le_mul_of_nonneg_left hout_le
      (div_nonneg expSpectralGap_pos.le hden_pos.le)
    linarith

end Papers.toc_v021a010
