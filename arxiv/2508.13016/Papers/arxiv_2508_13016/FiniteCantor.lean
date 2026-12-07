module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Marchwicki, Błażej Żmija, "Bounded
   ranges of cardinal functions", arXiv:2508.13016, https://arxiv.org/abs/2508.13016. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13016.General

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Finite Achievement Sets and Cantor Counterparts

This module formalizes Section 8 and the `{1, 3, 5, 7} ∈ FClass` remark from Section 3 of
Jacek Marchwicki and Błażej Żmija's *Bounded ranges of cardinal functions* (`arXiv:2508.13016`),
inside `namespace Papers.arxiv_2508_13016`:

1. **Positive integer realization**: `exists_pos_nat_of_mem_FClass` shows every set in `FClass`
   is the cardinal range of a nonempty finite sequence (`1 ≤ k`) of positive integers.
2. **Explicit finite cardinal ranges**: positive-integer realizations for `{1, 2}`, `{1, 3}`,
   `{1, 2, 3}`, `{1, 2, 4}`, `{1, 3, 4}`, `{1, 2, 3, 4}`, `{1, 2, 3, 5}`, `{1, 2, 4, 5}`,
   `{1, 3, 6}`, `{1, 4, 6}`, `{1, 2, 3, 6}`, `{1, 2, 4, 6}`, `{1, 3, 4, 6}`, `{1, 4, 5, 6}`,
   `{1, 2, 3, 4, 6}`, `{1, 2, 4, 5, 6}`, `{1, 3, 4, 5, 6}`, `{1, 2, 3, 4, 5, 6}`,
   `{1, 3, 5, 7}`, `{1, 5, 10}`, and `{1, 6, 15, 20}` in `FClass` (complementing
   `singleton_one_mem_FClass` for `{1}`, and hence in `CClass` via `FClass_subset_CClass`).
3. **Obstructions via minimal non-unique subsums**: `insert_one_notMem_FClass_of_subset_Icc`,
   `notMem_FClass_of_subset_insert_Icc`, `subset_notMem_FClass_cor`, and the sharpness remarks
   `{1, 4, 6}`, `{1, 5, 10}`, and `{1, 6, 15, 20}`.
4. **Comparison with `CClass`**: `FClass_subset_CClass`, `FClass_subset_fin`, and the open
   problem `ProblemFClassEqCClassFin`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2508_13016.exists_pos_nat_of_mem_FClass`
- `Papers.arxiv_2508_13016.one_three_five_seven_mem_FClass`
- `Papers.arxiv_2508_13016.insert_one_notMem_FClass_of_subset_Icc`
- `Papers.arxiv_2508_13016.subset_notMem_FClass_cor`
- `Papers.arxiv_2508_13016.FClass_subset_CClass`
- `Papers.arxiv_2508_13016.FClass_subset_fin`
- `Papers.arxiv_2508_13016.ProblemFClassEqCClassFin`

## Source correspondence

- `arXiv:2508.13016v1`, Section 3 (`{1, 3, 5, 7} ∈ F`), Section 8 (Theorem 8.1 at
  `Bounded-ranges-of-cardinal-functions-FIN.tex:1333`, explicit sets in `F`, Theorem 8.2 at
  `Bounded-ranges-of-cardinal-functions-FIN.tex:1449`, Corollary 8.3 at
  `Bounded-ranges-of-cardinal-functions-FIN.tex:1473`, sharpness remark, `F ⊆ C`, Problem 8.4).

## Formalization Notes

- In Theorem 8.2 (`Bounded-ranges-of-cardinal-functions-FIN.tex:1449`,
  `insert_one_notMem_FClass_of_subset_Icc`) and Corollary 8.3
  (`Bounded-ranges-of-cardinal-functions-FIN.tex:1473`, `notMem_FClass_of_subset_insert_Icc` and
  `subset_notMem_FClass_cor`), the hypotheses `A.Nonempty` and `A ≠ {1}` are made explicit,
  since `{1} ∈ FClass` (`singleton_one_mem_FClass`).
- In Theorem 8.1 (`Bounded-ranges-of-cardinal-functions-FIN.tex:1333`,
  `exists_pos_nat_of_mem_FClass`), `1 ≤ k` ensures `{1}` is realized by a nonempty positive-integer
  sequence rather than the empty sequence.
-/

public section

open Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2508_13016

/-! ### Positive integer realization of `FClass` -/

private lemma exists_pos_fin_of_mem_FClass {M : Set Cardinal} (hM : M ∈ FClass) :
    ∃ (k : ℕ) (w : Fin k → ℝ),
      (∀ i, 0 < w i) ∧ cardinalRange (extendFin w) = M := by
  classical
  rw [mem_FClass_iff] at hM
  obtain ⟨x, hx0, hxs, hfin, rfl⟩ := hM
  have hfin_supp : {n : ℕ | x n ≠ 0}.Finite := by
    by_contra hinf
    obtain ⟨y, hy_pos, _, _, hyA, _⟩ := exists_antitone_pos_rearrangement hx0 hxs hinf
    let s : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range k, y n
    have hs_strict : StrictMono s := strictMono_nat_of_lt_succ fun k ↦ by
      simp only [s, Finset.sum_range_succ, lt_add_iff_pos_right]
      exact hy_pos k
    have hs_mem : ∀ k, s k ∈ achievementSet y := fun k ↦ by
      rw [mem_achievementSet_iff]
      refine ⟨fun i ↦ decide (i.1 < k), ?_⟩
      rw [subsum_def]
      have h1 : (∑' i : {n : ℕ // y n ≠ 0}, if decide (i.1 < k) then y i.1 else 0) =
          ∑' n : ℕ, if n < k then y n else 0 := by
        have hsub : (∑' i : {n : ℕ // y n ≠ 0}, if decide (i.1 < k) then y i.1 else 0) =
            ∑' n : ℕ, if n < k ∧ y n ≠ 0 then y n else 0 := by
          rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | y n ≠ 0})]
          · refine tsum_congr fun i ↦ ?_
            by_cases hi : i.1 < k <;> simp [hi, i.2]
          · intro n hn
            simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hn
            exact hn.1.2
        rw [hsub]
        refine tsum_congr fun n ↦ ?_
        simp [(hy_pos n).ne']
      rw [h1]
      exact (tsum_eq_sum (s := Finset.range k) fun n hn ↦ by
        simp only [Finset.mem_range, not_lt] at hn; simp [not_lt.mpr hn]).trans
        (Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn])
    have hinf_y : (achievementSet y).Infinite :=
      (Set.infinite_range_of_injective hs_strict.injective).mono (Set.range_subset_iff.mpr hs_mem)
    rw [hyA] at hinf_y
    exact hinf_y hfin
  let F : Finset ℕ := hfin_supp.toFinset
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let w : Fin F.card → ℝ := fun i ↦ x (eF i).1
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by
    have hmem : (eF i).1 ∈ {n : ℕ | x n ≠ 0} := hfin_supp.mem_toFinset.mp (eF i).2
    exact lt_of_le_of_ne (hx0 _) (Ne.symm hmem)
  let eIdx : {n : ℕ // extendFin w n ≠ 0} ≃ {n : ℕ // x n ≠ 0} :=
    { toFun := fun ⟨n, hn⟩ ↦
        ⟨(eF ⟨n, by by_contra hge; exact hn (extendFin_ge w (not_lt.mp hge))⟩).1,
          hfin_supp.mem_toFinset.mp (eF _).2⟩
      invFun := fun ⟨n, hn⟩ ↦
        ⟨(F.equivFin ⟨n, hfin_supp.mem_toFinset.mpr hn⟩).1, by
          simp only [ne_eq]
          have hlt : (F.equivFin ⟨n, hfin_supp.mem_toFinset.mpr hn⟩).1 < F.card :=
            (F.equivFin ⟨n, hfin_supp.mem_toFinset.mpr hn⟩).2
          rw [extendFin_lt w hlt]
          have : eF (F.equivFin ⟨n, hfin_supp.mem_toFinset.mpr hn⟩) =
              ⟨n, hfin_supp.mem_toFinset.mpr hn⟩ := F.equivFin.symm_apply_apply _
          change x (eF _).1 ≠ 0
          rw [this]
          exact hn⟩
      left_inv := fun ⟨n, hn⟩ ↦ by
        ext1
        have hlt : n < F.card := by by_contra hge; exact hn (extendFin_ge w (not_lt.mp hge))
        exact congrArg Fin.val (F.equivFin.apply_symm_apply ⟨n, hlt⟩)
      right_inv := fun ⟨n, hn⟩ ↦ by
        ext1
        change (eF ⟨(F.equivFin ⟨n, hfin_supp.mem_toFinset.mpr hn⟩).1, _⟩).1 = n
        rw [Fin.eta]
        exact congrArg Subtype.val
          (F.equivFin.symm_apply_apply ⟨n, hfin_supp.mem_toFinset.mpr hn⟩) }
  refine ⟨F.card, w, hw_pos, cardinalRange_rearrange eIdx fun ⟨n, hn⟩ ↦ ?_⟩
  have hlt : n < F.card := by by_contra hge; exact hn (extendFin_ge w (not_lt.mp hge))
  rw [extendFin_lt w hlt]
  rfl

private lemma base_K_sum_eq_zero {K : ℤ} (hK : 2 ≤ K) :
    ∀ {s : ℕ} (c : Fin s → ℤ), (∀ j, |c j| < K) →
      (∑ j : Fin s, c j * K ^ j.1 = 0) → ∀ j, c j = 0
  | 0, _, _, _ => fun j ↦ Fin.elim0 j
  | s + 1, c, hc, hsum => by
    have hK_pos : 0 < K := by omega
    rw [Fin.sum_univ_succ] at hsum
    have hpow0 : K ^ (0 : Fin (s + 1)).1 = 1 := by simp
    have htail : ∑ j : Fin s, c j.succ * K ^ j.succ.1 =
        K * ∑ j : Fin s, c j.succ * K ^ j.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, pow_succ']
      ring
    rw [hpow0, mul_one, htail] at hsum
    have hdvd : K ∣ c 0 := ⟨-(∑ j : Fin s, c j.succ * K ^ j.1), by linarith⟩
    have hc0 : c 0 = 0 := by
      rcases hdvd with ⟨m, hm⟩
      have hm_abs : |m| < 1 := by
        have hlt := hc 0
        rw [hm, abs_mul, abs_of_pos hK_pos] at hlt
        nlinarith
      rw [abs_lt] at hm_abs
      have hm0 : m = 0 := by omega
      rw [hm, hm0, mul_zero]
    rw [hc0, zero_add] at hsum
    have htail_zero : ∑ j : Fin s, c j.succ * K ^ j.1 = 0 :=
      (mul_eq_zero.mp hsum).resolve_left hK_pos.ne'
    have ih := base_K_sum_eq_zero hK (fun j ↦ c j.succ) (fun j ↦ hc j.succ) htail_zero
    intro j
    exact Fin.cases hc0 ih j

private lemma cardinalRange_extendFin_eq_of_sum_iff {k : ℕ} {u₁ u₂ : Fin k → ℝ}
    (hu₁ : ∀ i, u₁ i ≠ 0) (hu₂ : ∀ i, u₂ i ≠ 0)
    (heq : ∀ ε₁ ε₂ : Fin k → Bool,
      (∑ i : Fin k, if ε₁ i then u₁ i else 0) = (∑ i : Fin k, if ε₂ i then u₁ i else 0) ↔
      (∑ i : Fin k, if ε₁ i then u₂ i else 0) = (∑ i : Fin k, if ε₂ i then u₂ i else 0)) :
    cardinalRange (extendFin u₁) = cardinalRange (extendFin u₂) := by
  have hcf : ∀ ε : Fin k → Bool,
      cardinalFun (extendFin u₁) (∑ i : Fin k, if ε i then u₁ i else 0) =
      cardinalFun (extendFin u₂) (∑ i : Fin k, if ε i then u₂ i else 0) := by
    intro ε
    rw [cardinalFun_extendFin hu₁, cardinalFun_extendFin hu₂]
    refine Cardinal.mk_congr
      { toFun := fun ⟨η, hη⟩ ↦ ⟨η, (heq η ε).mp hη⟩
        invFun := fun ⟨η, hη⟩ ↦ ⟨η, (heq η ε).mpr hη⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  ext c
  simp only [mem_cardinalRange_iff, achievementSet_extendFin hu₁, achievementSet_extendFin hu₂,
    Set.mem_range]
  constructor
  · rintro ⟨t, ⟨ε, rfl⟩, rfl⟩
    exact ⟨_, ⟨ε, rfl⟩, (hcf ε).symm⟩
  · rintro ⟨t, ⟨ε, rfl⟩, rfl⟩
    exact ⟨_, ⟨ε, rfl⟩, hcf ε⟩

private lemma cardinalRange_extendFin_abs {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, u i ≠ 0) :
    cardinalRange (extendFin fun i ↦ |u i|) = cardinalRange (extendFin u) := by
  have habs_ne : ∀ i, |u i| ≠ 0 := fun i ↦ abs_ne_zero.mpr (hu i)
  let flip : (Fin k → Bool) → (Fin k → Bool) :=
    fun ε i ↦ if 0 < u i then ε i else !(ε i)
  have hflip_inv : Function.Involutive flip := by
    intro ε
    ext i
    dsimp [flip]
    split_ifs <;> simp
  let eFlip : (Fin k → Bool) ≃ (Fin k → Bool) := hflip_inv.toPerm
  let N : ℝ := ∑ i : Fin k, if u i < 0 then -u i else 0
  have hsum_flip : ∀ ε : Fin k → Bool,
      (∑ i : Fin k, if flip ε i then |u i| else 0) =
      N + ∑ i : Fin k, if ε i then u i else 0 := by
    intro ε
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [flip]
    rcases lt_trichotomy (u i) 0 with hneg | hzero | hpos
    · have hnot : ¬ (0 < u i) := not_lt.mpr hneg.le
      simp only [hnot, ↓reduceIte, hneg, abs_of_neg hneg]
      cases ε i <;> simp
    · exact absurd hzero (hu i)
    · have hnot : ¬ (u i < 0) := not_lt.mpr hpos.le
      simp only [hpos, ↓reduceIte, hnot, abs_of_pos hpos, zero_add]
  have hcf : ∀ ε : Fin k → Bool,
      cardinalFun (extendFin fun i ↦ |u i|) (N + ∑ i : Fin k, if ε i then u i else 0) =
      cardinalFun (extendFin u) (∑ i : Fin k, if ε i then u i else 0) := by
    intro ε
    rw [cardinalFun_extendFin habs_ne, cardinalFun_extendFin hu]
    refine Cardinal.mk_congr
      { toFun := fun ⟨η, hη⟩ ↦ ⟨eFlip η, by
          have h1 : ∑ i : Fin k, (if flip (eFlip η) i then |u i| else 0) =
              N + ∑ i : Fin k, if eFlip η i then u i else 0 := hsum_flip (eFlip η)
          have h2 : flip (eFlip η) = η := hflip_inv η
          rw [h2, hη] at h1
          linarith⟩
        invFun := fun ⟨η, hη⟩ ↦ ⟨eFlip η, by
          change ∑ i : Fin k, (if flip η i then |u i| else 0) =
            N + ∑ i : Fin k, if ε i then u i else 0
          rw [hsum_flip η, hη]⟩
        left_inv := fun ⟨η, _⟩ ↦ Subtype.ext (hflip_inv η)
        right_inv := fun ⟨η, _⟩ ↦ Subtype.ext (hflip_inv η) }
  ext c
  simp only [mem_cardinalRange_iff, achievementSet_extendFin habs_ne,
    achievementSet_extendFin hu, Set.mem_range]
  constructor
  · rintro ⟨t, ⟨η, rfl⟩, rfl⟩
    refine ⟨∑ i : Fin k, if eFlip η i then u i else 0, ⟨eFlip η, rfl⟩, ?_⟩
    rw [← hcf (eFlip η), ← hsum_flip (eFlip η)]
    have h2 : flip (eFlip η) = η := hflip_inv η
    rw [h2]
  · rintro ⟨t, ⟨ε, rfl⟩, rfl⟩
    refine ⟨N + ∑ i : Fin k, if ε i then u i else 0, ⟨eFlip ε, hsum_flip ε⟩, hcf ε⟩

/-- Every set in `FClass` is the cardinal range of a nonempty finite sequence of positive
integers (`1 ≤ k`). -/
theorem exists_pos_nat_of_mem_FClass {M : Set Cardinal} (hM : M ∈ FClass) :
    ∃ (k : ℕ) (v : Fin k → ℕ), 1 ≤ k ∧ (∀ i, 0 < v i) ∧
      cardinalRange (extendFin fun i ↦ (v i : ℝ)) = M := by
  classical
  obtain ⟨k, w, hw_pos, hwR⟩ := exists_pos_fin_of_mem_FClass hM
  let H : Submodule ℚ ℝ := Submodule.span ℚ (Set.range w)
  have hH_fin : Module.Finite ℚ H := FiniteDimensional.span_of_finite ℚ (Set.finite_range w)
  let b := Module.finBasis ℚ H
  let s : ℕ := Module.finrank ℚ H
  let q : Fin k → Fin s → ℚ := fun i j ↦ b.repr ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ j
  have hw_repr : ∀ i : Fin k, (∑ j : Fin s, (q i j : ℝ) * (b j).1) = w i := by
    intro i
    have hsum := b.sum_repr ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hval := congrArg Subtype.val hsum
    simp only [Submodule.coe_sum, SetLike.val_smul, Rat.smul_def] at hval
    exact hval
  let D : ℕ := ∏ p : Fin k × Fin s, (q p.1 p.2).den
  have hD_pos : 0 < D := Finset.prod_pos fun p _ ↦ (q p.1 p.2).den_pos
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let z : Fin k → Fin s → ℤ := fun i j ↦ (q i j).num * ((D / (q i j).den : ℕ) : ℤ)
  have hz_eq : ∀ i j, (z i j : ℝ) / (D : ℝ) = (q i j : ℝ) := by
    intro i j
    have hdvd : (q i j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))
    have hden_ne : ((q i j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i j).den_pos.ne'
    have hmul : ((D / (q i j).den : ℕ) : ℝ) * ((q i j).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hrat : ((q i j).num : ℝ) / ((q i j).den : ℝ) = (q i j : ℝ) := by
      exact_mod_cast Rat.num_div_den (q i j)
    dsimp [z]
    push_cast
    rw [← hrat, div_eq_div_iff hD_ne hden_ne]
    calc
      ((q i j).num : ℝ) * ((D / (q i j).den : ℕ) : ℝ) * ((q i j).den : ℝ)
        = ((q i j).num : ℝ) * (((D / (q i j).den : ℕ) : ℝ) * ((q i j).den : ℝ)) := by ring
      _ = ((q i j).num : ℝ) * (D : ℝ) := by rw [hmul]
  have hw_z : ∀ i : Fin k, (∑ j : Fin s, ((z i j : ℝ) / (D : ℝ)) * (b j).1) = w i := by
    intro i
    calc
      (∑ j : Fin s, ((z i j : ℝ) / (D : ℝ)) * (b j).1)
        = ∑ j : Fin s, (q i j : ℝ) * (b j).1 := Finset.sum_congr rfl fun j _ ↦ by
            rw [hz_eq i j]
      _ = w i := hw_repr i
  let K : ℕ := 2 + 2 * ∑ i : Fin k, ∑ j : Fin s, (z i j).natAbs
  have hK_ge : (2 : ℤ) ≤ (K : ℤ) := by
    dsimp [K]
    omega
  let v_int : Fin k → ℤ := fun i ↦ ∑ j : Fin s, z i j * (K : ℤ) ^ j.1
  have hz_bound : ∀ (ε₁ ε₂ : Fin k → Bool) (j : Fin s),
      |(∑ i : Fin k, if ε₁ i then z i j else 0) -
        (∑ i : Fin k, if ε₂ i then z i j else 0)| < (K : ℤ) := by
    intro ε₁ ε₂ j
    have hsum1 : |∑ i : Fin k, if ε₁ i then z i j else 0| ≤
        ∑ i : Fin k, |z i j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      cases ε₁ i <;> simp
    have hsum2 : |∑ i : Fin k, if ε₂ i then z i j else 0| ≤
        ∑ i : Fin k, |z i j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      cases ε₂ i <;> simp
    have hle_total : (∑ i : Fin k, |z i j|) ≤
        ∑ i : Fin k, ∑ j' : Fin s, ((z i j').natAbs : ℤ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : |z i j| = ((z i j).natAbs : ℤ) := Int.abs_eq_natAbs _
      rw [h1]
      exact Finset.single_le_sum (fun j' _ ↦ Int.natCast_nonneg _) (Finset.mem_univ j)
    have habs_sub := abs_sub_le
      (∑ i : Fin k, if ε₁ i then z i j else 0) 0 (∑ i : Fin k, if ε₂ i then z i j else 0)
    rw [sub_zero, zero_sub, abs_neg] at habs_sub
    have hK_eq : (K : ℤ) = 2 + 2 * ∑ i : Fin k, ∑ j' : Fin s, ((z i j').natAbs : ℤ) := by
      dsimp [K]
      push_cast
      rfl
    linarith
  have hv_int_ne : ∀ i : Fin k, v_int i ≠ 0 := by
    intro i hv0
    have hz_lt : ∀ j : Fin s, |z i j| < (K : ℤ) := by
      intro j
      have h1 := hz_bound (fun i' ↦ decide (i' = i)) (fun _ ↦ false) j
      simpa using h1
    have hz0 : ∀ j : Fin s, z i j = 0 := base_K_sum_eq_zero hK_ge (z i) hz_lt hv0
    have hw0 : w i = 0 := by
      rw [← hw_z i]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hz0 j]
    exact (hw_pos i).ne' hw0
  have hsubsum_iff : ∀ ε₁ ε₂ : Fin k → Bool,
      (∑ i : Fin k, if ε₁ i then (v_int i : ℝ) else 0) =
        (∑ i : Fin k, if ε₂ i then (v_int i : ℝ) else 0) ↔
      (∑ i : Fin k, if ε₁ i then w i else 0) = (∑ i : Fin k, if ε₂ i then w i else 0) := by
    intro ε₁ ε₂
    have hsum_vint_eq : ∀ ε : Fin k → Bool,
        (∑ i : Fin k, if ε i then v_int i else 0) =
        ∑ j : Fin s, (∑ i : Fin k, if ε i then z i j else 0) * (K : ℤ) ^ j.1 := by
      intro ε
      calc
        (∑ i : Fin k, if ε i then v_int i else 0)
          = ∑ i : Fin k, ∑ j : Fin s, if ε i then z i j * (K : ℤ) ^ j.1 else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              cases ε i <;> simp [v_int]
        _ = ∑ j : Fin s, ∑ i : Fin k, (if ε i then z i j else 0) * (K : ℤ) ^ j.1 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              cases ε i <;> simp
        _ = ∑ j : Fin s, (∑ i : Fin k, if ε i then z i j else 0) * (K : ℤ) ^ j.1 := by
              refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    have hsum_w_eq : ∀ ε : Fin k → Bool,
        (∑ i : Fin k, if ε i then w i else 0) =
        ∑ j : Fin s, (((∑ i : Fin k, if ε i then z i j else 0 : ℤ) : ℝ) / (D : ℝ)) *
          (b j).1 := by
      intro ε
      calc
        (∑ i : Fin k, if ε i then w i else 0)
          = ∑ i : Fin k, ∑ j : Fin s,
              if ε i then ((z i j : ℝ) / (D : ℝ)) * (b j).1 else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              cases ε i <;> simp [hw_z i]
        _ = ∑ j : Fin s, ∑ i : Fin k,
              ((if ε i then (z i j : ℝ) else 0) / (D : ℝ)) * (b j).1 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              cases ε i <;> simp
        _ = ∑ j : Fin s,
              (((∑ i : Fin k, if ε i then z i j else 0 : ℤ) : ℝ) / (D : ℝ)) * (b j).1 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [div_eq_mul_inv, ← Finset.sum_mul]
              congr 2
              push_cast
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              cases ε i <;> simp
    have hcoeff_iff : (∀ j : Fin s,
        (∑ i : Fin k, if ε₁ i then z i j else 0) = (∑ i : Fin k, if ε₂ i then z i j else 0)) ↔
        (∑ i : Fin k, if ε₁ i then w i else 0) = (∑ i : Fin k, if ε₂ i then w i else 0) := by
      constructor
      · intro hj
        rw [hsum_w_eq ε₁, hsum_w_eq ε₂]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hj j]
      · intro hw_eq
        rw [hsum_w_eq ε₁, hsum_w_eq ε₂] at hw_eq
        let coeff : Fin s → ℚ := fun j ↦
          ((∑ i : Fin k, if ε₁ i then z i j else 0 : ℤ) -
            (∑ i : Fin k, if ε₂ i then z i j else 0 : ℤ) : ℚ) / (D : ℚ)
        have hlin : ∑ j : Fin s, coeff j • b j = 0 := by
          apply Subtype.ext
          simp only [Submodule.coe_sum, SetLike.val_smul, Rat.smul_def, ZeroMemClass.coe_zero]
          have hcoeff_cast : ∀ j : Fin s, (coeff j : ℝ) =
              (((∑ i : Fin k, if ε₁ i then z i j else 0 : ℤ) : ℝ) -
                ((∑ i : Fin k, if ε₂ i then z i j else 0 : ℤ) : ℝ)) / (D : ℝ) := by
            intro j
            dsimp [coeff]
            rw [Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_intCast]
          have hdiff : ∑ j : Fin s, (coeff j : ℝ) * (b j).1 =
              (∑ j : Fin s,
                (((∑ i : Fin k, if ε₁ i then z i j else 0 : ℤ) : ℝ) / (D : ℝ)) * (b j).1) -
              (∑ j : Fin s,
                (((∑ i : Fin k, if ε₂ i then z i j else 0 : ℤ) : ℝ) / (D : ℝ)) * (b j).1) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hcoeff_cast j]
            ring
          rw [hdiff, hw_eq, sub_self]
        have hcoeff0 : ∀ j : Fin s, coeff j = 0 := fun j ↦
          (Fintype.linearIndependent_iff.mp b.linearIndependent) coeff hlin j
        intro j
        have hq0 := hcoeff0 j
        dsimp [coeff] at hq0
        have hD_q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
        have hsub0 : ((∑ i : Fin k, if ε₁ i then z i j else 0 : ℤ) -
            (∑ i : Fin k, if ε₂ i then z i j else 0 : ℤ) : ℚ) = 0 :=
          (div_eq_zero_iff.mp hq0).resolve_right hD_q
        have hsub0' : (∑ i : Fin k, if ε₁ i then z i j else 0) -
            (∑ i : Fin k, if ε₂ i then z i j else 0) = 0 := by
          exact_mod_cast hsub0
        exact sub_eq_zero.mp hsub0'
    have hcast_vint : ∀ ε : Fin k → Bool,
        ((∑ i : Fin k, if ε i then v_int i else 0 : ℤ) : ℝ) =
        ∑ i : Fin k, if ε i then (v_int i : ℝ) else 0 := by
      intro ε
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      cases ε i <;> simp
    constructor
    · intro hv_eq
      have hv_eq_int : (∑ i : Fin k, if ε₁ i then v_int i else 0) =
          ∑ i : Fin k, if ε₂ i then v_int i else 0 :=
        Int.cast_injective ((hcast_vint ε₁).trans (hv_eq.trans (hcast_vint ε₂).symm))
      rw [hsum_vint_eq ε₁, hsum_vint_eq ε₂] at hv_eq_int
      have hdiff0 : ∑ j : Fin s, ((∑ i : Fin k, if ε₁ i then z i j else 0) -
          (∑ i : Fin k, if ε₂ i then z i j else 0)) * (K : ℤ) ^ j.1 = 0 := by
        have heq : ∑ j : Fin s, ((∑ i : Fin k, if ε₁ i then z i j else 0) -
            (∑ i : Fin k, if ε₂ i then z i j else 0)) * (K : ℤ) ^ j.1 =
            (∑ j : Fin s, (∑ i : Fin k, if ε₁ i then z i j else 0) * (K : ℤ) ^ j.1) -
            (∑ j : Fin s, (∑ i : Fin k, if ε₂ i then z i j else 0) * (K : ℤ) ^ j.1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [heq, hv_eq_int, sub_self]
      have hj := base_K_sum_eq_zero hK_ge _ (hz_bound ε₁ ε₂) hdiff0
      exact hcoeff_iff.mp fun j ↦ sub_eq_zero.mp (hj j)
    · intro hw_eq
      have hj := hcoeff_iff.mpr hw_eq
      have hv_eq_int : (∑ i : Fin k, if ε₁ i then v_int i else 0) =
          ∑ i : Fin k, if ε₂ i then v_int i else 0 := by
        rw [hsum_vint_eq ε₁, hsum_vint_eq ε₂]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hj j]
      exact (hcast_vint ε₁).symm.trans ((congrArg Int.cast hv_eq_int).trans (hcast_vint ε₂))
  have hR_int : cardinalRange (extendFin fun i ↦ (v_int i : ℝ)) = cardinalRange (extendFin w) :=
    cardinalRange_extendFin_eq_of_sum_iff
      (fun i ↦ Int.cast_ne_zero.mpr (hv_int_ne i)) (fun i ↦ (hw_pos i).ne') hsubsum_iff
  let v : Fin k → ℕ := fun i ↦ (v_int i).natAbs
  have hv_pos : ∀ i, 0 < v i := fun i ↦ Int.natAbs_pos.mpr (hv_int_ne i)
  have hv_abs : (fun i : Fin k ↦ (v i : ℝ)) = fun i ↦ |(v_int i : ℝ)| := by
    ext i
    dsimp [v]
    by_cases h0 : 0 ≤ v_int i
    · have hr0 : (0 : ℝ) ≤ (v_int i : ℝ) := by exact_mod_cast h0
      have hna : ((v_int i).natAbs : ℤ) = v_int i := Int.natAbs_of_nonneg h0
      rw [abs_of_nonneg hr0, ← Int.cast_natCast (R := ℝ), hna]
    · have hneg : v_int i < 0 := lt_of_not_ge h0
      have hrneg : (v_int i : ℝ) < 0 := by exact_mod_cast hneg
      have hna : ((v_int i).natAbs : ℤ) = -v_int i := Int.ofNat_natAbs_of_nonpos hneg.le
      rw [abs_of_neg hrneg, ← Int.cast_natCast (R := ℝ), hna, Int.cast_neg]
  have hR_nat : cardinalRange (extendFin fun i ↦ (v i : ℝ)) = M := by
    rw [hv_abs, cardinalRange_extendFin_abs (fun i ↦ Int.cast_ne_zero.mpr (hv_int_ne i)),
      hR_int, hwR]
  by_cases hk0 : k = 0
  · subst hk0
    have hzero : extendFin (fun i : Fin 0 ↦ (v i : ℝ)) = 0 := by
      ext n; exact extendFin_ge _ (Nat.zero_le n)
    have hM1 : M = {1} := by
      rw [← hR_nat, hzero]
      ext c
      simp only [mem_cardinalRange_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨ε, rfl⟩ := mem_achievementSet_iff.mp ht
        have hsub0 : subsum 0 ε = 0 := by rw [subsum_def]; simp
        rw [hsub0]
        exact cardinalFun_zero_eq_one (fun _ ↦ le_rfl) summable_zero
      · rintro rfl
        exact mem_cardinalRange_iff.mp
          (one_mem_cardinalRange (fun _ ↦ le_rfl) summable_zero)
    let v1 : Fin 1 → ℕ := fun _ ↦ 1
    have hv1_ne : ∀ i : Fin 1, (v1 i : ℝ) ≠ 0 := fun _ ↦ by dsimp [v1]; norm_num
    have hv1_nonneg : ∀ n : ℕ, 0 ≤ extendFin (fun i : Fin 1 ↦ (v1 i : ℝ)) n := fun n ↦ by
      by_cases hn : n < 1
      · rw [extendFin_lt _ hn]; positivity
      · rw [extendFin_ge _ (not_lt.mp hn)]
    refine ⟨1, v1, le_rfl, fun _ ↦ Nat.one_pos, ?_⟩
    rw [hM1]
    ext c
    simp only [mem_cardinalRange_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [achievementSet_extendFin hv1_ne] at ht
      obtain ⟨ε, rfl⟩ := ht
      cases hε : ε 0
      · have hsum0 : (∑ i : Fin 1, if ε i then (v1 i : ℝ) else 0) = 0 := by
          rw [Fin.sum_univ_one]; simp [hε]
        dsimp only
        rw [hsum0]
        exact cardinalFun_zero_eq_one hv1_nonneg (summable_extendFin _)
      · have hsum1 : (∑ i : Fin 1, if ε i then (v1 i : ℝ) else 0) = 1 := by
          rw [Fin.sum_univ_one]; simp [v1, hε]
        have htsum1 : (∑' n, extendFin (fun i : Fin 1 ↦ (v1 i : ℝ)) n) = 1 := by
          rw [tsum_extendFin, Fin.sum_univ_one]; simp [v1]
        dsimp only
        rw [hsum1, ← htsum1]
        exact cardinalFun_tsum_eq_one hv1_nonneg (summable_extendFin _)
    · rintro rfl
      exact mem_cardinalRange_iff.mp
        (one_mem_cardinalRange hv1_nonneg (summable_extendFin _))
  · exact ⟨k, v, Nat.pos_of_ne_zero hk0, hv_pos, hR_nat⟩

/-! ### Explicit finite sets in `FClass` -/

private def subsetSumsList : List ℕ → List ℕ
  | [] => [0]
  | a :: t =>
    let rest := subsetSumsList t
    rest ++ rest.map (a + ·)

private def checkRangeCounts (l expected : List ℕ) : Bool :=
  let ss := subsetSumsList l
  l.all (0 < ·) &&
  ss.all (fun s ↦ ss.count s ∈ expected) &&
  expected.all (fun m ↦ ss.any (fun s ↦ ss.count s == m))

private def finBoolSum (l : List ℕ) (ε : Fin l.length → Bool) : ℕ :=
  ∑ i : Fin l.length, if ε i then l[i] else 0

private lemma count_subsetSumsList :
    ∀ (l : List ℕ) (s : ℕ),
      (subsetSumsList l).count s = Fintype.card {ε : Fin l.length → Bool // finBoolSum l ε = s}
  | [], s => by
    simp only [subsetSumsList, List.length_nil]
    have hcard : Fintype.card {ε : Fin 0 → Bool // finBoolSum [] ε = s} =
        if s = 0 then 1 else 0 := by
      by_cases hs : s = 0
      · subst hs
        simp only [↓reduceIte]
        have : Unique {ε : Fin 0 → Bool // finBoolSum [] ε = 0} :=
          { default := ⟨Fin.elim0, by simp [finBoolSum]⟩
            uniq := fun ⟨ε, _⟩ ↦ by ext i; exact Fin.elim0 i }
        exact Fintype.card_unique
      · simp only [hs, ↓reduceIte]
        have : IsEmpty {ε : Fin 0 → Bool // finBoolSum [] ε = s} :=
          ⟨fun ⟨ε, hε⟩ ↦ hs (by simp [finBoolSum] at hε; exact hε.symm)⟩
        exact Fintype.card_eq_zero
    rw [hcard]
    by_cases hs : s = 0
    · subst hs; simp
    · simp [hs, List.count_cons_of_ne (Ne.symm hs)]
  | a :: t, s => by
    simp only [subsetSumsList, List.count_append]
    have he_sum : ∀ (b : Bool) (η : Fin t.length → Bool),
        finBoolSum (a :: t) (Fin.cons b η) = (if b then a else 0) + finBoolSum t η := by
      intro b η
      dsimp [finBoolSum]
      rw [Fin.sum_univ_succ]
      simp
    let eSub : {ε : Fin (a :: t).length → Bool // finBoolSum (a :: t) ε = s} ≃
        {η : Fin t.length → Bool // finBoolSum t η = s} ⊕
        {η : Fin t.length → Bool // a + finBoolSum t η = s} :=
      { toFun := fun ⟨ε, hε⟩ ↦
          have hcons : Fin.cons (ε 0) (fun i ↦ ε i.succ) = ε := by
            ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
          have hε' : finBoolSum (a :: t) (Fin.cons (ε 0) (fun i ↦ ε i.succ)) = s := by
            rw [hcons]; exact hε
          if hb : ε 0 = true then
            Sum.inr ⟨fun i ↦ ε i.succ, by
              rw [he_sum, hb] at hε'
              simpa using hε'⟩
          else
            Sum.inl ⟨fun i ↦ ε i.succ, by
              have hbf : ε 0 = false := Bool.eq_false_iff.mpr hb
              rw [he_sum, hbf] at hε'
              simpa using hε'⟩
        invFun := fun
          | Sum.inl ⟨η, hη⟩ => ⟨Fin.cons false η, by rw [he_sum]; simpa using hη⟩
          | Sum.inr ⟨η, hη⟩ => ⟨Fin.cons true η, by rw [he_sum]; simpa using hη⟩
        left_inv := fun ⟨ε, _⟩ ↦ by
          by_cases h0 : ε 0 = true
          · simp only [h0, ↓reduceDIte]
            ext i
            exact Fin.cases h0.symm (fun _ ↦ rfl) i
          · have h0f : ε 0 = false := Bool.eq_false_iff.mpr h0
            simp only [h0]
            ext i
            exact Fin.cases h0f.symm (fun _ ↦ rfl) i
        right_inv := fun x ↦ by
          rcases x with ⟨η, hη⟩ | ⟨η, hη⟩ <;> rfl }
    rw [Fintype.card_congr eSub, Fintype.card_sum, count_subsetSumsList t s]
    congr 1
    by_cases hle : a ≤ s
    · have hmap :
          ((subsetSumsList t).map (a + ·)).count s = (subsetSumsList t).count (s - a) := by
        have hs' : s = a + (s - a) := (Nat.add_sub_cancel' hle).symm
        conv_lhs => rw [hs']
        exact List.count_map_of_injective (subsetSumsList t) (a + ·) (add_right_injective a)
          (s - a)
      have heq_sub : Fintype.card {η : Fin t.length → Bool // a + finBoolSum t η = s} =
          Fintype.card {η : Fin t.length → Bool // finBoolSum t η = s - a} := by
        refine Fintype.card_congr
          { toFun := fun ⟨η, hη⟩ ↦ ⟨η, by omega⟩
            invFun := fun ⟨η, hη⟩ ↦ ⟨η, by omega⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [hmap, heq_sub, count_subsetSumsList t (s - a)]
    · have hnot : s ∉ (subsetSumsList t).map (a + ·) := by
        rw [List.mem_map]
        rintro ⟨u, _, rfl⟩
        omega
      have hempty : IsEmpty {η : Fin t.length → Bool // a + finBoolSum t η = s} :=
        ⟨fun ⟨_, hη⟩ ↦ hle (by omega)⟩
      rw [List.count_eq_zero.mpr hnot, Fintype.card_eq_zero]

private lemma mem_FClass_of_check {l expected : List ℕ} {M : Set Cardinal}
    (hcheck : checkRangeCounts l expected = true)
    (hM : ∀ c : Cardinal, c ∈ M ↔ ∃ m ∈ expected, c = (m : Cardinal)) :
    M ∈ FClass := by
  dsimp [checkRangeCounts] at hcheck
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨hl_pos, hss_sub⟩, hexp_cov⟩
  let v : Fin l.length → ℝ := fun i ↦ (l[i] : ℝ)
  have hv_pos : ∀ i : Fin l.length, 0 < v i := fun i ↦ by
    have hi : 0 < l[i] := hl_pos l[i] (List.getElem_mem i.2)
    exact Nat.cast_pos.mpr hi
  have hv_ne : ∀ i : Fin l.length, v i ≠ 0 := fun i ↦ (hv_pos i).ne'
  have hsum_cast : ∀ ε : Fin l.length → Bool,
      (∑ i : Fin l.length, if ε i then v i else 0) = ((finBoolSum l ε : ℕ) : ℝ) := by
    intro ε
    dsimp [finBoolSum, v]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases ε i <;> simp
  have hcf_count : ∀ s : ℕ,
      cardinalFun (extendFin v) (s : ℝ) = (((subsetSumsList l).count s : ℕ) : Cardinal) := by
    intro s
    rw [cardinalFun_extendFin hv_ne (s : ℝ)]
    have hcongr : {ε : Fin l.length → Bool // ∑ i : Fin l.length, (if ε i then v i else 0) = s} ≃
        {ε : Fin l.length → Bool // finBoolSum l ε = s} :=
      { toFun := fun ⟨ε, hε⟩ ↦ ⟨ε, by
          have : ((finBoolSum l ε : ℕ) : ℝ) = (s : ℝ) := (hsum_cast ε).symm.trans hε
          exact Nat.cast_inj.mp this⟩
        invFun := fun ⟨ε, hε⟩ ↦ ⟨ε, by rw [hsum_cast ε, hε]⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Cardinal.mk_congr hcongr, Cardinal.mk_fintype, count_subsetSumsList l s]
  have hmem_iff : ∀ t : ℝ, t ∈ achievementSet (extendFin v) ↔
      ∃ s ∈ subsetSumsList l, (s : ℝ) = t := by
    intro t
    rw [achievementSet_extendFin hv_ne, Set.mem_range]
    constructor
    · rintro ⟨ε, rfl⟩
      refine ⟨finBoolSum l ε, ?_, (hsum_cast ε).symm⟩
      rw [← List.count_pos_iff, count_subsetSumsList l (finBoolSum l ε)]
      exact Fintype.card_pos_iff.mpr ⟨⟨ε, rfl⟩⟩
    · rintro ⟨s, hs, rfl⟩
      rw [← List.count_pos_iff, count_subsetSumsList l s, Fintype.card_pos_iff] at hs
      obtain ⟨ε, hε⟩ := hs
      exact ⟨ε, by rw [hsum_cast ε, hε]⟩
  rw [mem_FClass_iff]
  refine ⟨extendFin v, fun n ↦ ?_, summable_extendFin v, finite_achievementSet_extendFin v, ?_⟩
  · by_cases hn : n < l.length
    · rw [extendFin_lt v hn]; exact (hv_pos _).le
    · rw [extendFin_ge v (not_lt.mp hn)]
  · ext c
    rw [mem_cardinalRange_iff, hM c]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨s, hs, rfl⟩ := (hmem_iff t).mp ht
      rw [hcf_count s]
      exact ⟨(subsetSumsList l).count s, hss_sub s hs, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨s, hs, hsm⟩ := hexp_cov m hm
      refine ⟨(s : ℝ), (hmem_iff (s : ℝ)).mpr ⟨s, hs, rfl⟩, ?_⟩
      rw [hcf_count s, hsm]

/-- `{1, 2} ∈ FClass`. -/
theorem one_two_mem_FClass : ({1, 2} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1]) (expected := [1, 2]) (by decide) fun c ↦ by simp

/-- `{1, 3} ∈ FClass`. -/
theorem one_three_mem_FClass : ({1, 3} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1]) (expected := [1, 3]) (by decide) fun c ↦ by simp

/-- `{1, 2, 3} ∈ FClass`. -/
theorem one_two_three_mem_FClass : ({1, 2, 3} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 3]) (expected := [1, 2, 3]) (by decide) fun c ↦ by simp

/-- `{1, 2, 4} ∈ FClass`. -/
theorem one_two_four_mem_FClass : ({1, 2, 4} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 3, 3]) (expected := [1, 2, 4]) (by decide) fun c ↦ by simp

/-- `{1, 3, 4} ∈ FClass`. -/
theorem one_three_four_mem_FClass : ({1, 3, 4} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 2]) (expected := [1, 3, 4]) (by decide) fun c ↦ by simp

/-- `{1, 2, 3, 4} ∈ FClass`. -/
theorem one_two_three_four_mem_FClass : ({1, 2, 3, 4} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 2, 2]) (expected := [1, 2, 3, 4]) (by decide) fun c ↦ by simp

/-- `{1, 2, 3, 5} ∈ FClass`. -/
theorem one_two_three_five_mem_FClass : ({1, 2, 3, 5} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 2, 2, 3]) (expected := [1, 2, 3, 5]) (by decide)
    fun c ↦ by simp

/-- `{1, 2, 4, 5} ∈ FClass`. -/
theorem one_two_four_five_mem_FClass : ({1, 2, 4, 5} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 2, 3, 3]) (expected := [1, 2, 4, 5]) (by decide)
    fun c ↦ by simp

/-- `{1, 3, 6} ∈ FClass`. -/
theorem one_three_six_mem_FClass : ({1, 3, 6} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 3, 3]) (expected := [1, 3, 6]) (by decide) fun c ↦ by simp

/-- `{1, 4, 6} ∈ FClass`. -/
theorem one_four_six_mem_FClass : ({1, 4, 6} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 1]) (expected := [1, 4, 6]) (by decide) fun c ↦ by simp

/-- `{1, 2, 3, 6} ∈ FClass`. -/
theorem one_two_three_six_mem_FClass : ({1, 2, 3, 6} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 4, 4]) (expected := [1, 2, 3, 6]) (by decide)
    fun c ↦ by simp

/-- `{1, 2, 4, 6} ∈ FClass`. -/
theorem one_two_four_six_mem_FClass : ({1, 2, 4, 6} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 1, 4]) (expected := [1, 2, 4, 6]) (by decide)
    fun c ↦ by simp

/-- `{1, 3, 4, 6} ∈ FClass`. -/
theorem one_three_four_six_mem_FClass : ({1, 3, 4, 6} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 4, 5]) (expected := [1, 3, 4, 6]) (by decide)
    fun c ↦ by simp

/-- `{1, 4, 5, 6} ∈ FClass`. -/
theorem one_four_five_six_mem_FClass : ({1, 4, 5, 6} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 1, 3]) (expected := [1, 4, 5, 6]) (by decide)
    fun c ↦ by simp

/-- `{1, 2, 3, 4, 6} ∈ FClass`. -/
theorem one_two_three_four_six_mem_FClass : ({1, 2, 3, 4, 6} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 3, 4]) (expected := [1, 2, 3, 4, 6]) (by decide)
    fun c ↦ by simp

/-- `{1, 2, 4, 5, 6} ∈ FClass`. -/
theorem one_two_four_five_six_mem_FClass : ({1, 2, 4, 5, 6} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 1, 3, 7]) (expected := [1, 2, 4, 5, 6]) (by decide)
    fun c ↦ by simp

/-- `{1, 3, 4, 5, 6} ∈ FClass`. -/
theorem one_three_four_five_six_mem_FClass : ({1, 3, 4, 5, 6} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 2, 3]) (expected := [1, 3, 4, 5, 6]) (by decide)
    fun c ↦ by simp

/-- `{1, 2, 3, 4, 5, 6} ∈ FClass`. -/
theorem one_two_three_four_five_six_mem_FClass :
    ({1, 2, 3, 4, 5, 6} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 2, 3, 8]) (expected := [1, 2, 3, 4, 5, 6]) (by decide)
    fun c ↦ by simp

/-- `{1, 3, 5, 7} ∈ FClass`. -/
theorem one_three_five_seven_mem_FClass : ({1, 3, 5, 7} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 2, 2]) (expected := [1, 3, 5, 7]) (by decide)
    fun c ↦ by simp

/-- `{1, 5, 10} ∈ FClass` (constant-`1` sequence of length `5`). -/
theorem one_five_ten_mem_FClass : ({1, 5, 10} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 1, 1]) (expected := [1, 5, 10]) (by decide)
    fun c ↦ by simp

/-- `{1, 6, 15, 20} ∈ FClass` (constant-`1` sequence of length `6`). -/
theorem one_six_fifteen_twenty_mem_FClass : ({1, 6, 15, 20} : Set Cardinal) ∈ FClass :=
  mem_FClass_of_check (l := [1, 1, 1, 1, 1, 1]) (expected := [1, 6, 15, 20]) (by decide)
    fun c ↦ by simp

/-! ### Obstructions to membership in `FClass` -/

/-- If `k ≥ 4` and `A` is a nonempty subset of `{k, k + 1, ..., Nat.choose k (k / 2) - 1}`,
then `insert 1 A ∉ FClass`. Here `A.Nonempty` makes explicit the paper's tacit assumption
needed because `{1} ∈ FClass`. -/
theorem insert_one_notMem_FClass_of_subset_Icc {k : ℕ} (hk : 4 ≤ k) {A : Set Cardinal}
    (hAne : A.Nonempty)
    (hA : A ⊆ {c : Cardinal | ∃ m : ℕ, k ≤ m ∧ m < Nat.choose k (k / 2) ∧ c = m}) :
    insert (1 : Cardinal) A ∉ FClass := by
  classical
  intro hF
  obtain ⟨N, v, -, hv_pos, hvR⟩ := exists_pos_nat_of_mem_FClass hF
  let x : ℕ → ℝ := extendFin fun i ↦ (v i : ℝ)
  have hv_ne : ∀ i : Fin N, (v i : ℝ) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (hv_pos i).ne'
  have hsum_cast : ∀ S : Finset (Fin N),
      (∑ i : Fin N, if decide (i ∈ S) then (v i : ℝ) else 0) = ((∑ i ∈ S, v i : ℕ) : ℝ) := by
    intro S
    have hnat : (∑ i : Fin N, if decide (i ∈ S) then v i else 0) = ∑ i ∈ S, v i := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    rw [← hnat]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ S <;> simp [hi]
  have hcf_nat : ∀ y : ℕ, cardinalFun x (y : ℝ) =
      (Fintype.card {S : Finset (Fin N) // ∑ i ∈ S, v i = y} : Cardinal) := by
    intro y
    rw [cardinalFun_extendFin hv_ne (y : ℝ)]
    let eS : {ε : Fin N → Bool // ∑ i : Fin N, (if ε i then (v i : ℝ) else 0) = (y : ℝ)} ≃
        {S : Finset (Fin N) // ∑ i ∈ S, v i = y} :=
      { toFun := fun ⟨ε, hε⟩ ↦ ⟨Finset.univ.filter (fun i ↦ ε i = true), by
          have h1 : (∑ i : Fin N, if decide (i ∈ Finset.univ.filter (fun i ↦ ε i = true)) then
              (v i : ℝ) else 0) = (y : ℝ) := by
            convert hε using 2 with i
            simp
          rw [hsum_cast] at h1
          exact Nat.cast_inj.mp h1⟩
        invFun := fun ⟨S, hS⟩ ↦ ⟨fun i ↦ decide (i ∈ S), by rw [hsum_cast S, hS]⟩
        left_inv := fun ⟨ε, _⟩ ↦ by
          ext i
          simp
        right_inv := fun ⟨S, _⟩ ↦ by
          ext i
          simp }
    rw [Cardinal.mk_congr eS, Cardinal.mk_fintype]
  have hmem_nat : ∀ S : Finset (Fin N), ((∑ i ∈ S, v i : ℕ) : ℝ) ∈ achievementSet x := by
    intro S
    rw [achievementSet_extendFin hv_ne]
    exact ⟨fun i ↦ decide (i ∈ S), hsum_cast S⟩
  have hex_y0 : ∃ y : ℕ, 1 < Fintype.card {S : Finset (Fin N) // ∑ i ∈ S, v i = y} := by
    obtain ⟨c₀, hc₀⟩ := hAne
    have hc₀_mem : c₀ ∈ cardinalRange x := hvR ▸ Set.mem_insert_of_mem 1 hc₀
    rw [mem_cardinalRange_iff] at hc₀_mem
    obtain ⟨t₀, ht₀, rfl⟩ := hc₀_mem
    rw [achievementSet_extendFin hv_ne] at ht₀
    obtain ⟨ε₀, rfl⟩ := ht₀
    let S₀ : Finset (Fin N) := Finset.univ.filter fun i ↦ ε₀ i = true
    let y₀ : ℕ := ∑ i ∈ S₀, v i
    have ht₀_eq : (∑ i : Fin N, if ε₀ i then (v i : ℝ) else 0) = (y₀ : ℝ) := by
      have h1 : (∑ i : Fin N, if ε₀ i then (v i : ℝ) else 0) =
          ∑ i : Fin N, if decide (i ∈ S₀) then (v i : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [S₀]
      rw [h1, hsum_cast S₀]
    dsimp only at hc₀
    rw [ht₀_eq, hcf_nat y₀] at hc₀
    obtain ⟨m₀, hm₀_ge, _, hm₀_eq⟩ := hA hc₀
    have hcard_eq : Fintype.card {S : Finset (Fin N) // ∑ i ∈ S, v i = y₀} = m₀ :=
      Nat.cast_inj.mp hm₀_eq
    refine ⟨y₀, ?_⟩
    omega
  let y : ℕ := Nat.find hex_y0
  have hy_spec : 1 < Fintype.card {S : Finset (Fin N) // ∑ i ∈ S, v i = y} := Nat.find_spec hex_y0
  have hy_min : ∀ y' < y, ¬ 1 < Fintype.card {S : Finset (Fin N) // ∑ i ∈ S, v i = y'} :=
    fun y' hy' ↦ Nat.find_min hex_y0 hy'
  have hy_pos : 0 < y := by
    by_contra hy0
    have h0 : y = 0 := by omega
    rw [h0] at hy_spec
    have hcard1 : Fintype.card {S : Finset (Fin N) // ∑ i ∈ S, v i = 0} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨∅, by simp⟩, fun ⟨S, hS⟩ ↦ Subtype.ext ?_⟩
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      have hle : v i ≤ ∑ j ∈ S, v j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      have hva : 0 < v i := hv_pos i
      omega
    omega
  have hk_le_card : k ≤ Fintype.card {S : Finset (Fin N) // ∑ i ∈ S, v i = y} := by
    obtain ⟨S₀, hS₀⟩ : ∃ S : Finset (Fin N), ∑ i ∈ S, v i = y := by
      have hpos : 0 < Fintype.card {S : Finset (Fin N) // ∑ i ∈ S, v i = y} := by omega
      obtain ⟨⟨S, hS⟩⟩ := Fintype.card_pos_iff.mp hpos
      exact ⟨S, hS⟩
    have hy_mem : (y : ℝ) ∈ achievementSet x := by
      rw [← hS₀]
      exact hmem_nat S₀
    have hcy_mem : cardinalFun x (y : ℝ) ∈ insert (1 : Cardinal) A := by
      rw [← hvR, mem_cardinalRange_iff]
      exact ⟨(y : ℝ), hy_mem, rfl⟩
    have hcy_gt1 : (1 : Cardinal) < cardinalFun x (y : ℝ) := by
      rw [hcf_nat y]
      exact_mod_cast hy_spec
    have hcy_A : cardinalFun x (y : ℝ) ∈ A :=
      (Set.mem_insert_iff.mp hcy_mem).resolve_left hcy_gt1.ne'
    obtain ⟨m, hm_ge, _, hm_eq⟩ := hA hcy_A
    rw [hcf_nat y] at hm_eq
    have hcard_eq : Fintype.card {S : Finset (Fin N) // ∑ i ∈ S, v i = y} = m :=
      Nat.cast_inj.mp hm_eq
    omega
  let U_y : Finset {S : Finset (Fin N) // ∑ i ∈ S, v i = y} := Finset.univ
  have hU_card : k ≤ U_y.card := by simpa [U_y] using hk_le_card
  obtain ⟨T, -, hT_card⟩ := Finset.exists_subset_card_eq hU_card
  let eT : T ≃ Fin k := T.equivFinOfCardEq hT_card
  let A_ : Fin k → Finset (Fin N) := fun p ↦ (eT.symm p).1.1
  have hA_sum : ∀ p : Fin k, ∑ i ∈ A_ p, v i = y := fun p ↦ (eT.symm p).1.2
  have hA_inj : Function.Injective A_ := by
    intro p q hpq
    have hsub : eT.symm p = eT.symm q := Subtype.ext (Subtype.ext hpq)
    exact eT.symm.injective hsub
  have hA_ne : ∀ p : Fin k, (A_ p).Nonempty := by
    intro p
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 := hA_sum p
    rw [hemp, Finset.sum_empty] at h0
    omega
  have hA_disj : ∀ p q : Fin k, p ≠ q → Disjoint (A_ p) (A_ q) := by
    intro p q hpq
    by_contra hndisj
    obtain ⟨a, ha⟩ := Finset.not_disjoint_iff.mp hndisj
    let z : ℕ := ∑ i ∈ A_ p ∩ A_ q, v i
    have hz_pos : 0 < z := by
      have ha_mem : a ∈ A_ p ∩ A_ q := Finset.mem_inter.mpr ha
      have hle : v a ≤ z := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha_mem
      have hva : 0 < v a := hv_pos a
      omega
    have hdisj_p : Disjoint (A_ p \ A_ q) (A_ p ∩ A_ q) :=
      disjoint_sdiff_self_left.mono_right Finset.inter_subset_right
    have hp_split : (∑ i ∈ A_ p \ A_ q, v i) + z = y := by
      dsimp [z]
      rw [← Finset.sum_union hdisj_p, Finset.sdiff_union_inter, hA_sum p]
    have hdisj_q : Disjoint (A_ q \ A_ p) (A_ p ∩ A_ q) :=
      disjoint_sdiff_self_left.mono_right Finset.inter_subset_left
    have hq_split : (∑ i ∈ A_ q \ A_ p, v i) + z = y := by
      dsimp [z]
      rw [← Finset.sum_union hdisj_q, Finset.inter_comm (A_ p) (A_ q),
        Finset.sdiff_union_inter, hA_sum q]
    have hlt_y : y - z < y := by omega
    have hsum1 : ∑ i ∈ A_ p \ A_ q, v i = y - z := by omega
    have hsum2 : ∑ i ∈ A_ q \ A_ p, v i = y - z := by omega
    have hne_diff : A_ p \ A_ q ≠ A_ q \ A_ p := by
      intro heq
      have hdisj : Disjoint (A_ p \ A_ q) (A_ q \ A_ p) := disjoint_sdiff_sdiff
      rw [heq] at hdisj
      have hemp2 : A_ q \ A_ p = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp hdisj
      have hsub1 : A_ q ⊆ A_ p := Finset.sdiff_eq_empty_iff_subset.mp hemp2
      have hemp1 : A_ p \ A_ q = ∅ := heq ▸ hemp2
      have hsub2 : A_ p ⊆ A_ q := Finset.sdiff_eq_empty_iff_subset.mp hemp1
      exact hpq (hA_inj (Finset.Subset.antisymm hsub2 hsub1))
    have hgt1 : 1 < Fintype.card {S : Finset (Fin N) // ∑ i ∈ S, v i = y - z} := by
      rw [Fintype.one_lt_card_iff]
      refine ⟨⟨A_ p \ A_ q, hsum1⟩, ⟨A_ q \ A_ p, hsum2⟩, ?_⟩
      intro h
      exact hne_diff (congrArg Subtype.val h)
    exact hy_min (y - z) hlt_y hgt1
  let j : ℕ := k / 2
  let I_pow : Finset (Finset (Fin k)) := Finset.univ.powersetCard j
  have hI_card : I_pow.card = Nat.choose k j := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  have hUnion_sum : ∀ I : Finset (Fin k), I ∈ I_pow →
      ∑ i ∈ I.biUnion A_, v i = j * y := by
    intro I hI
    have hI_len : I.card = j := (Finset.mem_powersetCard.mp hI).2
    rw [Finset.sum_biUnion fun p _ q _ hpq ↦ hA_disj p q hpq]
    simp only [hA_sum, Finset.sum_const, smul_eq_mul, hI_len]
  have hUnion_inj : Function.Injective (fun I : Finset (Fin k) ↦ I.biUnion A_) := by
    intro I₁ I₂ heq
    dsimp only at heq
    ext p
    constructor
    · intro hp
      obtain ⟨a, ha⟩ := hA_ne p
      have ha_in : a ∈ I₁.biUnion A_ := Finset.mem_biUnion.mpr ⟨p, hp, ha⟩
      rw [heq, Finset.mem_biUnion] at ha_in
      obtain ⟨q, hq, haq⟩ := ha_in
      by_cases hpq : p = q
      · exact hpq ▸ hq
      · exact False.elim (Finset.disjoint_left.mp (hA_disj p q hpq) ha haq)
    · intro hp
      obtain ⟨a, ha⟩ := hA_ne p
      have ha_in : a ∈ I₂.biUnion A_ := Finset.mem_biUnion.mpr ⟨p, hp, ha⟩
      rw [← heq, Finset.mem_biUnion] at ha_in
      obtain ⟨q, hq, haq⟩ := ha_in
      by_cases hpq : p = q
      · exact hpq ▸ hq
      · exact False.elim (Finset.disjoint_left.mp (hA_disj p q hpq) ha haq)
  let imgs : Finset {S : Finset (Fin N) // ∑ i ∈ S, v i = j * y} :=
    I_pow.attach.image fun I ↦ ⟨I.1.biUnion A_, hUnion_sum I.1 I.2⟩
  have himgs_card :
      Nat.choose k j ≤ Fintype.card {S : Finset (Fin N) // ∑ i ∈ S, v i = j * y} := by
    have hinj_att : Function.Injective
        (fun I : {I // I ∈ I_pow} ↦ (⟨I.1.biUnion A_, hUnion_sum I.1 I.2⟩ :
          {S : Finset (Fin N) // ∑ i ∈ S, v i = j * y})) := by
      intro I₁ I₂ h
      exact Subtype.ext (hUnion_inj (congrArg Subtype.val h))
    have hcard_eq : imgs.card = I_pow.card := by
      rw [Finset.card_image_of_injective _ hinj_att, Finset.card_attach]
    rw [← hI_card, ← hcard_eq]
    exact Finset.card_le_univ imgs
  have hchoose_ge : k ≤ Nat.choose k j := by
    simpa [Nat.choose_one_right] using Nat.choose_le_middle 1 k
  have hjy_mem : ((j * y : ℕ) : ℝ) ∈ achievementSet x := by
    have hpos : 0 < Fintype.card {S : Finset (Fin N) // ∑ i ∈ S, v i = j * y} := by omega
    obtain ⟨⟨S, hS⟩⟩ := Fintype.card_pos_iff.mp hpos
    rw [← hS]
    exact hmem_nat S
  have hcjy_mem : cardinalFun x ((j * y : ℕ) : ℝ) ∈ insert (1 : Cardinal) A := by
    rw [← hvR, mem_cardinalRange_iff]
    exact ⟨((j * y : ℕ) : ℝ), hjy_mem, rfl⟩
  have hcjy_gt1 : (1 : Cardinal) < cardinalFun x ((j * y : ℕ) : ℝ) := by
    rw [hcf_nat (j * y)]
    exact_mod_cast (by omega : 1 < Fintype.card {S : Finset (Fin N) // ∑ i ∈ S, v i = j * y})
  have hcjy_A : cardinalFun x ((j * y : ℕ) : ℝ) ∈ A :=
    (Set.mem_insert_iff.mp hcjy_mem).resolve_left hcjy_gt1.ne'
  obtain ⟨m, _, hm_lt, hm_eq⟩ := hA hcjy_A
  rw [hcf_nat (j * y)] at hm_eq
  have hcard_eq : Fintype.card {S : Finset (Fin N) // ∑ i ∈ S, v i = j * y} = m :=
    Nat.cast_inj.mp hm_eq
  have hj_eq : j = k / 2 := rfl
  rw [hj_eq] at himgs_card hchoose_ge hcard_eq
  omega

/-- If `k ≥ 4`, `A ≠ {1}`, and `A ⊆ {1, k, k + 1, ..., Nat.choose k (k / 2) - 1}`, then
`A ∉ FClass`. -/
theorem notMem_FClass_of_subset_insert_Icc {k : ℕ} (hk : 4 ≤ k) {A : Set Cardinal}
    (hAne : A ≠ {1})
    (hA : A ⊆ insert (1 : Cardinal)
      {c : Cardinal | ∃ m : ℕ, k ≤ m ∧ m < Nat.choose k (k / 2) ∧ c = m}) :
    A ∉ FClass := by
  intro hF
  have hR : A ∈ RClass := by
    rw [mem_RClass_iff]
    exact Or.inr (Or.inr (Or.inr hF))
  have h1 : (1 : Cardinal) ∈ A := one_mem_of_mem_RClass hR
  let B : Set Cardinal := A \ {1}
  have hBne : B.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have hsub : A ⊆ ({1} : Set Cardinal) := Set.sdiff_eq_empty.mp hemp
    exact hAne (Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr h1))
  have hB_sub : B ⊆ {c : Cardinal | ∃ m : ℕ, k ≤ m ∧ m < Nat.choose k (k / 2) ∧ c = m} := by
    intro c hc
    rcases Set.mem_insert_iff.mp (hA hc.1) with rfl | hrest
    · exact False.elim (hc.2 rfl)
    · exact hrest
  have hA_eq : insert (1 : Cardinal) B = A := Set.insert_sdiff_singleton.trans
    (Set.insert_eq_of_mem h1)
  have hnot := insert_one_notMem_FClass_of_subset_Icc hk hBne hB_sub
  rw [hA_eq] at hnot
  exact hnot hF

/-- Corollary to `insert_one_notMem_FClass_of_subset_Icc` for `k = 4, 5, 6`. Here `A ≠ {1}`
makes explicit the paper's tacit assumption needed because `{1} ∈ FClass`. -/
theorem subset_notMem_FClass_cor {A : Set Cardinal} (hAne : A ≠ {1})
    (hA : A ⊆ ({1, 4, 5} : Set Cardinal) ∨
      A ⊆ ({1, 5, 6, 7, 8, 9} : Set Cardinal) ∨
      A ⊆ insert (1 : Cardinal) {c : Cardinal | ∃ m : ℕ, 6 ≤ m ∧ m ≤ 19 ∧ c = m}) :
    A ∉ FClass := by
  rcases hA with h1 | h2 | h3
  · refine notMem_FClass_of_subset_insert_Icc (k := 4) (by omega) hAne (h1.trans ?_)
    intro c hc
    have hch : Nat.choose 4 (4 / 2) = 6 := by decide
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨4, by omega, by omega, by norm_num⟩
    · exact Set.mem_insert_of_mem _ ⟨5, by omega, by omega, by norm_num⟩
  · refine notMem_FClass_of_subset_insert_Icc (k := 5) (by omega) hAne (h2.trans ?_)
    intro c hc
    have hch : Nat.choose 5 (5 / 2) = 10 := by decide
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨5, by omega, by omega, by norm_num⟩
    · exact Set.mem_insert_of_mem _ ⟨6, by omega, by omega, by norm_num⟩
    · exact Set.mem_insert_of_mem _ ⟨7, by omega, by omega, by norm_num⟩
    · exact Set.mem_insert_of_mem _ ⟨8, by omega, by omega, by norm_num⟩
    · exact Set.mem_insert_of_mem _ ⟨9, by omega, by omega, by norm_num⟩
  · refine notMem_FClass_of_subset_insert_Icc (k := 6) (by omega) hAne (h3.trans ?_)
    intro c hc
    have hch : Nat.choose 6 (6 / 2) = 20 := by decide
    rcases Set.mem_insert_iff.mp hc with rfl | ⟨m, hm1, hm2, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨m, hm1, by omega, rfl⟩

/-! ### Comparison of `FClass` and `CClass`, and open problem -/

/-- `FClass ⊆ CClass`: every finite-achievement cardinal range is also realized by a Cantor
set. -/
theorem FClass_subset_CClass : FClass ⊆ CClass := by
  intro M hM
  rw [← mulFamily_FClass_CClass, mem_mulFamily_iff]
  exact ⟨M, hM, {1}, singleton_one_mem_CClass, (mulSet_singleton_one M).symm⟩

/-- Every set in `FClass` is a finite set of natural numbers (viewed in `Cardinal`). -/
theorem FClass_subset_fin :
    FClass ⊆ {M : Set Cardinal | M.Finite ∧ ∀ c ∈ M, ∃ n : ℕ, c = n} := by
  intro M hM
  obtain ⟨k, v, -, hv_pos, hvR⟩ := exists_pos_nat_of_mem_FClass hM
  have hv_ne : ∀ i : Fin k, (v i : ℝ) ≠ 0 := fun i ↦ Nat.cast_ne_zero.mpr (hv_pos i).ne'
  rw [← hvR]
  refine ⟨?_, ?_⟩
  · rw [cardinalRange_def]
    exact (finite_achievementSet_extendFin _).image _
  · intro c hc
    rw [mem_cardinalRange_iff] at hc
    obtain ⟨t, _, rfl⟩ := hc
    rw [cardinalFun_extendFin hv_ne t, Cardinal.mk_fintype]
    exact ⟨_, rfl⟩

/-- Combined inclusion `FClass ⊆ {M ∈ CClass | M.Finite ∧ ∀ c ∈ M, ∃ n : ℕ, c = n}`. -/
theorem FClass_subset_CClass_inter_fin :
    FClass ⊆ {M ∈ CClass | M.Finite ∧ ∀ c ∈ M, ∃ n : ℕ, c = n} :=
  fun _ hM ↦ ⟨FClass_subset_CClass hM, FClass_subset_fin hM⟩

/-- Open problem from Section 8: does `FClass` coincide with the collection of all finite
subsets of natural numbers belonging to `CClass`? -/
def ProblemFClassEqCClassFin : Prop :=
  FClass = {M ∈ CClass | M.Finite ∧ ∀ c ∈ M, ∃ n : ℕ, c = n}

/-- Definitional unfolding of `ProblemFClassEqCClassFin`. -/
theorem problemFClassEqCClassFin_def :
    ProblemFClassEqCClassFin ↔
      FClass = {M ∈ CClass | M.Finite ∧ ∀ c ∈ M, ∃ n : ℕ, c = n} :=
  Iff.rfl

end Papers.arxiv_2508_13016
