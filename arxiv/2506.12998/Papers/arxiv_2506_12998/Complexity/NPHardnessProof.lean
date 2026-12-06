module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedangi Bengali, Nikolaj Tatti, Iiro
   Kumpulainen, Florian Adriaens, Nate Veldt, "The Densest SWAMP problem: subhypergraphs with
   arbitrary monotonic partial edge rewards", arXiv:2506.12998,
   https://arxiv.org/abs/2506.12998. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12998.Complexity.NPHardnessHypergraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Containment `S ⊆ O`, Independence `lem:ind`, and Exact Equivalence

Proves the remaining Appendix A theorems on `swampOfCubic`:

* **Lemma `S ⊆ O`** (`subset_S_of_isOptimal`): every optimal subhypergraph contains all of `S`.
* **Lemma `lem:ind`** (`isIndep_projW_of_isOptimal`): `O ∩ W` is an independent set of `inst`.
* **Exact density formula** (`swampOfCubic_density_union_indep`) and **exact threshold
  equivalence** (`npHard_exact_equivalence`) for Theorem `prop:nphard`.

## Main results

* `Papers.arxiv_2506_12998.subset_S_of_isOptimal`: Lemma `S ⊆ O`.
* `Papers.arxiv_2506_12998.isIndep_projW_of_isOptimal`: Lemma `lem:ind`.
* `Papers.arxiv_2506_12998.npHard_exact_equivalence`: exact threshold equivalence.
-/

public section

namespace Papers.arxiv_2506_12998

/-! ### Lemma `S ⊆ O` (`main.tex:868–928`) -/

/-- **Lemma `S ⊆ O`** (`main.tex:868–928`): every optimal subhypergraph `O` of `swampOfCubic`
contains all auxiliary vertices `S`, proved via sharp repaired Lemma `lem:f1` and repaired `K`. -/
theorem subset_S_of_isOptimal (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (P : NPHardParams k r) (inst : CubicGraphInstance) (hC : inst.IsCubic)
    {O : Finset (Fin inst.numVerts ⊕ Fin (P.ell inst.numVerts inst.edges.length))}
    (hO : (swampOfCubic k r hr P inst hC).IsOptimal O) :
    auxVerts inst.numVerts (P.ell inst.numVerts inst.edges.length) ⊆ O := by
  let n := inst.numVerts
  let m := inst.edges.length
  let ℓ := P.ell n m
  let H := swampOfCubic k r hr P inst hC
  by_contra hnot
  set T := projS O
  set c := (projW O).card
  set d := T.card
  -- First show T is nonempty (1 ≤ d) and d < ℓ.
  have hT_ne : T.Nonempty := by
    by_cases hW : (projW O).Nonempty
    · obtain ⟨v, hv⟩ := hW
      have hen := lem_enough k r hr P inst hC hO hv
      have hK := P.one_le_K hr
      have hpos : 0 < (Finset.univ.filter fun s : Fin (P.K * P.b) ↦
          (projS O ∩ npSPartB P n m v s).Nonempty).card :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hen
      obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hs).2
      exact ⟨x, (Finset.mem_inter.mp hx).1⟩
    · obtain ⟨x, hx⟩ := hO.nonempty
      rcases x with u | s
      · exact False.elim (hW ⟨u, mem_projW.mpr hx⟩)
      · exact ⟨s, mem_projS.mpr hx⟩
  have hd_pos : 1 ≤ d := hT_ne.card_pos
  have hd_lt : d < ℓ := by
    have hle : d ≤ ℓ := by
      calc T.card ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_le_univ T
        _ = ℓ := by simp
    refine lt_of_le_of_ne hle fun heq ↦ hnot ?_
    have hTu : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using heq)
    intro x hx
    rw [auxVerts_eq] at hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hx
    exact mem_projS.mp (show s ∈ T by rw [hTu]; exact Finset.mem_univ s)
  -- Define O' = O ∪ S.
  set O' := O ∪ auxVerts n ℓ
  have hprojW' : projW O' = projW O := by
    ext u; simp [O', projW_eq, auxVerts_eq]
  have hprojS' : projS O' = Finset.univ := by
    ext s; simp [O', projS_eq, auxVerts_eq]
  have hcardO : O.card = c + d := card_eq_projW_add_projS O
  have hcardO' : O'.card = c + ℓ := by
    rw [card_eq_projW_add_projS O', hprojW', hprojS', Finset.card_univ, Fintype.card_fin]
  have hc_le_ℓ : c ≤ ℓ := by
    have hc_le_n : c ≤ n := by
      calc (projW O).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := by simp
    exact hc_le_n.trans (P.ell_ge_n hr n m)
  -- Real positivity facts.
  have hℓ2 : 2 ≤ ℓ := P.two_le_ell hr (m := m) hC.four_le
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ1R : (0 : ℝ) < ((ℓ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcR : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hcdR : (0 : ℝ) < (c : ℝ) + (d : ℝ) := by linarith
  have hcℓR : (0 : ℝ) < (c : ℝ) + (ℓ : ℝ) := by linarith
  have hℓdR : (0 : ℝ) < (ℓ : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < (ℓ : ℝ) := by exact_mod_cast hd_lt
    linarith
  have hα_pos : (0 : ℝ) < (P.alpha n m : ℝ) := by exact_mod_cast P.alpha_pos hr (m := m) hC.four_le
  -- Part 1: lower bound on α * f_1(O')/|O'| - α * f_1(O)/|O|.
  set f1S := score1Complete ℓ P.i (fun a ↦ (r a : ℝ)) Finset.univ
  set f1T := score1Complete ℓ P.i (fun a ↦ (r a : ℝ)) T
  have hf1T_nn : 0 ≤ f1T := by
    dsimp only [f1T]; rw [score1Complete_eq]
    refine Finset.sum_nonneg fun e he ↦ ?_
    have hle : (T ∩ e).card ≤ k := by
      have h1 : (T ∩ e).card ≤ P.i := (Finset.card_le_card Finset.inter_subset_right).trans
        (Finset.mem_powersetCard.mp he).2.le
      exact h1.trans P.hik
    exact_mod_cast hr.nonneg hle
  have hS_div_ℓ : f1S / (ℓ : ℝ) =
      (r 1 : ℝ) * (Nat.choose (ℓ - 1) (P.i - 1) : ℝ) +
        ((P.theta : ℝ) / (P.i : ℝ)) * (Nat.choose (ℓ - 1) (P.i - 1) : ℝ) := by
    have heq := score1Complete_eq_repaired_univ (ℓ := ℓ) (i := P.i)
      (by have := P.hi2; omega) (by omega) (fun a ↦ (r a : ℝ))
    have hth : (P.theta : ℝ) = (r P.i : ℝ) - (P.i : ℝ) * (r 1 : ℝ) := by
      rw [NPHardParams.theta_eq]; push_cast; rfl
    have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓR
    rw [show f1S = score1Complete ℓ P.i (fun a ↦ (r a : ℝ)) Finset.univ from rfl, heq, ← hth]
    field_simp [hℓne]
  have hT_div_d : f1T / (d : ℝ) ≤
      (r 1 : ℝ) * (Nat.choose (ℓ - 1) (P.i - 1) : ℝ) +
        ((P.theta : ℝ) / (P.i : ℝ)) * (Nat.choose (d - 1) (P.i - 1) : ℝ) := by
    have hle := score1Complete_le_repaired (ℓ := ℓ) (i := P.i)
      (by have := P.hi2; omega) (r := fun a ↦ (r a : ℝ))
      (by simp [hr.zero])
      (fun a ha1 ha2 ↦ by exact_mod_cast P.hi_min a ha1 ha2)
      hT_ne
    have hth : (P.theta : ℝ) = (r P.i : ℝ) - (P.i : ℝ) * (r 1 : ℝ) := by
      rw [NPHardParams.theta_eq]; push_cast; rfl
    rw [div_le_iff₀ hdR]
    change score1Complete ℓ P.i (fun a ↦ (r a : ℝ)) T ≤ _
    rw [← hth] at hle
    linarith
  have hdiff_per_node : ((P.theta : ℝ) / (P.i : ℝ)) *
      ((Nat.choose (ℓ - 1) (P.i - 1) : ℝ) - (Nat.choose (d - 1) (P.i - 1) : ℝ)) ≤
      f1S / (ℓ : ℝ) - f1T / (d : ℝ) := by linarith
  have hchoose_le : (Nat.choose (d - 1) (P.i - 1) : ℝ) ≤ (Nat.choose (ℓ - 1) (P.i - 1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose (P.i - 1) (by omega)
  have hθ_pos : (0 : ℝ) < (P.theta : ℝ) := by exact_mod_cast P.theta_pos
  have hi_pos : (0 : ℝ) < (P.i : ℝ) := Nat.cast_pos.mpr (by have := P.hi2; omega)
  have hdiff_nn : 0 ≤ f1S / (ℓ : ℝ) - f1T / (d : ℝ) :=
    le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hchoose_le)) hdiff_per_node
  -- Bound f1S / (c + ℓ) - f1T / (c + d) ≥ (1 / 2) * (f1S / ℓ - f1T / d).
  have hscaled_denom : (d : ℝ) + ((d : ℝ) / (ℓ : ℝ)) * (c : ℝ) ≤ (d : ℝ) + (c : ℝ) := by
    have hdl : (d : ℝ) / (ℓ : ℝ) ≤ 1 := (div_le_one hℓR).mpr (by exact_mod_cast le_of_lt hd_lt)
    nlinarith only [hdl, hcR]
  have hscaled_pos : 0 < (d : ℝ) + ((d : ℝ) / (ℓ : ℝ)) * (c : ℝ) := by positivity
  have hf1T_step : f1T / ((c : ℝ) + (d : ℝ)) ≤
      ((ℓ : ℝ) / ((ℓ : ℝ) + (c : ℝ))) * (f1T / (d : ℝ)) := by
    have heq : ((ℓ : ℝ) / ((ℓ : ℝ) + (c : ℝ))) * (f1T / (d : ℝ)) =
        f1T / ((d : ℝ) + ((d : ℝ) / (ℓ : ℝ)) * (c : ℝ)) := by
      have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓR
      have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdR
      have hℓcne : (ℓ : ℝ) + (c : ℝ) ≠ 0 := by linarith
      field_simp [hℓne, hdne, hℓcne]
    rw [heq]
    have hcd_eq : (c : ℝ) + (d : ℝ) = (d : ℝ) + (c : ℝ) := add_comm _ _
    rw [hcd_eq]
    exact div_le_div_of_nonneg_left hf1T_nn hscaled_pos hscaled_denom
  have hf1S_eq : f1S / ((c : ℝ) + (ℓ : ℝ)) = ((ℓ : ℝ) / ((ℓ : ℝ) + (c : ℝ))) * (f1S / (ℓ : ℝ)) := by
    have hℓne : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓR
    have hℓcne : (ℓ : ℝ) + (c : ℝ) ≠ 0 := by linarith
    have hcℓ_eq : (c : ℝ) + (ℓ : ℝ) = (ℓ : ℝ) + (c : ℝ) := add_comm _ _
    rw [hcℓ_eq]; field_simp [hℓne, hℓcne]
  have hhalf : (1 / 2 : ℝ) ≤ (ℓ : ℝ) / ((ℓ : ℝ) + (c : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have : (c : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hc_le_ℓ
    linarith
  have hf1_diff : (1 / 2 : ℝ) * (((P.theta : ℝ) / (P.i : ℝ)) *
      ((Nat.choose (ℓ - 1) (P.i - 1) : ℝ) - (Nat.choose (d - 1) (P.i - 1) : ℝ))) ≤
      f1S / ((c : ℝ) + (ℓ : ℝ)) - f1T / ((c : ℝ) + (d : ℝ)) := by
    calc _ ≤ (1 / 2 : ℝ) * (f1S / (ℓ : ℝ) - f1T / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff_per_node (by norm_num)
      _ ≤ ((ℓ : ℝ) / ((ℓ : ℝ) + (c : ℝ))) * (f1S / (ℓ : ℝ) - f1T / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hhalf hdiff_nn
      _ = ((ℓ : ℝ) / ((ℓ : ℝ) + (c : ℝ))) * (f1S / (ℓ : ℝ)) -
          ((ℓ : ℝ) / ((ℓ : ℝ) + (c : ℝ))) * (f1T / (d : ℝ)) := by ring
      _ ≤ f1S / ((c : ℝ) + (ℓ : ℝ)) - f1T / ((c : ℝ) + (d : ℝ)) := by
          rw [← hf1S_eq]; linarith
  -- Multiply by α and apply binomial ratio inequality.
  have hchoose_pos : (0 : ℝ) < (Nat.choose (ℓ - 1) (P.i - 1) : ℝ) :=
    Nat.cast_pos.mpr (P.choose_ell_sub_one_pos hr (m := m) hC.four_le)
  have hri_pos : (0 : ℝ) < (r P.i : ℝ) := by exact_mod_cast P.r_i_pos hr
  have hratio_nat : (ℓ - 1) * Nat.choose (d - 1) (P.i - 1) ≤
      (d - 1) * Nat.choose (ℓ - 1) (P.i - 1) :=
    choose_ratio_le P.hi2 hd_pos (le_of_lt hd_lt)
  have hratio_real : ((ℓ - 1 : ℕ) : ℝ) * (Nat.choose (d - 1) (P.i - 1) : ℝ) ≤
      ((d - 1 : ℕ) : ℝ) * (Nat.choose (ℓ - 1) (P.i - 1) : ℝ) := by exact_mod_cast hratio_nat
  have hcast_ℓ1 : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast_d1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast_ℓ1, hcast_d1] at hratio_real
  have hℓ1_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
    linarith
  have hratio_div : ((ℓ : ℝ) - (d : ℝ)) / ((ℓ : ℝ) - 1) ≤
      ((Nat.choose (ℓ - 1) (P.i - 1) : ℝ) - (Nat.choose (d - 1) (P.i - 1) : ℝ)) /
        (Nat.choose (ℓ - 1) (P.i - 1) : ℝ) := by
    rw [div_le_div_iff₀ hℓ1_pos hchoose_pos]
    nlinarith only [hratio_real]
  have hαf1_ge : ((P.theta : ℝ) * (P.beta : ℝ) / (2 * (r P.i : ℝ))) *
      (((ℓ : ℝ) - (d : ℝ)) / ((ℓ : ℝ) - 1)) ≤
      (P.alpha n m : ℝ) * f1S / ((c : ℝ) + (ℓ : ℝ)) -
        (P.alpha n m : ℝ) * f1T / ((c : ℝ) + (d : ℝ)) := by
    have hrew1 : (P.alpha n m : ℝ) * f1S / ((c : ℝ) + (ℓ : ℝ)) -
        (P.alpha n m : ℝ) * f1T / ((c : ℝ) + (d : ℝ)) =
        (P.alpha n m : ℝ) * (f1S / ((c : ℝ) + (ℓ : ℝ)) - f1T / ((c : ℝ) + (d : ℝ))) := by ring
    rw [hrew1]
    have hα_eq : (P.alpha n m : ℝ) =
        (P.beta : ℝ) * (P.i : ℝ) / ((Nat.choose (ℓ - 1) (P.i - 1) : ℝ) * (r P.i : ℝ)) := by
      rw [NPHardParams.alpha_eq]; push_cast; rfl
    have hmul := mul_le_mul_of_nonneg_left hf1_diff (le_of_lt hα_pos)
    have hsimp : (P.alpha n m : ℝ) * ((1 / 2 : ℝ) * (((P.theta : ℝ) / (P.i : ℝ)) *
          ((Nat.choose (ℓ - 1) (P.i - 1) : ℝ) - (Nat.choose (d - 1) (P.i - 1) : ℝ)))) =
        ((P.theta : ℝ) * (P.beta : ℝ) / (2 * (r P.i : ℝ))) *
          (((Nat.choose (ℓ - 1) (P.i - 1) : ℝ) - (Nat.choose (d - 1) (P.i - 1) : ℝ)) /
            (Nat.choose (ℓ - 1) (P.i - 1) : ℝ)) := by
      rw [hα_eq]
      have hine : (P.i : ℝ) ≠ 0 := ne_of_gt hi_pos
      have hcne : (Nat.choose (ℓ - 1) (P.i - 1) : ℝ) ≠ 0 := ne_of_gt hchoose_pos
      have hrine : (r P.i : ℝ) ≠ 0 := ne_of_gt hri_pos
      field_simp [hine, hcne, hrine]
    have hcoef_pos : (0 : ℝ) ≤ (P.theta : ℝ) * (P.beta : ℝ) / (2 * (r P.i : ℝ)) := by
      have hβ : (0 : ℝ) < (P.beta : ℝ) := by exact_mod_cast P.beta_pos hr
      positivity
    calc _ ≤ ((P.theta : ℝ) * (P.beta : ℝ) / (2 * (r P.i : ℝ))) *
            (((Nat.choose (ℓ - 1) (P.i - 1) : ℝ) - (Nat.choose (d - 1) (P.i - 1) : ℝ)) /
              (Nat.choose (ℓ - 1) (P.i - 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio_div hcoef_pos
      _ = _ := hsimp.symm
      _ ≤ _ := hmul
  -- Part 2: lower bound on f_2(O')/|O'| - f_2(O)/|O|.
  have hf2_mono : npScore2 k r P inst hC O ≤ npScore2 k r P inst hC O' := by
    rw [npScore2_eq, npScore2_eq, hprojW', hprojS']
    refine add_le_add (Finset.sum_le_sum fun p _ ↦ ?_) (Finset.sum_le_sum fun p _ ↦ ?_)
    · have hcard_le : (projS O ∩ npSPartA P n m p.1 p.2).card ≤
          (Finset.univ ∩ npSPartA P n m p.1 p.2).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_univ _))
      have hle_k : (projW O ∩ npWPartA inst hC p.1).card +
          (Finset.univ ∩ npSPartA P n m p.1 p.2).card ≤ k := by
        have h1 : (projW O ∩ npWPartA inst hC p.1).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (card_npWPartA inst hC p.1).le
        have h2 : (Finset.univ ∩ npSPartA P n m p.1 p.2).card ≤ P.j - 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans
            (card_npSPartA P n m p.1 p.2).le
        have := P.hj1; have := P.hjk; omega
      exact_mod_cast hr.mono _ _ (Nat.add_le_add_left hcard_le _) hle_k
    · have hcard_le : (projS O ∩ npSPartB P n m p.1 p.2).card ≤
          (Finset.univ ∩ npSPartB P n m p.1 p.2).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right (Finset.subset_univ _))
      have hle_k : (if p.1 ∈ projW O then 1 else 0) +
          (Finset.univ ∩ npSPartB P n m p.1 p.2).card ≤ k := by
        have h2 : (Finset.univ ∩ npSPartB P n m p.1 p.2).card ≤ P.i - 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans
            (card_npSPartB P n m p.1 p.2).le
        have := P.hi2; have := P.hik; split_ifs <;> omega
      exact_mod_cast hr.mono _ _ (Nat.add_le_add_left hcard_le _) hle_k
  have hf2_diff : -((maxRewardQ k r : ℝ) * (3 + (P.b : ℝ))) * (((ℓ : ℝ) - (d : ℝ)) / (ℓ : ℝ)) ≤
      npScore2 k r P inst hC O' / ((c : ℝ) + (ℓ : ℝ)) -
        npScore2 k r P inst hC O / ((c : ℝ) + (d : ℝ)) := by
    have hstep1 : npScore2 k r P inst hC O / ((c : ℝ) + (ℓ : ℝ)) -
        npScore2 k r P inst hC O / ((c : ℝ) + (d : ℝ)) ≤
        npScore2 k r P inst hC O' / ((c : ℝ) + (ℓ : ℝ)) -
          npScore2 k r P inst hC O / ((c : ℝ) + (d : ℝ)) := by
      have := div_le_div_of_nonneg_right hf2_mono (le_of_lt hcℓR)
      linarith
    have hstep2 : npScore2 k r P inst hC O / ((c : ℝ) + (ℓ : ℝ)) -
        npScore2 k r P inst hC O / ((c : ℝ) + (d : ℝ)) =
        -(npScore2 k r P inst hC O *
          (((ℓ : ℝ) - (d : ℝ)) / (((c : ℝ) + (ℓ : ℝ)) * ((c : ℝ) + (d : ℝ))))) := by
      have h1 : (c : ℝ) + (ℓ : ℝ) ≠ 0 := ne_of_gt hcℓR
      have h2 : (c : ℝ) + (d : ℝ) ≠ 0 := ne_of_gt hcdR
      field_simp [h1, h2]; ring
    have hbound := lem_bound k r hr P inst hC hO
    have hfrac_nn : 0 ≤ ((ℓ : ℝ) - (d : ℝ)) / (((c : ℝ) + (ℓ : ℝ)) * ((c : ℝ) + (d : ℝ))) := by
      positivity
    have hstep3 : npScore2 k r P inst hC O *
        (((ℓ : ℝ) - (d : ℝ)) / (((c : ℝ) + (ℓ : ℝ)) * ((c : ℝ) + (d : ℝ)))) ≤
        (maxRewardQ k r : ℝ) * (3 + (P.b : ℝ)) * ((d : ℝ) * (((ℓ : ℝ) - (d : ℝ)) /
          (((c : ℝ) + (ℓ : ℝ)) * ((c : ℝ) + (d : ℝ))))) := by
      have := mul_le_mul_of_nonneg_right hbound hfrac_nn
      linarith
    have hdenom_le : (d : ℝ) * (((ℓ : ℝ) - (d : ℝ)) /
        (((c : ℝ) + (ℓ : ℝ)) * ((c : ℝ) + (d : ℝ)))) ≤ ((ℓ : ℝ) - (d : ℝ)) / (ℓ : ℝ) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hcℓR hcdR) hℓR]
      have hprod : (ℓ : ℝ) * (d : ℝ) ≤ ((c : ℝ) + (ℓ : ℝ)) * ((c : ℝ) + (d : ℝ)) := by
        nlinarith only [hcR, hdR, hℓR]
      nlinarith only [hprod, hℓdR]
    have hRb_nn : (0 : ℝ) ≤ (maxRewardQ k r : ℝ) * (3 + (P.b : ℝ)) := by
      have hR : (0 : ℝ) < (maxRewardQ k r : ℝ) := by exact_mod_cast P.maxReward_pos hr
      positivity
    have hstep4 := mul_le_mul_of_nonneg_left hdenom_le hRb_nn
    linarith only [hstep1, hstep2, hstep3, hstep4]
  -- Combine Parts 1 & 2 to derive H.density O < H.density O', contradicting hO.
  have hgt_coef : (maxRewardQ k r : ℝ) * (3 + (P.b : ℝ)) <
      (P.theta : ℝ) * (P.beta : ℝ) / (2 * (r P.i : ℝ)) := by
    exact_mod_cast P.maxReward_mul_lt_theta_beta hr
  have hfrac_gt : ((ℓ : ℝ) - (d : ℝ)) / (ℓ : ℝ) < ((ℓ : ℝ) - (d : ℝ)) / ((ℓ : ℝ) - 1) :=
    div_lt_div_of_pos_left hℓdR hℓ1_pos (by linarith)
  have hstrict : (0 : ℝ) <
      ((P.theta : ℝ) * (P.beta : ℝ) / (2 * (r P.i : ℝ))) * (((ℓ : ℝ) - (d : ℝ)) / ((ℓ : ℝ) - 1)) -
        (maxRewardQ k r : ℝ) * (3 + (P.b : ℝ)) * (((ℓ : ℝ) - (d : ℝ)) / (ℓ : ℝ)) := by
    have hcoef_pos : (0 : ℝ) < (P.theta : ℝ) * (P.beta : ℝ) / (2 * (r P.i : ℝ)) := by
      have hβ : (0 : ℝ) < (P.beta : ℝ) := by exact_mod_cast P.beta_pos hr
      positivity
    have h1 : ((P.theta : ℝ) * (P.beta : ℝ) / (2 * (r P.i : ℝ))) *
          (((ℓ : ℝ) - (d : ℝ)) / (ℓ : ℝ)) <
        ((P.theta : ℝ) * (P.beta : ℝ) / (2 * (r P.i : ℝ))) *
          (((ℓ : ℝ) - (d : ℝ)) / ((ℓ : ℝ) - 1)) :=
      mul_lt_mul_of_pos_left hfrac_gt hcoef_pos
    have h2 : (maxRewardQ k r : ℝ) * (3 + (P.b : ℝ)) * (((ℓ : ℝ) - (d : ℝ)) / (ℓ : ℝ)) <
        ((P.theta : ℝ) * (P.beta : ℝ) / (2 * (r P.i : ℝ))) * (((ℓ : ℝ) - (d : ℝ)) / (ℓ : ℝ)) :=
      mul_lt_mul_of_pos_right hgt_coef (div_pos hℓdR hℓR)
    linarith only [h1, h2]
  have hdens_lt : H.density O < H.density O' := by
    rw [SwampHypergraph.density_eq_div, SwampHypergraph.density_eq_div]
    rw [swampOfCubic_score_eq, swampOfCubic_score_eq, hprojS', hcardO, hcardO']
    push_cast
    rw [add_div, add_div]
    linarith only [hαf1_ge, hf2_diff, hstrict]
  have hO'_le : H.density O' ≤ H.density O :=
    hO.le_density O' (hO.nonempty.mono Finset.subset_union_left)
  linarith only [hdens_lt, hO'_le]

/-! ### Lemma `lem:ind` (`main.tex:930–946`) -/

/-- **Lemma `lem:ind`** (`main.tex:930–946`): for an optimal subhypergraph `O` of `swampOfCubic`,
`O ∩ W` is an independent set of `inst`. -/
theorem isIndep_projW_of_isOptimal (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (P : NPHardParams k r) (inst : CubicGraphInstance) (hC : inst.IsCubic)
    {O : Finset (Fin inst.numVerts ⊕ Fin (P.ell inst.numVerts inst.edges.length))}
    (hO : (swampOfCubic k r hr P inst hC).IsOptimal O) :
    ∀ ei : Fin inst.edges.length, ¬(npWPartA inst hC ei ⊆ projW O) := by
  let n := inst.numVerts
  let m := inst.edges.length
  let ℓ := P.ell n m
  let H := swampOfCubic k r hr P inst hC
  have hℓ2 : 2 ≤ ℓ := P.two_le_ell hr (m := m) hC.four_le
  have hS_sub : auxVerts n ℓ ⊆ O := subset_S_of_isOptimal k r hr P inst hC hO
  have hprojS_univ : projS O = Finset.univ := by
    ext s
    simp only [projS_eq, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hS_sub (by rw [auxVerts_eq]; exact Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩)
  intro ei₀ hsub₀
  have hv₀ := hC.edges_valid _ (List.getElem_mem ei₀.isLt)
  let u : Fin n := ⟨(inst.edges[ei₀.val]).1, lt_trans hv₀.1 hv₀.2⟩
  have hu_in_e0 : u ∈ npWPartA inst hC ei₀ := by simp [npWPartA_eq, u]
  have hu_in_W : u ∈ projW O := hsub₀ hu_in_e0
  -- {Sum.inl u} ⊂ O because auxVerts ⊆ O is nonempty and disjoint from {Sum.inl u}.
  have hss : ({Sum.inl u} : Finset _) ⊂ O := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.singleton_subset_iff.mpr (mem_projW.mp hu_in_W), fun heq ↦ ?_⟩
    have h0 : (⟨0, by omega⟩ : Fin ℓ) ∈ projS O := by
      rw [hprojS_univ]; exact Finset.mem_univ _
    have hmem := mem_projS.mp h0
    rw [← heq, Finset.mem_singleton] at hmem
    exact Sum.inr_ne_inl hmem
  have hS_ne : (auxVerts n ℓ).Nonempty := by
    refine ⟨Sum.inr ⟨0, by omega⟩, ?_⟩
    rw [auxVerts_eq]
    exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hbeta_le : (P.beta : ℝ) ≤ H.score O - H.score (O \ {Sum.inl u}) := by
    have h1 := swampOfCubic_density_auxVerts_ge_beta k r hr P inst hC
    have h2 := hO.le_density _ hS_ne
    have h3 := H.sub_marginal_ge_density_of_isOptimal hO (Finset.singleton_nonempty _) hss
    rw [Finset.card_singleton, Nat.cast_one, div_one] at h3
    linarith
  -- Evaluate H.score O - H.score (O \ {Sum.inl u}) exactly since projS O = Finset.univ.
  rw [score_sub_inl_eq k r hr P inst hC O hu_in_W, hprojS_univ] at hbeta_le
  set inc := Finset.univ.filter fun ei : Fin m ↦ u ∈ npWPartA inst hC ei
  set both := inc.filter fun ei : Fin m ↦ npWPartA inst hC ei ⊆ projW O
  set single := inc.filter fun ei : Fin m ↦ ¬(npWPartA inst hC ei ⊆ projW O)
  have hinc_card : inc.card = 3 := card_incident_npWPartA inst hC u
  have hsplit_inc : both.card + single.card = 3 := by
    have hdisj : Disjoint both single := Finset.disjoint_filter_filter_not inc _ _
    have hunion : both ∪ single = inc := Finset.filter_union_filter_not_eq _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hinc_card]
  have hboth_pos : 1 ≤ both.card := by
    refine Finset.card_pos.mpr ⟨ei₀, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_in_e0⟩, hsub₀⟩⟩
  -- Compute the E_2 \ E_2' sum.
  have hsumA : (∑ ei ∈ inc, ∑ s : Fin P.K,
      (deltaQ r ((projW O ∩ npWPartA inst hC ei).card +
        (Finset.univ ∩ npSPartA P n m ei s).card) : ℝ)) =
      (both.card : ℝ) * (P.K : ℝ) * (deltaQ r (P.j + 1) : ℝ) +
        (single.card : ℝ) * (P.K : ℝ) * (deltaQ r P.j : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not inc (fun ei : Fin m ↦ npWPartA inst hC ei ⊆ projW O)]
    congr 1
    · have hterm : ∀ ei ∈ both,
          (∑ s : Fin P.K,
            (deltaQ r ((projW O ∩ npWPartA inst hC ei).card +
              (Finset.univ ∩ npSPartA P n m ei s).card) : ℝ)) =
          (P.K : ℝ) * (deltaQ r (P.j + 1) : ℝ) := by
        intro ei hei
        have hsub : npWPartA inst hC ei ⊆ projW O := (Finset.mem_filter.mp hei).2
        have hw : (projW O ∩ npWPartA inst hC ei).card = 2 := by
          rw [Finset.inter_eq_right.mpr hsub, card_npWPartA]
        have hs : ∀ s : Fin P.K, (Finset.univ ∩ npSPartA P n m ei s).card = P.j - 1 := fun s ↦ by
          rw [Finset.univ_inter, card_npSPartA]
        have heq : ∀ s : Fin P.K,
            (projW O ∩ npWPartA inst hC ei).card + (Finset.univ ∩ npSPartA P n m ei s).card =
            P.j + 1 := fun s ↦ by rw [hw, hs s]; have := P.hj1; omega
        simp_rw [heq]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
    · have hterm : ∀ ei ∈ single,
          (∑ s : Fin P.K,
            (deltaQ r ((projW O ∩ npWPartA inst hC ei).card +
              (Finset.univ ∩ npSPartA P n m ei s).card) : ℝ)) =
          (P.K : ℝ) * (deltaQ r P.j : ℝ) := by
        intro ei hei
        have hu_ei : u ∈ npWPartA inst hC ei :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hei).1).2
        have hnot : ¬(npWPartA inst hC ei ⊆ projW O) := (Finset.mem_filter.mp hei).2
        have hw : (projW O ∩ npWPartA inst hC ei).card = 1 := by
          have hge1 : 1 ≤ (projW O ∩ npWPartA inst hC ei).card :=
            Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨hu_in_W, hu_ei⟩⟩
          have hle2 : (projW O ∩ npWPartA inst hC ei).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_right).trans (card_npWPartA inst hC ei).le
          have hne2 : (projW O ∩ npWPartA inst hC ei).card ≠ 2 := by
            intro h2
            have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (by rw [card_npWPartA inst hC ei, h2])
            exact hnot (heq ▸ Finset.inter_subset_left)
          omega
        have hs : ∀ s : Fin P.K, (Finset.univ ∩ npSPartA P n m ei s).card = P.j - 1 := fun s ↦ by
          rw [Finset.univ_inter, card_npSPartA]
        have heq : ∀ s : Fin P.K,
            (projW O ∩ npWPartA inst hC ei).card + (Finset.univ ∩ npSPartA P n m ei s).card =
            P.j := fun s ↦ by rw [hw, hs s]; have := P.hj1; omega
        simp_rw [heq]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
  -- Compute the E_2' sum.
  have hsumB : (∑ s : Fin (P.K * P.b),
      (deltaQ r (1 + (Finset.univ ∩ npSPartB P n m u s).card) : ℝ)) =
      (P.K : ℝ) * (P.b : ℝ) * (deltaQ r P.i : ℝ) := by
    have heq : ∀ s : Fin (P.K * P.b),
        1 + (Finset.univ ∩ npSPartB P n m u s).card = P.i := fun s ↦ by
      rw [Finset.univ_inter, card_npSPartB]; have := P.hi2; omega
    simp_rw [heq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hsumA, hsumB] at hbeta_le
  -- Contradict β = K * (5 δ(j) + δ(j + 1)) / 2 + K * b * δ(i) since both.card ≥ 1 and η > 0.
  have hβ_eq : (P.beta : ℝ) =
      (P.K : ℝ) * ((5 * (deltaQ r P.j : ℝ) + (deltaQ r (P.j + 1) : ℝ)) / 2) +
        (P.K : ℝ) * (P.b : ℝ) * (deltaQ r P.i : ℝ) := by
    rw [NPHardParams.beta_eq]; push_cast; rfl
  rw [hβ_eq] at hbeta_le
  have hKpos : (0 : ℝ) < (P.K : ℝ) := Nat.cast_pos.mpr (P.one_le_K hr)
  have hηpos : (0 : ℝ) < (deltaQ r P.j : ℝ) - (deltaQ r (P.j + 1) : ℝ) := by
    rw [← Rat.cast_sub, ← NPHardParams.eta_eq]
    exact_mod_cast P.eta_pos
  have hsing_cast : (single.card : ℝ) = 3 - (both.card : ℝ) := by
    have : (both.card : ℝ) + (single.card : ℝ) = 3 := by exact_mod_cast hsplit_inc
    linarith
  have hboth_ge1 : (1 : ℝ) ≤ (both.card : ℝ) := by exact_mod_cast hboth_pos
  rw [hsing_cast] at hbeta_le
  have hdiff : (P.K : ℝ) * (((both.card : ℝ) - 1 / 2) *
      ((deltaQ r P.j : ℝ) - (deltaQ r (P.j + 1) : ℝ))) ≤ 0 := by linarith
  have hpos : 0 < (P.K : ℝ) * (((both.card : ℝ) - 1 / 2) *
      ((deltaQ r P.j : ℝ) - (deltaQ r (P.j + 1) : ℝ))) := by
    have : 0 < (both.card : ℝ) - 1 / 2 := by linarith
    positivity
  linarith

/-! ### Exact density of `S ∪ I` and exact threshold equivalence (`main.tex:948–974`) -/

/-- Exact density of `I.map inl ∪ S` for any independent set `I ⊆ Fin n` of `inst`:
`Γ(S ∪ I) = (β ℓ + ω + |I| · (K b δ(i) + 3 K δ(j))) / (ℓ + |I|) = P.threshold n m |I|`. -/
theorem swampOfCubic_density_union_indep (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (P : NPHardParams k r) (inst : CubicGraphInstance) (hC : inst.IsCubic)
    {I : Finset (Fin inst.numVerts)}
    (hI : ∀ ei : Fin inst.edges.length, ¬(npWPartA inst hC ei ⊆ I)) :
    (swampOfCubic k r hr P inst hC).density
      (I.map Function.Embedding.inl ∪
        auxVerts inst.numVerts (P.ell inst.numVerts inst.edges.length)) =
      (P.threshold inst.numVerts inst.edges.length I.card : ℝ) := by
  let n := inst.numVerts
  let m := inst.edges.length
  let ℓ := P.ell n m
  let X := I.map Function.Embedding.inl ∪ auxVerts n ℓ
  have hprojW : projW X = I := by ext u; simp [X, projW_eq, auxVerts_eq]
  have hprojS : projS X = Finset.univ := by ext s; simp [X, projS_eq, auxVerts_eq]
  have hcard : X.card = I.card + ℓ := by
    rw [card_eq_projW_add_projS, hprojW, hprojS, Finset.card_univ, Fintype.card_fin]
  have hscore1 : (P.alpha n m : ℝ) *
      score1Complete ℓ P.i (fun a ↦ (r a : ℝ)) Finset.univ = (P.beta : ℝ) * (ℓ : ℝ) := by
    rw [score1Complete_univ, ← mul_assoc]
    exact_mod_cast P.alpha_mul_choose_mul_r hr (m := m) hC.four_le
  -- Compute npScore2 X exactly.
  have hscore2 : npScore2 k r P inst hC X =
      (P.omega n m : ℝ) + (I.card : ℝ) * (P.stepGain : ℝ) := by
    rw [npScore2_eq]
    rw [hprojW, hprojS]
    -- Part A: edges in E_2 \ E_2'.
    set hit := Finset.univ.filter fun ei : Fin m ↦ (I ∩ npWPartA inst hC ei).Nonempty
    set miss := Finset.univ.filter fun ei : Fin m ↦ ¬(I ∩ npWPartA inst hC ei).Nonempty
    have hhit_card : hit.card = 3 * I.card := card_edges_meeting_indep inst hC hI
    have hsplit_m : hit.card + miss.card = m := by
      have hdisj : Disjoint hit miss := Finset.disjoint_filter_filter_not Finset.univ _ _
      have hunion : hit ∪ miss = Finset.univ := Finset.filter_union_filter_not_eq _ _
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hA : (∑ p : Fin m × Fin P.K,
        (r ((I ∩ npWPartA inst hC p.1).card +
            (Finset.univ ∩ npSPartA P n m p.1 p.2).card) : ℝ)) =
        (m : ℝ) * (P.K : ℝ) * (r (P.j - 1) : ℝ) +
          3 * (I.card : ℝ) * (P.K : ℝ) * (deltaQ r P.j : ℝ) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun ei : Fin m ↦ (I ∩ npWPartA inst hC ei).Nonempty)]
      have hhit_sum : ∑ ei ∈ hit, ∑ s : Fin P.K,
          (r ((I ∩ npWPartA inst hC ei).card + (Finset.univ ∩ npSPartA P n m ei s).card) : ℝ) =
          (hit.card : ℝ) * (P.K : ℝ) * (r P.j : ℝ) := by
        have hterm : ∀ ei ∈ hit,
            (∑ s : Fin P.K,
              (r ((I ∩ npWPartA inst hC ei).card + (Finset.univ ∩ npSPartA P n m ei s).card) : ℝ)) =
            (P.K : ℝ) * (r P.j : ℝ) := by
          intro ei hei
          have hne : (I ∩ npWPartA inst hC ei).Nonempty := (Finset.mem_filter.mp hei).2
          have hw : (I ∩ npWPartA inst hC ei).card = 1 := by
            have hge1 := hne.card_pos
            have hle2 : (I ∩ npWPartA inst hC ei).card ≤ 2 :=
              (Finset.card_le_card Finset.inter_subset_right).trans (card_npWPartA inst hC ei).le
            have hne2 : (I ∩ npWPartA inst hC ei).card ≠ 2 := by
              intro h2
              exact hI ei ((Finset.eq_of_subset_of_card_le Finset.inter_subset_right
                (by rw [card_npWPartA inst hC ei, h2])) ▸ Finset.inter_subset_left)
            omega
          have heq : ∀ s : Fin P.K,
              (I ∩ npWPartA inst hC ei).card + (Finset.univ ∩ npSPartA P n m ei s).card = P.j :=
            fun s ↦ by rw [hw, Finset.univ_inter, card_npSPartA]; have := P.hj1; omega
          simp_rw [heq]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      have hmiss_sum : ∑ ei ∈ miss, ∑ s : Fin P.K,
          (r ((I ∩ npWPartA inst hC ei).card + (Finset.univ ∩ npSPartA P n m ei s).card) : ℝ) =
          (miss.card : ℝ) * (P.K : ℝ) * (r (P.j - 1) : ℝ) := by
        have hterm : ∀ ei ∈ miss,
            (∑ s : Fin P.K,
              (r ((I ∩ npWPartA inst hC ei).card + (Finset.univ ∩ npSPartA P n m ei s).card) : ℝ)) =
            (P.K : ℝ) * (r (P.j - 1) : ℝ) := by
          intro ei hei
          have h0 : (I ∩ npWPartA inst hC ei).card = 0 := by
            rw [Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hei).2, Finset.card_empty]
          have heq : ∀ s : Fin P.K,
              (I ∩ npWPartA inst hC ei).card + (Finset.univ ∩ npSPartA P n m ei s).card =
              P.j - 1 := fun s ↦ by rw [h0, zero_add, Finset.univ_inter, card_npSPartA]
          simp_rw [heq]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hhit_sum, hmiss_sum]
      have hmiss_cast : (miss.card : ℝ) = (m : ℝ) - (hit.card : ℝ) := by
        have : (hit.card : ℝ) + (miss.card : ℝ) = (m : ℝ) := by exact_mod_cast hsplit_m
        linarith
      have hhit_cast : (hit.card : ℝ) = 3 * (I.card : ℝ) := by exact_mod_cast hhit_card
      rw [hmiss_cast, hhit_cast]
      rw [deltaQ_eq]; push_cast; ring
    -- Part B: edges in E_2'.
    have hB : (∑ p : Fin n × Fin (P.K * P.b),
        (r ((if p.1 ∈ I then 1 else 0) +
            (Finset.univ ∩ npSPartB P n m p.1 p.2).card) : ℝ)) =
        (n : ℝ) * (P.K : ℝ) * (P.b : ℝ) * (r (P.i - 1) : ℝ) +
          (I.card : ℝ) * (P.K : ℝ) * (P.b : ℝ) * (deltaQ r P.i : ℝ) := by
      rw [Fintype.sum_prod_type, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : Fin n ↦ u ∈ I)]
      have hf1 : Finset.univ.filter (fun u : Fin n ↦ u ∈ I) = I := by ext u; simp
      set outI := Finset.univ.filter fun u : Fin n ↦ u ∉ I
      have hsplit_n : I.card + outI.card = n := by
        have hdisj : Disjoint (Finset.univ.filter fun u : Fin n ↦ u ∈ I) outI :=
          Finset.disjoint_filter_filter_not Finset.univ _ _
        have hunion : (Finset.univ.filter fun u : Fin n ↦ u ∈ I) ∪ outI = Finset.univ :=
          Finset.filter_union_filter_not_eq _ _
        rw [← hf1, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
          Fintype.card_fin]
      rw [hf1]
      have hin : ∑ u ∈ I, ∑ s : Fin (P.K * P.b),
          (r ((if u ∈ I then 1 else 0) + (Finset.univ ∩ npSPartB P n m u s).card) : ℝ) =
          (I.card : ℝ) * ((P.K : ℝ) * (P.b : ℝ)) * (r P.i : ℝ) := by
        have hterm : ∀ u ∈ I,
            (∑ s : Fin (P.K * P.b),
              (r ((if u ∈ I then 1 else 0) + (Finset.univ ∩ npSPartB P n m u s).card) : ℝ)) =
            ((P.K : ℝ) * (P.b : ℝ)) * (r P.i : ℝ) := by
          intro u hu
          have heq : ∀ s : Fin (P.K * P.b),
              (if u ∈ I then 1 else 0) + (Finset.univ ∩ npSPartB P n m u s).card = P.i :=
            fun s ↦ by
              simp only [hu, ↓reduceIte, Finset.univ_inter, card_npSPartB]; have := P.hi2; omega
          simp_rw [heq]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      have hout : ∑ u ∈ outI, ∑ s : Fin (P.K * P.b),
          (r ((if u ∈ I then 1 else 0) + (Finset.univ ∩ npSPartB P n m u s).card) : ℝ) =
          (outI.card : ℝ) * ((P.K : ℝ) * (P.b : ℝ)) * (r (P.i - 1) : ℝ) := by
        have hterm : ∀ u ∈ outI,
            (∑ s : Fin (P.K * P.b),
              (r ((if u ∈ I then 1 else 0) + (Finset.univ ∩ npSPartB P n m u s).card) : ℝ)) =
            ((P.K : ℝ) * (P.b : ℝ)) * (r (P.i - 1) : ℝ) := by
          intro u hu
          have hnot : u ∉ I := (Finset.mem_filter.mp hu).2
          have heq : ∀ s : Fin (P.K * P.b),
              (if u ∈ I then 1 else 0) + (Finset.univ ∩ npSPartB P n m u s).card = P.i - 1 :=
            fun s ↦ by simp only [hnot, ↓reduceIte, zero_add, Finset.univ_inter, card_npSPartB]
          simp_rw [heq]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hin, hout]
      have hout_cast : (outI.card : ℝ) = (n : ℝ) - (I.card : ℝ) := by
        have : (I.card : ℝ) + (outI.card : ℝ) = (n : ℝ) := by exact_mod_cast hsplit_n
        linarith
      rw [hout_cast]
      rw [deltaQ_eq]; push_cast; ring
    rw [hA, hB]
    rw [NPHardParams.omega_eq, NPHardParams.stepGain_eq]
    push_cast; ring
  rw [SwampHypergraph.density_eq_div, NPHardParams.threshold_eq]
  rw [swampOfCubic_score_eq, hprojS, hscore1, hscore2, hcard]
  push_cast
  rw [add_comm (I.card : ℝ) (ℓ : ℝ), add_assoc]

/-- **Exact equivalence of Appendix A (`main.tex:948–974`)**: for any 3-regular graph `inst`
(`inst.IsCubic`) and any non-corner, non-convex monotonic reward `r` (`NPHardParams k r`),
`inst` has an independent set of size `≥ inst.target` if and only if `swampOfCubic` admits a
nonempty subhypergraph of density `≥ P.threshold inst.numVerts inst.edges.length inst.target`. -/
theorem npHard_exact_equivalence (k : ℕ) (r : ℕ → ℚ) (hr : IsMonotoneRewardQ k r)
    (P : NPHardParams k r) (inst : CubicGraphInstance) (hC : inst.IsCubic) :
    inst ∈ CubicIndependentSet ↔
      ∃ X : Finset (Fin inst.numVerts ⊕ Fin (P.ell inst.numVerts inst.edges.length)),
        X.Nonempty ∧
        (P.threshold inst.numVerts inst.edges.length inst.target : ℝ) ≤
          (swampOfCubic k r hr P inst hC).density X := by
  let n := inst.numVerts
  let m := inst.edges.length
  let ℓ := P.ell n m
  let H := swampOfCubic k r hr P inst hC
  have hℓ2 : 2 ≤ ℓ := P.two_le_ell hr (m := m) hC.four_le
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAB : ((P.beta : ℝ) * (ℓ : ℝ) + (P.omega n m : ℝ)) / (ℓ : ℝ) < (P.stepGain : ℝ) := by
    exact_mod_cast P.base_div_ell_lt_stepGain hr (m := m) hC.four_le
  have hthresh_mono : ∀ c₁ c₂ : ℕ,
      (P.threshold n m c₁ : ℝ) ≤ (P.threshold n m c₂ : ℝ) ↔ c₁ ≤ c₂ := by
    intro c₁ c₂
    have h1 := linearFrac_le_iff hℓpos (Nat.cast_nonneg c₁) (Nat.cast_nonneg c₂) hAB
    rw [NPHardParams.threshold_eq, NPHardParams.threshold_eq]
    push_cast
    exact h1.trans Nat.cast_le
  rw [mem_cubicIndependentSet_iff]
  constructor
  · rintro ⟨_, I, hInd, hcard⟩
    rw [CubicGraphInstance.isIndepSet_iff] at hInd
    obtain ⟨hIv, hIe⟩ := hInd
    let Ifin : Finset (Fin n) := Finset.univ.filter fun u ↦ u.val ∈ I
    have hIfin_card : Ifin.card = I.card := by
      refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
      · intro u hu; exact (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h; exact Fin.ext h
      · intro v hv; exact ⟨⟨v, hIv v hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    have hIfin_indep : ∀ ei : Fin m, ¬(npWPartA inst hC ei ⊆ Ifin) := by
      intro ei hsub
      have hv := hC.edges_valid _ (List.getElem_mem ei.isLt)
      have h1 : (inst.edges[ei.val]).1 ∈ I :=
        (Finset.mem_filter.mp (hsub (show (⟨(inst.edges[ei.val]).1, lt_trans hv.1 hv.2⟩ : Fin n) ∈
          npWPartA inst hC ei by simp [npWPartA_eq]))).2
      have h2 : (inst.edges[ei.val]).2 ∈ I :=
        (Finset.mem_filter.mp (hsub (show (⟨(inst.edges[ei.val]).2, hv.2⟩ : Fin n) ∈
          npWPartA inst hC ei by simp [npWPartA_eq]))).2
      exact hIe _ (List.getElem_mem ei.isLt) ⟨h1, h2⟩
    refine ⟨Ifin.map Function.Embedding.inl ∪ auxVerts n ℓ, ?_, ?_⟩
    · refine ⟨Sum.inr ⟨0, Nat.lt_of_lt_of_le (by decide) hℓ2⟩, Finset.mem_union_right _ ?_⟩
      rw [auxVerts_eq]
      exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · rw [swampOfCubic_density_union_indep k r hr P inst hC hIfin_indep, hthresh_mono, hIfin_card]
      exact hcard
  · rintro ⟨X, hXne, hXdens⟩
    have : Nonempty (Fin n ⊕ Fin ℓ) := ⟨Sum.inr ⟨0, by omega⟩⟩
    obtain ⟨O, hO⟩ := H.exists_isOptimal
    have hS_sub : auxVerts n ℓ ⊆ O := subset_S_of_isOptimal k r hr P inst hC hO
    have hO_indep : ∀ ei : Fin m, ¬(npWPartA inst hC ei ⊆ projW O) :=
      isIndep_projW_of_isOptimal k r hr P inst hC hO
    have hO_eq : O = (projW O).map Function.Embedding.inl ∪ auxVerts n ℓ := by
      have hS_eq : projS O = Finset.univ := by
        ext s
        simp only [projS_eq, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact hS_sub (by rw [auxVerts_eq]; exact Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩)
      conv_lhs => rw [eq_map_projW_union_projS O, hS_eq]
      rw [auxVerts_eq]
    have hOdens : H.density O = (P.threshold n m (projW O).card : ℝ) := by
      conv_lhs => rw [hO_eq]
      exact swampOfCubic_density_union_indep k r hr P inst hC hO_indep
    have hle : (P.threshold n m inst.target : ℝ) ≤ (P.threshold n m (projW O).card : ℝ) := by
      rw [← hOdens]
      exact hXdens.trans (hO.le_density X hXne)
    have ht_le : inst.target ≤ (projW O).card := (hthresh_mono _ _).mp hle
    refine ⟨hC, (projW O).image Fin.val, ?_, ?_⟩
    · rw [CubicGraphInstance.isIndepSet_iff]
      refine ⟨?_, ?_⟩
      · intro v hv
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
        exact u.isLt
      · intro e he ⟨h1, h2⟩
        obtain ⟨ei, hei, rfl⟩ := List.getElem_of_mem he
        obtain ⟨u₁, hu₁, heq₁⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, hu₂, heq₂⟩ := Finset.mem_image.mp h2
        have hv := hC.edges_valid _ he
        refine hO_indep ⟨ei, hei⟩ fun u hu ↦ ?_
        simp only [npWPartA_eq, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · have : u₁ = ⟨(inst.edges[ei]).1, lt_trans hv.1 hv.2⟩ := Fin.ext heq₁
          exact this ▸ hu₁
        · have : u₂ = ⟨(inst.edges[ei]).2, hv.2⟩ := Fin.ext heq₂
          exact this ▸ hu₂
    · rw [Finset.card_image_of_injective _ Fin.val_injective]
      exact ht_le

end Papers.arxiv_2506_12998

