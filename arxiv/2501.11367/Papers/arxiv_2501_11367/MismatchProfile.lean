module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Sha Wu,
   "Spectrality of a measure consisting of two line segments", arXiv:2501.11367,
   https://arxiv.org/abs/2501.11367, DOI: https://doi.org/10.1007/s00041-025-10212-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ThreeCircles
public import Papers.arxiv_2501_11367.FiniteComplexity
public import Papers.arxiv_2501_11367.SpectralGap

/-!
# Pigeonhole Mismatch Profiles for Non-Periodic Gap Sequences

Pigeonhole extraction of arbitrarily long agreeing blocks of consecutive first-coordinate gaps
followed by a mismatch, together with the shifted annihilator identity and quantitative
three-circles upper/lower bounds, for M. N. Kolountzakis and S. Wu,
*Spectrality of a measure consisting of two line segments* (`arXiv:2501.11367`, Lemma 4.4).

## Main declarations

* `exists_mismatch_profile_of_not_periodic`: if the consecutive gaps of `enumFst hΛ h0` are not
  eventually periodic, then for every `N : ℕ` there exist two shifted enumerations agreeing on the
  first `N` left steps and differing on the first right step, satisfying the `C^3` spectral-gap
  annihilator identity.
* `mismatchUpperBound`, `mismatchLowerBound`: explicit quantitative bounds on the second
  derivative of the glued holomorphic potential used to rule out non-periodicity.

## Source correspondence

* `sticks.tex`:
  * Section 4, Lemma `\label{l:periodic}` (lines 631–649):
    `exists_mismatch_profile_of_not_periodic`, `mismatchUpperBound`, `mismatchLowerBound`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform

namespace Papers.arxiv_2501_11367

section MismatchProfile

/-- If the consecutive gaps of `enumFst hΛ h0` are not periodic with any positive period `p`, then
for every `N : ℕ` there exist an orientation `σ ∈ {1, -1}` and shifted sequences `a, b, c, d'`
with step size `≥ δ` that match for `r < N` (`c r = d' r`) while `|b 1 - a 1| ≥ η > 0`, and
satisfy the `C^3` spectral-gap annihilator identity. -/
lemma exists_mismatch_profile_of_not_periodic {t : ℝ} (ht : t ≠ -1 / 2)
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Λ)
    (hnot_per : ¬ ∃ p : ℕ, 0 < p ∧ ∀ n : ℤ,
      enumFst hΛ h0 (n + 1 + (p : ℤ)) - enumFst hΛ h0 (n + (p : ℤ)) =
        enumFst hΛ h0 (n + 1) - enumFst hΛ h0 n) :
    ∃ (δ M_L η : ℝ), 0 < δ ∧ δ ≤ M_L ∧ 0 < η ∧ ∀ N : ℕ, ∃ (σ : ℝ) (a b c d' : ℕ → ℝ),
      (σ = 1 ∨ σ = -1) ∧ a 0 = 0 ∧ b 0 = 0 ∧ a 1 ≤ M_L ∧ b 1 ≤ M_L ∧ η ≤ |b 1 - a 1| ∧
      (∀ k : ℕ, δ ≤ a (k + 1) - a k ∧ δ ≤ b (k + 1) - b k ∧
        δ ≤ c (k + 1) - c k ∧ δ ≤ d' (k + 1) - d' k) ∧
      δ ≤ c 0 ∧ δ ≤ d' 0 ∧ (∀ r < N, c r = d' r) ∧
      ∀ ψ : ℝ → ℂ, ContDiff ℝ 3 ψ → (∀ ξ ∉ Set.Ioo (0 : ℝ) 1, ψ ξ = 0) →
        let α : ℂ := 2 * Real.pi * Complex.I * (σ : ℂ)
        (∑' k : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          (Complex.exp (-α * (ξ : ℂ) * (a (k + 1) : ℂ)) -
            Complex.exp (-α * (ξ : ℂ) * (b (k + 1) : ℂ)))) +
        (∑' j : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          (Complex.exp (α * (ξ : ℂ) * (c (N + j) : ℂ)) -
            Complex.exp (α * (ξ : ℂ) * (d' (N + j) : ℂ)))) = 0 := by
  classical
  let e : ℤ → ℝ := enumFst hΛ h0
  let d : ℤ → ℝ := fun n ↦ e (n + 1) - e n
  have hfin : (Set.range d).Finite := finite_consecutive_gaps_fst_of_isSpectralPair ht hΛ h0
  let L : Finset ℝ := hfin.toFinset
  have hd_mem : ∀ n : ℤ, d n ∈ L := fun n ↦ hfin.mem_toFinset.mpr ⟨n, rfl⟩
  have hL_ne : L.Nonempty := ⟨d 0, hd_mem 0⟩
  let δ : ℝ := L.min' hL_ne
  let M_L : ℝ := L.max' hL_ne
  have hδ_le : ∀ n : ℤ, δ ≤ d n := fun n ↦ L.min'_le _ (hd_mem n)
  have hδ_pos : 0 < δ := by
    obtain ⟨n, hn⟩ := hfin.mem_toFinset.mp (L.min'_mem hL_ne)
    change 0 < L.min' hL_ne
    rw [← hn]
    exact (enumFst_step_bounds hΛ h0 n).1
  have hδ_le_ML : δ ≤ M_L := L.min'_le _ (L.max'_mem hL_ne)
  let D : Finset ℝ := ((L ×ˢ L).filter fun q ↦ q.1 ≠ q.2).image fun q ↦ |q.2 - q.1|
  let η : ℝ := if hD : D.Nonempty then D.min' hD else 1
  have hη_pos : 0 < η := by
    dsimp [η]
    split_ifs with hD
    · obtain ⟨q, hq, hq_eq⟩ := Finset.mem_image.mp (D.min'_mem hD)
      have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      rw [← hq_eq]
      exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    · norm_num
  refine ⟨δ, M_L, η, hδ_pos, hδ_le_ML, hη_pos, fun N ↦ ?_⟩
  let f : Fin (L.card ^ N + 1) → (Fin N → L) := fun i r ↦
    ⟨d ((i : ℤ) - 1 - (r : ℤ)), hd_mem _⟩
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hex_pair : ∃ (n₀ : ℤ) (p : ℕ), 0 < p ∧
      ∀ r < N, d (n₀ - 1 - (r : ℤ)) = d (n₀ + (p : ℤ) - 1 - (r : ℤ)) := by
    rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hij' | hji'
    · refine ⟨(i : ℤ), (j : ℕ) - (i : ℕ), Nat.sub_pos_of_lt hij', fun r hr ↦ ?_⟩
      have h1 := congrArg Subtype.val (congrFun hfij ⟨r, hr⟩)
      have hj_eq : (j : ℤ) = (i : ℤ) + (((j : ℕ) - (i : ℕ) : ℕ) : ℤ) := by zify [hij'.le]; ring
      simpa [f, hj_eq] using h1
    · refine ⟨(j : ℤ), (i : ℕ) - (j : ℕ), Nat.sub_pos_of_lt hji', fun r hr ↦ ?_⟩
      have h1 := congrArg Subtype.val (congrFun hfij.symm ⟨r, hr⟩)
      have hi_eq : (i : ℤ) = (j : ℤ) + (((i : ℕ) - (j : ℕ) : ℕ) : ℤ) := by zify [hji'.le]; ring
      simpa [f, hi_eq] using h1
  obtain ⟨n₀, p, hp, hleft_match⟩ := hex_pair
  let S : Set ℕ := {k : ℕ | d (n₀ + (k : ℤ)) ≠ d (n₀ + (p : ℤ) + (k : ℤ))}
  have hex_orient : ∃ (σ : ℝ) (e₁ : ℤ → ℝ) (m m' : ℤ),
      (σ = 1 ∨ σ = -1) ∧
      (∀ n : ℤ, δ ≤ e₁ (n + 1) - e₁ n) ∧
      (e₁ (m + 1) - e₁ m ≠ e₁ (m' + 1) - e₁ m') ∧
      (∀ r < N, e₁ (m - 1 - (r : ℤ) + 1) - e₁ (m - 1 - (r : ℤ)) =
        e₁ (m' - 1 - (r : ℤ) + 1) - e₁ (m' - 1 - (r : ℤ))) ∧
      (∀ n : ℤ, e₁ n = if σ = 1 then e n else -e (-n)) := by
    by_cases hS : S.Nonempty
    · let k₀ := Nat.find hS
      have hk₀_spec : d (n₀ + (k₀ : ℤ)) ≠ d (n₀ + (p : ℤ) + (k₀ : ℤ)) := Nat.find_spec hS
      refine ⟨1, e, n₀ + (k₀ : ℤ), n₀ + (k₀ : ℤ) + (p : ℤ), Or.inl rfl, hδ_le, ?_,
        fun r hr ↦ ?_, fun _ ↦ by simp⟩
      · change d (n₀ + (k₀ : ℤ)) ≠ d (n₀ + (k₀ : ℤ) + (p : ℤ))
        rwa [add_right_comm (n₀ : ℤ) (k₀ : ℤ) (p : ℤ)]
      · by_cases hrk : r < k₀
        · have hmin : d (n₀ + ((k₀ - 1 - r : ℕ) : ℤ)) =
              d (n₀ + (p : ℤ) + ((k₀ - 1 - r : ℕ) : ℤ)) :=
            Classical.not_not.mp (Nat.find_min hS (by omega : k₀ - 1 - r < k₀))
          have hi1 : n₀ + (k₀ : ℤ) - 1 - (r : ℤ) = n₀ + ((k₀ - 1 - r : ℕ) : ℤ) := by omega
          have hi2 : n₀ + (k₀ : ℤ) + (p : ℤ) - 1 - (r : ℤ) =
              n₀ + (p : ℤ) + ((k₀ - 1 - r : ℕ) : ℤ) := by omega
          change d (n₀ + (k₀ : ℤ) - 1 - (r : ℤ)) = d (n₀ + (k₀ : ℤ) + (p : ℤ) - 1 - (r : ℤ))
          rw [hi1, hi2]
          exact hmin
        · have hi1 : n₀ + (k₀ : ℤ) - 1 - (r : ℤ) = n₀ - 1 - ((r - k₀ : ℕ) : ℤ) := by omega
          have hi2 : n₀ + (k₀ : ℤ) + (p : ℤ) - 1 - (r : ℤ) =
              n₀ + (p : ℤ) - 1 - ((r - k₀ : ℕ) : ℤ) := by omega
          change d (n₀ + (k₀ : ℤ) - 1 - (r : ℤ)) = d (n₀ + (k₀ : ℤ) + (p : ℤ) - 1 - (r : ℤ))
          rw [hi1, hi2]
          exact hleft_match (r - k₀) (by omega)
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      have hR_all : ∀ k : ℕ, d (n₀ + (k : ℤ)) = d (n₀ + (p : ℤ) + (k : ℤ)) := fun k ↦ by
        by_contra hne; have hkS : k ∈ S := hne; rw [hS] at hkS; exact hkS
      let T : Set ℕ := {k : ℕ | d (n₀ - 1 - (k : ℤ)) ≠ d (n₀ + (p : ℤ) - 1 - (k : ℤ))}
      have hT : T.Nonempty := by
        by_contra hTe; rw [Set.not_nonempty_iff_eq_empty] at hTe
        refine hnot_per ⟨p, hp, fun n ↦ ?_⟩
        rcases le_or_gt n₀ n with hle | hgt
        · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hle)
          have hn : n = n₀ + (k : ℤ) := by linarith
          change e (n + 1 + (p : ℤ)) - e (n + (p : ℤ)) = e (n + 1) - e n
          have h1 : n + 1 + (p : ℤ) = n₀ + (p : ℤ) + (k : ℤ) + 1 := by omega
          have h2 : n + (p : ℤ) = n₀ + (p : ℤ) + (k : ℤ) := by omega
          have h3 : n + 1 = n₀ + (k : ℤ) + 1 := by omega
          rw [h1, h2, h3, hn]
          exact (hR_all k).symm
        · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (Int.le_sub_one_of_lt hgt))
          have hn : n = n₀ - 1 - (k : ℤ) := by linarith
          by_contra hne
          have hkT : k ∈ T := by
            change d (n₀ - 1 - (k : ℤ)) ≠ d (n₀ + (p : ℤ) - 1 - (k : ℤ))
            have h1 : n₀ - 1 - (k : ℤ) + 1 + (p : ℤ) = n₀ + (p : ℤ) - 1 - (k : ℤ) + 1 := by omega
            have h2 : n₀ - 1 - (k : ℤ) + (p : ℤ) = n₀ + (p : ℤ) - 1 - (k : ℤ) := by omega
            have h3 : n₀ - 1 - (k : ℤ) + 1 = n + 1 := by omega
            change e (n₀ - 1 - (k : ℤ) + 1) - e (n₀ - 1 - (k : ℤ)) ≠
              e (n₀ + (p : ℤ) - 1 - (k : ℤ) + 1) - e (n₀ + (p : ℤ) - 1 - (k : ℤ))
            rw [← h1, ← h2, h3, ← hn]
            exact Ne.symm hne
          rw [hTe] at hkT; exact hkT
      let k₀ := Nat.find hT
      let e₁ : ℤ → ℝ := fun n ↦ -e (-n)
      have he₁_step : ∀ n : ℤ, e₁ (n + 1) - e₁ n = d (-n - 1) := fun n ↦ by
        dsimp [e₁, d]; ring_nf
      refine ⟨-1, e₁, -(n₀ - (k₀ : ℤ)), -(n₀ + (p : ℤ) - (k₀ : ℤ)), Or.inr rfl,
        fun n ↦ by rw [he₁_step]; exact hδ_le (-n - 1), ?_, fun r hr ↦ ?_,
        fun n ↦ by simp [e₁, show (-1 : ℝ) ≠ 1 by norm_num]⟩
      · rw [he₁_step, he₁_step,
          show -(-(n₀ - (k₀ : ℤ))) - 1 = n₀ - 1 - (k₀ : ℤ) by ring,
          show -(-(n₀ + (p : ℤ) - (k₀ : ℤ))) - 1 = n₀ + (p : ℤ) - 1 - (k₀ : ℤ) by ring]
        exact Nat.find_spec hT
      · rw [he₁_step, he₁_step]
        have hN_le : N ≤ k₀ := by
          by_contra hltN; push Not at hltN; exact Nat.find_spec hT (hleft_match k₀ hltN)
        have hmin : d (n₀ - 1 - ((k₀ - 1 - r : ℕ) : ℤ)) =
            d (n₀ + (p : ℤ) - 1 - ((k₀ - 1 - r : ℕ) : ℤ)) :=
          Classical.not_not.mp (Nat.find_min hT (by omega : k₀ - 1 - r < k₀))
        have hi1 : -(-(n₀ - (k₀ : ℤ)) - 1 - (r : ℤ)) - 1 = n₀ - 1 - ((k₀ - 1 - r : ℕ) : ℤ) := by
          omega
        have hi2 : -(-(n₀ + (p : ℤ) - (k₀ : ℤ)) - 1 - (r : ℤ)) - 1 =
            n₀ + (p : ℤ) - 1 - ((k₀ - 1 - r : ℕ) : ℤ) := by omega
        rw [hi1, hi2]
        exact hmin
  obtain ⟨σ, e₁, m, m', hσ, he₁_step, hm_ne, hm_left, he₁_def⟩ := hex_orient
  let a : ℕ → ℝ := fun k ↦ e₁ (m + (k : ℤ)) - e₁ m
  let b : ℕ → ℝ := fun k ↦ e₁ (m' + (k : ℤ)) - e₁ m'
  let c : ℕ → ℝ := fun r ↦ e₁ m - e₁ (m - ((r : ℤ) + 1))
  let d' : ℕ → ℝ := fun r ↦ e₁ m' - e₁ (m' - ((r : ℤ) + 1))
  have hc_eq : ∀ r < N, c r = d' r := by
    intro r
    induction r with
    | zero =>
      intro hr
      have h0 := hm_left 0 hr
      have hc0 : c 0 = e₁ m - e₁ (m - 1) := by dsimp [c]
      have hd0 : d' 0 = e₁ m' - e₁ (m' - 1) := by dsimp [d']
      have h0' : e₁ m - e₁ (m - 1) = e₁ m' - e₁ (m' - 1) := by
        simpa [sub_zero, sub_add_cancel] using h0
      linarith
    | succ r ih =>
      intro hr
      have h1 := ih (Nat.lt_of_succ_lt hr)
      have h2 := hm_left (r + 1) hr
      have hi1 : m - 1 - ((r + 1 : ℕ) : ℤ) = m - (((r + 1 : ℕ) : ℤ) + 1) := by omega
      have hi2 : m' - 1 - ((r + 1 : ℕ) : ℤ) = m' - (((r + 1 : ℕ) : ℤ) + 1) := by omega
      have hi3 : m - (((r + 1 : ℕ) : ℤ) + 1) + 1 = m - ((r : ℤ) + 1) := by omega
      have hi4 : m' - (((r + 1 : ℕ) : ℤ) + 1) + 1 = m' - ((r : ℤ) + 1) := by omega
      rw [hi1, hi2, hi3, hi4] at h2
      have hcr1 : c (r + 1) = e₁ m - e₁ (m - (((r + 1 : ℕ) : ℤ) + 1)) := rfl
      have hcr : c r = e₁ m - e₁ (m - ((r : ℤ) + 1)) := rfl
      have hdr1 : d' (r + 1) = e₁ m' - e₁ (m' - (((r + 1 : ℕ) : ℤ) + 1)) := rfl
      have hdr : d' r = e₁ m' - e₁ (m' - ((r : ℤ) + 1)) := rfl
      linarith
  have he₁_in_L : ∀ n : ℤ, e₁ (n + 1) - e₁ n ∈ L := by
    intro n
    rcases hσ with rfl | rfl
    · have h1 : e₁ (n + 1) - e₁ n = d n := by
        rw [he₁_def (n + 1), he₁_def n]; simp [d]
      rw [h1]; exact hd_mem n
    · have h1 : e₁ (n + 1) - e₁ n = d (-n - 1) := by
        rw [he₁_def (n + 1), he₁_def n]
        simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; dsimp [d]; ring_nf
      rw [h1]; exact hd_mem (-n - 1)
  have ha1_mem : a 1 ∈ L := by
    have h1 : a 1 = e₁ (m + 1) - e₁ m := by dsimp [a]
    rw [h1]; exact he₁_in_L m
  have hb1_mem : b 1 ∈ L := by
    have h1 : b 1 = e₁ (m' + 1) - e₁ m' := by dsimp [b]
    rw [h1]; exact he₁_in_L m'
  have ha1_ne_b1 : a 1 ≠ b 1 := by simpa [a, b] using hm_ne
  have hη_ab : η ≤ |b 1 - a 1| := by
    have hmemD : |b 1 - a 1| ∈ D :=
      Finset.mem_image.mpr ⟨(a 1, b 1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha1_mem, hb1_mem⟩, ha1_ne_b1⟩, rfl⟩
    have hD_ne : D.Nonempty := ⟨|b 1 - a 1|, hmemD⟩
    simp only [η, hD_ne, ↓reduceDIte]; exact D.min'_le _ hmemD
  refine ⟨σ, a, b, c, d', hσ, by simp [a], by simp [b], L.le_max' _ ha1_mem, L.le_max' _ hb1_mem,
    hη_ab, fun k ↦ ?_, ?_, ?_, hc_eq, fun ψ hψ hsupp ↦ ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have h := he₁_step (m + (k : ℤ))
      have ha0 : a k = e₁ (m + (k : ℤ)) - e₁ m := rfl
      have ha1 : a (k + 1) = e₁ (m + ((k + 1 : ℕ) : ℤ)) - e₁ m := rfl
      have hi : m + ((k + 1 : ℕ) : ℤ) = m + (k : ℤ) + 1 := by omega
      rw [hi] at ha1; linarith
    · have h := he₁_step (m' + (k : ℤ))
      have hb0 : b k = e₁ (m' + (k : ℤ)) - e₁ m' := rfl
      have hb1 : b (k + 1) = e₁ (m' + ((k + 1 : ℕ) : ℤ)) - e₁ m' := rfl
      have hi : m' + ((k + 1 : ℕ) : ℤ) = m' + (k : ℤ) + 1 := by omega
      rw [hi] at hb1; linarith
    · have h := he₁_step (m - (((k + 1 : ℕ) : ℤ) + 1))
      have hi : m - (((k + 1 : ℕ) : ℤ) + 1) + 1 = m - ((k : ℤ) + 1) := by omega
      rw [hi] at h
      have hc0 : c k = e₁ m - e₁ (m - ((k : ℤ) + 1)) := rfl
      have hc1 : c (k + 1) = e₁ m - e₁ (m - (((k + 1 : ℕ) : ℤ) + 1)) := rfl
      linarith
    · have h := he₁_step (m' - (((k + 1 : ℕ) : ℤ) + 1))
      have hi : m' - (((k + 1 : ℕ) : ℤ) + 1) + 1 = m' - ((k : ℤ) + 1) := by omega
      rw [hi] at h
      have hd0 : d' k = e₁ m' - e₁ (m' - ((k : ℤ) + 1)) := rfl
      have hd1 : d' (k + 1) = e₁ m' - e₁ (m' - (((k + 1 : ℕ) : ℤ) + 1)) := rfl
      linarith
  · have h := he₁_step (m - 1)
    have hc0 : c 0 = e₁ m - e₁ (m - 1) := by dsimp [c]
    rw [sub_add_cancel] at h; linarith
  · have h := he₁_step (m' - 1)
    have hd0 : d' 0 = e₁ m' - e₁ (m' - 1) := by dsimp [d']
    rw [sub_add_cancel] at h; linarith
  · dsimp only
    let α : ℂ := 2 * Real.pi * Complex.I * (σ : ℂ)
    let Λ₁ := (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ
    have he_bij : Function.Bijective fun n : ℤ ↦ (⟨e n, enumFst_mem hΛ h0 n⟩ : Λ₁) := by
      refine ⟨fun _ _ h ↦ (strictMono_enumFst hΛ h0).injective (Subtype.ext_iff.mp h), ?_⟩
      rintro ⟨x, hx⟩
      have hx' : x ∈ Set.range (enumFst hΛ h0) := (range_enumFst hΛ h0).symm ▸ hx
      obtain ⟨n, rfl⟩ := hx'; exact ⟨n, rfl⟩
    let eqZ : ℤ ≃ Λ₁ := Equiv.ofBijective _ he_bij
    have hvanish_e₁ : ∀ q : ℤ,
        Summable (fun n : ℤ ↦ ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (α * (ξ : ℂ) * ((e₁ q - e₁ n : ℝ) : ℂ))) ∧
        (∑' n : ℤ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (α * (ξ : ℂ) * ((e₁ q - e₁ n : ℝ) : ℂ))) = 0 := by
      intro q
      rcases hσ with rfl | rfl
      · obtain ⟨hs, ht0⟩ := tsum_fourier_fst_eq_zero_of_contDiff3 hΛ hψ hsupp (e q)
        have hcongr : ∀ n : ℤ, (∫ ξ in (0 : ℝ)..1, ψ ξ *
            Complex.exp (α * (ξ : ℂ) * ((e₁ q - e₁ n : ℝ) : ℂ))) =
            ∫ ξ in (0 : ℝ)..1, ψ ξ *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((e q - (eqZ n).1 : ℝ) : ℂ))) :=
          fun n ↦ intervalIntegral.integral_congr fun ξ _ ↦ by
            congr 2; dsimp [α, eqZ]; rw [he₁_def q, he₁_def n]; simp; ring
        refine ⟨(eqZ.summable_iff.mpr hs).congr fun n ↦ (hcongr n).symm, ?_⟩
        rw [tsum_congr hcongr]; exact (eqZ.tsum_eq _).trans ht0
      · obtain ⟨hs, ht0⟩ := tsum_fourier_fst_eq_zero_of_contDiff3 hΛ hψ hsupp (e (-q))
        let eqNeg : ℤ ≃ ℤ := Equiv.ofBijective (fun n : ℤ ↦ -n) neg_involutive.bijective
        have hcongr : ∀ n : ℤ, (∫ ξ in (0 : ℝ)..1, ψ ξ *
            Complex.exp (α * (ξ : ℂ) * ((e₁ q - e₁ n : ℝ) : ℂ))) =
            ∫ ξ in (0 : ℝ)..1, ψ ξ *
              Complex.exp (2 * Real.pi * Complex.I *
                ((ξ : ℂ) * ((e (-q) - (eqZ (eqNeg n)).1 : ℝ) : ℂ))) :=
          fun n ↦ intervalIntegral.integral_congr fun ξ _ ↦ by
            congr 2; dsimp [α, eqZ, eqNeg]; rw [he₁_def q, he₁_def n]
            simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; push_cast; ring
        refine ⟨(eqNeg.summable_iff.mpr (eqZ.summable_iff.mpr hs)).congr fun n ↦
          (hcongr n).symm, ?_⟩
        rw [tsum_congr hcongr]; exact (eqNeg.tsum_eq _).trans ((eqZ.tsum_eq _).trans ht0)
    have hsplit_q : ∀ q : ℤ,
        Summable (fun k : ℕ ↦ ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (-α * (ξ : ℂ) * ((e₁ (q + (k : ℤ)) - e₁ q : ℝ) : ℂ))) ∧
        Summable (fun k : ℕ ↦ ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (α * (ξ : ℂ) * ((e₁ q - e₁ (q - ((k : ℤ) + 1)) : ℝ) : ℂ))) ∧
        (∑' k : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (-α * (ξ : ℂ) * ((e₁ (q + (k : ℤ)) - e₁ q : ℝ) : ℂ))) +
        (∑' k : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (α * (ξ : ℂ) * ((e₁ q - e₁ (q - ((k : ℤ) + 1)) : ℝ) : ℂ))) = 0 := by
      intro q
      obtain ⟨hs, ht0⟩ := hvanish_e₁ q
      let eqShift : ℤ ≃ ℤ := Equiv.addLeft q
      have hs' := eqShift.summable_iff.mpr hs
      have hinj2 : Function.Injective fun k : ℕ ↦ -((k : ℤ) + 1) := by
        intro k₁ k₂ h
        have h' : (k₁ : ℤ) + 1 = (k₂ : ℤ) + 1 := Int.neg_inj.mp h
        exact Int.ofNat.inj (add_right_cancel h')
      have hs1 : Summable fun k : ℕ ↦ ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (-α * (ξ : ℂ) * ((e₁ (q + (k : ℤ)) - e₁ q : ℝ) : ℂ)) :=
        (hs'.comp_injective Nat.cast_injective).congr fun k ↦
          intervalIntegral.integral_congr fun ξ _ ↦ by
            dsimp [eqShift]; congr 2; push_cast; ring
      have hs2 : Summable fun k : ℕ ↦ ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (α * (ξ : ℂ) * ((e₁ q - e₁ (q - ((k : ℤ) + 1)) : ℝ) : ℂ)) :=
        (hs'.comp_injective hinj2).congr fun k ↦
          intervalIntegral.integral_congr fun ξ _ ↦ by
            dsimp [eqShift]; congr 2
      have hts := tsum_of_nat_of_neg_add_one
        (hs'.comp_injective Nat.cast_injective) (hs'.comp_injective hinj2)
      have hts_zero : (∑' n : ℤ, ((fun n ↦ ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (α * (ξ : ℂ) * ((e₁ q - e₁ n : ℝ) : ℂ))) ∘ eqShift) n) = 0 :=
        (eqShift.tsum_eq _).trans ht0
      rw [hts_zero] at hts
      have hts1 : (∑' k : ℕ, ((fun n ↦ ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (α * (ξ : ℂ) * ((e₁ q - e₁ n : ℝ) : ℂ))) ∘ eqShift) (k : ℤ)) =
          ∑' k : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
            Complex.exp (-α * (ξ : ℂ) * ((e₁ (q + (k : ℤ)) - e₁ q : ℝ) : ℂ)) :=
        tsum_congr fun k ↦ intervalIntegral.integral_congr fun ξ _ ↦ by
          dsimp [eqShift]; congr 2; push_cast; ring
      have hts2 : (∑' k : ℕ, ((fun n ↦ ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (α * (ξ : ℂ) * ((e₁ q - e₁ n : ℝ) : ℂ))) ∘ eqShift) (-((k : ℤ) + 1))) =
          ∑' k : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
            Complex.exp (α * (ξ : ℂ) * ((e₁ q - e₁ (q - ((k : ℤ) + 1)) : ℝ) : ℂ)) :=
        tsum_congr fun k ↦ intervalIntegral.integral_congr fun ξ _ ↦ by
          dsimp [eqShift]; congr 2
      rw [hts1, hts2] at hts
      exact ⟨hs1, hs2, hts.symm⟩
    obtain ⟨hsP1, hsM1, ht1⟩ := hsplit_q m
    obtain ⟨hsP2, hsM2, ht2⟩ := hsplit_q m'
    have hP_shift :
        (∑' k : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          (Complex.exp (-α * (ξ : ℂ) * (a (k + 1) : ℂ)) -
            Complex.exp (-α * (ξ : ℂ) * (b (k + 1) : ℂ)))) =
        (∑' k : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (-α * (ξ : ℂ) * (a k : ℂ))) -
        (∑' k : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (-α * (ξ : ℂ) * (b k : ℂ))) := by
      have haP1 : Summable fun k : ℕ ↦
          ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (-α * (ξ : ℂ) * (a k : ℂ)) := hsP1
      have hbP2 : Summable fun k : ℕ ↦
          ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (-α * (ξ : ℂ) * (b k : ℂ)) := hsP2
      have h1 : (∑' k : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          (Complex.exp (-α * (ξ : ℂ) * (a (k + 1) : ℂ)) -
            Complex.exp (-α * (ξ : ℂ) * (b (k + 1) : ℂ)))) =
          (∑' k : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (-α * (ξ : ℂ) * (a (k + 1) : ℂ))) -
          (∑' k : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (-α * (ξ : ℂ) * (b (k + 1) : ℂ))) := by
        rw [← ((summable_nat_add_iff 1).mpr haP1).tsum_sub ((summable_nat_add_iff 1).mpr hbP2)]
        refine tsum_congr fun k ↦ ?_
        rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
        exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
      rw [h1, haP1.tsum_eq_zero_add, hbP2.tsum_eq_zero_add]
      have h0_eq : (∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (-α * (ξ : ℂ) * (a 0 : ℂ))) =
          ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (-α * (ξ : ℂ) * (b 0 : ℂ)) := by simp [a, b]
      rw [h0_eq]; ring
    have hM_shift :
        (∑' j : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          (Complex.exp (α * (ξ : ℂ) * (c (N + j) : ℂ)) -
            Complex.exp (α * (ξ : ℂ) * (d' (N + j) : ℂ)))) =
        (∑' r : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (α * (ξ : ℂ) * (c r : ℂ))) -
        (∑' r : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (α * (ξ : ℂ) * (d' r : ℂ))) := by
      have hcM1 : Summable fun r : ℕ ↦
          ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (α * (ξ : ℂ) * (c r : ℂ)) := hsM1
      have hdM2 : Summable fun r : ℕ ↦
          ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (α * (ξ : ℂ) * (d' r : ℂ)) := hsM2
      have h1 : (∑' j : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          (Complex.exp (α * (ξ : ℂ) * (c (N + j) : ℂ)) -
            Complex.exp (α * (ξ : ℂ) * (d' (N + j) : ℂ)))) =
          (∑' j : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (α * (ξ : ℂ) * (c (N + j) : ℂ))) -
          (∑' j : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (α * (ξ : ℂ) * (d' (N + j) : ℂ))) := by
        have hc_tail : Summable fun j ↦ ∫ ξ in (0 : ℝ)..1, ψ ξ *
            Complex.exp (α * (ξ : ℂ) * (c (N + j) : ℂ)) :=
          ((summable_nat_add_iff N).mpr hcM1).congr fun j ↦ by
            rw [Nat.add_comm]
        have hd_tail : Summable fun j ↦ ∫ ξ in (0 : ℝ)..1, ψ ξ *
            Complex.exp (α * (ξ : ℂ) * (d' (N + j) : ℂ)) :=
          ((summable_nat_add_iff N).mpr hdM2).congr fun j ↦ by
            rw [Nat.add_comm]
        rw [← hc_tail.tsum_sub hd_tail]
        refine tsum_congr fun j ↦ ?_
        rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]
        exact intervalIntegral.integral_congr fun ξ _ ↦ by ring
      have hc_split : (∑' r : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (α * (ξ : ℂ) * (c r : ℂ))) =
          (∑ r ∈ Finset.range N, ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (α * (ξ : ℂ) * (c r : ℂ))) +
          ∑' j : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (α * (ξ : ℂ) * (c (N + j) : ℂ)) := by
        simpa [Nat.add_comm] using (hcM1.sum_add_tsum_nat_add N).symm
      have hd_split : (∑' r : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (α * (ξ : ℂ) * (d' r : ℂ))) =
          (∑ r ∈ Finset.range N, ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (α * (ξ : ℂ) * (d' r : ℂ))) +
          ∑' j : ℕ, ∫ ξ in (0 : ℝ)..1, ψ ξ * Complex.exp (α * (ξ : ℂ) * (d' (N + j) : ℂ)) := by
        simpa [Nat.add_comm] using (hdM2.sum_add_tsum_nat_add N).symm
      have hfin_eq : (∑ r ∈ Finset.range N, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (α * (ξ : ℂ) * (c r : ℂ))) =
          ∑ r ∈ Finset.range N, ∫ ξ in (0 : ℝ)..1, ψ ξ *
          Complex.exp (α * (ξ : ℂ) * (d' r : ℂ)) :=
        Finset.sum_congr rfl fun r hr ↦ by rw [hc_eq r (Finset.mem_range.mp hr)]
      rw [h1, hc_split, hd_split, hfin_eq]
      ring
    dsimp [a, b, c, d'] at hP_shift hM_shift ⊢
    rw [hP_shift, hM_shift]
    linear_combination ht1 - ht2

/-- Explicit Hadamard three-circles upper bound on the second derivative of the glued holomorphic
potential at `z₀ = 1 / 2 - i σ Y` for a mismatch profile of agreement length `N`. -/
@[expose] noncomputable def mismatchUpperBound (δ _M_L η : ℝ) (N : ℕ) : ℝ :=
  let S₀ : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
  let C₀ : ℝ := (2 / (4 * Real.pi ^ 2 * δ ^ 2)) * S₀
  let μ : ℝ := min δ η
  let Y : ℝ := max 1 (1 / μ)
  let M_Φ : ℝ := 4 * C₀ * (Y + 3) + 3 * C₀
  let B_hi : ℝ := 2 * M_Φ / (1 / 16 : ℝ) ^ 2
  let r_dec : ℝ := Real.exp (-min 1 δ)
  let C_dec : ℝ := 2 / (1 - r_dec)
  let θ₀ : ℝ := Complex.annulusExponent (1 / 8) (3 / 8) (1 / 4)
  let K : ℕ := ⌈8 * (Y + 1 / 2)⌉₊
  let q : ℝ := (1 - θ₀) ^ K
  B_hi * (min 1 (C_dec * r_dec ^ (N + 1) / B_hi)) ^ q

/-- Explicit positive lower bound on the second derivative of the glued holomorphic potential at
`z₀ = 1 / 2 - i σ Y` arising from the first mismatching gap pair `(a 1, b 1)`. -/
@[expose] noncomputable def mismatchLowerBound (δ M_L η : ℝ) : ℝ :=
  let μ : ℝ := min δ η
  let Y : ℝ := max 1 (1 / μ)
  (11 / 21) * Real.exp (-2 * Real.pi * Y * M_L)

end MismatchProfile

end Papers.arxiv_2501_11367
