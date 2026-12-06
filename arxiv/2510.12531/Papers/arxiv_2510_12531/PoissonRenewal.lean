module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12531.JumpTimes
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.Process.HasIndepIncrements

/-!
# i.i.d. Exponential Inter-Arrival Sequence for Homogeneous Poisson Processes

Proves the finite-dimensional product-exponential law and countable i.i.d.
$\mathrm{Exp}(\bar{\lambda})$ renewal theorem for homogeneous Poisson processes
(`hasLaw_interArrivalTime_fin_of_isNonhomogeneousPoissonProcess`,
`iIndepFun_interArrivalTime_of_isNonhomogeneousPoissonProcess`,
`hasLaw_interArrivalTime_of_isNonhomogeneousPoissonProcess`) supporting Remark 4.1 of Cinque and
Orsingher (*Interacting point processes*, `arXiv:2510.12531v1`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

section HomogeneousPoissonRenewal

private lemma ordered_a_mono {n : ℕ} (a b : Fin n → ℝ)
    (hab : ∀ i : Fin n, a i < b i)
    (hba : ∀ i : Fin (n - 1), b ⟨i.1, by omega⟩ ≤ a ⟨i.1 + 1, by omega⟩) :
    Monotone a := by
  intro i j hij
  have hind : ∀ j' : ℕ, ∀ (hj' : j' < n), i.1 ≤ j' → a i ≤ a ⟨j', hj'⟩ := by
    intro j'
    induction j' with
    | zero =>
      intro hj' hi0
      have hi_eq : i = ⟨0, hj'⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi0)
      exact hi_eq ▸ le_rfl
    | succ m ih =>
      intro hm1 him
      rcases eq_or_lt_of_le him with him_eq | hilt
      · exact (Fin.ext him_eq : i = ⟨m + 1, hm1⟩) ▸ le_rfl
      · have hm_lt : m < n := by omega
        have hstep1 := ih hm_lt (by omega)
        have hstep2 : a ⟨m, hm_lt⟩ ≤ b ⟨m, hm_lt⟩ := (hab _).le
        have hstep3 : b ⟨m, hm_lt⟩ ≤ a ⟨m + 1, hm1⟩ := hba ⟨m, by omega⟩
        exact hstep1.trans (hstep2.trans hstep3)
  exact hind j.1 j.2 hij

private lemma measure_nthJumpTime_orderedBox {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω)
    {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ)
    (ha0 : 0 ≤ a ⟨0, hn⟩) (hab : ∀ i : Fin n, a i < b i)
    (hba : ∀ i : Fin (n - 1), b ⟨i.1, by omega⟩ ≤ a ⟨i.1 + 1, by omega⟩) :
    P {ω | ∀ i : Fin n, nthJumpTime N (i.1 + 1) ω ∈ Ioc (a i) (b i)} =
      ENNReal.ofReal (lam_bar ^ (n - 1) *
        (∏ i : Fin (n - 1), (b ⟨i.1, by omega⟩ - a ⟨i.1, by omega⟩)) *
        (Real.exp (-(lam_bar * a ⟨n - 1, by omega⟩)) -
          Real.exp (-(lam_bar * b ⟨n - 1, by omega⟩)))) := by
  have := hN.isProbabilityMeasure
  have ha_mono := ordered_a_mono a b hab hba
  have ha_nn : ∀ i : Fin n, 0 ≤ a i := fun i ↦
    ha0.trans (ha_mono (Fin.le_def.mpr (Nat.zero_le i.1)))
  have hb_nn : ∀ i : Fin n, 0 ≤ b i := fun i ↦ (ha_nn i).trans (hab i).le
  let tFun : Fin (2 * n + 1) → ℝ≥0 := fun k ↦
    if hk0 : k.1 = 0 then 0
    else if hk1 : k.1 % 2 = 1 then ⟨a ⟨(k.1 - 1) / 2, by omega⟩, ha_nn _⟩
    else ⟨b ⟨(k.1 - 2) / 2, by omega⟩, hb_nn _⟩
  have ht0 : (tFun 0 : ℝ) = 0 := by simp [tFun]
  have ht_odd : ∀ (m : ℕ) (hm : m < n) (hk : 2 * m + 1 < 2 * n + 1),
      (tFun ⟨2 * m + 1, hk⟩ : ℝ) = a ⟨m, hm⟩ := by
    intro m hm hk
    simp only [tFun, show 2 * m + 1 ≠ 0 by omega, ↓reduceDIte,
      show (2 * m + 1) % 2 = 1 by omega]
    have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
    have hfin : (⟨(2 * m + 1 - 1) / 2, by omega⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext hdiv
    rw [hfin]; rfl
  have ht_even : ∀ (m : ℕ) (hm : m < n) (hk : 2 * m + 2 < 2 * n + 1),
      (tFun ⟨2 * m + 2, hk⟩ : ℝ) = b ⟨m, hm⟩ := by
    intro m hm hk
    simp only [tFun, show 2 * m + 2 ≠ 0 by omega, ↓reduceDIte,
      show (2 * m + 2) % 2 ≠ 1 by omega]
    have hdiv : (2 * m + 2 - 2) / 2 = m := by omega
    have hfin : (⟨(2 * m + 2 - 2) / 2, by omega⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext hdiv
    rw [hfin]; rfl
  have htFun_mono : Monotone tFun := by
    refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
    change (tFun k.castSucc : ℝ) ≤ (tFun k.succ : ℝ)
    rcases eq_or_ne k.1 0 with hk0 | hk0
    · have hk1 : k.castSucc = (0 : Fin (2 * n + 1)) := Fin.ext hk0
      have hk2 : k.succ = ⟨2 * 0 + 1, by omega⟩ := Fin.ext (by simp [hk0])
      rw [hk1, hk2, ht0, ht_odd 0 hn]; exact ha_nn _
    · by_cases hodd : k.1 % 2 = 1
      · let m := (k.1 - 1) / 2
        have hk1 : k.castSucc = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
        have hk2 : k.succ = ⟨2 * m + 2, by omega⟩ := Fin.ext (by dsimp [m]; simp; omega)
        rw [hk1, hk2, ht_odd m (by omega), ht_even m (by omega)]
        exact (hab _).le
      · let m := (k.1 - 2) / 2
        have hk1 : k.castSucc = ⟨2 * m + 2, by omega⟩ := Fin.ext (by dsimp [m]; omega)
        have hk2 : k.succ = ⟨2 * (m + 1) + 1, by omega⟩ := Fin.ext (by dsimp [m]; simp; omega)
        rw [hk1, hk2, ht_even m (by omega), ht_odd (m + 1) (by omega)]
        exact hba ⟨m, by omega⟩
  let S_inc : Fin (2 * n) → Set ℤ := fun k ↦
    if k.1 = 2 * n - 1 then Ici 1
    else if k.1 % 2 = 0 then {0}
    else {1}
  have hmS : ∀ k : Fin (2 * n), MeasurableSet (S_inc k) := fun k ↦ by
    dsimp only [S_inc]; split_ifs <;> simp
  let A : Set Ω := {ω | MonotoneOn (fun s ↦ N s ω) (Ici 0) ∧
    (∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω) ∧
    N 0 ω = 0 ∧ (∀ m : ℕ, ∃ t ≥ 0, m ≤ N t ω) ∧
    ∀ k : Fin (2 * n), N (tFun k.castSucc : ℝ) ω ≤ N (tFun k.succ : ℝ) ω}
  have hAc : P Aᶜ = 0 := by
    rw [compl_ofPred, ← ae_iff]
    have hle_all : ∀ᵐ ω ∂P, ∀ k : Fin (2 * n),
        N (tFun k.castSucc : ℝ) ω ≤ N (tFun k.succ : ℝ) ω := by
      rw [ae_all_iff]
      intro k
      exact hN.ae_le (tFun k.castSucc).2 (htFun_mono k.castSucc_le_succ)
    filter_upwards [hmono, hrc, hN.ae_zero,
      ae_unboundedAbove_of_isNonhomogeneousPoissonProcess hN hlam hmono, hle_all]
      with ω h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hset_eq : {ω | ∀ i : Fin n, nthJumpTime N (i.1 + 1) ω ∈ Ioc (a i) (b i)} ∩ A =
      (⋂ k : Fin (2 * n), (fun ω ↦ (N (tFun k.succ : ℝ) ω : ℤ) -
        (N (tFun k.castSucc : ℝ) ω : ℤ)) ⁻¹' S_inc k) ∩ A := by
    ext ω
    refine ⟨fun ⟨hbox, hω⟩ ↦ ⟨?_, hω⟩, fun ⟨hinter, hω⟩ ↦ ⟨?_, hω⟩⟩
    · rcases hω with ⟨hωm, hωrc, hω0, hωu, _⟩
      have hstate : ∀ i : Fin n, N (a i) ω ≤ i.1 ∧ i.1 + 1 ≤ N (b i) ω := fun i ↦ by
        have hmem := hbox i
        rw [mem_Ioc, lt_nthJumpTime_iff hωm hωrc (hωu (i.1 + 1)) (ha_nn i),
          nthJumpTime_le_iff hωm hωrc (hωu (i.1 + 1)) (hb_nn i)] at hmem
        exact ⟨Nat.le_of_lt_succ hmem.1, hmem.2⟩
      have ha_eq : ∀ i : Fin n, N (a i) ω = i.1 := fun i ↦ by
        rcases eq_or_ne i.1 0 with hi0 | hi0
        · have h0 := (hstate i).1
          rw [hi0] at h0 ⊢
          exact Nat.eq_zero_of_le_zero h0
        · let j : Fin n := ⟨i.1 - 1, by omega⟩
          have hj_le := (hstate j).2
          have hj_val : j.1 + 1 = i.1 := by dsimp [j]; omega
          rw [hj_val] at hj_le
          have hba_le : N (b j) ω ≤ N (a i) ω := by
            refine hωm (hb_nn j) (ha_nn i) ?_
            have h := hba ⟨i.1 - 1, by omega⟩
            have hj_eq : (⟨(⟨i.1 - 1, by omega⟩ : Fin (n - 1)).1, by omega⟩ : Fin n) = j := rfl
            have hi_eq : (⟨(⟨i.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) = i :=
              Fin.ext (by dsimp; omega)
            rw [hj_eq, hi_eq] at h
            exact h
          have hai_le := (hstate i).1
          omega
      have hb_eq : ∀ i : Fin (n - 1), N (b ⟨i.1, by omega⟩) ω = i.1 + 1 := fun i ↦ by
        have h1 : i.1 + 1 ≤ N (b ⟨i.1, by omega⟩) ω := (hstate ⟨i.1, by omega⟩).2
        have h2 : N (b ⟨i.1, by omega⟩) ω ≤ N (a ⟨i.1 + 1, by omega⟩) ω :=
          hωm (hb_nn ⟨i.1, by omega⟩) (ha_nn ⟨i.1 + 1, by omega⟩) (hba i)
        have h3 : N (a ⟨i.1 + 1, by omega⟩) ω = i.1 + 1 := ha_eq ⟨i.1 + 1, by omega⟩
        omega
      rw [mem_iInter]
      intro k
      change ((N (tFun k.succ : ℝ) ω : ℤ) - (N (tFun k.castSucc : ℝ) ω : ℤ)) ∈ S_inc k
      dsimp only [S_inc]
      by_cases hlast : k.1 = 2 * n - 1
      · simp only [hlast, ↓reduceIte, mem_Ici]
        have h1 : k.castSucc = ⟨2 * (n - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
        have h2 : k.succ = ⟨2 * (n - 1) + 2, by omega⟩ := Fin.ext (by simp; omega)
        rw [h1, h2, ht_odd (n - 1) (by omega), ht_even (n - 1) (by omega),
          ha_eq ⟨n - 1, by omega⟩]
        have hbn := (hstate ⟨n - 1, by omega⟩).2
        dsimp only at hbn; omega
      · simp only [hlast, ↓reduceIte]
        by_cases heven : k.1 % 2 = 0
        · simp only [heven, ↓reduceIte, mem_singleton_iff]
          rcases eq_or_ne k.1 0 with hk0 | hk0
          · have h1 : k.castSucc = 0 := Fin.ext hk0
            have h2 : k.succ = ⟨2 * 0 + 1, by omega⟩ := Fin.ext (by simp [hk0])
            rw [h1, h2, ht0, ht_odd 0 hn, hω0, ha_eq ⟨0, hn⟩]; simp
          · let m := (k.1 - 2) / 2
            have h1 : k.castSucc = ⟨2 * m + 2, by omega⟩ := Fin.ext (by dsimp [m]; omega)
            have h2 : k.succ = ⟨2 * (m + 1) + 1, by omega⟩ := Fin.ext (by dsimp [m]; simp; omega)
            rw [h1, h2, ht_even m (by omega), ht_odd (m + 1) (by omega),
              hb_eq ⟨m, by omega⟩, ha_eq ⟨m + 1, by omega⟩]
            simp
        · simp only [heven, ↓reduceIte, mem_singleton_iff]
          let m := (k.1 - 1) / 2
          have h1 : k.castSucc = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp [m]; omega)
          have h2 : k.succ = ⟨2 * m + 2, by omega⟩ := Fin.ext (by dsimp [m]; simp; omega)
          rw [h1, h2, ht_odd m (by omega), ht_even m (by omega),
            ha_eq ⟨m, by omega⟩, hb_eq ⟨m, by omega⟩]
          push_cast; ring
    · rcases hω with ⟨hωm, hωrc, hω0, hωu, _⟩
      rw [mem_iInter] at hinter
      have hdiff : ∀ k : Fin (2 * n),
          ((N (tFun k.succ : ℝ) ω : ℤ) - (N (tFun k.castSucc : ℝ) ω : ℤ)) ∈ S_inc k :=
        fun k ↦ hinter k
      have hfirst : N (a ⟨0, hn⟩) ω = 0 := by
        have h0 := hdiff ⟨0, by omega⟩
        dsimp only [S_inc] at h0
        have h0ne : (0 : ℕ) ≠ 2 * n - 1 := by omega
        simp only [h0ne, ↓reduceIte, Nat.zero_mod, mem_singleton_iff] at h0
        have h1 : (⟨0, by omega⟩ : Fin (2 * n)).castSucc = 0 := rfl
        have h2 : (⟨0, by omega⟩ : Fin (2 * n)).succ = ⟨2 * 0 + 1, by omega⟩ := rfl
        rw [h1, h2, ht0, ht_odd 0 hn, hω0] at h0
        omega
      have ha_eq : ∀ i : ℕ, ∀ hi : i < n, N (a ⟨i, hi⟩) ω = i := by
        intro i hi
        induction i with
        | zero => exact hfirst
        | succ m ih =>
          have hstep1 := hdiff ⟨2 * m + 1, by omega⟩
          have hstep2 := hdiff ⟨2 * m + 2, by omega⟩
          dsimp only [S_inc] at hstep1 hstep2
          simp only [show 2 * m + 1 ≠ 2 * n - 1 by omega, ↓reduceIte,
            show (2 * m + 1) % 2 ≠ 0 by omega, mem_singleton_iff] at hstep1
          simp only [show 2 * m + 2 ≠ 2 * n - 1 by omega, ↓reduceIte,
            show (2 * m + 2) % 2 = 0 by omega, mem_singleton_iff] at hstep2
          have h1 : (⟨2 * m + 1, by omega⟩ : Fin (2 * n)).castSucc =
              ⟨2 * m + 1, by omega⟩ := rfl
          have h2 : (⟨2 * m + 1, by omega⟩ : Fin (2 * n)).succ =
              ⟨2 * m + 2, by omega⟩ := rfl
          have h3 : (⟨2 * m + 2, by omega⟩ : Fin (2 * n)).castSucc =
              ⟨2 * m + 2, by omega⟩ := rfl
          have h4 : (⟨2 * m + 2, by omega⟩ : Fin (2 * n)).succ =
              ⟨2 * (m + 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [h1, h2, ht_odd m (by omega), ht_even m (by omega)] at hstep1
          rw [h3, h4, ht_even m (by omega), ht_odd (m + 1) hi] at hstep2
          have ihm := ih (by omega)
          omega
      intro i
      rw [mem_Ioc, lt_nthJumpTime_iff hωm hωrc (hωu (i.1 + 1)) (ha_nn i),
        nthJumpTime_le_iff hωm hωrc (hωu (i.1 + 1)) (hb_nn i)]
      have hai : N (a i) ω = i.1 := by simpa only [Fin.eta] using ha_eq i.1 i.2
      refine ⟨by rw [hai]; omega, ?_⟩
      have hlast := hdiff ⟨2 * i.1 + 1, by omega⟩
      have h1 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * n)).castSucc =
          ⟨2 * i.1 + 1, by omega⟩ := rfl
      have h2 : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * n)).succ =
          ⟨2 * i.1 + 2, by omega⟩ := rfl
      dsimp only [S_inc] at hlast
      rw [h1, h2, ht_odd i.1 i.2, ht_even i.1 i.2] at hlast
      simp only [Fin.eta] at hlast
      split_ifs at hlast with heq hmod
      · rw [mem_Ici] at hlast; omega
      · omega
      · rw [mem_singleton_iff] at hlast; omega
  have hinter_self : ∀ S : Set Ω, P (S ∩ A) = P S := fun S ↦ by
    refine le_antisymm (measure_mono inter_subset_left) ?_
    calc P S ≤ P (S ∩ A ∪ Aᶜ) := measure_mono fun ω hω ↦ by by_cases hA : ω ∈ A <;> simp [hω, hA]
      _ ≤ P (S ∩ A) + P Aᶜ := measure_union_le _ _
      _ = P (S ∩ A) := by rw [hAc, add_zero]
  have hP_eq : P {ω | ∀ i : Fin n, nthJumpTime N (i.1 + 1) ω ∈ Ioc (a i) (b i)} =
      ∏ k : Fin (2 * n), P ((fun ω ↦ (N (tFun k.succ : ℝ) ω : ℤ) -
        (N (tFun k.castSucc : ℝ) ω : ℤ)) ⁻¹' S_inc k) := by
    rw [← hinter_self {ω | ∀ i : Fin n, nthJumpTime N (i.1 + 1) ω ∈ Ioc (a i) (b i)},
      hset_eq, hinter_self]
    have hind := hN.hasIndepIncrements (2 * n) tFun htFun_mono
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind
    have hEq := hind Finset.univ fun k _ ↦ hmS k
    simpa only [Finset.mem_univ, iInter_true] using hEq
  have hfac : ∀ k : Fin (2 * n), P ((fun ω ↦ (N (tFun k.succ : ℝ) ω : ℤ) -
        (N (tFun k.castSucc : ℝ) ω : ℤ)) ⁻¹' S_inc k) =
      ENNReal.ofReal (if k.1 = 2 * n - 1 then
        1 - Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))))
      else if k.1 % 2 = 0 then
        Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))))
      else
        (lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))) *
          Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))))) := by
    intro k
    have hs0 : (0 : ℝ) ≤ (tFun k.castSucc : ℝ) := (tFun k.castSucc).2
    have hst : (tFun k.castSucc : ℝ) ≤ (tFun k.succ : ℝ) := htFun_mono k.castSucc_le_succ
    have hlaw_int := (hN.hasLaw_int_sub hs0 hst).map_eq
    have hm_cast : Measurable (Nat.cast : ℕ → ℤ) := measurable_of_countable _
    have hm_int : Measurable (fun ω ↦ (N (tFun k.succ : ℝ) ω : ℤ) -
        (N (tFun k.castSucc : ℝ) ω : ℤ)) :=
      (hm_cast.comp (hN.measurable_eval (hs0.trans hst))).sub
        (hm_cast.comp (hN.measurable_eval hs0))
    have hcr : cumulativeRate (fun _ ↦ lam_bar) (tFun k.castSucc : ℝ) (tFun k.succ : ℝ) =
        lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ)) := by
      rw [cumulativeRate_def, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hst]
      ring
    have hcr_nn : 0 ≤ lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ)) :=
      mul_nonneg hlam.le (sub_nonneg.mpr hst)
    rw [← Measure.map_apply hm_int (hmS k), hlaw_int, Measure.map_apply hm_cast (hmS k)]
    dsimp only [S_inc]
    split_ifs with hlast heven
    · have hpre : ((↑) : ℕ → ℤ) ⁻¹' Ici 1 = ({0} : Set ℕ)ᶜ := by ext m; simp; omega
      rw [hpre, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ,
        ← ofReal_measureReal, ProbabilityTheory.poissonMeasure_real_singleton,
        hcr, Real.coe_toNNReal _ hcr_nn]
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
        ENNReal.ofReal_sub _ (Real.exp_nonneg _), ENNReal.ofReal_one]
    · have hpre : ((↑) : ℕ → ℤ) ⁻¹' {0} = {0} := by ext m; simp
      rw [hpre, ← ofReal_measureReal, ProbabilityTheory.poissonMeasure_real_singleton,
        hcr, Real.coe_toNNReal _ hcr_nn]
      simp
    · have hpre : ((↑) : ℕ → ℤ) ⁻¹' {1} = {1} := by ext m; simp
      rw [hpre, ← ofReal_measureReal, ProbabilityTheory.poissonMeasure_real_singleton,
        hcr, Real.coe_toNNReal _ hcr_nn]
      simp [mul_comm (Real.exp _)]
  rw [hP_eq]
  simp_rw [hfac]
  have hnonneg : ∀ k : Fin (2 * n), 0 ≤ if k.1 = 2 * n - 1 then
      1 - Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))))
    else if k.1 % 2 = 0 then
      Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))))
    else
      (lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))) *
        Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ)))) := by
    intro k
    have hcr_nn : 0 ≤ lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ)) :=
      mul_nonneg hlam.le (sub_nonneg.mpr (htFun_mono k.castSucc_le_succ))
    split_ifs
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hcr_nn))
    · exact Real.exp_nonneg _
    · exact mul_nonneg hcr_nn (Real.exp_nonneg _)
  rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ hnonneg k)]
  congr 1
  let lastIdx : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  rw [Finset.prod_eq_mul_prod_sdiff_singleton lastIdx _ fun h ↦ absurd (Finset.mem_univ lastIdx) h]
  have hlast_cast : (tFun lastIdx.castSucc : ℝ) = a ⟨n - 1, by omega⟩ := by
    have h : lastIdx.castSucc = ⟨2 * (n - 1) + 1, by omega⟩ := Fin.ext (by simp [lastIdx]; omega)
    rw [h, ht_odd (n - 1) (by omega)]
  have hlast_succ : (tFun lastIdx.succ : ℝ) = b ⟨n - 1, by omega⟩ := by
    have h : lastIdx.succ = ⟨2 * (n - 1) + 2, by omega⟩ := Fin.ext (by simp [lastIdx]; omega)
    rw [h, ht_even (n - 1) (by omega)]
  have hlast_val : (if lastIdx.1 = 2 * n - 1 then
      1 - Real.exp (-(lam_bar * ((tFun lastIdx.succ : ℝ) - (tFun lastIdx.castSucc : ℝ))))
    else if lastIdx.1 % 2 = 0 then
      Real.exp (-(lam_bar * ((tFun lastIdx.succ : ℝ) - (tFun lastIdx.castSucc : ℝ))))
    else
      (lam_bar * ((tFun lastIdx.succ : ℝ) - (tFun lastIdx.castSucc : ℝ))) *
        Real.exp (-(lam_bar * ((tFun lastIdx.succ : ℝ) - (tFun lastIdx.castSucc : ℝ))))) =
      1 - Real.exp (-(lam_bar * (b ⟨n - 1, by omega⟩ - a ⟨n - 1, by omega⟩))) := by
    simp only [lastIdx, ↓reduceIte]; rw [hlast_cast, hlast_succ]
  have hrest_factor :
      (∏ k ∈ Finset.univ \ {lastIdx},
        if k.1 = 2 * n - 1 then
          1 - Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))))
        else if k.1 % 2 = 0 then
          Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))))
        else
          (lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))) *
            Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))))) =
      (∏ k ∈ Finset.univ \ {lastIdx},
        Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))))) *
      (∏ k ∈ (Finset.univ \ {lastIdx}).filter (fun k : Fin (2 * n) ↦ k.1 % 2 ≠ 0),
        (lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ)))) := by
    have hrewrite : ∀ k ∈ Finset.univ \ {lastIdx},
        (if k.1 = 2 * n - 1 then
          1 - Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))))
        else if k.1 % 2 = 0 then
          Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))))
        else
          (lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))) *
            Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))))) =
        Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ)))) *
          (if k.1 % 2 ≠ 0 then lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ)) else 1) := by
      intro k hk
      have hne : k.1 ≠ 2 * n - 1 := fun heq ↦ (Finset.mem_sdiff.mp hk).2
        (Finset.mem_singleton.mpr (Fin.ext heq))
      simp only [hne, ↓reduceIte]
      split_ifs with heven hodd
      · exact absurd heven hodd
      · ring
      · ring
    rw [Finset.prod_congr rfl hrewrite, Finset.prod_mul_distrib, ← Finset.prod_filter]
  have hexp_tel :
      (∏ k ∈ Finset.univ \ {lastIdx},
        Real.exp (-(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))))) =
      Real.exp (-(lam_bar * a ⟨n - 1, by omega⟩)) := by
    rw [← Real.exp_sum]
    have hsum_neg :
        (∑ k ∈ Finset.univ \ {lastIdx}, -(lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ)))) =
          -lam_bar *
            ∑ k ∈ Finset.univ \ {lastIdx}, ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ)) := by
      simp_rw [← neg_mul, ← Finset.mul_sum]
    have hsum_tel : ∑ k ∈ Finset.univ \ {lastIdx},
          ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ)) =
        (tFun lastIdx.castSucc : ℝ) - (tFun 0 : ℝ) := by
      let f_tFun : ℕ → ℝ := fun j ↦ if hj : j < 2 * n + 1 then (tFun ⟨j, hj⟩ : ℝ) else 0
      have htel_fin : ∀ (m : ℕ) (f : ℕ → ℝ),
          ∑ k : Fin m, (f (k.1 + 1) - f k.1) = f m - f 0 := by
        intro m f
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih]
          ring
      have hfull : (∑ k : Fin (2 * n), ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))) =
          (tFun (Fin.last (2 * n)) : ℝ) - (tFun 0 : ℝ) := by
        have hcongr : ∑ k : Fin (2 * n), ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ)) =
            ∑ k : Fin (2 * n), (f_tFun (k.1 + 1) - f_tFun k.1) :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hk1 : k.1 < 2 * n + 1 := by omega
            have hk2 : k.1 + 1 < 2 * n + 1 := by omega
            dsimp only [f_tFun]; split_ifs; rfl
        rw [hcongr, htel_fin (2 * n) f_tFun]
        simp [f_tFun, Fin.last]
      have hsplit : ∑ k : Fin (2 * n), ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ)) =
          ((tFun lastIdx.succ : ℝ) - (tFun lastIdx.castSucc : ℝ)) +
            ∑ k ∈ Finset.univ \ {lastIdx}, ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ)) := by
        rw [Finset.sdiff_singleton_eq_erase]
        exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ lastIdx)).symm
      have hsucc : lastIdx.succ = Fin.last (2 * n) := Fin.ext (by simp [lastIdx]; omega)
      rw [hfull, hsucc] at hsplit; linarith
    rw [hsum_neg, hsum_tel, ht0, hlast_cast, sub_zero, neg_mul]
  have hlen_prod :
      (∏ k ∈ (Finset.univ \ {lastIdx}).filter (fun k : Fin (2 * n) ↦ k.1 % 2 ≠ 0),
        (lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ)))) =
      lam_bar ^ (n - 1) * ∏ i : Fin (n - 1), (b ⟨i.1, by omega⟩ - a ⟨i.1, by omega⟩) := by
    let e : Fin (n - 1) ≃ {k : Fin (2 * n) //
        k ∈ (Finset.univ \ {lastIdx}).filter (fun k : Fin (2 * n) ↦ k.1 % 2 ≠ 0)} :=
      { toFun := fun i ↦ ⟨⟨2 * i.1 + 1, by omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
            true_and]
          refine ⟨fun heq ↦ ?_, by omega⟩
          have hv := congrArg Fin.val heq; dsimp only [lastIdx] at hv; omega⟩
        invFun := fun k ↦ ⟨(k.1.1 - 1) / 2, by
          have hk := Finset.mem_filter.mp k.2
          have hne : k.1.1 ≠ 2 * n - 1 := fun heq ↦ (Finset.mem_sdiff.mp hk.1).2
            (Finset.mem_singleton.mpr (Fin.ext heq))
          omega⟩
        left_inv := fun i ↦ Fin.ext (by dsimp; omega)
        right_inv := fun k ↦ Subtype.ext (Fin.ext (by
          have hk := (Finset.mem_filter.mp k.2).2; dsimp; omega)) }
    rw [← Finset.prod_coe_sort
        ((Finset.univ \ {lastIdx}).filter (fun k : Fin (2 * n) ↦ k.1 % 2 ≠ 0))
        (fun k : Fin (2 * n) ↦ lam_bar * ((tFun k.succ : ℝ) - (tFun k.castSucc : ℝ))),
      ← Fintype.prod_equiv e (fun i ↦ lam_bar * (b ⟨i.1, by omega⟩ - a ⟨i.1, by omega⟩))
        (fun k ↦ lam_bar * ((tFun k.1.succ : ℝ) - (tFun k.1.castSucc : ℝ))) ?_]
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · intro i
      have h1 : (e i).1.castSucc = ⟨2 * i.1 + 1, by omega⟩ := rfl
      have h2 : (e i).1.succ = ⟨2 * i.1 + 2, by omega⟩ := rfl
      rw [h1, h2, ht_odd i.1 (by omega), ht_even i.1 (by omega)]
  rw [hlast_val, hrest_factor, hexp_tel, hlen_prod]
  have hexp_sub : Real.exp (-(lam_bar * a ⟨n - 1, by omega⟩)) *
      (1 - Real.exp (-(lam_bar * (b ⟨n - 1, by omega⟩ - a ⟨n - 1, by omega⟩)))) =
      Real.exp (-(lam_bar * a ⟨n - 1, by omega⟩)) -
        Real.exp (-(lam_bar * b ⟨n - 1, by omega⟩)) := by
    rw [mul_one_sub, ← Real.exp_add]; congr 2; ring
  calc (1 - Real.exp (-(lam_bar * (b ⟨n - 1, by omega⟩ - a ⟨n - 1, by omega⟩)))) *
        (Real.exp (-(lam_bar * a ⟨n - 1, by omega⟩)) *
          (lam_bar ^ (n - 1) * ∏ i : Fin (n - 1), (b ⟨i.1, by omega⟩ - a ⟨i.1, by omega⟩)))
      = lam_bar ^ (n - 1) *
          (∏ i : Fin (n - 1), (b ⟨i.1, by omega⟩ - a ⟨i.1, by omega⟩)) *
          (Real.exp (-(lam_bar * a ⟨n - 1, by omega⟩)) *
            (1 - Real.exp (-(lam_bar * (b ⟨n - 1, by omega⟩ - a ⟨n - 1, by omega⟩))))) := by ring
    _ = _ := by rw [hexp_sub]

private def partialSumFinEquiv (n : ℕ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun w i := ∑ j : Fin n, if j ≤ i then w j else 0
  invFun t i := if h0 : i.1 = 0 then t i else t i - t ⟨i.1 - 1, by omega⟩
  left_inv w := by
    ext i
    dsimp only
    split_ifs with h0
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; split_ifs with hji
        · exact absurd (Fin.ext (by omega) : j = i) hj
        · rfl
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · let prev : Fin n := ⟨i.1 - 1, by omega⟩
      have hsplit : ∀ j : Fin n,
          (if j ≤ i then w j else 0) - (if j ≤ prev then w j else 0) =
            if j = i then w i else 0 := by
        intro j
        by_cases hji : j = i
        · subst hji
          have hnot : ¬ j ≤ prev := by simp [Fin.le_def, prev]; omega
          simp [hnot]
        · have hiff : j ≤ i ↔ j ≤ prev := by
            simp only [Fin.le_def, prev]
            have : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
            omega
          by_cases h : j ≤ prev
          · simp [h, hiff.mpr h, hji]
          · have h2 : ¬ j ≤ i := fun hle ↦ h (hiff.mp hle)
            simp [h, h2, hji]
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun j _ ↦ hsplit j)]
      simp
  right_inv t := by
    ext i
    dsimp only
    induction hi : i.1 using Nat.strong_induction_on generalizing i with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hj; split_ifs with hji
          · exact absurd (Fin.ext (by omega) : j = i) hj
          · exact absurd (Fin.ext (by omega) : j = i) hj
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      · let prev : Fin n := ⟨m - 1, by omega⟩
        have hsum_split : (∑ j : Fin n, if j ≤ i then
            (if h0 : j.1 = 0 then t j else t j - t ⟨j.1 - 1, by omega⟩) else 0) =
            (∑ j : Fin n, if j ≤ prev then
              (if h0 : j.1 = 0 then t j else t j - t ⟨j.1 - 1, by omega⟩) else 0) +
              (t i - t prev) := by
          have hitem : ∀ j : Fin n,
              (if j ≤ i then (if h0 : j.1 = 0 then t j else t j - t ⟨j.1 - 1, by omega⟩) else 0) =
                (if j ≤ prev then (if h0 : j.1 = 0 then t j else t j - t ⟨j.1 - 1, by omega⟩)
                  else 0) + (if j = i then t i - t prev else 0) := by
            intro j
            by_cases hji : j = i
            · subst hji
              have hnp : ¬ j ≤ prev := by simp [Fin.le_def, prev]; omega
              simp only [le_rfl, ↓reduceIte, hnp, zero_add]
              simp only [hi, hm0, ↓reduceDIte]; rfl
            · have hiff : j ≤ i ↔ j ≤ prev := by
                simp only [Fin.le_def, prev]
                have : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
                omega
              by_cases h : j ≤ prev
              · simp [h, hiff.mpr h, hji]
              · have h2 : ¬ j ≤ i := fun hle ↦ h (hiff.mp hle)
                simp [h, h2, hji]
          rw [Finset.sum_congr rfl (fun j _ ↦ hitem j), Finset.sum_add_distrib]
          simp
        rw [hsum_split, ih (m - 1) (by omega) prev rfl]
        ring
  measurable_toFun := by
    refine Measurable.of_eval fun i ↦ ?_
    change Measurable fun w : Fin n → ℝ ↦ ∑ j : Fin n, if j ≤ i then w j else 0
    exact Finset.measurable_sum Finset.univ fun j _ ↦ by
      split_ifs <;> [exact measurable_pi_apply j; exact measurable_const]
  measurable_invFun := by
    refine Measurable.of_eval fun i ↦ ?_
    change Measurable fun t : Fin n → ℝ ↦ if h0 : i.1 = 0 then t i else t i - t ⟨i.1 - 1, by omega⟩
    split_ifs
    · exact measurable_pi_apply i
    · exact (measurable_pi_apply i).sub (measurable_pi_apply _)

private lemma expMeasure_lintegral_Ioc_exp {lam a b : ℝ} (hlam : 0 < lam)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ t in Ioc a b, ENNReal.ofReal (Real.exp (lam * t)) ∂(expMeasure lam) =
      ENNReal.ofReal (lam * (b - a)) := by
  have := isProbabilityMeasure_expMeasure hlam
  have hbd : IntegrableOn (fun t ↦ Real.exp (lam * t)) (Ioc a b) (expMeasure lam) :=
    IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop) (Real.exp (lam * b))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam.le))
  rw [← ofReal_integral_eq_lintegral_ofReal hbd (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
    ← integral_indicator measurableSet_Ioc,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hlam]
  have hcongr : ∫ t in Ioi 0, (lam * Real.exp (-(lam * t))) •
        ((Ioc a b).indicator (fun t ↦ Real.exp (lam * t)) t) =
      ∫ t in Ioc a b, lam := by
    have h1 : ∀ t ∈ Ioi (0 : ℝ), (lam * Real.exp (-(lam * t))) •
          ((Ioc a b).indicator (fun t ↦ Real.exp (lam * t)) t) =
        (Ioc a b).indicator (fun _ ↦ lam) t := by
      intro t _
      by_cases ht : t ∈ Ioc a b
      · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul]
        calc lam * Real.exp (-(lam * t)) * Real.exp (lam * t)
            = lam * (Real.exp (-(lam * t)) * Real.exp (lam * t)) := mul_assoc _ _ _
          _ = lam := by rw [← Real.exp_add]; simp
      · simp [indicator_of_notMem ht]
    rw [setIntegral_congr_fun measurableSet_Ioi h1, ← integral_indicator measurableSet_Ioc]
    have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_of_le_of_lt ha ht.1
    rw [← integral_indicator measurableSet_Ioi, indicator_indicator,
      inter_eq_self_of_subset_right hsub]
  rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm]

private lemma pi_expMeasure_partialSum_orderedBox (lam : ℝ) (hlam : 0 < lam) :
    ∀ {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ),
      0 ≤ a ⟨0, hn⟩ → (∀ i : Fin n, a i < b i) →
      (∀ i : Fin (n - 1), b ⟨i.1, by omega⟩ ≤ a ⟨i.1 + 1, by omega⟩) →
      ((Measure.pi fun _ : Fin n ↦ expMeasure lam).map (partialSumFinEquiv n))
        (Set.univ.pi fun i ↦ Ioc (a i) (b i)) =
        ENNReal.ofReal (lam ^ (n - 1) *
          (∏ i : Fin (n - 1), (b ⟨i.1, by omega⟩ - a ⟨i.1, by omega⟩)) *
          (Real.exp (-(lam * a ⟨n - 1, by omega⟩)) -
            Real.exp (-(lam * b ⟨n - 1, by omega⟩)))) := by
  intro n
  induction n with
  | zero => intro hn; exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    intro hn a b ha0 hab hba
    have := isProbabilityMeasure_expMeasure hlam
    have hpre_meas : MeasurableSet (Set.univ.pi fun i : Fin (m + 1) ↦ Ioc (a i) (b i)) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    rw [Measure.map_apply (partialSumFinEquiv (m + 1)).measurable hpre_meas]
    rcases eq_or_ne m 0 with rfl | hm0
    · have huniv : partialSumFinEquiv 1 ⁻¹' (Set.univ.pi fun i ↦ Ioc (a i) (b i)) =
          Set.univ.pi fun (_ : Fin 1) ↦ Ioc (a 0) (b 0) := by
        ext w
        simp only [mem_preimage, mem_univ_pi, partialSumFinEquiv,
          MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        constructor
        · intro h i; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0; simpa using h 0
        · intro h i; have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0; simpa using h 0
      rw [huniv, Measure.pi_pi]
      have hprod1 : (∏ _i : Fin (0 + 1), (expMeasure lam) (Ioc (a 0) (b 0))) =
          (expMeasure lam) (Ioc (a 0) (b 0)) := by simp
      have hprod_empty : (∏ i : Fin (0 + 1 - 1),
          (b ⟨i.1, by omega⟩ - a ⟨i.1, by omega⟩)) = 1 := by simp
      rw [hprod1, hprod_empty]
      simp only [Nat.add_sub_cancel, pow_zero, mul_one, one_mul, Fin.zero_eta]
      have hIoc : Ioc (a 0) (b 0) = Ioi (a 0) \ Ioi (b 0) := by
        ext x; simp only [mem_Ioc, Set.mem_sdiff, mem_Ioi]; constructor <;> rintro ⟨h1, h2⟩
        · exact ⟨h1, not_lt.mpr h2⟩
        · exact ⟨h1, not_lt.mp h2⟩
      rw [hIoc, measure_sdiff (Ioi_subset_Ioi (hab 0).le) measurableSet_Ioi.nullMeasurableSet
          (measure_ne_top _ _),
        TauCeti.Probability.measure_Ioi_expMeasure hlam (a 0),
        TauCeti.Probability.measure_Ioi_expMeasure hlam (b 0)]
      have h0le : 0 ≤ a 0 := ha0
      have hble : 0 ≤ b 0 := h0le.trans (hab 0).le
      simp only [h0le, hble, ↓reduceIte]
      rw [← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ expMeasure lam) 0
      let S : Set (ℝ × (Fin m → ℝ)) := (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm ⁻¹'
        (partialSumFinEquiv (m + 1) ⁻¹' (Set.univ.pi fun i ↦ Ioc (a i) (b i)))
      have hmS : MeasurableSet S :=
        ((partialSumFinEquiv (m + 1)).measurable hpre_meas).preimage
          (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm.measurable
      rw [show (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure lam)
            (partialSumFinEquiv (m + 1) ⁻¹' (Set.univ.pi fun i ↦ Ioc (a i) (b i))) =
          ((expMeasure lam).prod (Measure.pi fun _ : Fin m ↦ expMeasure lam)) S by
        rw [← hmp.symm.measure_preimage
          (hpre_meas.preimage (partialSumFinEquiv (m + 1)).measurable).nullMeasurableSet]]
      rw [Measure.prod_apply hmS]
      have hmemS : ∀ t₀ : ℝ, ∀ w' : Fin m → ℝ, (t₀, w') ∈ S ↔
          t₀ ∈ Ioc (a 0) (b 0) ∧
          (partialSumFinEquiv m w') ∈ Set.univ.pi
            (fun j : Fin m ↦ Ioc (a j.succ - t₀) (b j.succ - t₀)) := by
        intro t₀ w'
        simp only [S, mem_preimage, mem_univ_pi]
        have h0_eq : partialSumFinEquiv (m + 1)
            ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm (t₀, w')) 0 = t₀ := by
          simp only [partialSumFinEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj; split_ifs with h0
            · exact absurd (Fin.le_zero_iff.mp h0) hj
            · rfl
          · intro hm; exact absurd (Finset.mem_univ 0) hm
        have hsucc_eq : ∀ j : Fin m, partialSumFinEquiv (m + 1)
            ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm (t₀, w')) j.succ =
            t₀ + partialSumFinEquiv m w' j := by
          intro j
          simp only [partialSumFinEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
          rw [Fin.sum_univ_succ]
          have hzero : (0 : Fin (m + 1)) ≤ j.succ := Fin.zero_le _
          simp [hzero]
        constructor
        · intro h
          refine ⟨h0_eq ▸ h 0, fun j ↦ ?_⟩
          have hj := h j.succ
          rw [hsucc_eq j] at hj
          exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
        · rintro ⟨ht₀, hw'⟩ i
          refine Fin.cases ?_ ?_ i
          · rw [h0_eq]; exact ht₀
          · intro j
            rw [hsucc_eq j]
            have hj := hw' j
            exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
      let C : ℝ := lam ^ (m - 1) *
        (∏ j : Fin (m - 1), (b ⟨j.1 + 1, by omega⟩ - a ⟨j.1 + 1, by omega⟩)) *
        (Real.exp (-(lam * a ⟨m, by omega⟩)) - Real.exp (-(lam * b ⟨m, by omega⟩)))
      have hC_nn : 0 ≤ C := by
        have hp : 0 ≤ ∏ j : Fin (m - 1), (b ⟨j.1 + 1, by omega⟩ - a ⟨j.1 + 1, by omega⟩) :=
          Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hab ⟨j.1 + 1, by omega⟩).le
        have h_last := (hab ⟨m, by omega⟩).le
        have hexp : 0 ≤ Real.exp (-(lam * a ⟨m, by omega⟩)) -
            Real.exp (-(lam * b ⟨m, by omega⟩)) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr
            (neg_le_neg (mul_le_mul_of_nonneg_left h_last hlam.le)))
        exact mul_nonneg (mul_nonneg (pow_nonneg hlam.le _) hp) hexp
      have hcongr : ∀ t₀ : ℝ,
          (Measure.pi fun _ : Fin m ↦ expMeasure lam) (Prod.mk t₀ ⁻¹' S) =
            if t₀ ∈ Ioc (a 0) (b 0) then
              ENNReal.ofReal C * ENNReal.ofReal (Real.exp (lam * t₀))
            else 0 := by
        intro t₀
        by_cases ht₀ : t₀ ∈ Ioc (a 0) (b 0)
        · simp only [ht₀, ↓reduceIte]
          have hpre_eq : Prod.mk t₀ ⁻¹' S =
              partialSumFinEquiv m ⁻¹'
                (Set.univ.pi fun j : Fin m ↦ Ioc (a j.succ - t₀) (b j.succ - t₀)) := by
            ext w'
            exact (hmemS t₀ w').trans (and_iff_right ht₀)
          rw [hpre_eq,
            ← Measure.map_apply (partialSumFinEquiv m).measurable
              (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)]
          have ha'_0 : 0 ≤ a (⟨0, hm_pos⟩ : Fin m).succ - t₀ := by
            have h0eq : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
            have h1eq : (⟨0, hm_pos⟩ : Fin m).succ = ⟨1, by omega⟩ := Fin.ext rfl
            have hba0 := hba ⟨0, by omega⟩
            dsimp only at hba0
            rw [h0eq] at hba0
            rw [h1eq]
            linarith [ht₀.2]
          have hih := ih hm_pos (fun j ↦ a j.succ - t₀) (fun j ↦ b j.succ - t₀)
            ha'_0
            (fun j ↦ sub_lt_sub_right (hab j.succ) t₀)
            (fun j ↦ sub_le_sub_right (hba ⟨j.1 + 1, by omega⟩) t₀)
          rw [hih, ← ENNReal.ofReal_mul hC_nn]
          congr 1
          have hprod_eq :
              (∏ i : Fin (m - 1), ((b (⟨i.1, by omega⟩ : Fin m).succ - t₀) -
                (a (⟨i.1, by omega⟩ : Fin m).succ - t₀))) =
              ∏ j : Fin (m - 1), (b ⟨j.1 + 1, by omega⟩ - a ⟨j.1 + 1, by omega⟩) :=
            Finset.prod_congr rfl fun j _ ↦ by
              have hfin : (⟨j.1, by omega⟩ : Fin m).succ = ⟨j.1 + 1, by omega⟩ := Fin.ext rfl
              rw [hfin]; ring
          have hexp_shift : ∀ x : ℝ,
              Real.exp (-(lam * (x - t₀))) = Real.exp (-(lam * x)) * Real.exp (lam * t₀) :=
            fun x ↦ by rw [← Real.exp_add]; congr 1; ring
          have hidx : (⟨m - 1, by omega⟩ : Fin m).succ = ⟨m, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hprod_eq, hidx, hexp_shift, hexp_shift]
          dsimp only [C]
          ring
        · simp only [ht₀, ↓reduceIte]
          have hempty : Prod.mk t₀ ⁻¹' S = ∅ := by
            ext w'; simp only [mem_preimage, mem_empty_iff_false, iff_false]
            intro h; exact ht₀ (hmemS t₀ w' |>.mp h).1
          rw [hempty, measure_empty]
      simp_rw [hcongr]
      have hind_eq : ∀ t₀ : ℝ,
          (if t₀ ∈ Ioc (a 0) (b 0) then
            ENNReal.ofReal C * ENNReal.ofReal (Real.exp (lam * t₀)) else 0) =
          (Ioc (a 0) (b 0)).indicator
            (fun t₀ ↦ ENNReal.ofReal C * ENNReal.ofReal (Real.exp (lam * t₀))) t₀ := by
        intro t₀; simp [indicator]
      simp_rw [hind_eq, lintegral_indicator measurableSet_Ioc,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h0eq : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
      rw [expMeasure_lintegral_Ioc_exp hlam (h0eq ▸ ha0) (hab 0).le,
        ← ENNReal.ofReal_mul hC_nn]
      congr 1
      have hprod_succ :
          (∏ i : Fin (m + 1 - 1), (b ⟨i.1, by omega⟩ - a ⟨i.1, by omega⟩)) =
            (b 0 - a 0) * ∏ j : Fin (m - 1), (b ⟨j.1 + 1, by omega⟩ - a ⟨j.1 + 1, by omega⟩) := by
        have hm1 : m + 1 - 1 = (m - 1) + 1 := by omega
        let e : Fin (m + 1 - 1) ≃ Fin ((m - 1) + 1) := finCongr hm1
        rw [Fintype.prod_equiv e (fun i : Fin (m + 1 - 1) ↦ b ⟨i.1, by omega⟩ - a ⟨i.1, by omega⟩)
            (fun i : Fin ((m - 1) + 1) ↦ b ⟨i.1, by omega⟩ - a ⟨i.1, by omega⟩) (fun _ ↦ rfl),
          Fin.prod_univ_succ]
        exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun _ _ ↦ rfl)
      have hpow : lam ^ (m + 1 - 1) = lam ^ (m - 1) * lam := by
        have hm1 : m + 1 - 1 = (m - 1) + 1 := by omega
        rw [hm1, pow_succ]
      have hlast_idx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
        Fin.ext (by simp)
      rw [hprod_succ, hpow, hlast_idx]
      dsimp only [C]
      ring

private def orderedSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {t | (∀ i : Fin n, 0 < t i) ∧
    ∀ i : Fin (n - 1), t ⟨i.1, by omega⟩ < t ⟨i.1 + 1, by omega⟩}

private lemma isOpen_orderedSimplex (n : ℕ) : IsOpen (orderedSimplex n) := by
  have h1 : IsOpen {t : Fin n → ℝ | ∀ i : Fin n, 0 < t i} := by
    rw [show {t : Fin n → ℝ | ∀ i : Fin n, 0 < t i} = ⋂ i : Fin n, (fun t ↦ t i) ⁻¹' Ioi 0
      by ext t; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
  have h2 : IsOpen {t : Fin n → ℝ | ∀ i : Fin (n - 1),
      t ⟨i.1, by omega⟩ < t ⟨i.1 + 1, by omega⟩} := by
    rw [show {t : Fin n → ℝ | ∀ i : Fin (n - 1),
        t ⟨i.1, by omega⟩ < t ⟨i.1 + 1, by omega⟩} =
      ⋂ i : Fin (n - 1), (fun t : Fin n → ℝ ↦ t ⟨i.1 + 1, by omega⟩ - t ⟨i.1, by omega⟩) ⁻¹'
        Ioi 0 by ext t; simp [sub_pos]]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioi.preimage
        ((continuous_apply (⟨i.1 + 1, by omega⟩ : Fin n)).sub
          (continuous_apply (⟨i.1, by omega⟩ : Fin n)))
  exact h1.inter h2

private def dyadicBox (n k : ℕ) (m : Fin n → ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun i ↦ Ioc ((m i : ℝ) / (2 : ℝ) ^ k) (((m i : ℝ) + 1) / (2 : ℝ) ^ k)

private lemma dyadicIoc_nested {k₁ k₂ m₁ m₂ : ℕ} (hk : k₁ ≤ k₂)
    (hne : (Ioc ((m₂ : ℝ) / (2 : ℝ) ^ k₂) (((m₂ : ℝ) + 1) / (2 : ℝ) ^ k₂) ∩
      Ioc ((m₁ : ℝ) / (2 : ℝ) ^ k₁) (((m₁ : ℝ) + 1) / (2 : ℝ) ^ k₁)).Nonempty) :
    Ioc ((m₂ : ℝ) / (2 : ℝ) ^ k₂) (((m₂ : ℝ) + 1) / (2 : ℝ) ^ k₂) ⊆
      Ioc ((m₁ : ℝ) / (2 : ℝ) ^ k₁) (((m₁ : ℝ) + 1) / (2 : ℝ) ^ k₁) := by
  obtain ⟨x, ⟨hx2_lo, hx2_hi⟩, ⟨hx1_lo, hx1_hi⟩⟩ := hne
  let d : ℕ := k₂ - k₁
  have hk2_eq : k₂ = k₁ + d := (Nat.add_sub_cancel' hk).symm
  have hpow2 : (0 : ℝ) < (2 : ℝ) ^ k₂ := by positivity
  have hscale1 : (m₁ : ℝ) / (2 : ℝ) ^ k₁ = ((m₁ * 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ k₂ := by
    rw [hk2_eq, pow_add]; push_cast; field_simp
  have hscale2 : ((m₁ : ℝ) + 1) / (2 : ℝ) ^ k₁ =
      (((m₁ + 1) * 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ k₂ := by
    rw [hk2_eq, pow_add]; push_cast; field_simp
  have hm_lo_real : m₁ * 2 ^ d < m₂ + 1 := by
    rw [hscale1] at hx1_lo
    have hlt : ((m₁ * 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ k₂ < ((m₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k₂ := by
      calc ((m₁ * 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ k₂ < x := hx1_lo
        _ ≤ ((m₂ : ℝ) + 1) / (2 : ℝ) ^ k₂ := hx2_hi
        _ = ((m₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k₂ := by push_cast; rfl
    exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hpow2).mp hlt)
  have hm_hi_real : m₂ < (m₁ + 1) * 2 ^ d := by
    rw [hscale2] at hx1_hi
    have hlt : (m₂ : ℝ) / (2 : ℝ) ^ k₂ < (((m₁ + 1) * 2 ^ d : ℕ) : ℝ) / (2 : ℝ) ^ k₂ :=
      hx2_lo.trans_le hx1_hi
    exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hpow2).mp hlt)
  have hm_le1 : m₁ * 2 ^ d ≤ m₂ := Nat.lt_succ_iff.mp hm_lo_real
  have hm_le2 : m₂ + 1 ≤ (m₁ + 1) * 2 ^ d := hm_hi_real
  intro y hy
  rw [hscale1, hscale2]
  refine ⟨lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hm_le1) hpow2.le) hy.1,
    hy.2.trans (div_le_div_of_nonneg_right ?_ hpow2.le)⟩
  exact_mod_cast hm_le2

private lemma dyadicIoc_disjoint_of_ne {k m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    Disjoint (Ioc ((m₁ : ℝ) / (2 : ℝ) ^ k) (((m₁ : ℝ) + 1) / (2 : ℝ) ^ k))
      (Ioc ((m₂ : ℝ) / (2 : ℝ) ^ k) (((m₂ : ℝ) + 1) / (2 : ℝ) ^ k)) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 : m₁ < m₂ + 1 := Nat.cast_lt.mp (by
    push_cast; exact (div_lt_div_iff_of_pos_right hpow).mp (hx1.1.trans_le hx2.2))
  have h2 : m₂ < m₁ + 1 := Nat.cast_lt.mp (by
    push_cast; exact (div_lt_div_iff_of_pos_right hpow).mp (hx2.1.trans_le hx1.2))
  omega

private lemma open_subset_orderedSimplex_eq_iUnion_boxes {n : ℕ} (hn : 0 < n)
    {V : Set (Fin n → ℝ)} (hV_open : IsOpen V) (hV_sub : V ⊆ orderedSimplex n) :
    ∃ ι : Type, ∃ (_ : Countable ι) (a b : ι → Fin n → ℝ),
      (∀ c : ι, 0 ≤ a c ⟨0, hn⟩) ∧
      (∀ c : ι, ∀ i : Fin n, a c i < b c i) ∧
      (∀ c : ι, ∀ i : Fin (n - 1), b c ⟨i.1, by omega⟩ ≤ a c ⟨i.1 + 1, by omega⟩) ∧
      Pairwise (fun c₁ c₂ ↦ Disjoint (Set.univ.pi fun i ↦ Ioc (a c₁ i) (b c₁ i))
        (Set.univ.pi fun i ↦ Ioc (a c₂ i) (b c₂ i))) ∧
      V = ⋃ c : ι, Set.univ.pi fun i ↦ Ioc (a c i) (b c i) := by
  let valid : ℕ → (Fin n → ℕ) → Prop := fun k m ↦ StrictMono m ∧ dyadicBox n k m ⊆ V
  let minCube : ℕ × (Fin n → ℕ) → Prop := fun p ↦
    valid p.1 p.2 ∧ ∀ k' < p.1, ∀ m', valid k' m' → ¬ (dyadicBox n p.1 p.2 ⊆ dyadicBox n k' m')
  let ι := {p : ℕ × (Fin n → ℕ) // minCube p}
  refine ⟨ι, inferInstance,
    fun c i ↦ (c.1.2 i : ℝ) / (2 : ℝ) ^ c.1.1,
    fun c i ↦ ((c.1.2 i : ℝ) + 1) / (2 : ℝ) ^ c.1.1,
    fun c ↦ by positivity,
    fun c i ↦ div_lt_div_of_pos_right (by linarith) (by positivity),
    fun c i ↦ by
      have hlt : c.1.2 ⟨i.1, by omega⟩ < c.1.2 ⟨i.1 + 1, by omega⟩ :=
        c.2.1.1 (by simp [Fin.lt_def])
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hlt,
    ?_, ?_⟩
  · intro c₁ c₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    change x ∈ dyadicBox n c₁.1.1 c₁.1.2 at hx1
    change x ∈ dyadicBox n c₂.1.1 c₂.1.2 at hx2
    rcases lt_trichotomy c₁.1.1 c₂.1.1 with hk | hk | hk
    · have hsub : dyadicBox n c₂.1.1 c₂.1.2 ⊆ dyadicBox n c₁.1.1 c₁.1.2 := by
        intro y hy i hi
        have hxi := hx1 i (mem_univ i)
        have hyi := hy i hi
        exact dyadicIoc_nested hk.le ⟨x i, hx2 i (mem_univ i), hxi⟩ hyi
      exact c₂.2.2 c₁.1.1 hk c₁.1.2 c₁.2.1 hsub
    · have hm_ne : c₁.1.2 ≠ c₂.1.2 := fun heq ↦ hne (Subtype.ext (Prod.ext hk heq))
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hm_ne
      have hx1i : x i ∈ Ioc ((c₁.1.2 i : ℝ) / (2 : ℝ) ^ c₁.1.1)
          (((c₁.1.2 i : ℝ) + 1) / (2 : ℝ) ^ c₁.1.1) := hx1 i (mem_univ i)
      have hx2i : x i ∈ Ioc ((c₂.1.2 i : ℝ) / (2 : ℝ) ^ c₁.1.1)
          (((c₂.1.2 i : ℝ) + 1) / (2 : ℝ) ^ c₁.1.1) := by
        have h := hx2 i (mem_univ i)
        rwa [← hk] at h
      exact Set.disjoint_left.mp (dyadicIoc_disjoint_of_ne hi) hx1i hx2i
    · have hsub : dyadicBox n c₁.1.1 c₁.1.2 ⊆ dyadicBox n c₂.1.1 c₂.1.2 := by
        intro y hy i hi
        have hyi := hy i hi
        exact dyadicIoc_nested hk.le ⟨x i, hx1 i (mem_univ i), hx2 i (mem_univ i)⟩ hyi
      exact c₁.2.2 c₂.1.1 hk c₂.1.2 c₂.2.1 hsub
  · ext t
    constructor
    · intro htV
      have ht_ord := hV_sub htV
      rw [Metric.isOpen_iff] at hV_open
      obtain ⟨ε, hε, hball⟩ := hV_open t htV
      have hex_k : ∃ k : ℕ, ∃ m : Fin n → ℕ, valid k m ∧ t ∈ dyadicBox n k m := by
        have hpos_eps : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
            ∀ i : Fin (n - 1), δ < (t ⟨i.1 + 1, by omega⟩ - t ⟨i.1, by omega⟩) / 2 := by
          let S : Finset ℝ := insert ε
            (Finset.univ.image fun i : Fin (n - 1) ↦
              (t ⟨i.1 + 1, by omega⟩ - t ⟨i.1, by omega⟩) / 2)
          have hS_pos : ∀ r ∈ S, 0 < r := by
            intro r hr
            simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hr
            rcases hr with rfl | ⟨i, rfl⟩
            · exact hε
            · exact half_pos (sub_pos.mpr (ht_ord.2 i))
          let m_val : ℝ := S.min' (Finset.insert_nonempty _ _)
          have hm_pos : 0 < m_val := hS_pos _ (Finset.min'_mem _ _)
          refine ⟨m_val / 2, half_pos hm_pos,
            (half_le_self hm_pos.le).trans (Finset.min'_le _ _ (Finset.mem_insert_self _ _)),
            fun i ↦ ?_⟩
          exact (half_lt_self hm_pos).trans_le (Finset.min'_le _ _
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        obtain ⟨δ, hδ_pos, hδε, hδ_gap⟩ := hpos_eps
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hmesh : 1 / (2 : ℝ) ^ k < δ := by simpa [one_div, inv_pow] using hk
        let m : Fin n → ℕ := fun i ↦ Nat.ceil (t i * (2 : ℝ) ^ k) - 1
        have ht_box : t ∈ dyadicBox n k m := by
          intro i _
          rw [mem_Ioc]
          have hti_pos : 0 < t i * (2 : ℝ) ^ k := mul_pos (ht_ord.1 i) hpow_pos
          have hm_pos : 1 ≤ Nat.ceil (t i * (2 : ℝ) ^ k) := Nat.one_le_ceil_iff.mpr hti_pos
          refine ⟨?_, ?_⟩
          · have hlt := Nat.lt_ceil.mp (show m i < Nat.ceil (t i * (2 : ℝ) ^ k) by dsimp [m]; omega)
            exact (div_lt_iff₀ hpow_pos).mpr hlt
          · have hle : t i * (2 : ℝ) ^ k ≤ (Nat.ceil (t i * (2 : ℝ) ^ k) : ℝ) := Nat.le_ceil _
            have hcast : ((m i : ℝ) + 1) = (Nat.ceil (t i * (2 : ℝ) ^ k) : ℝ) := by
              dsimp [m]; rw [Nat.cast_sub hm_pos]; simp
            rw [hcast]
            exact (le_div_iff₀ hpow_pos).mpr hle
        have hm_strict : StrictMono m := by
          intro i j hij
          suffices hstep : ∀ i : ℕ, ∀ (hi : i + 1 < n),
              m ⟨i, by omega⟩ < m ⟨i + 1, hi⟩ by
            have hmono_k : ∀ d : ℕ, ∀ (hj : i.1 + 1 + d < n),
                m i < m ⟨i.1 + 1 + d, hj⟩ := by
              intro d
              induction d with
              | zero =>
                intro hj
                exact hstep i.1 hj
              | succ d ihd =>
                intro hjd
                exact (ihd (by omega)).trans (hstep (i.1 + 1 + d) hjd)
            have hj_eq : j = ⟨i.1 + 1 + (j.1 - i.1 - 1), by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hj_eq]
            exact hmono_k (j.1 - i.1 - 1) (by omega)
          intro i hi
          have hgap : 2 * (1 / (2 : ℝ) ^ k) < t ⟨i + 1, hi⟩ - t ⟨i, by omega⟩ := by
            have hdg : δ < (t ⟨i + 1, hi⟩ - t ⟨i, by omega⟩) / 2 := hδ_gap ⟨i, by omega⟩
            linarith
          have ht1_lo := (ht_box ⟨i, by omega⟩ (mem_univ _)).1
          have ht2_hi := (ht_box ⟨i + 1, hi⟩ (mem_univ _)).2
          have h1 : ((m ⟨i, by omega⟩ : ℝ) + 1) / (2 : ℝ) ^ k <
              t ⟨i, by omega⟩ + 1 / (2 : ℝ) ^ k := by
            rw [add_div]; linarith
          have h2 : t ⟨i + 1, hi⟩ - 1 / (2 : ℝ) ^ k ≤
              (m ⟨i + 1, hi⟩ : ℝ) / (2 : ℝ) ^ k := by
            have h2div : ((m ⟨i + 1, hi⟩ : ℝ) + 1) / (2 : ℝ) ^ k =
                (m ⟨i + 1, hi⟩ : ℝ) / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := add_div _ _ _
            linarith
          have hdiff_real : ((m ⟨i, by omega⟩ : ℝ) + 1) / (2 : ℝ) ^ k <
              (m ⟨i + 1, hi⟩ : ℝ) / (2 : ℝ) ^ k := by linarith
          have hnat : m ⟨i, by omega⟩ + 1 < m ⟨i + 1, hi⟩ :=
            Nat.cast_lt.mp (by
              push_cast; exact (div_lt_div_iff_of_pos_right hpow_pos).mp hdiff_real)
          omega
        have hbox_sub : dyadicBox n k m ⊆ V := by
          intro y hy
          refine hball ?_
          rw [Metric.mem_ball, dist_pi_lt_iff hε]
          intro i
          rw [Real.dist_eq, abs_lt]
          have hy1 := (hy i (mem_univ i)).1
          have hy2 := (hy i (mem_univ i)).2
          have ht1 := (ht_box i (mem_univ i)).1
          have ht2 := (ht_box i (mem_univ i)).2
          have hwid : ((m i : ℝ) + 1) / (2 : ℝ) ^ k - (m i : ℝ) / (2 : ℝ) ^ k =
              1 / (2 : ℝ) ^ k := by rw [add_div]; ring
          have hmesh_ε : 1 / (2 : ℝ) ^ k < ε := hmesh.trans_le hδε
          constructor <;> linarith
        exact ⟨k, m, ⟨hm_strict, hbox_sub⟩, ht_box⟩
      classical
      let P_k : ℕ → Prop := fun k ↦ ∃ m : Fin n → ℕ, valid k m ∧ t ∈ dyadicBox n k m
      let k₀ : ℕ := Nat.find (show ∃ k, P_k k from hex_k)
      obtain ⟨m₀, hm₀_val, hm₀_mem⟩ := Nat.find_spec (show ∃ k, P_k k from hex_k)
      have hmin : minCube (k₀, m₀) := by
        refine ⟨hm₀_val, fun k' hk' m' hm'_val hsub ↦ ?_⟩
        exact Nat.find_min (show ∃ k, P_k k from hex_k) hk' ⟨m', hm'_val, hsub hm₀_mem⟩
      exact mem_iUnion.mpr ⟨⟨(k₀, m₀), hmin⟩, hm₀_mem⟩
    · rintro ⟨_, ⟨c, rfl⟩, ht_c⟩
      exact c.2.1.2 ht_c

theorem hasLaw_interArrivalTime_fin_of_isNonhomogeneousPoissonProcess {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω) (n : ℕ) :
    HasLaw (fun ω (i : Fin n) ↦ interArrivalTime N i.1 ω)
      (Measure.pi fun _ : Fin n ↦ expMeasure lam_bar) P := by
  have := hN.isProbabilityMeasure
  have := isProbabilityMeasure_expMeasure hlam
  obtain ⟨T', hT'_meas, hT'0, _, hT'_ae⟩ :=
    exists_measurable_monotone_nthJumpTime hN hlam hmono
  let W' : ℕ → Ω → ℝ := fun k ω ↦ T' (k + 1) ω - T' k ω
  have hm_ia : AEMeasurable (fun ω (i : Fin n) ↦ interArrivalTime N i.1 ω) P := by
    refine ⟨fun ω (i : Fin n) ↦ W' i.1 ω,
      Measurable.of_eval (fun i ↦ (hT'_meas (i.1 + 1)).sub (hT'_meas i.1)), ?_⟩
    have hae_T := ae_all_iff.mpr hT'_ae
    filter_upwards [hae_T] with ω hT
    ext i
    simp [W', interArrivalTime_def, hT (i.1 + 1), hT i.1]
  refine ⟨hm_ia, ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · refine Measure.ext fun s hs ↦ ?_
    by_cases h0 : (fun _ : Fin 0 ↦ (0 : ℝ)) ∈ s
    · have hs_univ : s = Set.univ := Set.eq_univ_iff_forall.mpr fun f ↦
        (Subsingleton.elim f (fun _ ↦ 0)).symm ▸ h0
      subst hs_univ; simp [Measure.map_apply_of_aemeasurable hm_ia hs]
    · have hs_empty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦
        h0 ((Subsingleton.elim f (fun _ ↦ 0)) ▸ hf)
      subst hs_empty; simp
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let Φ := partialSumFinEquiv n
    have htel : ∀ ω (i : Fin n),
        nthJumpTime N (i.1 + 1) ω = Φ (fun j : Fin n ↦ interArrivalTime N j.1 ω) i := by
      intro ω i
      dsimp only [Φ, partialSumFinEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        interArrivalTime_def]
      have hite_mem : (∑ j : Fin n, if j ≤ i then
          nthJumpTime N (j.1 + 1) ω - nthJumpTime N j.1 ω else 0) =
          ∑ j ∈ Finset.univ.filter (· ≤ i),
            (nthJumpTime N (j.1 + 1) ω - nthJumpTime N j.1 ω) := by
        rw [Finset.sum_filter]
      have hsum_range : ∑ j ∈ Finset.univ.filter (· ≤ i),
          (nthJumpTime N (j.1 + 1) ω - nthJumpTime N j.1 ω) =
          ∑ k ∈ Finset.range (i.1 + 1),
            (nthJumpTime N (k + 1) ω - nthJumpTime N k ω) :=
        Finset.sum_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hj).2)))
          (fun a _ b _ hab ↦ Fin.ext hab)
          (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hite_mem, hsum_range, Finset.sum_range_sub (fun k ↦ nthJumpTime N k ω) (i.1 + 1)]
      simp [nthJumpTime_zero]
    let fT : Ω → (Fin n → ℝ) := fun ω i ↦ T' (i.1 + 1) ω
    have hm_fT : Measurable fT := Measurable.of_eval fun i ↦ hT'_meas (i.1 + 1)
    let μ₁ : Measure (Fin n → ℝ) := P.map fT
    let μ₂ : Measure (Fin n → ℝ) :=
      (Measure.pi fun _ : Fin n ↦ expMeasure lam_bar).map Φ
    have hμ₁_fin : IsFiniteMeasure μ₁ :=
      ⟨by rw [Measure.map_apply hm_fT MeasurableSet.univ]; simp⟩
    have hμ₁_simp : μ₁ (orderedSimplex n)ᶜ = 0 := by
      rw [Measure.map_apply hm_fT (isOpen_orderedSimplex n).measurableSet.compl,
        show fT ⁻¹' (orderedSimplex n)ᶜ = {ω | ¬ fT ω ∈ orderedSimplex n} from rfl, ← ae_iff]
      filter_upwards [ae_strictMono_nthJumpTime_of_isNonhomogeneousPoissonProcess hN hlam hmono hrc,
        ae_all_iff.mpr hT'_ae] with ω hωs hT
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · change 0 < T' (i.1 + 1) ω
        rw [hT (i.1 + 1), ← nthJumpTime_zero N ω]; exact hωs (Nat.succ_pos i.1)
      · change T' (i.1 + 1) ω < T' (i.1 + 1 + 1) ω
        rw [hT (i.1 + 1), hT (i.1 + 1 + 1)]
        exact hωs (by simp : i.1 + 1 < i.1 + 1 + 1)
    have hμ₂_simp : μ₂ (orderedSimplex n)ᶜ = 0 := by
      rw [Measure.map_apply Φ.measurable (isOpen_orderedSimplex n).measurableSet.compl]
      have hae_pos : ∀ᵐ w ∂(Measure.pi fun _ : Fin n ↦ expMeasure lam_bar),
          ∀ i : Fin n, 0 < w i := by
        rw [ae_all_iff]
        intro i
        exact (measurePreserving_eval
          (fun _ : Fin n ↦ expMeasure lam_bar) i).quasiMeasurePreserving.ae
          (TauCeti.Probability.ae_pos_expMeasure lam_bar)
      rw [show Φ ⁻¹' (orderedSimplex n)ᶜ = {w | ¬ Φ w ∈ orderedSimplex n} from rfl, ← ae_iff]
      filter_upwards [hae_pos] with w hw
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · change 0 < ∑ j : Fin n, if j ≤ i then w j else 0
        exact Finset.sum_pos' (fun j _ ↦ by split_ifs <;> [exact (hw j).le; exact le_rfl])
          ⟨i, Finset.mem_univ i, by simp [hw i]⟩
      · change (∑ j : Fin n, if j ≤ ⟨i.1, by omega⟩ then w j else 0) <
          ∑ j : Fin n, if j ≤ ⟨i.1 + 1, by omega⟩ then w j else 0
        refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨⟨i.1 + 1, by omega⟩, Finset.mem_univ _, ?_⟩
        · split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (h1.trans (by simp [Fin.le_def])) h2
          · exact (hw j).le
          · exact le_rfl
        · have hnot : ¬ (⟨i.1 + 1, by omega⟩ : Fin n) ≤ ⟨i.1, by omega⟩ := by
            simp [Fin.le_def]
          simp only [hnot, ↓reduceIte, le_rfl]
          exact hw ⟨i.1 + 1, by omega⟩
    have hμ_eq : μ₁ = μ₂ := by
      refine MeasureTheory.ext_of_generate_finite {U : Set (Fin n → ℝ) | IsOpen U}
        (BorelSpace.measurable_eq (α := Fin n → ℝ)) isPiSystem_isOpen (fun U hU ↦ ?_) ?_
      · have hU_eq : ∀ μ : Measure (Fin n → ℝ), μ (orderedSimplex n)ᶜ = 0 →
            μ U = μ (U ∩ orderedSimplex n) := fun μ hμc ↦ by
          rw [← measure_inter_add_sdiff U (isOpen_orderedSimplex n).measurableSet]
          have hdiff0 : μ (U \ orderedSimplex n) = 0 :=
            measure_mono_null (fun _ hx ↦ hx.2) hμc
          rw [hdiff0, add_zero]
        rw [hU_eq μ₁ hμ₁_simp, hU_eq μ₂ hμ₂_simp]
        obtain ⟨ι, hι_cnt, a, b, ha0, hab, hba, hdisj, hdecomp⟩ :=
          open_subset_orderedSimplex_eq_iUnion_boxes hn
            (hU.inter (isOpen_orderedSimplex n)) Set.inter_subset_right
        rw [hdecomp,
          measure_iUnion hdisj (fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc),
          measure_iUnion hdisj (fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)]
        refine tsum_congr fun c ↦ ?_
        have hbox_m : MeasurableSet (Set.univ.pi fun i ↦ Ioc (a c i) (b c i)) :=
          MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
        rw [Measure.map_apply hm_fT hbox_m]
        have hP_box_eq : P (fT ⁻¹' Set.univ.pi fun i ↦ Ioc (a c i) (b c i)) =
            P {ω | ∀ i : Fin n, nthJumpTime N (i.1 + 1) ω ∈ Ioc (a c i) (b c i)} := by
          refine measure_congr ?_
          filter_upwards [ae_all_iff.mpr hT'_ae] with ω hT
          simp [fT, hT]
        rw [hP_box_eq,
          measure_nthJumpTime_orderedBox hN hlam hmono hrc hn (a c) (b c) (ha0 c) (hab c) (hba c),
          pi_expMeasure_partialSum_orderedBox lam_bar hlam hn (a c) (b c) (ha0 c) (hab c) (hba c)]
      · rw [Measure.map_apply hm_fT MeasurableSet.univ,
          Measure.map_apply Φ.measurable MeasurableSet.univ]
        simp
    let fW : Ω → (Fin n → ℝ) := fun ω i ↦ W' i.1 ω
    have hm_fW : Measurable fW := Measurable.of_eval fun i ↦ (hT'_meas (i.1 + 1)).sub (hT'_meas i.1)
    have hfW_ae : (fun ω (i : Fin n) ↦ interArrivalTime N i.1 ω) =ᵐ[P] fW := by
      filter_upwards [ae_all_iff.mpr hT'_ae] with ω hT
      ext i
      simp [fW, W', interArrivalTime_def, hT (i.1 + 1), hT i.1]
    have hmap_W : P.map (fun ω (i : Fin n) ↦ interArrivalTime N i.1 ω) = P.map fW :=
      Measure.map_congr hfW_ae
    have hmap_comp : (P.map fW).map Φ = μ₁ := by
      rw [Measure.map_map Φ.measurable hm_fW]
      refine Measure.map_congr ?_
      filter_upwards [ae_all_iff.mpr hT'_ae] with ω hT
      have h1 : fT ω = Φ (fW ω) := by
        have h2 : Φ (fW ω) = Φ (fun i ↦ interArrivalTime N i.1 ω) := by
          congr 1; ext i; simp [fW, W', interArrivalTime_def, hT (i.1 + 1), hT i.1]
        have h3 : (fun i : Fin n ↦ nthJumpTime N (i.1 + 1) ω) =
            Φ (fun i ↦ interArrivalTime N i.1 ω) := funext (htel ω)
        rw [h2, ← h3]; ext i; exact hT (i.1 + 1)
      exact h1.symm
    have hinv := congrArg (fun μ ↦ μ.map Φ.symm) (hmap_comp.trans hμ_eq)
    dsimp only [μ₂] at hinv
    rw [Measure.map_map Φ.symm.measurable Φ.measurable,
      Measure.map_map Φ.symm.measurable Φ.measurable] at hinv
    rw [hmap_W]
    simpa [Φ, Function.comp_def] using hinv

theorem iIndepFun_interArrivalTime_of_isNonhomogeneousPoissonProcess {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω) :
    iIndepFun (fun k ω ↦ interArrivalTime N k ω) P := by
  have := hN.isProbabilityMeasure
  have := isProbabilityMeasure_expMeasure hlam
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · let M : ℕ := S.max' hSne + 1
    let hlaw := (hasLaw_interArrivalTime_fin_of_isNonhomogeneousPoissonProcess
      hN hlam hmono hrc M).map_eq
    have hltM : ∀ k ∈ S, k < M := fun k hk ↦ Nat.lt_succ_of_le (Finset.le_max' S k hk)
    let setsM : Fin M → Set ℝ := fun i ↦ if i.1 ∈ S then sets i.1 else Set.univ
    have hm_setsM : ∀ i : Fin M, MeasurableSet (setsM i) := fun i ↦ by
      dsimp only [setsM]; split_ifs with hi
      · exact hsets i.1 hi
      · exact MeasurableSet.univ
    have hm_ia : AEMeasurable (fun ω (i : Fin M) ↦ interArrivalTime N i.1 ω) P :=
      AEMeasurable.of_eval fun i ↦
        aemeasurable_interArrivalTime_of_isNonhomogeneousPoissonProcess hN hlam hmono i.1
    have hLHS : P (⋂ i ∈ S, interArrivalTime N i ⁻¹' sets i) =
        (Measure.pi fun _ : Fin M ↦ expMeasure lam_bar) (Set.univ.pi setsM) := by
      have hinter_eq : (⋂ i ∈ S, interArrivalTime N i ⁻¹' sets i) =
          (fun ω (i : Fin M) ↦ interArrivalTime N i.1 ω) ⁻¹' (Set.univ.pi setsM) := by
        ext ω
        simp only [mem_iInter, mem_preimage, mem_univ_pi, setsM]
        constructor
        · intro h i; split_ifs with hi
          · exact h i.1 hi
          · trivial
        · intro h k hk
          simpa [hk] using h ⟨k, hltM k hk⟩
      rw [hinter_eq, ← Measure.map_apply_of_aemeasurable hm_ia
        (MeasurableSet.univ_pi hm_setsM), hlaw]
    have hterm : ∀ k ∈ S, P (interArrivalTime N k ⁻¹' sets k) = expMeasure lam_bar (sets k) := by
      intro k hk
      have hsing : interArrivalTime N k ⁻¹' sets k =
          (fun ω (i : Fin M) ↦ interArrivalTime N i.1 ω) ⁻¹'
            (Set.univ.pi fun i : Fin M ↦ if i = ⟨k, hltM k hk⟩ then sets k else Set.univ) := by
        ext ω
        simp only [mem_preimage, mem_univ_pi]
        constructor
        · intro h i; split_ifs with hi
          · subst hi; exact h
          · trivial
        · intro h
          simpa using h ⟨k, hltM k hk⟩
      rw [hsing, ← Measure.map_apply_of_aemeasurable hm_ia (MeasurableSet.univ_pi fun i ↦ by
            split_ifs <;> [exact hsets k hk; exact MeasurableSet.univ]),
        hlaw, Measure.pi_pi]
      rw [Finset.prod_eq_single ⟨k, hltM k hk⟩]
      · simp
      · intro i _ hi; simp [hi]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hLHS, Measure.pi_pi, Finset.prod_congr rfl hterm]
    let e : S ≃ {i : Fin M // i.1 ∈ S} :=
      { toFun := fun k ↦ ⟨⟨k.1, hltM k.1 k.2⟩, k.2⟩
        invFun := fun i ↦ ⟨i.1.1, i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hprod_filt : ∏ i : Fin M, expMeasure lam_bar (setsM i) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin M ↦ i.1 ∈ S), expMeasure lam_bar (sets i.1) := by
      have hrewrite : ∀ i : Fin M, expMeasure lam_bar (setsM i) =
          if i.1 ∈ S then expMeasure lam_bar (sets i.1) else 1 := fun i ↦ by
        dsimp only [setsM]; split_ifs with hi
        · rfl
        · exact measure_univ
      rw [Finset.prod_congr rfl (fun i _ ↦ hrewrite i), ← Finset.prod_filter]
    rw [hprod_filt]
    refine (Finset.prod_bij (fun k hk ↦ (⟨k, hltM k hk⟩ : Fin M))
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      (fun a _ b _ hab ↦ congrArg Fin.val hab)
      (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm

theorem hasLaw_interArrivalTime_of_isNonhomogeneousPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ → Ω → ℕ} {lam_bar : ℝ}
    (hN : IsNonhomogeneousPoissonProcess P N (fun _ ↦ lam_bar)) (hlam : 0 < lam_bar)
    (hmono : ∀ᵐ ω ∂P, MonotoneOn (fun s ↦ N s ω) (Ici 0))
    (hrc : ∀ᵐ ω ∂P, ∀ x ≥ 0, ∀ᶠ r in 𝓝[Ici x] x, N r ω = N x ω) (k : ℕ) :
    HasLaw (interArrivalTime N k) (expMeasure lam_bar) P := by
  have := hN.isProbabilityMeasure
  have := isProbabilityMeasure_expMeasure hlam
  obtain ⟨T', hT'_meas, _, _, hT'_ae⟩ :=
    exists_measurable_monotone_nthJumpTime hN hlam hmono
  let fW : Ω → (Fin (k + 1) → ℝ) := fun ω i ↦ T' (i.1 + 1) ω - T' i.1 ω
  have hm_fW : Measurable fW :=
    Measurable.of_eval fun i ↦ (hT'_meas (i.1 + 1)).sub (hT'_meas i.1)
  have hfW_ae : (fun ω (i : Fin (k + 1)) ↦ interArrivalTime N i.1 ω) =ᵐ[P] fW := by
    filter_upwards [ae_all_iff.mpr hT'_ae] with ω hT
    ext i
    simp [fW, interArrivalTime_def, hT (i.1 + 1), hT i.1]
  have hlaw := (hasLaw_interArrivalTime_fin_of_isNonhomogeneousPoissonProcess
    hN hlam hmono hrc (k + 1)).map_eq
  rw [Measure.map_congr hfW_ae] at hlaw
  have hmp : MeasurePreserving (fun w : Fin (k + 1) → ℝ ↦ w ⟨k, Nat.lt_succ_self k⟩)
      (Measure.pi fun _ : Fin (k + 1) ↦ expMeasure lam_bar) (expMeasure lam_bar) :=
    measurePreserving_eval (fun _ : Fin (k + 1) ↦ expMeasure lam_bar) ⟨k, Nat.lt_succ_self k⟩
  refine ⟨aemeasurable_interArrivalTime_of_isNonhomogeneousPoissonProcess hN hlam hmono k, ?_⟩
  have hk_ae : interArrivalTime N k =ᵐ[P] fun ω ↦ fW ω ⟨k, Nat.lt_succ_self k⟩ := by
    filter_upwards [hfW_ae] with ω h
    exact congrFun h ⟨k, Nat.lt_succ_self k⟩
  rw [Measure.map_congr hk_ae]
  calc P.map (fun ω ↦ fW ω ⟨k, Nat.lt_succ_self k⟩)
      = (P.map fW).map (fun w : Fin (k + 1) → ℝ ↦ w ⟨k, Nat.lt_succ_self k⟩) := by
          rw [Measure.map_map (measurable_pi_apply _) hm_fW]; rfl
    _ = (Measure.pi fun _ : Fin (k + 1) ↦ expMeasure lam_bar).map
          (fun w : Fin (k + 1) → ℝ ↦ w ⟨k, Nat.lt_succ_self k⟩) := by rw [hlaw]
    _ = expMeasure lam_bar := hmp.map_eq

end HomogeneousPoissonRenewal

end Papers.arxiv_2510_12531
