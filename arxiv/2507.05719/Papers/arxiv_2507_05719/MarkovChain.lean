module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bart Jacobs, "Discrete Boltzmann distributions via multisets and their coefficients",
arXiv:2507.05719 (2025), https://arxiv.org/abs/2507.05719. Original paper copyright (c) 2025
Bart Jacobs, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2507_05719.ShiftChannel

/-!
# Detailed Balance and Stationarity of the Boltzmann-on-Multisets Markov Chain

This module proves detailed balance for `shiftChannel` with respect to the multiset-coefficient
weights `multisetCoef` and deduces stationarity of `boltzmannMlt` under `shiftChannel`, from
Subsection 8.2 of Bart Jacobs (`arXiv:2507.05719`).

## Main declarations

* `Papers.arxiv_2507_05719.shiftChannel_detailed_balance`: Detailed balance
  `multisetCoef φ * shiftChannel hN hK φ ψ = multisetCoef ψ * shiftChannel hN hK ψ φ`.
* `Papers.arxiv_2507_05719.shiftChannel_stationary`: Stationarity of `boltzmannMlt` under
  `shiftChannel`.

## Source correspondence

Formalizes the equilibrium equation `\shift_*(\boltzmannmlt[N,K](i)) = \boltzmannmlt[N,K](i)` in
Subsection 8.2 of Bart Jacobs, *"Discrete Boltzmann distributions
via multisets and their coefficients"*, `arXiv:2507.05719` (`boltzmann-coefficients.tex`):

* Stationary equilibrium `\shift_*(\boltzmannmlt[N,K](i)) = \boltzmannmlt[N,K](i)`:
  `Papers.arxiv_2507_05719.shiftChannel_detailed_balance`,
  `Papers.arxiv_2507_05719.shiftChannel_stationary`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_05719

open scoped ENNReal

private def shiftFin (N : ℕ) (x : Fin N) : Fin N :=
  if hx : x.val + 1 < N then ⟨x.val + 1, hx⟩ else ⟨0, Fin.pos x⟩

private def unshiftFin (N : ℕ) (x : Fin N) : Fin N :=
  if hx : 0 < x.val then ⟨x.val - 1, by omega⟩ else ⟨N - 1, by have := Fin.pos x; omega⟩

private lemma shiftFin_unshiftFin (N : ℕ) (x : Fin N) : shiftFin N (unshiftFin N x) = x := by
  dsimp only [unshiftFin, shiftFin]
  split_ifs with h1 h2 h3
  · exact Fin.ext (by dsimp only; omega)
  · exfalso; dsimp only at h2; omega
  · exfalso; dsimp only at h3; have := x.isLt; omega
  · exact Fin.ext (by dsimp only; omega)

private lemma unshiftFin_shiftFin (N : ℕ) (x : Fin N) : unshiftFin N (shiftFin N x) = x := by
  dsimp only [shiftFin, unshiftFin]
  split_ifs with h1 h2 h3
  · exact Fin.ext (by dsimp only; omega)
  · exfalso; dsimp only at h2; omega
  · exfalso; dsimp only at h3; omega
  · exact Fin.ext (by dsimp only; have := x.isLt; omega)

private def shiftPairEquiv (N : ℕ) : Fin N × Fin N ≃ Fin N × Fin N where
  toFun p := (shiftFin N p.2, unshiftFin N p.1)
  invFun p := (shiftFin N p.2, unshiftFin N p.1)
  left_inv p := Prod.ext (shiftFin_unshiftFin N p.1) (unshiftFin_shiftFin N p.2)
  right_inv p := Prod.ext (shiftFin_unshiftFin N p.1) (unshiftFin_shiftFin N p.2)

private lemma downgradeSym_congr_arg {N K : ℕ} {φ₁ φ₂ : Sym (Fin N) K} {d₁ d₂ : Fin N}
    (hφ : φ₁ = φ₂) (hd : d₁ = d₂) (hd₁ : 0 < d₁.val) (hm₁ : d₁ ∈ φ₁.val)
    (hd₂ : 0 < d₂.val) (hm₂ : d₂ ∈ φ₂.val) :
    downgradeSym φ₁ d₁ hd₁ hm₁ = downgradeSym φ₂ d₂ hd₂ hm₂ := by
  subst hφ hd
  rfl

private lemma upgradeSym_congr_arg {N K : ℕ} {χ₁ χ₂ : Sym (Fin N) K} {u₁ u₂ : Fin N}
    (hχ : χ₁ = χ₂) (hu : u₁ = u₂) (hu₁ : u₁.val + 1 < N) (hm₁ : u₁ ∈ χ₁.val)
    (hu₂ : u₂.val + 1 < N) (hm₂ : u₂ ∈ χ₂.val) :
    upgradeSym χ₁ u₁ hu₁ hm₁ = upgradeSym χ₂ u₂ hu₂ hm₂ := by
  subst hχ hu
  rfl

private lemma shiftChannel_move_term_pos_symm {N K : ℕ} (hN : 1 ≤ N) (φ ψ : Sym (Fin N) K)
    {d u : Fin N} (hd : 0 < d.val) (hu : u.val + 1 < N)
    (hdm : d ∈ φ.val) (hum : u ∈ (downgradeSym φ d hd hdm).val)
    (hψ : upgradeSym (downgradeSym φ d hd hdm) u hu hum = ψ)
    (hu' : 0 < (shiftFin N u).val) :
    (multisetCoef φ : ℝ≥0∞) *
        (((φ.val.count d : ℝ≥0∞) / (K : ℝ≥0∞)) *
          (((downgradeSym φ d hd hdm).val.count u : ℝ≥0∞) /
            ((K - (downgradeSym φ d hd hdm).val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞))) =
      (if hu'm : shiftFin N u ∈ ψ.val then
        if hd' : (unshiftFin N d).val + 1 < N then
          if hd'm : unshiftFin N d ∈ (downgradeSym ψ (shiftFin N u) hu' hu'm).val then
            if upgradeSym (downgradeSym ψ (shiftFin N u) hu' hu'm)
                (unshiftFin N d) hd' hd'm = φ then
              (multisetCoef ψ : ℝ≥0∞) *
                (((ψ.val.count (shiftFin N u) : ℝ≥0∞) / (K : ℝ≥0∞)) *
                  (((downgradeSym ψ (shiftFin N u) hu' hu'm).val.count
                      (unshiftFin N d) : ℝ≥0∞) /
                    ((K - (downgradeSym ψ (shiftFin N u) hu' hu'm).val.count
                      ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)))
            else 0
          else 0
        else 0
      else 0) := by
  let χ := downgradeSym φ d hd hdm
  have hu'_val : shiftFin N u = ⟨u.val + 1, hu⟩ := by
    dsimp only [shiftFin]
    exact dite_eq_left hu
  have hd'_val : unshiftFin N d = ⟨d.val - 1, by omega⟩ := by
    dsimp only [unshiftFin]
    exact dite_eq_left hd
  have hd' : (unshiftFin N d).val + 1 < N := by
    rw [hd'_val, Fin.val_mk]
    have := d.isLt
    omega
  have hu'm : shiftFin N u ∈ ψ.val := by
    rw [← hψ, hu'_val]
    exact succ_mem_upgradeSym χ u hu hum
  have hdg_eq : downgradeSym ψ (shiftFin N u) hu' hu'm = χ := by
    have h1 := downgradeSym_upgradeSym χ u hu hum
    have h2 :
        downgradeSym ψ (shiftFin N u) hu' hu'm =
          downgradeSym (upgradeSym χ u hu hum) ⟨u.val + 1, hu⟩ (by simp)
            (succ_mem_upgradeSym χ u hu hum) :=
      downgradeSym_congr_arg hψ.symm hu'_val hu' hu'm (by simp)
        (succ_mem_upgradeSym χ u hu hum)
    exact h2.trans h1
  have hd'm : unshiftFin N d ∈ (downgradeSym ψ (shiftFin N u) hu' hu'm).val := by
    rw [hdg_eq, hd'_val]
    exact pred_mem_downgradeSym φ d hd hdm
  have hφ :
      upgradeSym (downgradeSym ψ (shiftFin N u) hu' hu'm) (unshiftFin N d) hd' hd'm = φ := by
    have hup :
        upgradeSym (downgradeSym ψ (shiftFin N u) hu' hu'm) (unshiftFin N d) hd' hd'm =
          upgradeSym χ ⟨d.val - 1, by omega⟩
            (by rw [Fin.val_mk, Nat.sub_add_cancel hd]; exact d.isLt)
            (pred_mem_downgradeSym φ d hd hdm) :=
      upgradeSym_congr_arg hdg_eq hd'_val hd' hd'm
        (by rw [Fin.val_mk, Nat.sub_add_cancel hd]; exact d.isLt)
        (pred_mem_downgradeSym φ d hd hdm)
    exact hup.trans (upgradeSym_downgradeSym φ d hd hdm)
  rw [dite_eq_left hu'm, dite_eq_left hd', dite_eq_left hd'm, ite_eq_left hφ]
  have hcount_phi :
      multisetCoef φ * φ.val.count d = multisetCoef χ * χ.val.count (unshiftFin N d) := by
    rw [hd'_val]
    exact multisetCoef_downgradeSym_mul_count φ d hd hdm
  have hcount_psi :
      multisetCoef ψ * ψ.val.count (shiftFin N u) = multisetCoef χ * χ.val.count u := by
    have hpred_val : (⟨(shiftFin N u).val - 1, by omega⟩ : Fin N) = u := by
      apply Fin.ext
      rw [Fin.val_mk, hu'_val, Fin.val_mk]
      omega
    have h := multisetCoef_downgradeSym_mul_count ψ (shiftFin N u) hu' hu'm
    have hc1 :
        multisetCoef (downgradeSym ψ (shiftFin N u) hu' hu'm) *
            (downgradeSym ψ (shiftFin N u) hu' hu'm).val.count
              ⟨(shiftFin N u).val - 1, by omega⟩ =
          multisetCoef χ * χ.val.count u := by
      rw [hdg_eq, hpred_val]
    exact h.trans hc1
  have hcnt_chi :
      (downgradeSym ψ (shiftFin N u) hu' hu'm).val.count (unshiftFin N d) =
        χ.val.count (unshiftFin N d) := by
    rw [hdg_eq]
  have htop_chi :
      (downgradeSym ψ (shiftFin N u) hu' hu'm).val.count ⟨N - 1, by omega⟩ =
        χ.val.count ⟨N - 1, by omega⟩ := by
    rw [hdg_eq]
  rw [hcnt_chi, htop_chi]
  simp_rw [div_eq_mul_inv]
  have hcast_phi :
      (multisetCoef φ : ℝ≥0∞) * (φ.val.count d : ℝ≥0∞) =
        (multisetCoef χ : ℝ≥0∞) * (χ.val.count (unshiftFin N d) : ℝ≥0∞) := by
    exact_mod_cast hcount_phi
  have hcast_psi :
      (multisetCoef ψ : ℝ≥0∞) * (ψ.val.count (shiftFin N u) : ℝ≥0∞) =
        (multisetCoef χ : ℝ≥0∞) * (χ.val.count u : ℝ≥0∞) := by
    exact_mod_cast hcount_psi
  calc
    (multisetCoef φ : ℝ≥0∞) *
        ((φ.val.count d : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹ *
          ((χ.val.count u : ℝ≥0∞) *
            ((K - χ.val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)⁻¹))
      = ((multisetCoef φ : ℝ≥0∞) * (φ.val.count d : ℝ≥0∞)) * (χ.val.count u : ℝ≥0∞) *
          (K : ℝ≥0∞)⁻¹ * ((K - χ.val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)⁻¹ := by
        ring
    _ = ((multisetCoef χ : ℝ≥0∞) * (χ.val.count (unshiftFin N d) : ℝ≥0∞)) *
          (χ.val.count u : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹ *
          ((K - χ.val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [hcast_phi]
    _ = ((multisetCoef χ : ℝ≥0∞) * (χ.val.count u : ℝ≥0∞)) *
          (χ.val.count (unshiftFin N d) : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹ *
          ((K - χ.val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)⁻¹ := by
        ring
    _ = ((multisetCoef ψ : ℝ≥0∞) * (ψ.val.count (shiftFin N u) : ℝ≥0∞)) *
          (χ.val.count (unshiftFin N d) : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹ *
          ((K - χ.val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [hcast_psi]
    _ = (multisetCoef ψ : ℝ≥0∞) *
        ((ψ.val.count (shiftFin N u) : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹ *
          ((χ.val.count (unshiftFin N d) : ℝ≥0∞) *
            ((K - χ.val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)⁻¹)) := by
        ring

private lemma shiftChannel_move_exists_of_rev {N K : ℕ} (φ ψ : Sym (Fin N) K) {d u : Fin N}
    (hd : 0 < d.val) (hu : u.val + 1 < N)
    (hu' : 0 < (shiftFin N u).val) (hd' : (unshiftFin N d).val + 1 < N)
    (hu'm : shiftFin N u ∈ ψ.val)
    (hd'm : unshiftFin N d ∈ (downgradeSym ψ (shiftFin N u) hu' hu'm).val)
    (hφ : upgradeSym (downgradeSym ψ (shiftFin N u) hu' hu'm) (unshiftFin N d) hd' hd'm = φ) :
    ∃ hdm : d ∈ φ.val, ∃ hum : u ∈ (downgradeSym φ d hd hdm).val,
      upgradeSym (downgradeSym φ d hd hdm) u hu hum = ψ := by
  have hu'_val : shiftFin N u = ⟨u.val + 1, hu⟩ := by
    dsimp only [shiftFin]
    exact dite_eq_left hu
  have hd'_val : unshiftFin N d = ⟨d.val - 1, by omega⟩ := by
    dsimp only [unshiftFin]
    exact dite_eq_left hd
  let χ := downgradeSym ψ (shiftFin N u) hu' hu'm
  let d'' : Fin N := ⟨(unshiftFin N d).val + 1, hd'⟩
  have heq_d : d'' = d := by
    apply Fin.ext
    dsimp only [d'']
    rw [hd'_val, Fin.val_mk]
    omega
  have hdm : d ∈ φ.val := by
    have hd''m : d'' ∈ φ.val := by
      rw [← hφ]
      exact succ_mem_upgradeSym χ (unshiftFin N d) hd' hd'm
    exact heq_d ▸ hd''m
  have hdg_eq : downgradeSym φ d hd hdm = χ := by
    have h1 := downgradeSym_upgradeSym χ (unshiftFin N d) hd' hd'm
    have h2 :
        downgradeSym φ d hd hdm =
          downgradeSym (upgradeSym χ (unshiftFin N d) hd' hd'm) d'' (by simp [d''])
            (succ_mem_upgradeSym χ (unshiftFin N d) hd' hd'm) :=
      downgradeSym_congr_arg hφ.symm heq_d.symm hd hdm (by simp [d''])
        (succ_mem_upgradeSym χ (unshiftFin N d) hd' hd'm)
    exact h2.trans h1
  let u'' : Fin N := ⟨(shiftFin N u).val - 1, by omega⟩
  have heq_u : u'' = u := by
    apply Fin.ext
    dsimp only [u'']
    rw [hu'_val, Fin.val_mk]
    omega
  have hum : u ∈ (downgradeSym φ d hd hdm).val := by
    rw [hdg_eq]
    exact heq_u ▸ pred_mem_downgradeSym ψ (shiftFin N u) hu' hu'm
  refine ⟨hdm, hum, ?_⟩
  have hup :
      upgradeSym (downgradeSym φ d hd hdm) u hu hum =
        upgradeSym χ u''
          (by
            dsimp only [u'']
            rw [Fin.val_mk, Nat.sub_add_cancel hu']
            exact (shiftFin N u).isLt)
          (pred_mem_downgradeSym ψ (shiftFin N u) hu' hu'm) :=
    upgradeSym_congr_arg hdg_eq heq_u.symm hu hum
      (by
        dsimp only [u'']
        rw [Fin.val_mk, Nat.sub_add_cancel hu']
        exact (shiftFin N u).isLt)
      (pred_mem_downgradeSym ψ (shiftFin N u) hu' hu'm)
  exact hup.trans (upgradeSym_downgradeSym ψ (shiftFin N u) hu' hu'm)

private lemma shiftChannel_move_term_symm {N K : ℕ} (hN : 1 ≤ N) (φ ψ : Sym (Fin N) K)
    (d u : Fin N) :
    (if hd : 0 < d.val then
      if hdm : d ∈ φ.val then
        if hu : u.val + 1 < N then
          if hum : u ∈ (downgradeSym φ d hd hdm).val then
            if upgradeSym (downgradeSym φ d hd hdm) u hu hum = ψ then
              (multisetCoef φ : ℝ≥0∞) *
                (((φ.val.count d : ℝ≥0∞) / (K : ℝ≥0∞)) *
                  (((downgradeSym φ d hd hdm).val.count u : ℝ≥0∞) /
                    ((K - (downgradeSym φ d hd hdm).val.count ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)))
            else 0
          else 0
        else 0
      else 0
    else 0) =
    (if hu' : 0 < (shiftFin N u).val then
      if hu'm : shiftFin N u ∈ ψ.val then
        if hd' : (unshiftFin N d).val + 1 < N then
          if hd'm : unshiftFin N d ∈ (downgradeSym ψ (shiftFin N u) hu' hu'm).val then
            if upgradeSym (downgradeSym ψ (shiftFin N u) hu' hu'm)
                (unshiftFin N d) hd' hd'm = φ then
              (multisetCoef ψ : ℝ≥0∞) *
                (((ψ.val.count (shiftFin N u) : ℝ≥0∞) / (K : ℝ≥0∞)) *
                  (((downgradeSym ψ (shiftFin N u) hu' hu'm).val.count (unshiftFin N d) : ℝ≥0∞) /
                    ((K - (downgradeSym ψ (shiftFin N u) hu' hu'm).val.count
                      ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)))
            else 0
          else 0
        else 0
      else 0
    else 0) := by
  by_cases hd : 0 < d.val
  · by_cases hu : u.val + 1 < N
    · have hu' : 0 < (shiftFin N u).val := by
        dsimp only [shiftFin]
        rw [dite_eq_left hu]
        simp
      have hd' : (unshiftFin N d).val + 1 < N := by
        dsimp only [unshiftFin]
        rw [dite_eq_left hd, Fin.val_mk]
        have := d.isLt
        omega
      rw [dite_eq_left hd, dite_eq_left hu']
      by_cases hcondL :
          ∃ hdm : d ∈ φ.val, ∃ hum : u ∈ (downgradeSym φ d hd hdm).val,
            upgradeSym (downgradeSym φ d hd hdm) u hu hum = ψ
      · obtain ⟨hdm, hum, hψ⟩ := hcondL
        rw [dite_eq_left hdm, dite_eq_left hu, dite_eq_left hum, ite_eq_left hψ]
        exact shiftChannel_move_term_pos_symm hN φ ψ hd hu hdm hum hψ hu'
      · have hnotR :
            ¬ (∃ hu'm : shiftFin N u ∈ ψ.val,
              ∃ hd'm : unshiftFin N d ∈ (downgradeSym ψ (shiftFin N u) hu' hu'm).val,
                upgradeSym (downgradeSym ψ (shiftFin N u) hu' hu'm)
                  (unshiftFin N d) hd' hd'm = φ) := by
          rintro ⟨hu'm, hd'm, hφ⟩
          exact hcondL (shiftChannel_move_exists_of_rev φ ψ hd hu hu' hd' hu'm hd'm hφ)
        have hL0 :
            (if hdm : d ∈ φ.val then
              if hu : u.val + 1 < N then
                if hum : u ∈ (downgradeSym φ d hd hdm).val then
                  if upgradeSym (downgradeSym φ d hd hdm) u hu hum = ψ then
                    (multisetCoef φ : ℝ≥0∞) *
                      (((φ.val.count d : ℝ≥0∞) / (K : ℝ≥0∞)) *
                        (((downgradeSym φ d hd hdm).val.count u : ℝ≥0∞) /
                          ((K - (downgradeSym φ d hd hdm).val.count
                            ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)))
                  else 0
                else 0
              else 0
            else 0) = 0 := by
          split_ifs with h1 h2 h3
          · exact absurd ⟨h1, h2, h3⟩ hcondL
          all_goals rfl
        have hR0 :
            (if hu'm : shiftFin N u ∈ ψ.val then
              if hd' : (unshiftFin N d).val + 1 < N then
                if hd'm : unshiftFin N d ∈ (downgradeSym ψ (shiftFin N u) hu' hu'm).val then
                  if upgradeSym (downgradeSym ψ (shiftFin N u) hu' hu'm)
                      (unshiftFin N d) hd' hd'm = φ then
                    (multisetCoef ψ : ℝ≥0∞) *
                      (((ψ.val.count (shiftFin N u) : ℝ≥0∞) / (K : ℝ≥0∞)) *
                        (((downgradeSym ψ (shiftFin N u) hu' hu'm).val.count
                            (unshiftFin N d) : ℝ≥0∞) /
                          ((K - (downgradeSym ψ (shiftFin N u) hu' hu'm).val.count
                            ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)))
                  else 0
                else 0
              else 0
            else 0) = 0 := by
          split_ifs with h1 h2 h3
          · exact absurd ⟨h1, h2, h3⟩ hnotR
          all_goals rfl
        exact hL0.trans hR0.symm
    · have hu'_not : ¬ (0 < (shiftFin N u).val) := by
        dsimp only [shiftFin]
        rw [dite_eq_right hu]
        simp
      rw [dite_eq_right hu'_not]
      split_ifs <;> rfl
  · have hd'_not : ¬ ((unshiftFin N d).val + 1 < N) := by
      dsimp only [unshiftFin]
      rw [dite_eq_right hd]
      dsimp only
      omega
    rw [dite_eq_right hd]
    symm
    by_cases hu' : 0 < (shiftFin N u).val
    · rw [dite_eq_left hu']
      by_cases hu'm : shiftFin N u ∈ ψ.val
      · rw [dite_eq_left hu'm, dite_eq_right hd'_not]
      · rw [dite_eq_right hu'm]
    · rw [dite_eq_right hu']

/-- Detailed balance for `shiftChannel` with respect to the multiset-coefficient weights
`multisetCoef`: for all `φ ψ : Sym (Fin N) K`,
`multisetCoef φ * shiftChannel hN hK φ ψ = multisetCoef ψ * shiftChannel hN hK ψ φ`. -/
theorem shiftChannel_detailed_balance {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (φ ψ : Sym (Fin N) K) :
    (multisetCoef φ : ℝ≥0∞) * shiftChannel hN hK φ ψ =
      (multisetCoef ψ : ℝ≥0∞) * shiftChannel hN hK ψ φ := by
  rw [shiftChannel_apply, shiftChannel_apply, mul_add, mul_add]
  have hstay :
      (multisetCoef φ : ℝ≥0∞) *
          (if φ = ψ then (φ.val.count ⟨0, hN⟩ : ℝ≥0∞) / (K : ℝ≥0∞) else 0) =
        (multisetCoef ψ : ℝ≥0∞) *
          (if ψ = φ then (ψ.val.count ⟨0, hN⟩ : ℝ≥0∞) / (K : ℝ≥0∞) else 0) := by
    by_cases h : φ = ψ
    · subst h
      rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]
  rw [hstay]
  congr 1
  have hpush :
      ∀ (a b : Sym (Fin N) K),
        (multisetCoef a : ℝ≥0∞) *
            (∑ d : Fin N, if hd : 0 < d.val then
              if hdm : d ∈ a.val then
                ∑ u : Fin N, if hu : u.val + 1 < N then
                  if hum : u ∈ (downgradeSym a d hd hdm).val then
                    if upgradeSym (downgradeSym a d hd hdm) u hu hum = b then
                      ((a.val.count d : ℝ≥0∞) / (K : ℝ≥0∞)) *
                        (((downgradeSym a d hd hdm).val.count u : ℝ≥0∞) /
                          ((K - (downgradeSym a d hd hdm).val.count
                            ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞))
                    else 0
                  else 0
                else 0
              else 0
            else 0) =
          ∑ p : Fin N × Fin N,
            if hd : 0 < p.1.val then
              if hdm : p.1 ∈ a.val then
                if hu : p.2.val + 1 < N then
                  if hum : p.2 ∈ (downgradeSym a p.1 hd hdm).val then
                    if upgradeSym (downgradeSym a p.1 hd hdm) p.2 hu hum = b then
                      (multisetCoef a : ℝ≥0∞) *
                        (((a.val.count p.1 : ℝ≥0∞) / (K : ℝ≥0∞)) *
                          (((downgradeSym a p.1 hd hdm).val.count p.2 : ℝ≥0∞) /
                            ((K - (downgradeSym a p.1 hd hdm).val.count
                              ⟨N - 1, by omega⟩ : ℕ) : ℝ≥0∞)))
                    else 0
                  else 0
                else 0
              else 0
            else 0 := by
    intro a b
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hd : 0 < d.val
    · rw [dite_eq_left hd]
      by_cases hdm : d ∈ a.val
      · rw [dite_eq_left hdm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        dsimp only
        rw [dite_eq_left hd, dite_eq_left hdm]
        by_cases hu : u.val + 1 < N
        · rw [dite_eq_left hu, dite_eq_left hu]
          by_cases hum : u ∈ (downgradeSym a d hd hdm).val
          · rw [dite_eq_left hum, dite_eq_left hum]
            by_cases hEq : upgradeSym (downgradeSym a d hd hdm) u hu hum = b
            · rw [ite_eq_left hEq, ite_eq_left hEq]
            · rw [ite_eq_right hEq, ite_eq_right hEq, mul_zero]
          · rw [dite_eq_right hum, dite_eq_right hum, mul_zero]
        · rw [dite_eq_right hu, dite_eq_right hu, mul_zero]
      · rw [dite_eq_right hdm, mul_zero]
        symm
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        dsimp only
        rw [dite_eq_left hd, dite_eq_right hdm]
    · rw [dite_eq_right hd, mul_zero]
      symm
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      dsimp only
      rw [dite_eq_right hd]
  rw [hpush φ ψ, hpush ψ φ]
  exact Fintype.sum_equiv (shiftPairEquiv N) _ _ fun p ↦ shiftChannel_move_term_symm hN φ ψ p.1 p.2

/-- The Boltzmann-on-multisets distribution `boltzmannMlt hN hi` is stationary for the shift
channel `shiftChannel hN hK`. -/
theorem shiftChannel_stationary {N K i : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hi : i ≤ (N - 1) * K) :
    (boltzmannMlt hN hi).bind (shiftChannel hN hK) = boltzmannMlt hN hi := by
  refine PMF.ext fun ψ ↦ ?_
  rw [PMF.bind_apply, tsum_fintype]
  by_cases hψ : multisetSum ψ = i
  · have hterm :
        ∀ φ : Sym (Fin N) K,
          boltzmannMlt hN hi φ * shiftChannel hN hK φ ψ =
            ((multisetCoef φ : ℝ≥0∞) * shiftChannel hN hK φ ψ) / (nnomial N K i : ℝ≥0∞) := by
      intro φ
      by_cases hφ : multisetSum φ = i
      · rw [boltzmannMlt_apply, ite_eq_left hφ, div_eq_mul_inv, div_eq_mul_inv]
        ring
      · have hzero : shiftChannel hN hK φ ψ = 0 := by
          by_contra hne
          have hmem : ψ ∈ (shiftChannel hN hK φ).support := (PMF.mem_support_iff _ _).mpr hne
          have hsum := multisetSum_eq_of_mem_support_shiftChannel hN hK hmem
          exact hφ (hψ.symm.trans hsum).symm
        rw [hzero, mul_zero, mul_zero, ENNReal.zero_div]
    rw [Finset.sum_congr rfl fun φ _ ↦ hterm φ]
    have hdb :
        ∑ φ : Sym (Fin N) K,
            ((multisetCoef φ : ℝ≥0∞) * shiftChannel hN hK φ ψ) / (nnomial N K i : ℝ≥0∞) =
          ∑ φ : Sym (Fin N) K,
            ((multisetCoef ψ : ℝ≥0∞) * shiftChannel hN hK ψ φ) / (nnomial N K i : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [shiftChannel_detailed_balance hN hK φ ψ]
    have hsum1 : ∑ φ : Sym (Fin N) K, shiftChannel hN hK ψ φ = 1 :=
      (tsum_fintype (fun φ : Sym (Fin N) K ↦ shiftChannel hN hK ψ φ)).symm.trans
        (shiftChannel hN hK ψ).tsum_coe
    rw [hdb]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum1, mul_one, ← div_eq_mul_inv, boltzmannMlt_apply,
      ite_eq_left hψ]
  · rw [boltzmannMlt_apply_of_ne hN hi hψ]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    by_cases hφ : multisetSum φ = i
    · have hzero : shiftChannel hN hK φ ψ = 0 := by
        by_contra hne
        have hmem : ψ ∈ (shiftChannel hN hK φ).support := (PMF.mem_support_iff _ _).mpr hne
        have hsum := multisetSum_eq_of_mem_support_shiftChannel hN hK hmem
        exact hψ (hsum.trans hφ)
      rw [hzero, mul_zero]
    · rw [boltzmannMlt_apply_of_ne hN hi hφ, zero_mul]

end Papers.arxiv_2507_05719
