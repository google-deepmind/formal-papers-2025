module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2506_16420.FockSpinSector
import Mathlib.Tactic.Ring

/-!
# Slater-Condon Rules for `\widehat{V}` and Section 4.1 / Appendix A.1 Errata

Formalizes Hermiticity of the two-body operator `\widehat{V}`, the diagonal and cross-spin
Slater-Condon matrix elements on `S_z = 0` configurations, singlet/triplet first-order two-body
expectation values, and concrete `N_p = 1, N_b = 2` counterexamples documenting the source
discrepancies
in `arXiv:2506.16420v2` under standard Lean axioms.

## Source correspondence & errata

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), lines 681-687,
  Section 4.1 (lines 697-736), and Appendix A.1 (lines 1016-1053).
* Errata (`Np = 1, Nb = 2`): line 686 cross-spin index transpose; lines 712, 720, 1035 swapped
  singlet/triplet signs and `S^2 = 3/4` vs `2`; line 1026 extra `2\sum \varepsilon_j^0`;
  lines 1048-1049 sign flips.
-/
public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex

private theorem fockInner_neg_left {Nb : ℕ} (x y : FermionFockSpace Nb) :
    fockInner (-x) y = -fockInner x y := by
  rw [← neg_one_smul ℂ x, fockInner_smul_left]; simp

private theorem fockInner_neg_right {Nb : ℕ} (x y : FermionFockSpace Nb) :
    fockInner x (-y) = -fockInner x y := by
  rw [← neg_one_smul ℂ y, fockInner_smul_right]; simp

private theorem mem_toLex_ext {Nb : ℕ} {s t : Finset (SpinOrbital Nb)}
    (h : ∀ (k : Fin Nb) (τ : Bool), toLex (k, τ) ∈ s ↔ toLex (k, τ) ∈ t) : s = t :=
  Finset.ext fun p ↦ let ⟨⟨k, τ⟩, e⟩ := toLex.surjective p; e ▸ h k τ

private theorem toLex_lt_toLex_iff {Nb : ℕ} (k p : Fin Nb) (τ σ : Bool) :
    toLex (k, τ) < toLex (p, σ) ↔ k < p ∨ (k = p ∧ τ < σ) := by simp [Prod.Lex.lt_iff]

private theorem bool_lt_false (τ : Bool) : ¬(τ < false) := by cases τ <;> decide

private theorem bool_lt_true_iff (τ : Bool) : τ < true ↔ τ = false := by cases τ <;> decide

private theorem disjoint_spin_images {Nb : ℕ} (Sα Sβ : Finset (Fin Nb)) :
    Disjoint (Sα.image (fun i ↦ toLex (i, false))) (Sβ.image (fun i ↦ toLex (i, true))) := by
  rw [Finset.disjoint_left]; intro p h₁ h₂
  obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h₂
  exact Bool.false_ne_true (congrArg Prod.snd (toLex.injective h)).symm

private theorem inv_sqrt_two_mul_self :
    starRingEnd ℂ (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) = (1 / 2 : ℂ) := by
  have hc : (1 / Real.sqrt 2 : ℂ) = (((1 / Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; rfl
  rw [hc, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
    Real.mul_self_sqrt (by norm_num)]; push_cast; ring

private theorem sum4_swap_pairs {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (f : ι → ι → ι → ι → α) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-! ### 1. Hermiticity and Diagonal / Off-Diagonal Slater-Condon Rules -/

theorem fockInner_fockTwoBody_left {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (x y : FermionFockSpace Nb) :
    fockInner (fockTwoBody V x) y = fockInner x (fockTwoBody V y) := by
  rw [fockTwoBody_def, LinearMap.smul_apply, LinearMap.smul_apply, fockInner_smul_left,
    fockInner_smul_right, Complex.conj_ofReal]; congr 1
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    fockInner_sum_left, fockInner_sum_right, fockInner_smul_left, fockInner_smul_right,
    Complex.conj_ofReal]
  have ht : ∀ κ l μ ν : Fin Nb, ∀ σ σ' : Bool,
      fockInner (fermionCreate (toLex (κ, σ)) (fermionCreate (toLex (l, σ'))
        (fermionAnnihilate (toLex (ν, σ')) (fermionAnnihilate (toLex (μ, σ)) x)))) y =
      fockInner x (fermionCreate (toLex (μ, σ)) (fermionCreate (toLex (ν, σ'))
        (fermionAnnihilate (toLex (l, σ')) (fermionAnnihilate (toLex (κ, σ)) y)))) :=
    fun _ _ _ _ _ _ ↦ by
      rw [fockInner_fermionCreate_left, fockInner_fermionCreate_left,
        fockInner_fermionCreate_right, fockInner_fermionCreate_right]
  simp_rw [ht]; rw [sum4_swap_pairs]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦
    Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ by
        rw [V.symm_left μ κ ν l, V.symm_right κ μ ν l]

private theorem fockInner_annihilate_two_slaterDet_ne {Nb : ℕ} {p q r u : SpinOrbital Nb}
    {s₁ s₂ : Finset (SpinOrbital Nb)}
    (hne : ¬(p ∈ s₁ ∧ q ∈ s₁ ∧ p ≠ q ∧ u ∈ s₂ ∧ r ∈ s₂ ∧ u ≠ r) ∨
      (s₁.erase p).erase q ≠ (s₂.erase u).erase r) :
    fockInner (fermionAnnihilate q (fermionAnnihilate p (slaterDet s₁)))
      (fermionAnnihilate r (fermionAnnihilate u (slaterDet s₂))) = 0 := by
  rw [fermionAnnihilate_slaterDet, fermionAnnihilate_slaterDet]
  split_ifs with hp hu <;> try simp only [map_zero, fockInner_zero_left, fockInner_zero_right]
  · rw [map_smul, map_smul, fermionAnnihilate_slaterDet, fermionAnnihilate_slaterDet]
    split_ifs with hq hr <;>
      try simp only [smul_zero, fockInner_zero_left, fockInner_zero_right]
    · have hne' : (s₁.erase p).erase q ≠ (s₂.erase u).erase r := hne.elim
        (fun h ↦ False.elim (h ⟨hp, Finset.mem_of_mem_erase hq, (Finset.ne_of_mem_erase hq).symm,
          hu, Finset.mem_of_mem_erase hr, (Finset.ne_of_mem_erase hr).symm⟩)) id
      simp_rw [fockInner_smul_left, fockInner_smul_right]
      rw [fockInner_slaterDet, ite_eq_right hne', mul_zero, mul_zero, mul_zero, mul_zero]

private theorem fockInner_annihilate_two_self {Nb : ℕ} {a b : SpinOrbital Nb}
    {s : Finset (SpinOrbital Nb)} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    fockInner (fermionAnnihilate b (fermionAnnihilate a (slaterDet s)))
      (fermionAnnihilate b (fermionAnnihilate a (slaterDet s))) = 1 := by
  rw [fermionAnnihilate_slaterDet, ite_eq_left_iff.mpr (fun h ↦ absurd ha h), map_smul,
    fermionAnnihilate_slaterDet,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_erase.mpr ⟨hab.symm, hb⟩) h),
    smul_smul, fockInner_smul_left, fockInner_smul_right, fockInner_slaterDet,
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
  have hsq : ∀ n : ℕ, ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := fun n ↦ by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hc : ∀ n : ℕ, starRingEnd ℂ ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := fun n ↦ by simp
  rw [map_mul, hc, hc, mul_mul_mul_comm, hsq, hsq, mul_one]

private theorem twoBody_diag_term {Nb : ℕ} (s : Finset (SpinOrbital Nb))
    (p q r u : SpinOrbital Nb) :
    fockInner (slaterDet s) (fermionCreate p (fermionCreate q
        (fermionAnnihilate r (fermionAnnihilate u (slaterDet s))))) =
      if p ∈ s ∧ q ∈ s ∧ p ≠ q then
        (if p = u ∧ q = r then 1 else if p = r ∧ q = u then -1 else 0) else 0 := by
  rw [fockInner_fermionCreate_right, fockInner_fermionCreate_right]
  by_cases hpq : p ∈ s ∧ q ∈ s ∧ p ≠ q
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpq h)]
    by_cases h1 : p = u ∧ q = r
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      rcases h1 with ⟨rfl, rfl⟩; exact fockInner_annihilate_two_self hpq.1 hpq.2.1 hpq.2.2
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      by_cases h2 : p = r ∧ q = u
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
        rcases h2 with ⟨rfl, rfl⟩
        rw [eq_neg_of_add_eq_zero_left (fermionAnnihilate_anticomm q p (slaterDet s)),
          fockInner_neg_left, fockInner_annihilate_two_self hpq.2.1 hpq.1 hpq.2.2.symm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
        refine fockInner_annihilate_two_slaterDet_ne ?_
        by_cases hru : u ∈ s ∧ r ∈ s ∧ u ≠ r
        · right; intro heq
          have hmem : ∀ x ∈ s, x ∉ (s.erase u).erase r → x = u ∨ x = r := fun x hx hn ↦ by
            by_contra h; push Not at h
            exact hn (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, hx⟩⟩)
          have hp0 : p ∉ (s.erase u).erase r := heq ▸ fun h ↦
            Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h) rfl
          have hq0 : q ∉ (s.erase u).erase r := heq ▸ fun h ↦ Finset.ne_of_mem_erase h rfl
          rcases hmem p hpq.1 hp0 with rfl | rfl <;> rcases hmem q hpq.2.1 hq0 with rfl | rfl
          · exact hpq.2.2 rfl
          · exact h1 ⟨rfl, rfl⟩
          · exact h2 ⟨rfl, rfl⟩
          · exact hpq.2.2 rfl
        · left; exact fun ⟨_, _, _, h3, h4, h5⟩ ↦ hru ⟨h3, h4, h5⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq)]
    exact fockInner_annihilate_two_slaterDet_ne (Or.inl fun h ↦ hpq ⟨h.1, h.2.1, h.2.2.1⟩)

private theorem sum_ite_pair_eq {Nb : ℕ} (a b : Fin Nb) (f : Fin Nb → Fin Nb → ℂ) :
    (∑ μ : Fin Nb, ∑ ν : Fin Nb, if a = μ ∧ b = ν then f μ ν else 0) = f a b := by
  rw [Finset.sum_eq_single a (fun μ _ hμ ↦ Finset.sum_eq_zero fun ν _ ↦
      ite_eq_right fun h ↦ hμ h.1.symm) (fun h ↦ absurd (Finset.mem_univ a) h),
    Finset.sum_eq_single b (fun ν _ hν ↦ ite_eq_right fun h ↦ hν h.2.symm)
      (fun h ↦ absurd (Finset.mem_univ b) h), ite_eq_left ⟨rfl, rfl⟩]

theorem fockInner_slaterDet_fockTwoBody_self {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (s : Finset (SpinOrbital Nb)) :
    fockInner (slaterDet s) (fockTwoBody V (slaterDet s)) =
      ((1 / 2 : ℝ) : ℂ) * ∑ p ∈ s, ∑ q ∈ s,
        if (ofLex p).2 = (ofLex q).2 then
          (V.antisym (ofLex p).1 (ofLex p).1 (ofLex q).1 (ofLex q).1 : ℂ)
        else (V (ofLex p).1 (ofLex p).1 (ofLex q).1 (ofLex q).1 : ℂ) := by
  rw [fockTwoBody_def, LinearMap.smul_apply, fockInner_smul_right]; congr 1
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    fockInner_sum_right, fockInner_smul_right, twoBody_diag_term]
  have hA : ∀ κ l : Fin Nb, (∑ μ : Fin Nb, ∑ ν : Fin Nb, ∑ σ : Bool, ∑ σ' : Bool,
      (V κ μ l ν : ℂ) *
        if toLex (κ, σ) ∈ s ∧ toLex (l, σ') ∈ s ∧ toLex (κ, σ) ≠ toLex (l, σ') then
          (if toLex (κ, σ) = toLex (μ, σ) ∧ toLex (l, σ') = toLex (ν, σ') then 1
           else if toLex (κ, σ) = toLex (ν, σ') ∧ toLex (l, σ') = toLex (μ, σ) then -1 else 0)
        else 0) =
      ∑ σ : Bool, ∑ σ' : Bool, if toLex (κ, σ) ∈ s ∧ toLex (l, σ') ∈ s then
        (if σ = σ' then (V.antisym κ κ l l : ℂ) else (V κ κ l l : ℂ)) else 0 := by
    intro κ l
    calc _ = ∑ μ, ∑ σ, ∑ ν, ∑ σ', _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ μ, ∑ σ, ∑ σ', ∑ ν, _ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ σ, ∑ μ, ∑ σ', ∑ ν, _ := Finset.sum_comm
      _ = ∑ σ, ∑ σ', ∑ μ, ∑ ν, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
        by_cases hpq : toLex (κ, σ) ∈ s ∧ toLex (l, σ') ∈ s
        · rw [ite_eq_left hpq]
          by_cases hne : toLex (κ, σ) ≠ toLex (l, σ')
          · have hmem : toLex (κ, σ) ∈ s ∧ toLex (l, σ') ∈ s ∧
                toLex (κ, σ) ≠ toLex (l, σ') := ⟨hpq.1, hpq.2, hne⟩
            simp_rw [ite_eq_left hmem, toLex.injective.eq_iff, Prod.ext_iff]
            by_cases hσ : σ = σ'
            · subst hσ; have hne' : κ ≠ l := fun h ↦ hne (by rw [h])
              have hst : ∀ μ ν, (V κ μ l ν : ℂ) *
                  (if (κ = μ ∧ True) ∧ (l = ν ∧ True) then 1
                   else if (κ = ν ∧ True) ∧ (l = μ ∧ True) then -1 else 0) =
                  (if κ = μ ∧ l = ν then (V κ μ l ν : ℂ) else 0) -
                  (if l = μ ∧ κ = ν then (V κ μ l ν : ℂ) else 0) := fun μ ν ↦ by
                by_cases h1 : κ = μ ∧ l = ν
                · rcases h1 with ⟨rfl, rfl⟩; simp [hne'.symm]
                · by_cases h2 : κ = ν ∧ l = μ
                  · rcases h2 with ⟨rfl, rfl⟩; simp [hne', hne'.symm]
                  · simp [h1, h2, and_comm]
              simp_rw [hst, Finset.sum_sub_distrib, sum_ite_pair_eq]
              simp [TwoElectronIntegrals.antisym_apply]
            · have hst : ∀ μ ν, (V κ μ l ν : ℂ) *
                  (if (κ = μ ∧ True) ∧ (l = ν ∧ True) then 1
                   else if (κ = ν ∧ σ = σ') ∧ (l = μ ∧ σ' = σ) then -1 else 0) =
                  (if κ = μ ∧ l = ν then (V κ μ l ν : ℂ) else 0) := fun μ ν ↦ by
                by_cases hμ : κ = μ <;> by_cases hν : l = ν <;> simp [hμ, hν, hσ]
              simp_rw [hst, sum_ite_pair_eq, ite_eq_right hσ]
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (toLex.injective (not_not.mp hne))
            simp [hpq]
        · have hno : ¬(toLex (κ, σ) ∈ s ∧ toLex (l, σ') ∈ s ∧
              toLex (κ, σ) ≠ toLex (l, σ')) := fun h ↦ hpq ⟨h.1, h.2.1⟩
          simp_rw [ite_eq_right hno, mul_zero, Finset.sum_const_zero]
          rw [ite_eq_right hpq]
  simp_rw [hA]
  have hre : (∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ σ : Bool, ∑ σ' : Bool,
      if toLex (κ, σ) ∈ s ∧ toLex (l, σ') ∈ s then
        (if σ = σ' then (V.antisym κ κ l l : ℂ) else (V κ κ l l : ℂ)) else 0) =
      ∑ p : SpinOrbital Nb, ∑ q : SpinOrbital Nb, if p ∈ s ∧ q ∈ s then
        (if (ofLex p).2 = (ofLex q).2 then
          (V.antisym (ofLex p).1 (ofLex p).1 (ofLex q).1 (ofLex q).1 : ℂ)
        else (V (ofLex p).1 (ofLex p).1 (ofLex q).1 (ofLex q).1 : ℂ)) else 0 := by
    calc _ = ∑ κ, ∑ σ, ∑ l, ∑ σ', _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p : Fin Nb × Bool, ∑ q : Fin Nb × Bool, _ := by
          rw [← Fintype.sum_prod_type']; exact Finset.sum_congr rfl fun _ _ ↦
            (Fintype.sum_prod_type' _).symm
      _ = _ := Fintype.sum_equiv toLex _ _ fun _ ↦ Fintype.sum_equiv toLex _ _ fun _ ↦ by simp
  rw [hre]; simp [Finset.sum_ite_mem, ite_and]

theorem fockInner_configDet_fockTwoBody_self {Np Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (c : SzZeroConfig Np Nb) :
    fockInner (configDet c) (fockTwoBody V (configDet c)) =
      (((1 / 2 : ℝ) * ∑ i ∈ c.1.1, ∑ j ∈ c.1.1, V.antisym i i j j +
        (1 / 2 : ℝ) * ∑ i ∈ c.2.1, ∑ j ∈ c.2.1, V.antisym i i j j +
        ∑ i ∈ c.1.1, ∑ j ∈ c.2.1, V i i j j : ℝ) : ℂ) := by
  rw [configDet_def, fockInner_slaterDet_fockTwoBody_self]
  have hsp : ∀ f : SpinOrbital Nb → ℂ, (∑ p ∈ configSpinSet c, f p) =
      ∑ i ∈ c.1.1, f (toLex (i, false)) + ∑ i ∈ c.2.1, f (toLex (i, true)) := fun f ↦ by
    rw [configSpinSet_def, Finset.sum_union (disjoint_spin_images c.1.1 c.2.1),
      Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst (toLex.injective h)),
      Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst (toLex.injective h))]
  simp_rw [hsp]
  have hcross : (∑ i ∈ c.2.1, ∑ j ∈ c.1.1, (V i i j j : ℂ)) =
      ∑ i ∈ c.1.1, ∑ j ∈ c.2.1, (V i i j j : ℂ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [V.symm_pair j j i i]
  simp only [Finset.sum_add_distrib, ofLex_toLex, ↓reduceIte, Bool.false_eq_true,
    Bool.true_eq_false]
  rw [hcross]; push_cast; ring

theorem fockInner_fciGroundState0_fockTwoBody {Np Nb : ℕ} (hNb : Np ≤ Nb)
    (V : TwoElectronIntegrals Nb) :
    fockInner (fciGroundState0 hNb) (fockTwoBody V (fciGroundState0 hNb)) =
      ((∑ i ∈ occBelow Np Nb, ∑ j ∈ occBelow Np Nb, (V.antisym i i j j + V i i j j) : ℝ) : ℂ) := by
  rw [fciGroundState0_def, fockInner_configDet_fockTwoBody_self, gsConfig_def]
  simp only [Finset.sum_add_distrib]; push_cast; ring

theorem fockInner_fciExcitedAlpha0_fockTwoBody_sub_groundState0 {Np Nb : ℕ} (hNp : 1 ≤ Np)
    (hNb : Np + 1 ≤ Nb) (V : TwoElectronIntegrals Nb) :
    fockInner (fciExcitedAlpha0 hNp hNb) (fockTwoBody V (fciExcitedAlpha0 hNp hNb)) -
        fockInner (fciGroundState0 (Nat.le_of_succ_le hNb))
          (fockTwoBody V (fciGroundState0 (Nat.le_of_succ_le hNb))) =
      ((∑ j ∈ (occBelow Np Nb).erase ⟨Np - 1, by omega⟩, V.antisym ⟨Np, hNb⟩ ⟨Np, hNb⟩ j j -
        ∑ j ∈ (occBelow Np Nb).erase ⟨Np - 1, by omega⟩,
          V.antisym ⟨Np - 1, by omega⟩ ⟨Np - 1, by omega⟩ j j +
        ∑ j ∈ occBelow Np Nb, V ⟨Np, hNb⟩ ⟨Np, hNb⟩ j j -
        ∑ j ∈ occBelow Np Nb, V ⟨Np - 1, by omega⟩ ⟨Np - 1, by omega⟩ j j : ℝ) : ℂ) := by
  rw [fciExcitedAlpha0_eq_neg_configDet, map_neg, fockInner_neg_left, fockInner_neg_right, neg_neg,
    fockInner_configDet_fockTwoBody_self, fciGroundState0_def, fockInner_configDet_fockTwoBody_self]
  let i : Fin Nb := ⟨Np - 1, by omega⟩
  let a : Fin Nb := ⟨Np, hNb⟩
  let core := (occBelow Np Nb).erase i
  have him : i ∈ occBelow Np Nb := by rw [mem_occBelow]; dsimp [i]; omega
  have han : a ∉ core := fun h ↦ by
    have hlt := mem_occBelow.mp (Finset.mem_of_mem_erase h); dsimp [a] at hlt; omega
  have ha1 : (alphaHLConfig hNp hNb).1.1 = insert a core := by rw [alphaHLConfig_def]
  have ha2 : (alphaHLConfig hNp hNb).2.1 = occBelow Np Nb := by rw [alphaHLConfig_def]
  have hg1 : (gsConfig (Nat.le_of_succ_le hNb)).1.1 = occBelow Np Nb := by rw [gsConfig_def]
  have hg2 : (gsConfig (Nat.le_of_succ_le hNb)).2.1 = occBelow Np Nb := by rw [gsConfig_def]
  have hocc : occBelow Np Nb = insert i core := (Finset.insert_erase him).symm
  have hin : i ∉ core := Finset.notMem_erase i _
  have hpair : ∀ x, x ∉ core → (∑ y ∈ insert x core, ∑ z ∈ insert x core, V.antisym y y z z) =
      ∑ y ∈ core, ∑ z ∈ core, V.antisym y y z z + 2 * ∑ j ∈ core, V.antisym x x j j := by
    intro x hx; rw [Finset.sum_insert hx]; simp_rw [Finset.sum_insert hx]
    rw [Finset.sum_add_distrib, V.antisym_self_same]
    have hsym : (∑ y ∈ core, V.antisym y y x x) = ∑ j ∈ core, V.antisym x x j j :=
      Finset.sum_congr rfl fun j _ ↦ V.antisym_swap_pair x x j j
    rw [hsym]; ring
  have hgs_aa : ∑ y ∈ occBelow Np Nb, ∑ z ∈ occBelow Np Nb, V.antisym y y z z =
      ∑ y ∈ core, ∑ z ∈ core, V.antisym y y z z + 2 * ∑ j ∈ core, V.antisym i i j j := by
    conv_lhs => rw [hocc]
    exact hpair i hin
  have hcross_gs : ∑ x ∈ occBelow Np Nb, ∑ z ∈ occBelow Np Nb, V x x z z =
      ∑ z ∈ occBelow Np Nb, V i i z z + ∑ x ∈ core, ∑ z ∈ occBelow Np Nb, V x x z z := by
    conv_lhs => arg 1; rw [hocc]
    exact Finset.sum_insert hin
  rw [ha1, ha2, hg1, hg2, hpair a han, Finset.sum_insert han, hgs_aa, hcross_gs]
  push_cast; ring

theorem fockInner_fciExcitedBeta0_fockTwoBody_eq_alpha {Np Nb : ℕ} (hNp : 1 ≤ Np)
    (hNb : Np + 1 ≤ Nb) (V : TwoElectronIntegrals Nb) :
    fockInner (fciExcitedBeta0 hNp hNb) (fockTwoBody V (fciExcitedBeta0 hNp hNb)) =
      fockInner (fciExcitedAlpha0 hNp hNb) (fockTwoBody V (fciExcitedAlpha0 hNp hNb)) := by
  rw [fciExcitedBeta0_eq_configDet, fciExcitedAlpha0_eq_neg_configDet, map_neg, fockInner_neg_left,
    fockInner_neg_right, neg_neg, fockInner_configDet_fockTwoBody_self,
    fockInner_configDet_fockTwoBody_self]
  have h1 : (betaHLConfig hNp hNb).1.1 = (alphaHLConfig hNp hNb).2.1 := by
    rw [betaHLConfig_def, swapConfig_def, alphaHLConfig_def]
  have h2 : (betaHLConfig hNp hNb).2.1 = (alphaHLConfig hNp hNb).1.1 := by
    rw [betaHLConfig_def, swapConfig_def, alphaHLConfig_def]
  rw [h1, h2]
  have hc : (∑ i ∈ (alphaHLConfig hNp hNb).2.1, ∑ j ∈ (alphaHLConfig hNp hNb).1.1, V i i j j) =
      ∑ i ∈ (alphaHLConfig hNp hNb).1.1, ∑ j ∈ (alphaHLConfig hNp hNb).2.1, V i i j j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      V.symm_pair j j i i
  rw [hc]; push_cast; ring

theorem fockInner_fciExcitedAlpha0_fockTwoBody_fciExcitedBeta0 {Np Nb : ℕ} (hNp : 1 ≤ Np)
    (hNb : Np + 1 ≤ Nb) (V : TwoElectronIntegrals Nb) :
    fockInner (fciExcitedAlpha0 hNp hNb) (fockTwoBody V (fciExcitedBeta0 hNp hNb)) =
      (V ⟨Np - 1, by omega⟩ ⟨Np, hNb⟩ ⟨Np, hNb⟩ ⟨Np - 1, by omega⟩ : ℂ) := by
  let i : Fin Nb := ⟨Np - 1, by omega⟩
  let a : Fin Nb := ⟨Np, hNb⟩
  let sA := configSpinSet (alphaHLConfig hNp hNb)
  let sB := configSpinSet (betaHLConfig hNp hNb)
  let c₀ : SzZeroConfig (Np - 1) Nb := gsConfig (by omega : Np - 1 ≤ Nb)
  let core := configSpinSet c₀
  have hi_val : i.1 = Np - 1 := rfl
  have ha_val : a.1 = Np := rfl
  have hsA_ann : fermionAnnihilate (toLex (i, true))
      (fermionAnnihilate (toLex (a, false)) (slaterDet sA)) = -slaterDet core := by
    have haA : toLex (a, false) ∈ sA := by simp [sA, alphaHLConfig_def, a]
    have hiA : toLex (i, true) ∈ sA.erase (toLex (a, false)) :=
      Finset.mem_erase.mpr ⟨by simp, by simp [sA, alphaHLConfig_def, hi_val]; omega⟩
    rw [fermionAnnihilate_slaterDet, ite_eq_left_iff.mpr (fun h ↦ absurd haA h), map_smul,
      fermionAnnihilate_slaterDet, ite_eq_left_iff.mpr (fun h ↦ absurd hiA h), smul_smul,
      ← pow_add]
    have hf1 : sA.filter (· < toLex (a, false)) = sA.erase (toLex (a, false)) :=
      mem_toLex_ext fun k τ ↦ by
        simp only [Finset.mem_filter, Finset.mem_erase, sA, mem_configSpinSet, alphaHLConfig_def,
          Finset.mem_insert, mem_occBelow, toLex_lt_toLex_iff, Fin.lt_def, ne_eq,
          toLex.injective.eq_iff, Prod.ext_iff, Fin.ext_iff, ha_val, bool_lt_false]
        cases τ <;> simp
        omega
    have hf2 : (sA.erase (toLex (a, false))).filter (· < toLex (i, true)) =
        (sA.erase (toLex (a, false))).erase (toLex (i, true)) :=
      mem_toLex_ext fun k τ ↦ by
        simp only [Finset.mem_filter, Finset.mem_erase, sA, mem_configSpinSet, alphaHLConfig_def,
          Finset.mem_insert, mem_occBelow, toLex_lt_toLex_iff, Fin.lt_def, ne_eq,
          toLex.injective.eq_iff, Prod.ext_iff, Fin.ext_iff, hi_val, ha_val, bool_lt_true_iff]
        cases τ <;> simp <;> omega
    rw [hf1, hf2, Finset.card_erase_of_mem hiA, Finset.card_erase_of_mem haA,
      card_configSpinSet (alphaHLConfig hNp hNb),
      show 2 * Np - 1 + (2 * Np - 1 - 1) = 2 * (2 * Np - 2) + 1 by omega, pow_add, pow_mul]
    have hpowA : ((-1 : ℂ) ^ 2) ^ (2 * Np - 2) * (-1 : ℂ) ^ 1 = -1 := by norm_num
    rw [hpowA, neg_one_smul]; congr 2; refine mem_toLex_ext fun k τ ↦ ?_
    cases τ <;> simp [sA, core, c₀, alphaHLConfig_def, gsConfig_def, Finset.mem_erase,
      Prod.ext_iff, Fin.ext_iff, hi_val, ha_val] <;> omega
  have hsB_ann : fermionAnnihilate (toLex (a, true))
      (fermionAnnihilate (toLex (i, false)) (slaterDet sB)) = slaterDet core := by
    have hiB : toLex (i, false) ∈ sB := by
      simp [sB, betaHLConfig_def, swapConfig_def, alphaHLConfig_def, hi_val]; omega
    have haB : toLex (a, true) ∈ sB.erase (toLex (i, false)) :=
      Finset.mem_erase.mpr
        ⟨by simp, by simp [sB, betaHLConfig_def, swapConfig_def, alphaHLConfig_def, a]⟩
    rw [fermionAnnihilate_slaterDet, ite_eq_left_iff.mpr (fun h ↦ absurd hiB h), map_smul,
      fermionAnnihilate_slaterDet, ite_eq_left_iff.mpr (fun h ↦ absurd haB h), smul_smul,
      ← pow_add]
    have hf1 : sB.filter (· < toLex (i, false)) = core := mem_toLex_ext fun k τ ↦ by
      simp only [Finset.mem_filter, sB, core, c₀, mem_configSpinSet, betaHLConfig_def,
        swapConfig_def, alphaHLConfig_def, gsConfig_def, mem_occBelow, Finset.mem_insert,
        Finset.mem_erase, toLex_lt_toLex_iff, Fin.lt_def, Fin.ext_iff, hi_val, bool_lt_false]
      cases τ <;> simp [Fin.ext_iff] <;> omega
    have hf2 : (sB.erase (toLex (i, false))).filter (· < toLex (a, true)) = core :=
      mem_toLex_ext fun k τ ↦ by
        simp only [Finset.mem_filter, Finset.mem_erase, sB, core, c₀, mem_configSpinSet,
          betaHLConfig_def, swapConfig_def, alphaHLConfig_def, gsConfig_def, mem_occBelow,
          Finset.mem_insert, toLex_lt_toLex_iff, Fin.lt_def, Fin.ext_iff, ha_val, bool_lt_true_iff]
        cases τ <;> simp [Fin.ext_iff] <;> omega
    rw [hf1, hf2, card_configSpinSet c₀,
      show 2 * (Np - 1) + 2 * (Np - 1) = 2 * (2 * (Np - 1)) by ring, pow_mul]
    have hpowB : ((-1 : ℂ) ^ 2) ^ (2 * (Np - 1)) = 1 := by norm_num
    rw [hpowB, one_smul]; congr 1; refine mem_toLex_ext fun k τ ↦ ?_
    cases τ <;> simp [sB, core, c₀, betaHLConfig_def, swapConfig_def, alphaHLConfig_def,
      gsConfig_def, Finset.mem_erase, Prod.ext_iff, Fin.ext_iff, hi_val, ha_val] <;> omega
  have hterm : ∀ κ l μ ν : Fin Nb, ∀ σ σ' : Bool,
      fockInner (slaterDet sA) (fermionCreate (toLex (κ, σ)) (fermionCreate (toLex (l, σ'))
        (fermionAnnihilate (toLex (ν, σ')) (fermionAnnihilate (toLex (μ, σ)) (slaterDet sB))))) =
      if (σ = false ∧ σ' = true ∧ κ = a ∧ l = i ∧ μ = i ∧ ν = a) ∨
         (σ = true ∧ σ' = false ∧ κ = i ∧ l = a ∧ μ = a ∧ ν = i) then -1 else 0 := by
    intro κ l μ ν σ σ'; rw [fockInner_fermionCreate_right, fockInner_fermionCreate_right]
    split_ifs with hmatch
    · rcases hmatch with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [hsA_ann, hsB_ann, fockInner_neg_left, fockInner_slaterDet, ite_eq_left rfl]
      · rw [eq_neg_of_add_eq_zero_left (fermionAnnihilate_anticomm _ _ (slaterDet sA)),
          eq_neg_of_add_eq_zero_left (fermionAnnihilate_anticomm _ _ (slaterDet sB)),
          hsA_ann, hsB_ann, neg_neg, fockInner_neg_right, fockInner_slaterDet, ite_eq_left rfl]
    · refine fockInner_annihilate_two_slaterDet_ne (Or.inr fun heq ↦ ?_)
      have hmustA : ∀ x ∈ sA, x ∉ sB → x = toLex (κ, σ) ∨ x = toLex (l, σ') := fun x hx hnx ↦ by
        by_contra hn; push Not at hn
        have hm := Finset.mem_erase.mpr ⟨hn.2, Finset.mem_erase.mpr ⟨hn.1, hx⟩⟩
        rw [heq] at hm; exact hnx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      have hmustB : ∀ x ∈ sB, x ∉ sA → x = toLex (μ, σ) ∨ x = toLex (ν, σ') := fun x hx hnx ↦ by
        by_contra hn; push Not at hn
        have hm := Finset.mem_erase.mpr ⟨hn.2, Finset.mem_erase.mpr ⟨hn.1, hx⟩⟩
        rw [← heq] at hm; exact hnx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      have h1 := hmustA (toLex (i, true)) (by simp [sA, alphaHLConfig_def, i]; omega)
        (by
          simp [sB, betaHLConfig_def, swapConfig_def, alphaHLConfig_def, Fin.ext_iff, hi_val]
          omega)
      have h2 := hmustA (toLex (a, false)) (by simp [sA, alphaHLConfig_def, a])
        (by simp [sB, betaHLConfig_def, swapConfig_def, alphaHLConfig_def, ha_val])
      have h3 := hmustB (toLex (i, false))
        (by simp [sB, betaHLConfig_def, swapConfig_def, alphaHLConfig_def, i]; omega)
        (by simp [sA, alphaHLConfig_def, Fin.ext_iff, hi_val]; omega)
      have h4 := hmustB (toLex (a, true))
        (by simp [sB, betaHLConfig_def, swapConfig_def, alphaHLConfig_def, a])
        (by simp [sA, alphaHLConfig_def, ha_val])
      cases σ <;> cases σ' <;> simp_all [Prod.ext_iff]
  rw [fciExcitedAlpha0_eq_neg_configDet, fciExcitedBeta0_eq_configDet, configDet_def, configDet_def,
    fockInner_neg_left, fockTwoBody_def, LinearMap.smul_apply, fockInner_smul_right]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    fockInner_sum_right, fockInner_smul_right]
  change -(((1 / 2 : ℝ) : ℂ) * ∑ κ, ∑ l, ∑ μ, ∑ ν, ∑ σ, ∑ σ', (V κ μ l ν : ℂ) *
    fockInner (slaterDet sA) (fermionCreate (toLex (κ, σ)) (fermionCreate (toLex (l, σ'))
      (fermionAnnihilate (toLex (ν, σ')) (fermionAnnihilate (toLex (μ, σ)) (slaterDet sB)))))) =
    (V i a a i : ℂ)
  simp_rw [hterm]
  have hsum : (∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb, ∑ σ : Bool, ∑ σ' : Bool,
      (V κ μ l ν : ℂ) * if (σ = false ∧ σ' = true ∧ κ = a ∧ l = i ∧ μ = i ∧ ν = a) ∨
        (σ = true ∧ σ' = false ∧ κ = i ∧ l = a ∧ μ = a ∧ ν = i) then -1 else 0) =
      -(V a i i a : ℂ) - (V i a a i : ℂ) := by
    have hsplit : ∀ κ l μ ν : Fin Nb, (∑ σ : Bool, ∑ σ' : Bool, (V κ μ l ν : ℂ) *
        if (σ = false ∧ σ' = true ∧ κ = a ∧ l = i ∧ μ = i ∧ ν = a) ∨
          (σ = true ∧ σ' = false ∧ κ = i ∧ l = a ∧ μ = a ∧ ν = i) then -1 else 0) =
        (if κ = a ∧ l = i ∧ μ = i ∧ ν = a then -(V κ μ l ν : ℂ) else 0) +
        (if κ = i ∧ l = a ∧ μ = a ∧ ν = i then -(V κ μ l ν : ℂ) else 0) := by
      intro κ l μ ν; rw [Fintype.sum_bool, Fintype.sum_bool]
      have hne : i ≠ a := by simp [Fin.ext_iff, hi_val, ha_val]; omega
      by_cases h1 : κ = a ∧ l = i ∧ μ = i ∧ ν = a <;>
        by_cases h2 : κ = i ∧ l = a ∧ μ = a ∧ ν = i <;> simp [h1, h2, hne, hne.symm]
    simp_rw [hsplit, Finset.sum_add_distrib, ite_and]; simp [sub_eq_add_neg]
  rw [hsum, V.symm_pair a i i a]; push_cast; ring

theorem fockInner_fciSinglet0_fockTwoBody {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (V : TwoElectronIntegrals Nb) :
    fockInner (fciSinglet0 hNp hNb) (fockTwoBody V (fciSinglet0 hNp hNb)) =
      fockInner (fciExcitedAlpha0 hNp hNb) (fockTwoBody V (fciExcitedAlpha0 hNp hNb)) +
        (V ⟨Np - 1, by omega⟩ ⟨Np, hNb⟩ ⟨Np, hNb⟩ ⟨Np - 1, by omega⟩ : ℂ) := by
  have hsym : fockInner (fciExcitedBeta0 hNp hNb) (fockTwoBody V (fciExcitedAlpha0 hNp hNb)) =
      (V ⟨Np - 1, by omega⟩ ⟨Np, hNb⟩ ⟨Np, hNb⟩ ⟨Np - 1, by omega⟩ : ℂ) := by
    rw [← fockInner_fockTwoBody_left, ← fockInner_conj_symm,
      fockInner_fciExcitedAlpha0_fockTwoBody_fciExcitedBeta0, Complex.conj_ofReal]
  rw [fciSinglet0_def, map_smul, map_add, fockInner_smul_left, fockInner_smul_right, ← mul_assoc,
    inv_sqrt_two_mul_self, fockInner_add_left, fockInner_add_right, fockInner_add_right,
    fockInner_fciExcitedBeta0_fockTwoBody_eq_alpha,
    fockInner_fciExcitedAlpha0_fockTwoBody_fciExcitedBeta0, hsym]; ring

theorem fockInner_fciTriplet0_fockTwoBody {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (V : TwoElectronIntegrals Nb) :
    fockInner (fciTriplet0 hNp hNb) (fockTwoBody V (fciTriplet0 hNp hNb)) =
      fockInner (fciExcitedAlpha0 hNp hNb) (fockTwoBody V (fciExcitedAlpha0 hNp hNb)) -
        (V ⟨Np - 1, by omega⟩ ⟨Np, hNb⟩ ⟨Np, hNb⟩ ⟨Np - 1, by omega⟩ : ℂ) := by
  have hsym : fockInner (fciExcitedBeta0 hNp hNb) (fockTwoBody V (fciExcitedAlpha0 hNp hNb)) =
      (V ⟨Np - 1, by omega⟩ ⟨Np, hNb⟩ ⟨Np, hNb⟩ ⟨Np - 1, by omega⟩ : ℂ) := by
    rw [← fockInner_fockTwoBody_left, ← fockInner_conj_symm,
      fockInner_fciExcitedAlpha0_fockTwoBody_fciExcitedBeta0, Complex.conj_ofReal]
  rw [fciTriplet0_def, map_smul, map_sub, fockInner_smul_left, fockInner_smul_right, ← mul_assoc,
    inv_sqrt_two_mul_self, fockInner_sub_left, fockInner_sub_right, fockInner_sub_right,
    fockInner_fciExcitedBeta0_fockTwoBody_eq_alpha,
    fockInner_fciExcitedAlpha0_fockTwoBody_fciExcitedBeta0, hsym]; ring

/-! ### 2. Concrete `Np = 1, Nb = 2` Source Discrepancy Counterexamples -/

/-- Buggy cross-spin two-body operator obtained by literally applying the transposed shorthand of
`LR_Kahler_v2.tex` line 686 `(\kappa\mu|\lambda\nu)_{\sigma\sigma'} :=
(\kappa_\sigma\lambda_\sigma|\mu_{\sigma'}\nu_{\sigma'})` (`\sigma \neq \sigma'`). -/
def fockTwoBodyLine686 {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    FermionFockSpace Nb →ₗ[ℂ] FermionFockSpace Nb :=
  ((1 / 2 : ℝ) : ℂ) •
    ∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb, ∑ σ : Bool, ∑ σ' : Bool,
      (if σ = σ' then (V κ μ l ν : ℂ) else (V κ l μ ν : ℂ)) •
        (fermionCreate (toLex (κ, σ)) ∘ₗ fermionCreate (toLex (l, σ')) ∘ₗ
          fermionAnnihilate (toLex (ν, σ')) ∘ₗ fermionAnnihilate (toLex (μ, σ)))

theorem fockTwoBodyLine686_def {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    fockTwoBodyLine686 V = ((1 / 2 : ℝ) : ℂ) •
      ∑ κ : Fin Nb, ∑ l : Fin Nb, ∑ μ : Fin Nb, ∑ ν : Fin Nb, ∑ σ : Bool, ∑ σ' : Bool,
        (if σ = σ' then (V κ μ l ν : ℂ) else (V κ l μ ν : ℂ)) •
          (fermionCreate (toLex (κ, σ)) ∘ₗ fermionCreate (toLex (l, σ')) ∘ₗ
            fermionAnnihilate (toLex (ν, σ')) ∘ₗ fermionAnnihilate (toLex (μ, σ))) := by rfl

private def erratumVal2 (p q r s : Fin 2) : Bool :=
  (p == 1 && q == 1 && r == 0 && s == 0) || (p == 0 && q == 0 && r == 1 && s == 1)

/-- Explicit `N_b = 2` two-electron integral tensor witnessing the source discrepancies
(`(11|00) = 1`). -/
def erratumIntegrals2 : TwoElectronIntegrals 2 where
  val p q r s := if erratumVal2 p q r s then 1 else 0
  symm_left p q r s := by congr 1; revert p q r s; decide
  symm_right p q r s := by congr 1; revert p q r s; decide
  symm_pair p q r s := by congr 1; revert p q r s; decide

@[simp]
theorem erratumIntegrals2_apply (p q r s : Fin 2) :
    erratumIntegrals2 p q r s =
      if (p = 1 ∧ q = 1 ∧ r = 0 ∧ s = 0) ∨ (p = 0 ∧ q = 0 ∧ r = 1 ∧ s = 1) then 1 else 0 := by
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    simp [erratumIntegrals2, erratumVal2]

/-- Erratum (`LR_Kahler_v2.tex` line 686): for `Np = 1, Nb = 2`, the transposed cross-spin rule
gives `0` for `\langle\Phi_\alpha^{(0)}|\widehat{V}_{\mathrm{line\,686}}|\Phi_\alpha^{(0)}\rangle`
and `(1, 0 | 1, 0) = 0`, whereas the Mulliken formula gives `1`. -/
theorem erratum_line686_cross_spin_transpose :
    let Φα := fciExcitedAlpha0 (Np := 1) (Nb := 2) le_rfl le_rfl
    fockInner Φα (fockTwoBody erratumIntegrals2 Φα) = 1 ∧
      fockInner Φα (fockTwoBodyLine686 erratumIntegrals2 Φα) = 0 ∧
      fockTwoBodyLine686 erratumIntegrals2 ≠ fockTwoBody erratumIntegrals2 := by
  intro Φα
  have h1 : fockInner Φα (fockTwoBody erratumIntegrals2 Φα) = 1 := by
    have h := fockInner_fciExcitedAlpha0_fockTwoBody_sub_groundState0 (Np := 1) (Nb := 2) le_rfl
      le_rfl erratumIntegrals2
    have hg : fockInner (fciGroundState0 (Np := 1) (Nb := 2) (by omega))
        (fockTwoBody erratumIntegrals2 (fciGroundState0 (Np := 1) (Nb := 2) (by omega))) = 0 := by
      rw [fockInner_fciGroundState0_fockTwoBody]; simp [occBelow_def, Finset.sum_filter]
    rw [hg, sub_zero] at h; rw [h]; simp [occBelow_def]
  have h2 : fockInner Φα (fockTwoBodyLine686 erratumIntegrals2 Φα) = 0 := by
    dsimp [Φα]
    rw [fciExcitedAlpha0_eq_neg_configDet, map_neg, fockInner_neg_left, fockInner_neg_right,
      neg_neg, configDet_def, fockTwoBodyLine686_def, LinearMap.smul_apply, fockInner_smul_right]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      fockInner_sum_right, fockInner_smul_right, twoBody_diag_term]
    simp only [Fin.sum_univ_two, Fintype.sum_bool, mem_configSpinSet, alphaHLConfig_def,
      occBelow_def, erratumIntegrals2_apply]
    norm_num
  exact ⟨h1, h2, fun h ↦ by rw [h, h1] at h2; norm_num at h2⟩

/-- Erratum (`LR_Kahler_v2.tex` lines 712, 720, 1035): for `Np = 1, Nb = 2`, line 712 swaps the
singlet and triplet combination signs and assigns `\widehat{S}^2 = 3/4` instead of `2`. -/
theorem erratum_line712_swapped_singlet_triplet_and_spin_sq :
    let ψS_paper := (1 / Real.sqrt 2 : ℂ) •
      (fciExcitedAlpha0 (Np := 1) (Nb := 2) le_rfl le_rfl - fciExcitedBeta0 le_rfl le_rfl)
    let ψT_paper := (1 / Real.sqrt 2 : ℂ) •
      (fciExcitedAlpha0 (Np := 1) (Nb := 2) le_rfl le_rfl + fciExcitedBeta0 le_rfl le_rfl)
    let ψT_true := fciTriplet0 (Np := 1) (Nb := 2) le_rfl le_rfl
    fockSpinSq ψS_paper = (2 : ℂ) • ψS_paper ∧ fockSpinSq ψS_paper ≠ 0 ∧
      fockSpinSq ψT_paper = 0 ∧ fockSpinSq ψT_paper ≠ ((3 / 4 : ℝ) : ℂ) • ψT_paper ∧
      fockSpinSq ψT_true = (2 : ℂ) • ψT_true ∧
      fockSpinSq ψT_true ≠ ((3 / 4 : ℝ) : ℂ) • ψT_true := by
  intro ψS_paper ψT_paper ψT_true
  have hS : ψS_paper = ψT_true := by dsimp only [ψS_paper, ψT_true]; rw [fciTriplet0_def]
  have hT : ψT_paper = fciSinglet0 (Np := 1) (Nb := 2) le_rfl le_rfl := by
    dsimp only [ψT_paper]; rw [fciSinglet0_def]
  have hsqT : fockSpinSq ψT_true = (2 : ℂ) • ψT_true := fockSpinSq_fciTriplet0 le_rfl le_rfl
  have hsqS : fockSpinSq ψT_paper = 0 := hT ▸ fockSpinSq_fciSinglet0 le_rfl le_rfl
  have hne0 : fockSpinSq ψT_true ≠ 0 := fun h0 ↦ by
    have hin : fockInner ψT_true (fockSpinSq ψT_true) = 0 := by rw [h0, fockInner_zero_right]
    rw [hsqT, fockInner_smul_right, fockInner_fciTriplet0_self] at hin; norm_num at hin
  have hne34_true : fockSpinSq ψT_true ≠ ((3 / 4 : ℝ) : ℂ) • ψT_true := fun h0 ↦ by
    have hin := congrArg (fockInner ψT_true) h0
    rw [hsqT, fockInner_smul_right, fockInner_smul_right, fockInner_fciTriplet0_self] at hin
    norm_num at hin
  have hne34_sing : fockSpinSq ψT_paper ≠ ((3 / 4 : ℝ) : ℂ) • ψT_paper := fun h0 ↦ by
    have hin := congrArg (fockInner ψT_paper) h0
    rw [hsqS, hT, fockInner_zero_right, fockInner_smul_right,
      fockInner_fciSinglet0_self] at hin
    norm_num at hin
  exact ⟨hS ▸ hsqT, hS ▸ hne0, hsqS, hne34_sing, hsqT, hne34_true⟩

/-- Erratum (`LR_Kahler_v2.tex` line 1026): for `Np = 1, Nb = 2`, the zero-order excitation energy
is `\varepsilon_1^0 - \varepsilon_0^0 = 1`, whereas line 1026 adds `2\varepsilon_0^0`,
giving `3`. -/
theorem erratum_line1026_zero_order_excitation_energy :
    let ε₀ : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 1 else 2
    let Φ₀ := fciGroundState0 (Np := 1) (Nb := 2) (by omega)
    let ψS := fciSinglet0 (Np := 1) (Nb := 2) le_rfl le_rfl
    fockInner ψS (fockOneBody ε₀ ψS) - fockInner Φ₀ (fockOneBody ε₀ Φ₀) =
      ((ε₀ 1 - ε₀ 0 : ℝ) : ℂ) ∧ (2 : ℝ) * ε₀ 0 + (ε₀ 1 - ε₀ 0) ≠ ε₀ 1 - ε₀ 0 := by
  intro ε₀ Φ₀ ψS
  have h0 : fockInner Φ₀ (fockOneBody ε₀ Φ₀) = (2 * ε₀ 0 : ℂ) := by
    dsimp [Φ₀]
    rw [fockOneBody_fciGroundState0, fockInner_smul_right, fciGroundState0_def, fockInner_configDet]
    rw [ite_eq_left rfl, mul_one, occBelow_def, Finset.sum_filter, Fin.sum_univ_two]; simp [ε₀]
  have hS : fockOneBody ε₀ ψS =
      (((2 : ℝ) * ε₀ 0 + (ε₀ 1 - ε₀ 0) : ℝ) : ℂ) • ψS := by
    dsimp [ψS]
    rw [fciSinglet0_def, map_smul, map_add, fockOneBody_fciExcitedAlpha0,
      fockOneBody_fciExcitedBeta0, ← smul_add, smul_smul, mul_comm (1 / Real.sqrt 2 : ℂ),
      ← smul_smul]
    congr 2; rw [occBelow_def, Finset.sum_filter, Fin.sum_univ_two]; simp [ε₀]
  have hSi : fockInner ψS (fockOneBody ε₀ ψS) =
      (((2 : ℝ) * ε₀ 0 + (ε₀ 1 - ε₀ 0) : ℝ) : ℂ) := by
    rw [hS, fockInner_smul_right, fockInner_fciSinglet0_self, mul_one]
  refine ⟨?_, by norm_num [ε₀]⟩
  rw [hSi, h0]; push_cast; ring

/-- Erratum (`LR_Kahler_v2.tex` lines 1048-1049): for `Np = 1, Nb = 2`, the sign flips in
lines 1048-1049 yield `-1` instead of the true first-order triplet energy shift `+1`. -/
theorem erratum_lines1048_1049_triplet_sign_flips :
    let ψT := fciTriplet0 (Np := 1) (Nb := 2) le_rfl le_rfl
    let Φ₀ := fciGroundState0 (Np := 1) (Nb := 2) (by omega)
    let V := erratumIntegrals2
    fockInner ψT (fockTwoBody V ψT) - fockInner Φ₀ (fockTwoBody V Φ₀) = (1 : ℂ) ∧
      (V.antisym 0 0 0 0 - V 1 1 0 0 - V 0 0 0 0 - V 1 0 0 1 : ℝ) = -1 := by
  intro ψT Φ₀ V
  have hT := fockInner_fciTriplet0_fockTwoBody (Np := 1) (Nb := 2) le_rfl le_rfl V
  have hsub := fockInner_fciExcitedAlpha0_fockTwoBody_sub_groundState0 (Np := 1) (Nb := 2)
    le_rfl le_rfl V
  have h00 : (⟨1 - 1, by omega⟩ : Fin 2) = 0 := rfl
  have h11 : (⟨1, Nat.one_lt_two⟩ : Fin 2) = 1 := rfl
  rw [h00, h11] at hT hsub
  have hV0 : V 0 1 1 0 = 0 := by simp [V]
  refine ⟨?_, by norm_num [V]⟩
  dsimp [ψT, Φ₀]; rw [hT, sub_right_comm, hsub, hV0]
  simp [occBelow_def, V]

end Papers.arxiv_2506_16420
