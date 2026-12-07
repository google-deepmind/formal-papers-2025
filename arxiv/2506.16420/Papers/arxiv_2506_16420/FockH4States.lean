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
public import Papers.arxiv_2506_16420.FockExcitation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eight Lowest Non-Interacting H4 FCI Eigenstates (Section 5.2)

Formalizes the eight lowest-lying non-interacting FCI eigenstates `\Psi_0^{\mathrm{FCI}}(0), \dots,
\Psi_7^{\mathrm{FCI}}(0)` for the minimal-basis H4 (`N_p = 2, N_b = 4`) model, their wedge-product
representations, pairwise orthonormality, exact `\widehat{S}^2` and `\Pi` eigenvalues, zero-order
energies, degeneracies, strict ordering with a concrete non-vacuity witness satisfying `(H)`, and
the CP2 superposition identity (`arXiv:2506.16420v2`, Section 5.2, lines 968–977 and 982) under
standard Lean axioms.

## Source correspondence & errata

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 5.2
  (lines 968–977 and 982). Source discrepancies: none.
-/
public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex

/-! ### 1. Private Helpers for Spin-Flip Actions, Pair Eigenstates, and Wedge Products -/

private theorem inv_sqrt_two_mul_self :
    starRingEnd ℂ (1 / Real.sqrt 2 : ℂ) * (1 / Real.sqrt 2 : ℂ) = (1 / 2 : ℂ) := by
  have hc : (1 / Real.sqrt 2 : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
    Real.mul_self_sqrt (by norm_num)]; push_cast; ring

private theorem fockInner_neg_left {Nb : ℕ} (x y : FermionFockSpace Nb) :
    fockInner (-x) y = -fockInner x y := by rw [← neg_one_smul ℂ x, fockInner_smul_left]; simp

private theorem fockInner_neg_right {Nb : ℕ} (x y : FermionFockSpace Nb) :
    fockInner x (-y) = -fockInner x y := by rw [← neg_one_smul ℂ y, fockInner_smul_right]; simp

private theorem mem_toLex_ext {Nb : ℕ} {s t : Finset (SpinOrbital Nb)}
    (h : ∀ (k : Fin Nb) (τ : Bool), toLex (k, τ) ∈ s ↔ toLex (k, τ) ∈ t) : s = t :=
  Finset.ext fun p ↦ let ⟨⟨k, τ⟩, e⟩ := toLex.surjective p; e ▸ h k τ

private theorem spinFlip_slaterDet {Nb : ℕ} (p : Fin Nb) (σ σ' : Bool) (hσ : σ' = !σ)
    (s : Finset (SpinOrbital Nb)) :
    fermionCreate (toLex (p, σ)) (fermionAnnihilate (toLex (p, σ')) (slaterDet s)) =
      if toLex (p, σ') ∈ s ∧ toLex (p, σ) ∉ s then
        slaterDet (insert (toLex (p, σ)) (s.erase (toLex (p, σ')))) else 0 := by
  subst hσ; by_cases hm : toLex (p, !σ) ∈ s
  · by_cases hnm : toLex (p, σ) ∉ s
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hm, hnm⟩ h),
        fermionCreate_fermionAnnihilate_slaterDet_of_not_mem_of_mem hnm hm]
      have h1 : s.filter (· < toLex (p, !σ)) = s.filter fun q ↦ (ofLex q).1 < p :=
        mem_toLex_ext fun k τ ↦ by
          simp only [Finset.mem_filter, Prod.Lex.lt_iff, ofLex_toLex]
          exact ⟨fun ⟨hk, h⟩ ↦ ⟨hk, h.elim id fun ⟨rfl, _⟩ ↦ by cases σ <;> cases τ <;> simp_all⟩,
            fun ⟨hk, h⟩ ↦ ⟨hk, Or.inl h⟩⟩
      have h2 : (s.erase (toLex (p, !σ))).filter (· < toLex (p, σ)) =
          s.filter fun q ↦ (ofLex q).1 < p := mem_toLex_ext fun k τ ↦ by
        simp only [Finset.mem_filter, Finset.mem_erase, Prod.Lex.lt_iff, ofLex_toLex]
        exact ⟨fun ⟨⟨_, hk⟩, h⟩ ↦ ⟨hk, h.elim id fun ⟨rfl, _⟩ ↦ by
            cases σ <;> cases τ <;> simp_all⟩,
          fun ⟨hk, h⟩ ↦ ⟨⟨fun e ↦ h.ne (congrArg Prod.fst (toLex.injective e)), hk⟩, Or.inl h⟩⟩
      rw [h1, h2, ← two_mul, pow_mul]; norm_num
    · have hp' : toLex (p, σ) ∈ s.erase (toLex (p, !σ)) := Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congrArg Prod.snd (toLex.injective h); cases σ <;> simp at this,
          not_not.mp hnm⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnm), fermionAnnihilate_slaterDet,
        ite_eq_left_iff.mpr (fun h ↦ absurd hm h), map_smul, fermionCreate_slaterDet,
        ite_eq_left_iff.mpr (fun h ↦ absurd hp' h), smul_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hm), fermionAnnihilate_slaterDet,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hm), map_zero]

private theorem card_sdiff_eq_one {A B : SubsetNp 2 4} (h : (A.1 ∩ B.1).card = 1) :
    ∃ a : Fin 4, ∀ p : Fin 4, p ∈ A.1 ∧ p ∉ B.1 ↔ p = a := by
  have h1 : (A.1 \ B.1).card = 1 := by
    have := Finset.card_inter_add_card_sdiff A.1 B.1; rw [A.2, h] at this; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
  exact ⟨a, fun p ↦ by rw [← Finset.mem_sdiff, ha, Finset.mem_singleton]⟩

private def h4TripletSet (A B : Finset (Fin 4)) : Finset (SpinOrbital 4) :=
  ((A ∪ B).image fun i ↦ toLex (i, false)) ∪ ((A ∩ B).image fun i ↦ toLex (i, true))

private theorem mem_h4TripletSet (A B : Finset (Fin 4)) (k : Fin 4) (τ : Bool) :
    toLex (k, τ) ∈ h4TripletSet A B ↔ Bool.rec (k ∈ A ∨ k ∈ B) (k ∈ A ∧ k ∈ B) τ := by
  cases τ <;> simp [h4TripletSet, toLex.injective.eq_iff, Prod.ext_iff]

private theorem fockSpinPlus_pair_one {A B : SubsetNp 2 4} (hcard : (A.1 ∩ B.1).card = 1) :
    fockSpinPlus (configDet (A, B)) = slaterDet (h4TripletSet A.1 B.1) := by
  obtain ⟨b, hb_iff⟩ := card_sdiff_eq_one (Finset.inter_comm A.1 B.1 ▸ hcard)
  rw [fockSpinPlus_def, configDet_def, LinearMap.sum_apply, Fintype.sum_eq_single b]
  · rw [LinearMap.comp_apply, spinFlip_slaterDet b false true rfl, ite_eq_left_iff.mpr fun h ↦
      absurd ⟨(mem_configSpinSet (A, B) b true).mpr ((hb_iff b).mpr rfl).1,
        by simpa using ((hb_iff b).mpr rfl).2⟩ h]
    congr 1; refine mem_toLex_ext fun k τ ↦ ?_
    have := hb_iff k; have := (hb_iff b).mpr rfl
    cases τ <;> simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_false_eq_true,
      true_and, mem_configSpinSet, mem_h4TripletSet, toLex.injective.eq_iff, Prod.ext_iff,
      Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, false_or] <;>
      rcases eq_or_ne k b with rfl | _ <;> tauto
  · intro p hp; rw [LinearMap.comp_apply, spinFlip_slaterDet p false true rfl]
    exact ite_eq_right fun ⟨h1, h2⟩ ↦ hp ((hb_iff p).mp ⟨by simpa using h1, by simpa using h2⟩)

private theorem fockSpinMinus_pair {A B : SubsetNp 2 4} (hcard : (A.1 ∩ B.1).card = 1) :
    fockSpinMinus (slaterDet (h4TripletSet A.1 B.1)) = configDet (A, B) + configDet (B, A) := by
  obtain ⟨a, ha_iff⟩ := card_sdiff_eq_one hcard
  obtain ⟨b, hb_iff⟩ := card_sdiff_eq_one (Finset.inter_comm A.1 B.1 ▸ hcard)
  have hab : a ≠ b := fun h ↦ ((hb_iff b).mpr rfl).2 (h ▸ ((ha_iff a).mpr rfl).1)
  have hminus : ∀ {X Y : SubsetNp 2 4} {q : Fin 4}, (∀ p, p ∈ Y.1 ∧ p ∉ X.1 ↔ p = q) →
      (∀ k, (k ∈ X.1 ∨ k ∈ Y.1 ↔ k ∈ A.1 ∨ k ∈ B.1) ∧
        (k ∈ X.1 ∧ k ∈ Y.1 ↔ k ∈ A.1 ∧ k ∈ B.1)) →
      insert (toLex (q, true)) ((h4TripletSet A.1 B.1).erase (toLex (q, false))) =
        configSpinSet (X, Y) := fun {X Y q} hq hXY ↦ mem_toLex_ext fun k τ ↦ by
    have := hq k; have := (hq q).mpr rfl; have := hXY k
    cases τ <;> simp only [Finset.mem_insert, Finset.mem_erase, ne_eq, not_false_eq_true,
      true_and, mem_h4TripletSet, mem_configSpinSet, toLex.injective.eq_iff, Prod.ext_iff,
      Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, false_or] <;>
      rcases eq_or_ne k q with rfl | _ <;> tauto
  have hm : ∀ p : Fin 4, (fermionCreate (toLex (p, true)) ∘ₗ
      fermionAnnihilate (toLex (p, false))) (slaterDet (h4TripletSet A.1 B.1)) =
      (if p = b then configDet (A, B) else 0) + (if p = a then configDet (B, A) else 0) := by
    intro p; rw [LinearMap.comp_apply, spinFlip_slaterDet p true false rfl]
    have hmem : (toLex (p, false) ∈ h4TripletSet A.1 B.1 ∧
        toLex (p, true) ∉ h4TripletSet A.1 B.1) ↔ (p = b ∨ p = a) := by
      rw [mem_h4TripletSet, mem_h4TripletSet]; have := ha_iff p; have := hb_iff p; dsimp only; tauto
    by_cases hpb : p = b
    · subst hpb; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hmem.mpr (Or.inl rfl)) h),
        ite_eq_left rfl, ite_eq_right hab.symm, add_zero, configDet_def,
        hminus hb_iff fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩]
    · by_cases hpa : p = a
      · subst hpa; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hmem.mpr (Or.inr rfl)) h),
          ite_eq_right hpb, ite_eq_left rfl, zero_add, configDet_def,
          hminus ha_iff fun _ ↦ ⟨or_comm, and_comm⟩]
      · rw [ite_eq_right hpb, ite_eq_right hpa, add_zero]
        exact ite_eq_right fun h ↦ by rcases hmem.mp h with rfl | rfl <;> contradiction
  rw [fockSpinMinus_def, LinearMap.sum_apply]; simp_rw [hm, Finset.sum_add_distrib]; simp

private def h4Pair (A B : SubsetNp 2 4) (s : ℂ) : FermionFockSpace 4 :=
  (1 / Real.sqrt 2 : ℂ) • (configDet (A, B) + s • configDet (B, A))

private theorem h4Pair_eigen {A B : SubsetNp 2 4} (hcard : (A.1 ∩ B.1).card = 1) (ε₀ : Fin 4 → ℝ) :
    fockParity 2 (h4Pair A B (-1)) = h4Pair A B (-1) ∧ fockParity 2 (h4Pair A B 1) = -h4Pair A B 1 ∧
    fockSpinSq (h4Pair A B (-1)) = 0 ∧ fockSpinSq (h4Pair A B 1) = (2 : ℂ) • h4Pair A B 1 ∧
    fockOneBody ε₀ (h4Pair A B (-1)) =
      ((∑ p ∈ A.1, ε₀ p + ∑ p ∈ B.1, ε₀ p : ℝ) : ℂ) • h4Pair A B (-1) ∧
    fockOneBody ε₀ (h4Pair A B 1) =
      ((∑ p ∈ A.1, ε₀ p + ∑ p ∈ B.1, ε₀ p : ℝ) : ℂ) • h4Pair A B 1 := by
  have hp1 : fockParity 2 (configDet (A, B)) = -configDet (B, A) := by
    rw [fockParity_configDet, hcard, swapConfig_def]; norm_num
  have hp2 : fockParity 2 (configDet (B, A)) = -configDet (A, B) := by
    rw [fockParity_configDet, Finset.inter_comm, hcard, swapConfig_def]; norm_num
  have hz : ∀ s : ℂ, fockSpinZ (h4Pair A B s) = 0 := fun s ↦ by
    dsimp [h4Pair]; simp [fockSpinZ_configDet]
  have hs1 := fockSpinPlus_pair_one hcard
  have hs2 : fockSpinPlus (configDet (B, A)) = slaterDet (h4TripletSet A.1 B.1) := by
    rw [fockSpinPlus_pair_one (Finset.inter_comm A.1 B.1 ▸ hcard)]
    simp only [h4TripletSet, Finset.union_comm, Finset.inter_comm]
  have hone : ∀ s : ℂ, fockOneBody ε₀ (h4Pair A B s) =
      ((∑ p ∈ A.1, ε₀ p + ∑ p ∈ B.1, ε₀ p : ℝ) : ℂ) • h4Pair A B s := fun s ↦ by
    set E : ℂ := ((∑ p ∈ A.1, ε₀ p + ∑ p ∈ B.1, ε₀ p : ℝ) : ℂ)
    have h1 : fockOneBody ε₀ (configDet (A, B)) = E • configDet (A, B) := by
      rw [fockOneBody_configDet]
    have h2 : fockOneBody ε₀ (configDet (B, A)) = E • configDet (B, A) := by
      rw [fockOneBody_configDet]; dsimp only; rw [add_comm (∑ p ∈ B.1, ε₀ p)]
    dsimp [h4Pair]; rw [map_smul, map_add, map_smul, h1, h2, smul_comm s E, ← smul_add, smul_comm]
  refine ⟨?_, ?_, ?_, ?_, hone (-1), hone 1⟩
  · dsimp [h4Pair]; rw [map_smul, map_add, map_smul, hp1, hp2, neg_one_smul, neg_neg,
      add_comm (-configDet (B, A)), ← neg_one_smul ℂ (configDet (B, A))]
  · dsimp [h4Pair]; rw [map_smul, map_add, one_smul, hp1, hp2, add_comm, ← neg_add, smul_neg]
  · have hsp : fockSpinPlus (h4Pair A B (-1)) = 0 := by simp [h4Pair, hs1, hs2]
    simp [fockSpinSq_def, hz (-1), hsp]
  · simp only [fockSpinSq_def, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      hz 1, zero_add, add_zero]
    have hsp : fockSpinPlus (h4Pair A B 1) =
        (2 : ℂ) • ((1 / Real.sqrt 2 : ℂ) • slaterDet (h4TripletSet A.1 B.1)) := by
      dsimp [h4Pair]; rw [map_smul, map_add, one_smul, hs1, hs2, ← two_smul ℂ,
        smul_comm (1 / Real.sqrt 2 : ℂ)]
    rw [hsp, map_smul, map_smul, fockSpinMinus_pair hcard]; dsimp [h4Pair]; rw [one_smul, smul_comm]

private theorem fockWedgeProd_swap_mid {Nb : ℕ} (a b c d : SpinOrbital Nb) :
    fockWedgeProd [a, b, c, d] = -fockWedgeProd [a, c, b, d] := by
  have h : ∀ (p : SpinOrbital Nb) (l : List (SpinOrbital Nb)),
      fockWedgeProd (p :: l) = fermionCreate p (fockWedgeProd l) := fun _ _ ↦ by
    rw [fockWedgeProd_def, fockWedgeProd_def, fermionCreate_apply, List.map_cons, List.prod_cons]
  rw [h a, h b, h c, eq_neg_of_add_eq_zero_left (fermionCreate_anticomm b c _), map_neg, ← h b,
    ← h c, ← h a]

private theorem configDet_eq_fockWedgeProd {Np : ℕ} (c : SzZeroConfig Np 4)
    (l : List (SpinOrbital 4)) (hl : l.Pairwise (· < ·))
    (hm : ∀ k τ, toLex (k, τ) ∈ l ↔ Bool.rec (k ∈ c.1.1) (k ∈ c.2.1) τ) :
    configDet c = fockWedgeProd l := by
  rw [configDet_def, slaterDet_eq_fockWedgeProd_sort]; congr 1
  refine List.Perm.eq_of_pairwise' ((configSpinSet c).pairwise_sort (· ≤ ·)) (hl.imp le_of_lt) ?_
  refine (List.perm_ext_iff_of_nodup ((configSpinSet c).sort_nodup (· ≤ ·)) hl.nodup).mpr fun p ↦ ?_
  obtain ⟨⟨k, τ⟩, rfl⟩ := toLex.surjective p; rw [Finset.mem_sort, mem_configSpinSet, hm]

/-! ### 2. Eight Lowest Non-Interacting H4 FCI Eigenstates -/

/-- Doubly excited H4 configuration `({0, 2}, {0, 2})` (`|1\alpha 1\beta 3\alpha 3\beta\rangle`). -/
def h4DoubleConfig : SzZeroConfig 2 4 := (⟨{0, 2}, by decide⟩, ⟨{0, 2}, by decide⟩)
theorem h4DoubleConfig_def : h4DoubleConfig = (⟨{0, 2}, by decide⟩, ⟨{0, 2}, by decide⟩) := by rfl

/-- Non-interacting H4 ground state `\Psi_0^{\mathrm{FCI}}(0)`. -/
def h4State0 : FermionFockSpace 4 := fciGroundState0 (Np := 2) (Nb := 4) (by omega)
/-- Non-interacting H4 `2 \to 3` singlet `\Psi_1^{\mathrm{FCI}}(0)`. -/
def h4State1 : FermionFockSpace 4 := fciSinglet0 (Np := 2) (Nb := 4) (by omega) (by omega)
/-- Non-interacting H4 `2 \to 3` triplet `\Psi_2^{\mathrm{FCI}}(0)`. -/
def h4State2 : FermionFockSpace 4 := fciTriplet0 (Np := 2) (Nb := 4) (by omega) (by omega)
/-- Non-interacting H4 `2^2 \to 3^2` doubly excited singlet `\Psi_3^{\mathrm{FCI}}(0)`. -/
def h4State3 : FermionFockSpace 4 := configDet h4DoubleConfig
/-- Non-interacting H4 `1 \to 3` singlet `\Psi_4^{\mathrm{FCI}}(0)`. -/
def h4State4 : FermionFockSpace 4 := (1 / Real.sqrt 2 : ℂ) •
  (configDet (Np := 2) (⟨{0, 1}, by decide⟩, ⟨{1, 2}, by decide⟩) -
    configDet (Np := 2) (⟨{1, 2}, by decide⟩, ⟨{0, 1}, by decide⟩))
/-- Non-interacting H4 `1 \to 3` triplet `\Psi_5^{\mathrm{FCI}}(0)`. -/
def h4State5 : FermionFockSpace 4 := (1 / Real.sqrt 2 : ℂ) •
  (configDet (Np := 2) (⟨{0, 1}, by decide⟩, ⟨{1, 2}, by decide⟩) +
    configDet (Np := 2) (⟨{1, 2}, by decide⟩, ⟨{0, 1}, by decide⟩))
/-- Non-interacting H4 `2 \to 4` singlet `\Psi_6^{\mathrm{FCI}}(0)`. -/
def h4State6 : FermionFockSpace 4 := (1 / Real.sqrt 2 : ℂ) •
  (configDet (Np := 2) (⟨{0, 1}, by decide⟩, ⟨{0, 3}, by decide⟩) -
    configDet (Np := 2) (⟨{0, 3}, by decide⟩, ⟨{0, 1}, by decide⟩))
/-- Non-interacting H4 `2 \to 4` triplet `\Psi_7^{\mathrm{FCI}}(0)`. -/
def h4State7 : FermionFockSpace 4 := (1 / Real.sqrt 2 : ℂ) •
  (configDet (Np := 2) (⟨{0, 1}, by decide⟩, ⟨{0, 3}, by decide⟩) +
    configDet (Np := 2) (⟨{0, 3}, by decide⟩, ⟨{0, 1}, by decide⟩))

theorem h4State0_def : h4State0 = fciGroundState0 (Np := 2) (Nb := 4) (by omega) := by rfl
theorem h4State1_def : h4State1 = fciSinglet0 (Np := 2) (Nb := 4) (by omega) (by omega) := by rfl
theorem h4State2_def : h4State2 = fciTriplet0 (Np := 2) (Nb := 4) (by omega) (by omega) := by rfl
theorem h4State3_def : h4State3 = configDet h4DoubleConfig := by rfl
theorem h4State4_def : h4State4 = (1 / Real.sqrt 2 : ℂ) •
  (configDet (Np := 2) (⟨{0, 1}, by decide⟩, ⟨{1, 2}, by decide⟩) -
    configDet (Np := 2) (⟨{1, 2}, by decide⟩, ⟨{0, 1}, by decide⟩)) := by rfl
theorem h4State5_def : h4State5 = (1 / Real.sqrt 2 : ℂ) •
  (configDet (Np := 2) (⟨{0, 1}, by decide⟩, ⟨{1, 2}, by decide⟩) +
    configDet (Np := 2) (⟨{1, 2}, by decide⟩, ⟨{0, 1}, by decide⟩)) := by rfl
theorem h4State6_def : h4State6 = (1 / Real.sqrt 2 : ℂ) •
  (configDet (Np := 2) (⟨{0, 1}, by decide⟩, ⟨{0, 3}, by decide⟩) -
    configDet (Np := 2) (⟨{0, 3}, by decide⟩, ⟨{0, 1}, by decide⟩)) := by rfl
theorem h4State7_def : h4State7 = (1 / Real.sqrt 2 : ℂ) •
  (configDet (Np := 2) (⟨{0, 1}, by decide⟩, ⟨{0, 3}, by decide⟩) +
    configDet (Np := 2) (⟨{0, 3}, by decide⟩, ⟨{0, 1}, by decide⟩)) := by rfl

/-- Indexed family `(\Psi_k^{\mathrm{FCI}}(0))_{0 \le k \le 7}` of the eight H4 FCI states. -/
def h4EightStates : Fin 8 → FermionFockSpace 4
  | 0 => h4State0 | 1 => h4State1 | 2 => h4State2 | 3 => h4State3
  | 4 => h4State4 | 5 => h4State5 | 6 => h4State6 | 7 => h4State7

theorem h4EightStates_def (k : Fin 8) : h4EightStates k = match k with
    | 0 => h4State0 | 1 => h4State1 | 2 => h4State2 | 3 => h4State3
    | 4 => h4State4 | 5 => h4State5 | 6 => h4State6 | 7 => h4State7 := by rfl

private def h4Sub : Fin 4 → SubsetNp 2 4
  | 0 => ⟨{0, 1}, by decide⟩ | 1 => ⟨{0, 2}, by decide⟩
  | 2 => ⟨{1, 2}, by decide⟩ | 3 => ⟨{0, 3}, by decide⟩

private theorem h4Sub_inj : Function.Injective h4Sub := by
  intro i j h; fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd (congrArg Subtype.val h) (by decide)

private theorem h4State_repr :
    h4State0 = configDet (h4Sub 0, h4Sub 0) ∧ h4State1 = h4Pair (h4Sub 0) (h4Sub 1) (-1) ∧
    h4State2 = -h4Pair (h4Sub 0) (h4Sub 1) 1 ∧ h4State3 = configDet (h4Sub 1, h4Sub 1) ∧
    h4State4 = h4Pair (h4Sub 0) (h4Sub 2) (-1) ∧ h4State5 = h4Pair (h4Sub 0) (h4Sub 2) 1 ∧
    h4State6 = h4Pair (h4Sub 0) (h4Sub 3) (-1) ∧ h4State7 = h4Pair (h4Sub 0) (h4Sub 3) 1 := by
  have hocc : occBelow 2 4 = (h4Sub 0).1 :=
    Finset.ext fun x ↦ by fin_cases x <;> simp [occBelow_def, h4Sub]
  have ha : alphaHLConfig (Np := 2) (Nb := 4) (by omega) (by omega) = (h4Sub 1, h4Sub 0) := by
    rw [alphaHLConfig_def]
    exact Prod.ext (Subtype.ext (Finset.ext fun x ↦ by fin_cases x <;> simp [occBelow_def, h4Sub]))
      (Subtype.ext hocc)
  have hb : betaHLConfig (Np := 2) (Nb := 4) (by omega) (by omega) = (h4Sub 0, h4Sub 1) := by
    rw [betaHLConfig_def, ha, swapConfig_def]
  refine ⟨?_, ?_, ?_, rfl, by simp [h4Pair, h4State4_def, h4Sub, sub_eq_add_neg],
    by simp [h4Pair, h4State5_def, h4Sub], by simp [h4Pair, h4State6_def, h4Sub, sub_eq_add_neg],
    by simp [h4Pair, h4State7_def, h4Sub]⟩
  · rw [h4State0_def, fciGroundState0_def, gsConfig_def]; congr 1
    exact Prod.ext (Subtype.ext hocc) (Subtype.ext hocc)
  · rw [h4State1_def, fciSinglet0_def, fciExcitedAlpha0_eq_neg_configDet,
      fciExcitedBeta0_eq_configDet, ha, hb, neg_add_eq_sub]
    dsimp [h4Pair]; rw [neg_one_smul, sub_eq_add_neg]
  · rw [h4State2_def, fciTriplet0_def, fciExcitedAlpha0_eq_neg_configDet,
      fciExcitedBeta0_eq_configDet, ha, hb]; dsimp [h4Pair]
    rw [one_smul, show -configDet (h4Sub 1, h4Sub 0) - configDet (h4Sub 0, h4Sub 1) =
      -(configDet (h4Sub 0, h4Sub 1) + configDet (h4Sub 1, h4Sub 0)) by abel, smul_neg]

private theorem h4Line974_wedges :
    fockWedgeProd [toLex (0, false), toLex (1, true), toLex (1, false), toLex (2, true)] =
      -configDet (h4Sub 0, h4Sub 2) ∧
    fockWedgeProd [toLex (0, true), toLex (1, true), toLex (1, false), toLex (2, false)] =
      -configDet (h4Sub 2, h4Sub 0) :=
  ⟨by rw [fockWedgeProd_swap_mid, ← configDet_eq_fockWedgeProd (h4Sub 0, h4Sub 2) _ (by decide)
      (fun k τ ↦ by fin_cases k <;> cases τ <;> decide)],
   by rw [fockWedgeProd_swap_mid, ← configDet_eq_fockWedgeProd (h4Sub 2, h4Sub 0) _ (by decide)
      (fun k τ ↦ by fin_cases k <;> cases τ <;> decide)]⟩

/-- Wedge-product representation of `\Psi_4^{\mathrm{FCI}}(0)` (`LR_Kahler_v2.tex` line 974). -/
theorem h4State4_eq_wedge : h4State4 = -(1 / Real.sqrt 2 : ℂ) •
    (fockWedgeProd [toLex (0, false), toLex (1, true), toLex (1, false), toLex (2, true)] -
      fockWedgeProd [toLex (0, true), toLex (1, true), toLex (1, false), toLex (2, false)]) := by
  rw [h4State_repr.2.2.2.2.1, h4Line974_wedges.1, h4Line974_wedges.2, neg_smul, ← smul_neg]
  dsimp [h4Pair]; rw [neg_one_smul]; congr 1; abel

/-- Wedge-product representation of `\Psi_5^{\mathrm{FCI}}(0)` (`LR_Kahler_v2.tex` line 974). -/
theorem h4State5_eq_wedge : h4State5 = -(1 / Real.sqrt 2 : ℂ) •
    (fockWedgeProd [toLex (0, false), toLex (1, true), toLex (1, false), toLex (2, true)] +
      fockWedgeProd [toLex (0, true), toLex (1, true), toLex (1, false), toLex (2, false)]) := by
  rw [h4State_repr.2.2.2.2.2.1, h4Line974_wedges.1, h4Line974_wedges.2, ← neg_add, smul_neg,
    neg_smul, neg_neg]; dsimp [h4Pair]; rw [one_smul]

/-! ### 3. Orthonormality, Spin / Parity Eigenvalues, and Line 982 Superposition -/

private theorem fockInner_h4Pair_eq {k₁ k₂ : Fin 4} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (s₁ s₂ : ℂ) :
    fockInner (h4Pair (h4Sub 0) (h4Sub k₁) s₁) (h4Pair (h4Sub 0) (h4Sub k₂) s₂) =
      if k₁ = k₂ then (1 / 2 : ℂ) * (1 + starRingEnd ℂ s₁ * s₂) else 0 := by
  dsimp [h4Pair]
  rw [fockInner_smul_left, fockInner_smul_right, ← mul_assoc, inv_sqrt_two_mul_self,
    fockInner_add_left, fockInner_add_right, fockInner_add_right, fockInner_smul_left,
    fockInner_smul_left, fockInner_smul_right, fockInner_smul_right, fockInner_configDet,
    fockInner_configDet, fockInner_configDet, fockInner_configDet]
  have h12 : (h4Sub 0, h4Sub k₁) ≠ (h4Sub k₂, h4Sub 0) := fun h ↦
    hk₂ (h4Sub_inj (Prod.ext_iff.mp h).1).symm
  have h21 : (h4Sub k₁, h4Sub 0) ≠ (h4Sub 0, h4Sub k₂) := fun h ↦
    hk₁ (h4Sub_inj (Prod.ext_iff.mp h).1)
  have h11 : ((h4Sub 0, h4Sub k₁) = (h4Sub 0, h4Sub k₂)) ↔ k₁ = k₂ :=
    ⟨fun h ↦ h4Sub_inj (Prod.ext_iff.mp h).2, fun h ↦ h ▸ rfl⟩
  have h22 : ((h4Sub k₁, h4Sub 0) = (h4Sub k₂, h4Sub 0)) ↔ k₁ = k₂ :=
    ⟨fun h ↦ h4Sub_inj (Prod.ext_iff.mp h).1, fun h ↦ h ▸ rfl⟩
  simp only [h12, h21, h11, h22, ↓reduceIte]; split_ifs <;> ring

private theorem fockInner_diag_h4Pair (d : Fin 4) {k : Fin 4} (hk : k ≠ 0) (s : ℂ) :
    fockInner (configDet (h4Sub d, h4Sub d)) (h4Pair (h4Sub 0) (h4Sub k) s) = 0 := by
  have h1 : (h4Sub d, h4Sub d) ≠ (h4Sub 0, h4Sub k) := fun h ↦
    hk (h4Sub_inj ((Prod.ext_iff.mp h).1.symm.trans (Prod.ext_iff.mp h).2)).symm
  have h2 : (h4Sub d, h4Sub d) ≠ (h4Sub k, h4Sub 0) := fun h ↦
    hk (h4Sub_inj ((Prod.ext_iff.mp h).2.symm.trans (Prod.ext_iff.mp h).1)).symm
  dsimp [h4Pair]; simp [fockInner_smul_right, fockInner_add_right, fockInner_configDet, h1, h2]

private theorem fockInner_h4Pair_diag {k : Fin 4} (hk : k ≠ 0) (s : ℂ) (d : Fin 4) :
    fockInner (h4Pair (h4Sub 0) (h4Sub k) s) (configDet (h4Sub d, h4Sub d)) = 0 := by
  rw [← fockInner_conj_symm, fockInner_diag_h4Pair d hk s, map_zero]

/-- Pairwise orthonormality of the eight lowest non-interacting H4 FCI states. -/
@[simp]
theorem fockInner_h4EightStates (i j : Fin 8) :
    fockInner (h4EightStates i) (h4EightStates j) = if i = j then 1 else 0 := by
  rcases h4State_repr with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  fin_cases i <;> fin_cases j <;>
    simp only [h4EightStates_def, h0, h1, h2, h3, h4, h5, h6, h7,
      fockInner_neg_left, fockInner_neg_right, fockInner_configDet, fockInner_diag_h4Pair,
      fockInner_h4Pair_diag, fockInner_h4Pair_eq, ne_eq, Fin.isValue, Fin.reduceEq,
      not_false_eq_true, Prod.mk.injEq, h4Sub_inj.eq_iff] <;> norm_num

/-- Exact `\widehat{S}^2` eigenvalues: `0` on `{0,1,3,4,6}` and `2` on `{2,5,7}`. -/
theorem fockSpinSq_h4EightStates (i : Fin 8) :
    fockSpinSq (h4EightStates i) =
      if i = 2 ∨ i = 5 ∨ i = 7 then (2 : ℂ) • h4EightStates i else 0 := by
  have h12 : ((h4Sub 0).1 ∩ (h4Sub 2).1).card = 1 := by decide
  have h03 : ((h4Sub 0).1 ∩ (h4Sub 3).1).card = 1 := by decide
  have h3 : fockSpinSq h4State3 = 0 := by
    have hp : fockSpinPlus h4State3 = 0 := by
      rw [h4State3_def, configDet_def, fockSpinPlus_def, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [LinearMap.comp_apply, spinFlip_slaterDet p false true rfl,
        ite_eq_right_iff.mpr fun ⟨ha, hb⟩ ↦ absurd (by simpa [h4DoubleConfig_def] using ha) hb]
    rw [fockSpinSq_def, LinearMap.add_apply, LinearMap.comp_apply, hp, map_zero, zero_add]
    simp [h4State3_def, fockSpinZ_configDet]
  rcases h4State_repr with ⟨_, _, _, _, h4, h5, h6, h7⟩
  fin_cases i <;> simp only [h4EightStates_def] <;>
    first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
  · exact fockSpinSq_fciGroundState0 _
  · exact fockSpinSq_fciSinglet0 _ _
  · exact fockSpinSq_fciTriplet0 _ _
  · exact h3
  · rw [h4]; exact (h4Pair_eigen h12 (fun _ ↦ 0)).2.2.1
  · rw [h5]; exact (h4Pair_eigen h12 (fun _ ↦ 0)).2.2.2.1
  · rw [h6]; exact (h4Pair_eigen h03 (fun _ ↦ 0)).2.2.1
  · rw [h7]; exact (h4Pair_eigen h03 (fun _ ↦ 0)).2.2.2.1

/-- Exact `\Pi` eigenvalues (`N_p = 2`): `+1` on `{0,1,3,4,6}` and `-1` on `{2,5,7}`. -/
theorem fockParity_h4EightStates (i : Fin 8) :
    fockParity 2 (h4EightStates i) =
      if i = 2 ∨ i = 5 ∨ i = 7 then -h4EightStates i else h4EightStates i := by
  have h12 : ((h4Sub 0).1 ∩ (h4Sub 2).1).card = 1 := by decide
  have h03 : ((h4Sub 0).1 ∩ (h4Sub 3).1).card = 1 := by decide
  have h3 : fockParity 2 h4State3 = h4State3 := by
    rw [h4State3_def, fockParity_configDet,
      show (h4DoubleConfig.1.1 ∩ h4DoubleConfig.2.1).card = 2 by rw [h4DoubleConfig_def]; decide,
      show swapConfig h4DoubleConfig = h4DoubleConfig by rw [swapConfig_def, h4DoubleConfig_def]]
    norm_num
  rcases h4State_repr with ⟨_, _, _, _, h4, h5, h6, h7⟩
  fin_cases i <;> simp only [h4EightStates_def] <;>
    first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
  · exact fockParity_fciGroundState0 _
  · exact fockParity_fciSinglet0 _ _
  · exact fockParity_fciTriplet0 _ _
  · exact h3
  · rw [h4]; exact (h4Pair_eigen h12 (fun _ ↦ 0)).1
  · rw [h5]; exact (h4Pair_eigen h12 (fun _ ↦ 0)).2.1
  · rw [h6]; exact (h4Pair_eigen h03 (fun _ ↦ 0)).1
  · rw [h7]; exact (h4Pair_eigen h03 (fun _ ↦ 0)).2.1

/-- Line 982 superposition squared overlaps (`|c_S|^2 = |c_T|^2 = 1/2`). -/
theorem normSq_fockInner_h4State1_2 :
    Complex.normSq (fockInner h4State1
      (fciExcitedAlpha0 (Np := 2) (Nb := 4) (by omega) (by omega))) = 1 / 2 ∧
    Complex.normSq (fockInner h4State2
      (fciExcitedAlpha0 (Np := 2) (Nb := 4) (by omega) (by omega))) = 1 / 2 ∧
    Complex.normSq (fockInner h4State1
      (fciExcitedBeta0 (Np := 2) (Nb := 4) (by omega) (by omega))) = 1 / 2 ∧
    Complex.normSq (fockInner h4State2
      (fciExcitedBeta0 (Np := 2) (Nb := 4) (by omega) (by omega))) = 1 / 2 :=
  normSq_fockInner_singlet_triplet_excitedAlpha_beta (Np := 2) (Nb := 4) (by omega) (by omega)

/-! ### 4. Zero-Order Energies, Degeneracy Pairs, Ordering, and Witness -/

/-- Zero-order eigenvalues `E_k^{(0)}` (`0 \le k \le 7`) of `\widehat{H}_0 = \widehat{h}`. -/
def h4Energy0 (ε₀ : Fin 4 → ℝ) : Fin 8 → ℝ
  | 0 => 2 * ε₀ 0 + 2 * ε₀ 1 | 1 => 2 * ε₀ 0 + ε₀ 1 + ε₀ 2 | 2 => 2 * ε₀ 0 + ε₀ 1 + ε₀ 2
  | 3 => 2 * ε₀ 0 + 2 * ε₀ 2 | 4 => ε₀ 0 + 2 * ε₀ 1 + ε₀ 2 | 5 => ε₀ 0 + 2 * ε₀ 1 + ε₀ 2
  | 6 => 2 * ε₀ 0 + ε₀ 1 + ε₀ 3 | 7 => 2 * ε₀ 0 + ε₀ 1 + ε₀ 3

theorem h4Energy0_def (ε₀ : Fin 4 → ℝ) (i : Fin 8) : h4Energy0 ε₀ i = match i with
    | 0 => 2 * ε₀ 0 + 2 * ε₀ 1 | 1 => 2 * ε₀ 0 + ε₀ 1 + ε₀ 2 | 2 => 2 * ε₀ 0 + ε₀ 1 + ε₀ 2
    | 3 => 2 * ε₀ 0 + 2 * ε₀ 2 | 4 => ε₀ 0 + 2 * ε₀ 1 + ε₀ 2 | 5 => ε₀ 0 + 2 * ε₀ 1 + ε₀ 2
    | 6 => 2 * ε₀ 0 + ε₀ 1 + ε₀ 3 | 7 => 2 * ε₀ 0 + ε₀ 1 + ε₀ 3 := by rfl

/-- Exact `\widehat{h}` eigenvalue equation `\widehat{h} \Psi_i^{\mathrm{FCI}}(0) =
E_i^{(0)} \Psi_i^{\mathrm{FCI}}(0)` for all eight states. -/
theorem fockOneBody_h4EightStates (ε₀ : Fin 4 → ℝ) (i : Fin 8) :
    fockOneBody ε₀ (h4EightStates i) = (h4Energy0 ε₀ i : ℂ) • h4EightStates i := by
  have h12 : ((h4Sub 0).1 ∩ (h4Sub 2).1).card = 1 := by decide
  have h03 : ((h4Sub 0).1 ∩ (h4Sub 3).1).card = 1 := by decide
  have hocc : (∑ k ∈ occBelow 2 4, ε₀ k) = ε₀ 0 + ε₀ 1 := by
    rw [occBelow_def, Finset.sum_filter, Fin.sum_univ_four]; simp
  have hs2 : (∑ p ∈ (h4Sub 0).1, ε₀ p) + ∑ p ∈ (h4Sub 2).1, ε₀ p = ε₀ 0 + 2 * ε₀ 1 + ε₀ 2 := by
    simp [h4Sub, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]; ring
  have hs3 : (∑ p ∈ (h4Sub 0).1, ε₀ p) + ∑ p ∈ (h4Sub 3).1, ε₀ p = 2 * ε₀ 0 + ε₀ 1 + ε₀ 3 := by
    simp [h4Sub, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3)]; ring
  rcases h4State_repr with ⟨_, _, _, _, h4, h5, h6, h7⟩
  fin_cases i <;> simp only [h4EightStates_def, h4Energy0_def]
  · simp [h4State0_def, fockOneBody_fciGroundState0, hocc]; ring_nf
  · simp only [h4State1_def, fciSinglet0_def, map_smul, map_add, fockOneBody_fciExcitedAlpha0,
      fockOneBody_fciExcitedBeta0, hocc]; rw [← smul_add, smul_comm]; congr 2; push_cast; ring
  · simp only [h4State2_def, fciTriplet0_def, map_smul, map_sub, fockOneBody_fciExcitedAlpha0,
      fockOneBody_fciExcitedBeta0, hocc]; rw [← smul_sub, smul_comm]; congr 2; push_cast; ring
  · simp only [h4State3_def, fockOneBody_configDet, h4DoubleConfig_def]
    congr 2; simp [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2)]; ring
  · rw [h4, (h4Pair_eigen h12 ε₀).2.2.2.2.1, hs2]
  · rw [h5, (h4Pair_eigen h12 ε₀).2.2.2.2.2, hs2]
  · rw [h6, (h4Pair_eigen h03 ε₀).2.2.2.2.1, hs3]
  · rw [h7, (h4Pair_eigen h03 ε₀).2.2.2.2.2, hs3]

/-- Exact zero-order degeneracy pairs `(1, 2)`, `(4, 5)`, and `(6, 7)`. -/
theorem h4Energy0_degeneracies (ε₀ : Fin 4 → ℝ) :
    h4Energy0 ε₀ 1 = h4Energy0 ε₀ 2 ∧ h4Energy0 ε₀ 4 = h4Energy0 ε₀ 5 ∧
    h4Energy0 ε₀ 6 = h4Energy0 ε₀ 7 := ⟨rfl, rfl, rfl⟩

/-- Strict zero-order energy ordering `E_0 < E_1 = E_2 < E_3 < E_4 = E_5 < E_6 = E_7`. -/
theorem h4Energy0_ordering {ε₀ : Fin 4 → ℝ} (hMono : StrictMono ε₀)
    (hgap1 : ε₀ 0 + ε₀ 2 < 2 * ε₀ 1) (hgap2 : ε₀ 1 + ε₀ 2 < ε₀ 0 + ε₀ 3) :
    h4Energy0 ε₀ 0 < h4Energy0 ε₀ 1 ∧ h4Energy0 ε₀ 1 = h4Energy0 ε₀ 2 ∧
    h4Energy0 ε₀ 2 < h4Energy0 ε₀ 3 ∧ h4Energy0 ε₀ 3 < h4Energy0 ε₀ 4 ∧
    h4Energy0 ε₀ 4 = h4Energy0 ε₀ 5 ∧ h4Energy0 ε₀ 5 < h4Energy0 ε₀ 6 ∧
    h4Energy0 ε₀ 6 = h4Energy0 ε₀ 7 := by
  have h12 : ε₀ 1 < ε₀ 2 := hMono (by decide)
  simp only [h4Energy0_def]
  exact ⟨by linarith, trivial, by linarith, by linarith, trivial, by linarith, trivial⟩

/-- Concrete non-vacuity orbital-energy witness `![-4, -2, -1, 5]` for `N_p = 2, N_b = 4`. -/
def h4WitnessEps : Fin 4 → ℝ := ![-4, -2, -1, 5]
theorem h4WitnessEps_def : h4WitnessEps = ![-4, -2, -1, 5] := by rfl

/-- `h4WitnessEps` satisfies Assumption `(H)` (`HasNonDegenerateOrbitalSums 2 4`). -/
theorem hasNonDegenerateOrbitalSums_h4WitnessEps :
    HasNonDegenerateOrbitalSums 2 4 h4WitnessEps := by
  let w : Fin 4 → ℤ := ![-4, -2, -1, 5]
  have hw : ∀ k : Fin 4, h4WitnessEps k = (w k : ℝ) := fun k ↦ by
    fin_cases k <;> simp [h4WitnessEps_def, w]
  have hmono : StrictMono w := by decide
  have hinj : ∀ s₁ s₂ : Finset (Fin 4), s₁.card = 2 → s₂.card = 2 →
      (∑ p ∈ s₁, w p) = (∑ p ∈ s₂, w p) → s₁ = s₂ := by decide
  refine (hasNonDegenerateOrbitalSums_iff 2 4 h4WitnessEps).mpr ⟨fun i j hij ↦ ?_,
    fun s₁ s₂ hs₁ hs₂ hsum ↦ ?_⟩
  · rw [hw i, hw j]; exact Int.cast_lt.mpr (hmono hij)
  · simp_rw [hw, ← Int.cast_sum] at hsum; exact hinj s₁ s₂ hs₁ hs₂ (Int.cast_injective hsum)

/-- Strict energy ordering `E_0 < E_1 = E_2 < E_3 < E_4 = E_5 < E_6 = E_7` on `h4WitnessEps`. -/
theorem h4Energy0_h4WitnessEps_ordering :
    h4Energy0 h4WitnessEps 0 < h4Energy0 h4WitnessEps 1 ∧
    h4Energy0 h4WitnessEps 1 = h4Energy0 h4WitnessEps 2 ∧
    h4Energy0 h4WitnessEps 2 < h4Energy0 h4WitnessEps 3 ∧
    h4Energy0 h4WitnessEps 3 < h4Energy0 h4WitnessEps 4 ∧
    h4Energy0 h4WitnessEps 4 = h4Energy0 h4WitnessEps 5 ∧
    h4Energy0 h4WitnessEps 5 < h4Energy0 h4WitnessEps 6 ∧
    h4Energy0 h4WitnessEps 6 = h4Energy0 h4WitnessEps 7 :=
  h4Energy0_ordering ((hasNonDegenerateOrbitalSums_iff 2 4 h4WitnessEps).mp
    hasNonDegenerateOrbitalSums_h4WitnessEps).1
    (by norm_num [h4WitnessEps_def]) (by norm_num [h4WitnessEps_def])

end Papers.arxiv_2506_16420
