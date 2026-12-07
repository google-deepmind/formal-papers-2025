module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Lin, "On the 1-leg Donaldson-Thomas
   $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex", arXiv:2512.24196, https://arxiv.org/abs/2512.24196.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24196.StaircaseTransfer
public import Papers.arxiv_2512_24196.VertexOperators
public import Papers.arxiv_2512_24196.MacMahonRatios
public import Papers.arxiv_2512_24196.DiagEvenProducts

/-!
# Stabilized Infinite Diagonal $E_\pm$ Operators (`arXiv:2512.24196v2`, Section 4.3)

Degreewise-stabilized infinite products $\prod_{i \ge 0} E_+(x q_0^i)$ and
$\prod_{i \ge 0} E_-(x q_0^i)$ acting on completed partition Fock space
`CompPartFock (MvPowerSeries σ ℚ)`, proved under standard Lean axioms.

These operators provide the algebraic foundation for the diagonal $E_\pm$-exchange laws
(Lemmas 4.24–4.29) and the $\mathbb{Z}_4$-vertex / $\mathfrak{RP}_-$ staircase relation
(Lemma 4.30) of Yijie Lin, *"On the 1-leg Donaldson-Thomas
$\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`).
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

section DiagInfE

variable {σ : Type*}

private lemma partKet_eq (R : Type*) [Semiring R] (lam : YoungDiagram) :
    partKet R lam = Finsupp.single lam 1 := by rfl

private lemma opEMinus_eq (R : Type*) [CommRing R] [Algebra ℚ R] (x : R) :
    opEMinus x = dualEnd (opEPlus x) := by rfl

private lemma compVacuum_eq (R : Type*) [CommRing R] :
    compVacuum R = compKet R ⊥ := by rfl

/-- Finite product $\prod_{i = 0}^{n - 1} E_+(x q_0^i)$ on `PartFock (MvPowerSeries σ ℚ)`. -/
noncomputable def diagEPlusProd (x q₀ : MvPowerSeries σ ℚ) :
    ℕ → PartEnd (MvPowerSeries σ ℚ)
  | 0 => 1
  | n + 1 => opEPlus (x * q₀ ^ n) * diagEPlusProd x q₀ n

@[simp] theorem diagEPlusProd_zero (x q₀ : MvPowerSeries σ ℚ) :
    diagEPlusProd x q₀ 0 = 1 := by rfl

theorem diagEPlusProd_succ (x q₀ : MvPowerSeries σ ℚ) (n : ℕ) :
    diagEPlusProd x q₀ (n + 1) = opEPlus (x * q₀ ^ n) * diagEPlusProd x q₀ n := by rfl

/-- Finite product $\prod_{i = 0}^{n - 1} E_-(x q_0^i)$ on `CompPartFock (MvPowerSeries σ ℚ)`. -/
noncomputable def diagEMinusProd (x q₀ : MvPowerSeries σ ℚ) :
    ℕ → CompEnd (MvPowerSeries σ ℚ)
  | 0 => 1
  | n + 1 => opEMinus (x * q₀ ^ n) * diagEMinusProd x q₀ n

@[simp] theorem diagEMinusProd_zero (x q₀ : MvPowerSeries σ ℚ) :
    diagEMinusProd x q₀ 0 = 1 := by rfl

theorem diagEMinusProd_succ (x q₀ : MvPowerSeries σ ℚ) (n : ℕ) :
    diagEMinusProd x q₀ (n + 1) = opEMinus (x * q₀ ^ n) * diagEMinusProd x q₀ n := by rfl

private lemma interlacedBy_self (lam : YoungDiagram) : lam.InterlacedBy lam :=
  YoungDiagram.interlacedBy_iff.mpr fun i ↦ ⟨lam.rowLen_anti i (i + 1) (Nat.le_succ i), le_rfl⟩

/-- `opEPlus` is lower-triangular with respect to diagram inclusion. -/
theorem opEPlus_le_mv (x : MvPowerSeries σ ℚ) (lam μ : YoungDiagram)
    (h : opEPlus x (partKet (MvPowerSeries σ ℚ) lam) μ ≠ 0) : μ ≤ lam := by
  classical
  rw [opEPlus_eq_gammaPlus_neg_mul_gammaPlus, mul_apply_eq_comp,
    gammaPlus_partKet, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨η, hη, hηne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hηne
  have h2 := right_ne_zero_of_mul hηne
  rw [gammaPlus_partKet_apply] at h2; split_ifs at h2 with hi
  · exact hi.le.trans (Finset.mem_filter.mp hη).2.le
  · exact absurd rfl h2

/-- Diagonal matrix entry of `opEPlus` is `1`. -/
theorem opEPlus_diag (x : MvPowerSeries σ ℚ) (lam : YoungDiagram) :
    opEPlus x (partKet (MvPowerSeries σ ℚ) lam) lam = 1 := by
  classical
  rw [opEPlus_eq_gammaPlus_neg_mul_gammaPlus, mul_apply_eq_comp,
    gammaPlus_partKet, map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single lam]
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, gammaPlus_partKet_apply,
      ite_eq_left (interlacedBy_self lam), Nat.sub_self, pow_zero, pow_zero, one_mul]
  · intro η hη hne
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, gammaPlus_partKet_apply]
    split_ifs with hi
    · exact absurd (le_antisymm (Finset.mem_filter.mp hη).2.le hi.le) hne
    · simp
  · intro hn; exact absurd (Finset.mem_filter.mpr ⟨YoungDiagram.mem_subdiagrams.mpr le_rfl,
      interlacedBy_self lam⟩) hn

private lemma coeff_opEPlus_pow_eq {x q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0)
    (i : ℕ) (lam μ : YoungDiagram) {d : σ →₀ ℕ} (hd : d.degree < i) :
    coeff d (opEPlus (x * q₀ ^ i) (partKet (MvPowerSeries σ ℚ) lam) μ) =
      if lam = μ then coeff d 1 else 0 := by
  classical
  by_cases hlm : lam = μ
  · subst hlm; rw [ite_eq_left rfl, opEPlus_diag]
  · rw [ite_eq_right hlm, opEPlus_eq_gammaPlus_neg_mul_gammaPlus, mul_apply_eq_comp,
      gammaPlus_partKet, map_sum, Finsupp.finsetSum_apply, map_sum]
    refine Finset.sum_eq_zero fun η hη ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, gammaPlus_partKet_apply]
    split_ifs with hi
    · have hle1 : η ≤ lam := (Finset.mem_filter.mp hη).2.le
      have hle2 : μ ≤ η := hi.le
      have hcard1 : η.card ≤ lam.card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle1)
      have hcard2 : μ.card ≤ η.card :=
        Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hle2)
      have hlt : μ.card < lam.card := by
        by_contra hge
        have hEq : μ.cells = lam.cells :=
          Finset.eq_of_subset_of_card_le (YoungDiagram.cells_subset_iff.mpr (hle2.trans hle1))
            (by change lam.card ≤ μ.card; omega)
        exact hlm (YoungDiagram.ext hEq).symm
      rw [show (x * q₀ ^ i) ^ (lam.card - η.card) * (-(x * q₀ ^ i)) ^ (η.card - μ.card) =
          (x ^ (lam.card - η.card) * (-x) ^ (η.card - μ.card)) *
            q₀ ^ (i * (lam.card - μ.card)) by
          rw [mul_pow, show -(x * q₀ ^ i) = (-x) * q₀ ^ i by ring, mul_pow, ← pow_mul, ← pow_mul]
          rw [show x ^ (lam.card - η.card) * q₀ ^ (i * (lam.card - η.card)) *
                ((-x) ^ (η.card - μ.card) * q₀ ^ (i * (η.card - μ.card))) =
              (x ^ (lam.card - η.card) * (-x) ^ (η.card - μ.card)) *
                (q₀ ^ (i * (lam.card - η.card)) * q₀ ^ (i * (η.card - μ.card))) by ring,
            ← pow_add, ← mul_add, show (lam.card - η.card) + (η.card - μ.card) =
              lam.card - μ.card by omega]]
      have hmul_le : i ≤ i * (lam.card - μ.card) := Nat.le_mul_of_pos_right i (by omega)
      exact coeff_mul_eq_zero_lt (a := 0) (b := i * (lam.card - μ.card)) (by omega)
        (fun _ h ↦ by omega) (fun _ ↦ coeff_pow_eq_zero_lt hq₀)
    · rw [mul_zero, map_zero]

private lemma partFock_eq_sum_support' (v : PartFock (MvPowerSeries σ ℚ)) :
    v = ∑ η ∈ v.support, v η • partKet (MvPowerSeries σ ℚ) η := by
  classical
  refine Finsupp.ext fun ξ ↦ ?_; rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul, partKet_eq, Finsupp.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  by_cases h : v ξ = 0 <;> simp [h]

/-- `diagEPlusProd` is lower-triangular with respect to diagram inclusion. -/
theorem diagEPlusProd_le (x q₀ : MvPowerSeries σ ℚ) (n : ℕ) (lam μ : YoungDiagram) :
    diagEPlusProd x q₀ n (partKet (MvPowerSeries σ ℚ) lam) μ ≠ 0 → μ ≤ lam := by
  classical
  induction n generalizing lam μ with
  | zero =>
    intro h; rw [diagEPlusProd_zero, one_apply_eq_self, partKet_eq, Finsupp.single_apply] at h
    split_ifs at h with heq; exacts [heq ▸ le_rfl, absurd rfl h]
  | succ n ih =>
    intro h; rw [diagEPlusProd_succ, mul_apply_eq_comp] at h
    rw [partFock_eq_sum_support' (diagEPlusProd x q₀ n (partKet _ lam)), map_sum,
      Finsupp.finsetSum_apply] at h
    obtain ⟨η, hη, hηne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hηne
    exact (opEPlus_le_mv _ _ _ (right_ne_zero_of_mul hηne)).trans
      (ih lam η (Finsupp.mem_support_iff.mp hη))

/-- `opEPlus` commutes with any finite `diagEPlusProd`. -/
theorem commute_opEPlus_diagEPlusProd (y x q₀ : MvPowerSeries σ ℚ) (n : ℕ) :
    Commute (opEPlus y) (diagEPlusProd x q₀ n) := by
  induction n with
  | zero => exact Commute.one_right _
  | succ n ih => exact ((lemma2_6_same_sign_commute y _).2.2.2.2.1).mul_right ih

/-- Any two finite `diagEPlusProd` operators commute. -/
theorem diagEPlusProd_comm (x y q₀ : MvPowerSeries σ ℚ) (m n : ℕ) :
    Commute (diagEPlusProd x q₀ m) (diagEPlusProd y q₀ n) := by
  induction m with
  | zero => exact Commute.one_left _
  | succ m ih => exact (commute_opEPlus_diagEPlusProd _ y q₀ n).mul_left ih

/-- Right-peeling step for `diagEPlusProd`. -/
theorem diagEPlusProd_succ_right (x q₀ : MvPowerSeries σ ℚ) (n : ℕ) :
    diagEPlusProd x q₀ (n + 1) = diagEPlusProd x q₀ n * opEPlus (x * q₀ ^ n) :=
  (commute_opEPlus_diagEPlusProd (x * q₀ ^ n) x q₀ n).eq

/-- Left-shift step for `diagEPlusProd`. -/
theorem diagEPlusProd_succ_shift (x q₀ : MvPowerSeries σ ℚ) (n : ℕ) :
    diagEPlusProd x q₀ (n + 1) = opEPlus x * diagEPlusProd (x * q₀) q₀ n := by
  induction n with
  | zero => simp [diagEPlusProd_succ, diagEPlusProd_zero]
  | succ n ih =>
    rw [diagEPlusProd_succ, ih, ← mul_assoc, ((lemma2_6_same_sign_commute _ x).2.2.2.2.1).eq,
      mul_assoc, diagEPlusProd_succ, mul_assoc x q₀ (q₀ ^ n), ← pow_succ']

/-- Additive splitting of `diagEPlusProd`. -/
theorem diagEPlusProd_add (x q₀ : MvPowerSeries σ ℚ) (m n : ℕ) :
    diagEPlusProd x q₀ (m + n) = diagEPlusProd x q₀ m * diagEPlusProd (x * q₀ ^ m) q₀ n := by
  induction m generalizing x with
  | zero => simp [diagEPlusProd_zero]
  | succ m ih =>
    rw [Nat.add_right_comm m 1 n, diagEPlusProd_succ_shift, ih (x * q₀),
      diagEPlusProd_succ_shift, mul_assoc, ← pow_succ' q₀ m, ← mul_assoc]

/-- Duality between `diagEMinusProd` and `diagEPlusProd`. -/
theorem diagEMinusProd_eq_dualEnd (x q₀ : MvPowerSeries σ ℚ) (n : ℕ) :
    diagEMinusProd x q₀ n = dualEnd (diagEPlusProd x q₀ n) := by
  induction n with
  | zero => simp [diagEMinusProd_zero, diagEPlusProd_zero]
  | succ n ih =>
    rw [diagEMinusProd_succ, ih, opEMinus_eq, ← dualEnd_mul, ← diagEPlusProd_succ_right]

/-- Any two finite `diagEMinusProd` operators commute. -/
theorem diagEMinusProd_comm (x y q₀ : MvPowerSeries σ ℚ) (m n : ℕ) :
    Commute (diagEMinusProd x q₀ m) (diagEMinusProd y q₀ n) := by
  rw [diagEMinusProd_eq_dualEnd, diagEMinusProd_eq_dualEnd]
  exact commute_dualEnd (diagEPlusProd_comm x y q₀ m n)

/-- Right-peeling step for `diagEMinusProd`. -/
theorem diagEMinusProd_succ_right (x q₀ : MvPowerSeries σ ℚ) (n : ℕ) :
    diagEMinusProd x q₀ (n + 1) = diagEMinusProd x q₀ n * opEMinus (x * q₀ ^ n) := by
  rw [diagEMinusProd_eq_dualEnd, diagEPlusProd_succ, dualEnd_mul, opEMinus_eq,
    diagEMinusProd_eq_dualEnd]

/-- Left-shift step for `diagEMinusProd`. -/
theorem diagEMinusProd_succ_shift (x q₀ : MvPowerSeries σ ℚ) (n : ℕ) :
    diagEMinusProd x q₀ (n + 1) = opEMinus x * diagEMinusProd (x * q₀) q₀ n := by
  rw [diagEMinusProd_eq_dualEnd, diagEMinusProd_eq_dualEnd, opEMinus_eq, ← dualEnd_mul,
    diagEPlusProd_succ_shift, (commute_opEPlus_diagEPlusProd x (x * q₀) q₀ n).eq]

/-- Additive splitting of `diagEMinusProd`. -/
theorem diagEMinusProd_add (x q₀ : MvPowerSeries σ ℚ) (m n : ℕ) :
    diagEMinusProd x q₀ (m + n) = diagEMinusProd x q₀ m * diagEMinusProd (x * q₀ ^ m) q₀ n := by
  rw [diagEMinusProd_eq_dualEnd, diagEMinusProd_eq_dualEnd, diagEMinusProd_eq_dualEnd,
    ← dualEnd_mul, diagEPlusProd_add, (diagEPlusProd_comm x (x * q₀ ^ m) q₀ m n).eq]

/-- `evalLoweringFn` preserves `KetEqBelow N`. -/
theorem evalLoweringFn_preserves_eq_below (L : PartEnd (MvPowerSeries σ ℚ)) {N : ℕ}
    {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)} (hEq : KetEqBelow N Ψ Φ) :
    KetEqBelow N (evalLoweringFn L Ψ) (evalLoweringFn L Φ) := fun _ _ hd ↦
  Finset.sum_congr rfl fun lam _ ↦ coeff_mul_eq_of_eq_below (fun r hr ↦ hEq lam r hr) hd

/-- High powers in `opEPlus (x * q₀ ^ i)` act trivially below degree `i`. -/
theorem opEPlus_pow_ketEqBelow {x q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0)
    (i : ℕ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    KetEqBelow i (evalLoweringFn (opEPlus (x * q₀ ^ i)) Ψ) Ψ := fun μ d hd ↦ by
  classical
  change (∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
    coeff d (opEPlus (x * q₀ ^ i) (partKet _ lam) μ * Ψ lam)) = coeff d (Ψ μ)
  rw [Finset.sum_eq_single μ]
  · rw [opEPlus_diag, one_mul]
  · intro lam _ hne
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
    rw [coeff_opEPlus_pow_eq hq₀ i lam μ (by omega), ite_eq_right hne, zero_mul]
  · intro hn; exact absurd (mem_youngDiagramsLeCard.mpr (by omega)) hn

/-- `dualEnd` preserves `KetEqBelow N`. -/
theorem dualEnd_preserves_eq_below (L : PartEnd (MvPowerSeries σ ℚ)) {N : ℕ}
    {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)} (hEq : KetEqBelow N Ψ Φ) :
    KetEqBelow N (dualEnd L Ψ) (dualEnd L Φ) := fun μ d hd ↦ by
  classical
  rw [dualEnd_apply, dualEnd_apply, partFock_eq_sum_support' (L (partKet _ μ)), map_sum,
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, compPair_partKet, compPair_partKet,
    smul_eq_mul, smul_eq_mul]
  exact coeff_mul_eq_of_eq_below (fun r hr ↦ hEq lam r hr) hd

/-- High powers in `opEMinus (x * q₀ ^ i)` act trivially below degree `i`. -/
theorem opEMinus_pow_ketEqBelow {x q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0)
    (i : ℕ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    KetEqBelow i (opEMinus (x * q₀ ^ i) Ψ) Ψ := fun μ d hd ↦ by
  classical
  have hsum : opEPlus (x * q₀ ^ i) (partKet _ μ) =
      ∑ lam ∈ μ.subdiagrams, opEPlus (x * q₀ ^ i) (partKet _ μ) lam • partKet _ lam := by
    refine Finsupp.ext fun ξ ↦ ?_
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, partKet_eq,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · by_contra hne; exact h (YoungDiagram.mem_subdiagrams.mpr (opEPlus_le_mv _ _ _ hne))
  rw [opEMinus_eq, dualEnd_apply, hsum, map_sum, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_eq_single μ]
  · rw [map_smul, LinearMap.smul_apply, compPair_partKet, smul_eq_mul, opEPlus_diag, one_mul]
  · intro lam _ hne
    rw [map_smul, LinearMap.smul_apply, compPair_partKet, smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
    rw [coeff_opEPlus_pow_eq hq₀ i μ lam (by omega), ite_eq_right hne.symm, zero_mul]
  · intro hn; exact absurd (YoungDiagram.mem_subdiagrams.mpr le_rfl) hn

/-- Scalar multiplication preserves `IsWeightGradedKet`. -/
theorem isWeightGradedKet_smul (c : MvPowerSeries σ ℚ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (c • Ψ) := fun μ d hd ↦
  coeff_mul_eq_zero_lt (a := 0) (b := μ.card) (by omega) (fun _ h ↦ by omega) (hΨ μ)

/-- `evalLoweringFn (opEPlus x)` preserves `IsWeightGradedKet`. -/
theorem isWeightGradedKet_evalLoweringFn_opEPlus_mv (x : MvPowerSeries σ ℚ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (evalLoweringFn (opEPlus x) Ψ) :=
  isWeightGradedKet_evalLoweringFn (opEPlus_le_mv x) hΨ

/-- `evalLoweringFn (diagEPlusProd x q₀ n)` preserves `IsWeightGradedKet`. -/
theorem isWeightGradedKet_evalLoweringFn_diagEPlusProd (x q₀ : MvPowerSeries σ ℚ) (n : ℕ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (evalLoweringFn (diagEPlusProd x q₀ n) Ψ) :=
  isWeightGradedKet_evalLoweringFn (diagEPlusProd_le x q₀ n) hΨ

/-- `diagEMinusProd x q₀ n` preserves `IsWeightGradedKet` when `constantCoeff x = 0`. -/
theorem isWeightGradedKet_diagEMinusProd {x q₀ : MvPowerSeries σ ℚ}
    (hx : constantCoeff x = 0) (n : ℕ) {Ψ : CompPartFock (MvPowerSeries σ ℚ)}
    (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (diagEMinusProd x q₀ n Ψ) := by
  induction n with
  | zero => simpa [diagEMinusProd_zero] using hΨ
  | succ n ih =>
    rw [diagEMinusProd_succ, mul_apply_eq_comp]
    exact (isWeightGradedKet_raising_ops (by simp [hx]) ih).2.2

/-- Degreewise-stabilized infinite lowering product $\prod_{i = 0}^\infty E_+(x q_0^i)$ acting on
weight-graded completed kets (valid for any $x$, including $x = 1$). -/
noncomputable def diagInfOpEPlus (x q₀ : MvPowerSeries σ ℚ)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : CompPartFock (MvPowerSeries σ ℚ) :=
  fun μ d ↦ coeff d (evalLoweringFn (diagEPlusProd x q₀ (d.degree + 1)) Ψ μ)

theorem diagInfOpEPlus_def (x q₀ : MvPowerSeries σ ℚ)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    diagInfOpEPlus x q₀ Ψ =
      fun μ d ↦ coeff d (evalLoweringFn (diagEPlusProd x q₀ (d.degree + 1)) Ψ μ) := by rfl

/-- Degreewise-stabilized infinite raising product $\prod_{i = 0}^\infty E_-(x q_0^i)$ acting on
completed kets. -/
noncomputable def diagInfOpEMinus (x q₀ : MvPowerSeries σ ℚ)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : CompPartFock (MvPowerSeries σ ℚ) :=
  fun μ d ↦ coeff d (diagEMinusProd x q₀ (d.degree + 1) Ψ μ)

theorem diagInfOpEMinus_def (x q₀ : MvPowerSeries σ ℚ)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    diagInfOpEMinus x q₀ Ψ =
      fun μ d ↦ coeff d (diagEMinusProd x q₀ (d.degree + 1) Ψ μ) := by rfl

private lemma mvCoeff_apply (f : MvPowerSeries σ ℚ) (d : σ →₀ ℕ) :
    coeff d f = f d := rfl

private lemma coeff_diagInfOpEPlus_self (x q₀ : MvPowerSeries σ ℚ)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) (μ : YoungDiagram) (d : σ →₀ ℕ) :
    coeff d (diagInfOpEPlus x q₀ Ψ μ) =
      coeff d (evalLoweringFn (diagEPlusProd x q₀ (d.degree + 1)) Ψ μ) := by
  rw [mvCoeff_apply]; rfl

private lemma coeff_diagInfOpEMinus_self (x q₀ : MvPowerSeries σ ℚ)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) (μ : YoungDiagram) (d : σ →₀ ℕ) :
    coeff d (diagInfOpEMinus x q₀ Ψ μ) =
      coeff d (diagEMinusProd x q₀ (d.degree + 1) Ψ μ) := by
  rw [mvCoeff_apply]; rfl

/-- Coefficient stabilization of `diagInfOpEPlus` for any cutoff `N > d.degree`. -/
theorem coeff_diagInfOpEPlus_eq_of_lt {x q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ)
    (μ : YoungDiagram) (d : σ →₀ ℕ) {N : ℕ} (hN : d.degree < N) :
    coeff d (diagInfOpEPlus x q₀ Ψ μ) = coeff d (evalLoweringFn (diagEPlusProd x q₀ N) Ψ μ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = d.degree + 1 + k := ⟨N - (d.degree + 1), by omega⟩
  clear hN
  induction k with
  | zero => rw [Nat.add_zero]; exact coeff_diagInfOpEPlus_self x q₀ Ψ μ d
  | succ k ih =>
    rw [ih, ← add_assoc, diagEPlusProd_succ_right,
      evalLoweringFn_mul (diagEPlusProd_le x q₀ (d.degree + 1 + k))
        (opEPlus_le_mv (x * q₀ ^ (d.degree + 1 + k))) (Or.inr hΨ)]
    exact (evalLoweringFn_preserves_eq_below _
      (opEPlus_pow_ketEqBelow hq₀ (d.degree + 1 + k) Ψ) μ d (by omega)).symm

/-- Coefficient stabilization of `diagInfOpEMinus` for any cutoff `N > d.degree`. -/
theorem coeff_diagInfOpEMinus_eq_of_lt {x q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) (μ : YoungDiagram) (d : σ →₀ ℕ) {N : ℕ}
    (hN : d.degree < N) :
    coeff d (diagInfOpEMinus x q₀ Ψ μ) = coeff d (diagEMinusProd x q₀ N Ψ μ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = d.degree + 1 + k := ⟨N - (d.degree + 1), by omega⟩
  clear hN
  induction k with
  | zero => rw [Nat.add_zero]; exact coeff_diagInfOpEMinus_self x q₀ Ψ μ d
  | succ k ih =>
    rw [ih, ← add_assoc, diagEMinusProd_succ_right, mul_apply_eq_comp, diagEMinusProd_eq_dualEnd]
    exact (dualEnd_preserves_eq_below _
      (opEMinus_pow_ketEqBelow hq₀ (d.degree + 1 + k) Ψ) μ d (by omega)).symm

/-- `diagInfOpEPlus` preserves `IsWeightGradedKet`. -/
theorem isWeightGradedKet_diagInfOpEPlus {x q₀ : MvPowerSeries σ ℚ}
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (diagInfOpEPlus x q₀ Ψ) := fun μ d hd ↦ by
  rw [coeff_diagInfOpEPlus_self]
  exact isWeightGradedKet_evalLoweringFn (diagEPlusProd_le x q₀ (d.degree + 1)) hΨ μ d hd

/-- `diagInfOpEMinus` preserves `IsWeightGradedKet` whenever `constantCoeff x = 0`. -/
theorem isWeightGradedKet_diagInfOpEMinus {x q₀ : MvPowerSeries σ ℚ}
    (hx : constantCoeff x = 0)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (diagInfOpEMinus x q₀ Ψ) := fun μ d hd ↦ by
  rw [coeff_diagInfOpEMinus_self]
  exact isWeightGradedKet_diagEMinusProd hx (d.degree + 1) hΨ μ d hd

/-- `diagInfOpEPlus` preserves `KetEqBelow N`. -/
theorem diagInfOpEPlus_preserves_eq_below (x q₀ : MvPowerSeries σ ℚ) {N : ℕ}
    {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)} (hEq : KetEqBelow N Ψ Φ) :
    KetEqBelow N (diagInfOpEPlus x q₀ Ψ) (diagInfOpEPlus x q₀ Φ) := fun μ d hd ↦ by
  rw [coeff_diagInfOpEPlus_self, coeff_diagInfOpEPlus_self]
  exact evalLoweringFn_preserves_eq_below (diagEPlusProd x q₀ (d.degree + 1)) hEq μ d hd

/-- `diagInfOpEMinus` preserves `KetEqBelow N`. -/
theorem diagInfOpEMinus_preserves_eq_below (x q₀ : MvPowerSeries σ ℚ) {N : ℕ}
    {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)} (hEq : KetEqBelow N Ψ Φ) :
    KetEqBelow N (diagInfOpEMinus x q₀ Ψ) (diagInfOpEMinus x q₀ Φ) := fun μ d hd ↦ by
  rw [coeff_diagInfOpEMinus_self, coeff_diagInfOpEMinus_self, diagEMinusProd_eq_dualEnd]
  exact dualEnd_preserves_eq_below (diagEPlusProd x q₀ (d.degree + 1)) hEq μ d hd

/-- Scalar linearity of `diagInfOpEPlus` on weight-graded kets. -/
theorem diagInfOpEPlus_smul {x q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0)
    (c : MvPowerSeries σ ℚ) {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    diagInfOpEPlus x q₀ (c • Ψ) = c • diagInfOpEPlus x q₀ Ψ := by
  have hwg := isWeightGradedKet_smul c hΨ
  funext μ; ext d
  rw [coeff_diagInfOpEPlus_eq_of_lt hq₀ hwg μ d (Nat.lt_succ_self d.degree),
    evalLoweringFn_smul (Or.inr hΨ)]
  change coeff d (c * evalLoweringFn (diagEPlusProd x q₀ (d.degree + 1)) Ψ μ) =
    coeff d (c * diagInfOpEPlus x q₀ Ψ μ)
  exact coeff_mul_eq_of_eq_below (N := d.degree + 1)
    (fun r hr ↦ (coeff_diagInfOpEPlus_eq_of_lt hq₀ hΨ μ r hr).symm) (Nat.lt_succ_self d.degree)

/-- Scalar linearity of `diagInfOpEMinus`. -/
theorem diagInfOpEMinus_smul {x q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0)
    (c : MvPowerSeries σ ℚ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    diagInfOpEMinus x q₀ (c • Ψ) = c • diagInfOpEMinus x q₀ Ψ := by
  funext μ; ext d
  rw [coeff_diagInfOpEMinus_eq_of_lt hq₀ (c • Ψ) μ d (Nat.lt_succ_self d.degree), map_smul]
  change coeff d (c * diagEMinusProd x q₀ (d.degree + 1) Ψ μ) =
    coeff d (c * diagInfOpEMinus x q₀ Ψ μ)
  exact coeff_mul_eq_of_eq_below (N := d.degree + 1)
    (fun r hr ↦ (coeff_diagInfOpEMinus_eq_of_lt hq₀ Ψ μ r hr).symm) (Nat.lt_succ_self d.degree)

/-- Finite-prefix splitting for `diagInfOpEPlus`. -/
theorem diagInfOpEPlus_split {x q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0) (n : ℕ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    diagInfOpEPlus x q₀ Ψ =
      evalLoweringFn (diagEPlusProd x q₀ n) (diagInfOpEPlus (x * q₀ ^ n) q₀ Ψ) := by
  funext μ; ext d
  rw [coeff_diagInfOpEPlus_eq_of_lt hq₀ hΨ μ d (N := n + (d.degree + 1)) (by omega),
    diagEPlusProd_add, evalLoweringFn_mul (diagEPlusProd_le x q₀ n)
      (diagEPlusProd_le (x * q₀ ^ n) q₀ (d.degree + 1)) (Or.inr hΨ)]
  exact evalLoweringFn_preserves_eq_below _ (N := d.degree + 1)
    (fun ξ r hr ↦ (coeff_diagInfOpEPlus_eq_of_lt hq₀ hΨ ξ r hr).symm) μ d (Nat.lt_succ_self _)

/-- One-step unfolding of `diagInfOpEPlus`. -/
theorem diagInfOpEPlus_unfold {x q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    diagInfOpEPlus x q₀ Ψ = evalLoweringFn (opEPlus x) (diagInfOpEPlus (x * q₀) q₀ Ψ) := by
  simpa [diagEPlusProd_succ, diagEPlusProd_zero] using diagInfOpEPlus_split (x := x) hq₀ 1 hΨ

/-- Finite-prefix splitting for `diagInfOpEMinus`. -/
theorem diagInfOpEMinus_split {x q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0) (n : ℕ)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    diagInfOpEMinus x q₀ Ψ =
      diagEMinusProd x q₀ n (diagInfOpEMinus (x * q₀ ^ n) q₀ Ψ) := by
  funext μ; ext d
  rw [coeff_diagInfOpEMinus_eq_of_lt hq₀ Ψ μ d (N := n + (d.degree + 1)) (by omega),
    diagEMinusProd_add, mul_apply_eq_comp, diagEMinusProd_eq_dualEnd]
  exact dualEnd_preserves_eq_below _ (N := d.degree + 1)
    (fun ξ r hr ↦ (coeff_diagInfOpEMinus_eq_of_lt hq₀ Ψ ξ r hr).symm) μ d (Nat.lt_succ_self _)

/-- One-step unfolding of `diagInfOpEMinus`. -/
theorem diagInfOpEMinus_unfold {x q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    diagInfOpEMinus x q₀ Ψ = opEMinus x (diagInfOpEMinus (x * q₀) q₀ Ψ) := by
  simpa [diagEMinusProd_succ, diagEMinusProd_zero] using diagInfOpEMinus_split (x := x) hq₀ 1 Ψ

/-- Commutativity of two `diagInfOpEPlus` operators on weight-graded kets. -/
theorem diagInfOpEPlus_comm {x y q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    diagInfOpEPlus x q₀ (diagInfOpEPlus y q₀ Ψ) =
      diagInfOpEPlus y q₀ (diagInfOpEPlus x q₀ Ψ) := by
  funext μ; ext d; set N := d.degree + 1
  have hN : d.degree < N := Nat.lt_succ_self d.degree
  have hL : coeff d (diagInfOpEPlus x q₀ (diagInfOpEPlus y q₀ Ψ) μ) =
      coeff d (evalLoweringFn (diagEPlusProd x q₀ N * diagEPlusProd y q₀ N) Ψ μ) := by
    rw [coeff_diagInfOpEPlus_eq_of_lt hq₀ (isWeightGradedKet_diagInfOpEPlus hΨ) μ d hN,
      evalLoweringFn_mul (diagEPlusProd_le x q₀ N) (diagEPlusProd_le y q₀ N) (Or.inr hΨ)]
    exact evalLoweringFn_preserves_eq_below _ (N := N)
      (fun ξ r hr ↦ coeff_diagInfOpEPlus_eq_of_lt hq₀ hΨ ξ r hr) μ d hN
  have hR : coeff d (diagInfOpEPlus y q₀ (diagInfOpEPlus x q₀ Ψ) μ) =
      coeff d (evalLoweringFn (diagEPlusProd y q₀ N * diagEPlusProd x q₀ N) Ψ μ) := by
    rw [coeff_diagInfOpEPlus_eq_of_lt hq₀ (isWeightGradedKet_diagInfOpEPlus hΨ) μ d hN,
      evalLoweringFn_mul (diagEPlusProd_le y q₀ N) (diagEPlusProd_le x q₀ N) (Or.inr hΨ)]
    exact evalLoweringFn_preserves_eq_below _ (N := N)
      (fun ξ r hr ↦ coeff_diagInfOpEPlus_eq_of_lt hq₀ hΨ ξ r hr) μ d hN
  rw [hL, hR, (diagEPlusProd_comm x y q₀ N N).eq]

/-- Commutativity of two `diagInfOpEMinus` operators. -/
theorem diagInfOpEMinus_comm {x y q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    diagInfOpEMinus x q₀ (diagInfOpEMinus y q₀ Ψ) =
      diagInfOpEMinus y q₀ (diagInfOpEMinus x q₀ Ψ) := by
  funext μ; ext d; set N := d.degree + 1
  have hN : d.degree < N := Nat.lt_succ_self d.degree
  have hL : coeff d (diagInfOpEMinus x q₀ (diagInfOpEMinus y q₀ Ψ) μ) =
      coeff d ((diagEMinusProd x q₀ N * diagEMinusProd y q₀ N) Ψ μ) := by
    rw [coeff_diagInfOpEMinus_eq_of_lt hq₀ _ μ d hN, mul_apply_eq_comp,
      diagEMinusProd_eq_dualEnd]
    exact dualEnd_preserves_eq_below _ (N := N)
      (fun ξ r hr ↦ coeff_diagInfOpEMinus_eq_of_lt hq₀ Ψ ξ r hr) μ d hN
  have hR : coeff d (diagInfOpEMinus y q₀ (diagInfOpEMinus x q₀ Ψ) μ) =
      coeff d ((diagEMinusProd y q₀ N * diagEMinusProd x q₀ N) Ψ μ) := by
    rw [coeff_diagInfOpEMinus_eq_of_lt hq₀ _ μ d hN, mul_apply_eq_comp,
      diagEMinusProd_eq_dualEnd]
    exact dualEnd_preserves_eq_below _ (N := N)
      (fun ξ r hr ↦ coeff_diagInfOpEMinus_eq_of_lt hq₀ Ψ ξ r hr) μ d hN
  rw [hL, hR, (diagEMinusProd_comm x y q₀ N N).eq]

/-- Right vacuum equation for `evalLoweringFn (opEPlus x)`. -/
theorem evalLoweringFn_opEPlus_compVacuum (x : MvPowerSeries σ ℚ) :
    evalLoweringFn (opEPlus x) (compVacuum (MvPowerSeries σ ℚ)) =
      compVacuum (MvPowerSeries σ ℚ) := by
  funext μ; ext d
  change (∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
    coeff d (opEPlus x (partKet _ lam) μ * compVacuum _ lam)) = coeff d (compVacuum _ μ)
  rw [Finset.sum_eq_single ⊥]
  · by_cases hμ : μ = ⊥
    · subst hμ; rw [opEPlus_diag, one_mul]
    · have h0 : opEPlus x (partKet _ ⊥) μ = 0 := by
        by_contra hne; exact hμ (le_bot_iff.mp (opEPlus_le_mv _ _ _ hne))
      rw [h0, zero_mul, map_zero, compVacuum_eq, compKet_apply, ite_eq_right hμ, map_zero]
  · intro lam _ hne; rw [compVacuum_eq, compKet_apply, ite_eq_right hne, mul_zero, map_zero]
  · intro hn; exact absurd (mem_youngDiagramsLeCard.mpr (by simp [YoungDiagram.card])) hn

/-- Right vacuum equation for `diagInfOpEPlus`. -/
theorem diagInfOpEPlus_compVacuum (x q₀ : MvPowerSeries σ ℚ) :
    diagInfOpEPlus x q₀ (compVacuum (MvPowerSeries σ ℚ)) = compVacuum (MvPowerSeries σ ℚ) := by
  have hvac (n : ℕ) : evalLoweringFn (diagEPlusProd x q₀ n) (compVacuum (MvPowerSeries σ ℚ)) =
      compVacuum (MvPowerSeries σ ℚ) := by
    induction n with
    | zero => simp [diagEPlusProd_zero]
    | succ n ih =>
      rw [diagEPlusProd_succ,
        evalLoweringFn_mul (opEPlus_le_mv (x * q₀ ^ n)) (diagEPlusProd_le x q₀ n)
          (Or.inr isWeightGradedKet_compVacuum),
        ih, evalLoweringFn_opEPlus_compVacuum]
  funext μ; ext d; rw [coeff_diagInfOpEPlus_self, hvac]

/-- Left vacuum equation for `diagInfOpEMinus`: `(diagInfOpEMinus x q₀ Ψ) ⊥ = Ψ ⊥`. -/
theorem diagInfOpEMinus_bot (x q₀ : MvPowerSeries σ ℚ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    diagInfOpEMinus x q₀ Ψ ⊥ = Ψ ⊥ := by
  have hbot (n : ℕ) : diagEMinusProd x q₀ n Ψ ⊥ = Ψ ⊥ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [diagEMinusProd_succ, mul_apply_eq_comp, vacuum_opEMinus, ih]
  ext d; rw [coeff_diagInfOpEMinus_self, hbot]

end DiagInfE

end Papers.arxiv_2512_24196
