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

public import Papers.arxiv_2512_24196.OrbifoldZnNotations
public import Papers.arxiv_2512_24196.OrbifoldZnFormula
public import Papers.arxiv_2512_24196.OrbifoldZnVertex

/-!
# Transfer-Chain Support Bounds and Finite-Window Skew-Schur Matching (`arXiv:2512.24196v2`)

Monomial support lower bounds for the finite-window $\mathbb{Z}_n$-transfer chain `znStepChain`,
factorization by the minimal base-degree monomial `znBaseDeg`, and normal-form matching of the
cleared finite-window skew-Schur sum for the general three-leg Bryan–Cadman–Young
$\mathbb{Z}_n$-vertex formula, proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

/-! ### 1. Monomial support and transfer-chain lower bound -/

section ChainLowerBound

private abbrev PS (n : ℕ) := MvPowerSeries (ZMod n) ℚ

private lemma coeff_monomial_one_mul {σ : Type*} (e d' : σ →₀ ℕ) (f : MvPowerSeries σ ℚ) :
    coeff d' (monomial e (1 : ℚ) * f) = if e ≤ d' then coeff (d' - e) f else 0 := by
  classical
  rw [coeff_mul]; by_cases hle : e ≤ d'
  · rw [ite_eq_left hle, Finset.sum_eq_single (e, d' - e)
      (fun p hp hne ↦ by
        rw [coeff_monomial]; split_ifs with heq
        · exfalso; apply hne; ext1; · exact heq
          have hsum := Finset.mem_antidiagonal.mp hp
          rw [heq] at hsum; exact (tsub_eq_of_eq_add_rev hsum.symm).symm
        · exact zero_mul _)
      (fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (add_tsub_cancel_of_le hle)) hnot),
      coeff_monomial_same, one_mul]
  · rw [ite_eq_right hle]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [coeff_monomial]; split_ifs with heq
    · exfalso; apply hle; rw [← Finset.mem_antidiagonal.mp hp, heq]; exact le_self_add
    · exact zero_mul _

private lemma coeff_add_monomial_one_mul {σ : Type*} (e d : σ →₀ ℕ) (f : MvPowerSeries σ ℚ) :
    coeff (d + e) (monomial e (1 : ℚ) * f) = coeff d f := by
  rw [coeff_monomial_one_mul, ite_eq_left le_add_self, add_tsub_cancel_right]

/-- Left cancellation by a monic monomial in `MvPowerSeries σ ℚ`. -/
theorem mul_left_cancel_monomial_one {σ : Type*} {e : σ →₀ ℕ} {f g : MvPowerSeries σ ℚ}
    (h : monomial e (1 : ℚ) * f = monomial e (1 : ℚ) * g) : f = g := by
  ext d; rw [← coeff_add_monomial_one_mul e d f, ← coeff_add_monomial_one_mul e d g, h]

private lemma X_pow_eq_monomial {σ : Type*} (c : σ) (m : ℕ) :
    (MvPowerSeries.X c : MvPowerSeries σ ℚ) ^ m = monomial (Finsupp.single c m) 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, X_def, monomial_mul_monomial, one_mul, ← Finsupp.single_add]

/-- A finite product of variable powers `X (f i) ^ e i` equals the monic monomial of the
corresponding sum of singletons. -/
theorem prod_X_pow_eq_monomial_sum {σ ι : Type*} (s : Finset ι) (f : ι → σ) (e : ι → ℕ) :
    (∏ i ∈ s, (MvPowerSeries.X (f i) : MvPowerSeries σ ℚ) ^ e i) =
      monomial (∑ i ∈ s, Finsupp.single (f i) (e i)) (1 : ℚ) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul]

private lemma exists_chain_of_coeff_znStepChain_ne_zero (n : ℕ) {τ : ℤ → ℤ}
    (hτ_pair : ∀ s, τ s = 1 ∨ τ s = -1) {B : ℤ} (hB : τ B = -1) (μ : YoungDiagram) :
    ∀ (k : ℕ) (ξ : YoungDiagram) (d' : ZMod n →₀ ℕ),
      coeff d' (znStepChain n τ B μ k ξ) ≠ 0 →
      ∃ η : ℤ → YoungDiagram,
        (∀ m < -B, η m = μ) ∧
        (∀ m, (k : ℤ) - B ≤ m → η m = ξ) ∧
        (∀ m, -B ≤ m → m ≤ (k : ℤ) - B →
          YoungDiagram.SignedInterlaced (τ (-m)) (η m) (η (m - 1))) ∧
        (∑ m ∈ Finset.Ico (-B) ((k : ℤ) - B), Finsupp.single (m : ZMod n) (η m).card) = d'
  | 0, ξ, d', hne => by
    rw [znStepChain_zero, gammaMinus_compKet] at hne
    by_cases hi : ξ.InterlacedBy μ
    · rw [ite_eq_left hi, one_pow, coeff_one] at hne
      have hd0 : d' = 0 := by by_contra h0; exact hne (ite_eq_right h0)
      subst hd0
      refine ⟨fun m ↦ if m < -B then μ else ξ, fun m hm ↦ ite_eq_left hm,
        fun m hm ↦ ite_eq_right (by omega), fun m hm1 hm2 ↦ ?_, by simp⟩
      have hm : m = -B := by omega
      subst hm; dsimp only
      rw [neg_neg, hB, YoungDiagram.signedInterlaced_neg_one,
        ite_eq_right (by omega), ite_eq_left (by omega)]; exact hi
    · rw [ite_eq_right hi, map_zero] at hne; exact absurd rfl hne
  | k + 1, ξ, d', hne => by
    classical
    set m₀ : ℤ := (k : ℤ) - B; set s : ℤ := B - ((k : ℤ) + 1)
    set c : ZMod n := (m₀ : ZMod n); set q : PS n := MvPowerSeries.X c
    have htop : ((k + 1 : ℕ) : ℤ) - B = m₀ + 1 := by dsimp only [m₀]; push_cast; ring
    have hqc : MvPowerSeries.X ((-(s + 1) : ℤ) : ZMod n) = q := by
      dsimp only [q, c, m₀, s]; congr 1; push_cast; ring
    have hstep_iff (ζ : YoungDiagram) :
        (if τ s = 1 then ζ.InterlacedBy ξ else ξ.InterlacedBy ζ) ↔
          YoungDiagram.SignedInterlaced (τ s) ξ ζ := by
      rcases hτ_pair s with h1 | h2
      · simp [h1, YoungDiagram.signedInterlaced_one]
      · simp [h2, YoungDiagram.signedInterlaced_neg_one]
    have hex : ∃ ζ : YoungDiagram, YoungDiagram.SignedInterlaced (τ s) ξ ζ ∧
        Finsupp.single c ζ.card ≤ d' ∧
        coeff (d' - Finsupp.single c ζ.card) (znStepChain n τ B μ k ζ) ≠ 0 := by
      rw [znStepChain_succ] at hne; dsimp only at hne
      rw [show B - (k + 1 : ℤ) = s from rfl, hqc] at hne
      by_cases hτ : τ s = 1
      · rw [ite_eq_left hτ] at hne
        change (∑ ζ ∈ youngDiagramsLeCard (ξ.card + d'.degree),
          coeff d' (gammaPlus 1 (partKet _ ζ) ξ *
            compWeightOp q (znStepChain n τ B μ k) ζ)) ≠ 0 at hne
        obtain ⟨ζ, _, hζ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [gammaPlus_partKet_apply, compWeightOp_apply] at hζ
        split_ifs at hζ with hi
        · rw [one_pow, one_mul, X_pow_eq_monomial, coeff_monomial_one_mul] at hζ
          split_ifs at hζ with hle
          · exact ⟨ζ, (hstep_iff ζ).mp (by rwa [ite_eq_left hτ]), hle, hζ⟩
          · exact absurd rfl hζ
        · rw [zero_mul, map_zero] at hζ; exact absurd rfl hζ
      · rw [ite_eq_right hτ, gammaMinus_apply, map_sum] at hne
        obtain ⟨ζ, hζmem, hζ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [one_pow, one_mul, compWeightOp_apply, X_pow_eq_monomial, coeff_monomial_one_mul] at hζ
        split_ifs at hζ with hle
        · exact ⟨ζ, (hstep_iff ζ).mp
            (by rw [ite_eq_right hτ]; exact (Finset.mem_filter.mp hζmem).2), hle, hζ⟩
        · exact absurd rfl hζ
    obtain ⟨ζ, hsi, hle, hne'⟩ := hex
    obtain ⟨η', h1, h2, hs, hd⟩ :=
      exists_chain_of_coeff_znStepChain_ne_zero n hτ_pair hB μ k ζ _ hne'
    let η : ℤ → YoungDiagram := fun m ↦ if m₀ + 1 ≤ m then ξ else η' m
    have hη_le : ∀ {m : ℤ}, m ≤ m₀ → η m = η' m := fun hm ↦ ite_eq_right (by omega)
    refine ⟨η, fun m hm ↦ by rw [hη_le (by dsimp only [m₀]; omega)]; exact h1 m hm,
      fun m hm ↦ ite_eq_left (by rw [htop] at hm; exact hm), fun m hm1 hm2 ↦ ?_, ?_⟩
    · rw [htop] at hm2; by_cases heq : m = m₀ + 1
      · subst heq; dsimp only [η]
        rw [show -(m₀ + 1) = s by omega, ite_eq_left le_rfl, add_sub_cancel_right,
          ite_eq_right (by omega), h2 m₀ le_rfl]; exact hsi
      · rw [hη_le (by omega), hη_le (by omega)]; exact hs m hm1 (by omega)
    · rw [htop, show Finset.Ico (-B) (m₀ + 1) = insert m₀ (Finset.Ico (-B) m₀) by
          ext u; simp only [Finset.mem_Ico, Finset.mem_insert]; dsimp only [m₀]; omega,
        Finset.sum_insert (by simp), add_comm,
        Finset.sum_congr rfl fun m hm ↦ by
          rw [hη_le (by have := (Finset.mem_Ico.mp hm).2; omega)],
        hη_le le_rfl, h2 m₀ le_rfl, hd, tsub_add_cancel_of_le hle]

private lemma znBaseDeg_le_of_coeff_znStepChain_ne_zero (n : ℕ) (lam μ ν : YoungDiagram)
    {B : ℕ} (hB : znLegBound lam μ ν < B) {d' : ZMod n →₀ ℕ}
    (hne : coeff d' (znStepChain n ν.transpose.edgeSeq B μ (2 * B + 1) lam.transpose) ≠ 0) :
    znBaseDeg n lam μ ν B ≤ d' := by
  have hbL := le_max_left (max (lam.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0))
  have hbR := le_max_right (max (lam.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0))
  have hbL2 := le_max_right (lam.rowLen 0) (ν.colLen 0)
  have hbR2 := le_max_right (μ.colLen 0) (ν.rowLen 0)
  have hB_neg : ν.transpose.edgeSeq B = -1 := YoungDiagram.edgeSeq_eq_neg_one_of_ge <| by
    rw [YoungDiagram.rowLen_transpose, znLegBound_def] at *; omega
  have htop : ((2 * B + 1 : ℕ) : ℤ) - (B : ℤ) = (B : ℤ) + 1 := by push_cast; ring
  have hIco : Finset.Ico (-(B : ℤ)) (((2 * B + 1 : ℕ) : ℤ) - (B : ℤ)) =
      Finset.Icc (-(B : ℤ)) B := by
    rw [htop]; ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  obtain ⟨η, h1, h2, hs, hd⟩ := exists_chain_of_coeff_znStepChain_ne_zero n
    ν.transpose.edgeSeq_mem_pair hB_neg μ (2 * B + 1) lam.transpose d' hne
  have hchain : Asymptotic3DPartition.IsDiagSliceChain lam μ ν η := by
    rw [Asymptotic3DPartition.isDiagSliceChain_def]
    refine ⟨fun m ↦ ?_, ⟨(B : ℤ) + 1, fun m hm ↦ h2 m (by rw [htop]; exact hm)⟩,
      ⟨-(B : ℤ) - 1, fun m hm ↦ h1 m (by omega)⟩⟩
    by_cases hm1 : m < -(B : ℤ)
    · rw [h1 m hm1, h1 (m - 1) (by omega), YoungDiagram.edgeSeq_eq_neg_one_of_ge (by
        rw [YoungDiagram.rowLen_transpose, znLegBound_def] at *; omega),
        YoungDiagram.signedInterlaced_neg_one]
      exact YoungDiagram.interlacedBy_iff_le_and_colLen_sub_le_one.mpr ⟨le_rfl, fun _ ↦ by omega⟩
    · by_cases hm2 : m ≤ (B : ℤ) + 1
      · exact hs m (by omega) (by rw [htop]; exact hm2)
      · rw [h2 m (by rw [htop]; omega), h2 (m - 1) (by rw [htop]; omega),
          YoungDiagram.edgeSeq_eq_one_of_lt (by
            rw [YoungDiagram.colLen_transpose, znLegBound_def] at *; omega),
          YoungDiagram.signedInterlaced_one]
        exact YoungDiagram.interlacedBy_iff_le_and_colLen_sub_le_one.mpr ⟨le_rfl, fun _ ↦ by omega⟩
  set π := (Asymptotic3DPartition.diagSliceEquiv lam μ ν).symm ⟨η, hchain⟩
  have hslice : ∀ m : ℤ, π.diagSlice m = η m := fun m ↦
    (Asymptotic3DPartition.diagSliceEquiv_apply π m).symm.trans
      (congrFun (congrArg Subtype.val
        ((Asymptotic3DPartition.diagSliceEquiv lam μ ν).apply_symm_apply _)) m)
  rw [← hd, hIco, znBaseDeg_def]
  refine Finset.sum_le_sum fun m _ ↦ Finsupp.single_mono ?_
  rw [← hslice m]; refine Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr fun ⟨r, k⟩ hk ↦ ?_)
  rw [YoungDiagram.mem_iff_lt_rowLen, Asymptotic3DPartition.rowLen_diagSlice,
    ← Asymptotic3DPartition.mem_iff_lt_colHeight (ν.not_memBCY_sliceRay m r)] at hk ⊢
  exact (bot_le : (⊥ : Asymptotic3DPartition lam μ ν) ≤ π) hk

/-- Shifted finite-window transfer series obtained by dividing out the base-degree monomial
`znBaseDeg n lam μ ν B`. -/
noncomputable def znStepChainDivBase (n : ℕ) (lam μ ν : YoungDiagram) (B : ℕ) :
    MvPowerSeries (ZMod n) ℚ :=
  fun d ↦ coeff (d + znBaseDeg n lam μ ν B)
    (znStepChain n ν.transpose.edgeSeq B μ (2 * B + 1) lam.transpose)

/-- Coefficient evaluation of `znStepChainDivBase`. -/
@[simp]
theorem coeff_znStepChainDivBase (n : ℕ) (lam μ ν : YoungDiagram) (B : ℕ) (d : ZMod n →₀ ℕ) :
    coeff d (znStepChainDivBase n lam μ ν B) =
      coeff (d + znBaseDeg n lam μ ν B)
        (znStepChain n ν.transpose.edgeSeq B μ (2 * B + 1) lam.transpose) := by rfl

/-- Factorization of the finite-window transfer chain by the minimal base-degree monomial. -/
theorem znStepChain_eq_monomial_mul_divBase (n : ℕ) (lam μ ν : YoungDiagram)
    {B : ℕ} (hB : znLegBound lam μ ν < B) :
    znStepChain n ν.transpose.edgeSeq B μ (2 * B + 1) lam.transpose =
      monomial (znBaseDeg n lam μ ν B) (1 : ℚ) * znStepChainDivBase n lam μ ν B := by
  ext d'; rw [coeff_monomial_one_mul]; split_ifs with hle
  · rw [coeff_znStepChainDivBase, tsub_add_cancel_of_le hle]
  · by_contra hne; exact hle (znBaseDeg_le_of_coeff_znStepChain_ne_zero n lam μ ν hB hne)

end ChainLowerBound

/-! ### 2. Normal-form expansion and finite-window skew-Schur matching -/

section NormalFormMatching

private lemma applyGammaMinusList_add {R : Type*} [CommRing R] (ys : List R)
    (Ψ₁ Ψ₂ : CompPartFock R) :
    applyGammaMinusList ys (Ψ₁ + Ψ₂) =
      applyGammaMinusList ys Ψ₁ + applyGammaMinusList ys Ψ₂ := by
  induction ys with
  | nil => rw [applyGammaMinusList_nil, applyGammaMinusList_nil, applyGammaMinusList_nil]
  | cons y ys ih =>
    rw [applyGammaMinusList_cons, applyGammaMinusList_cons, applyGammaMinusList_cons, ih, map_add]

private lemma applyGammaMinusList_zero {R : Type*} [CommRing R] (ys : List R) :
    applyGammaMinusList ys (0 : CompPartFock R) = 0 := by
  induction ys with
  | nil => rw [applyGammaMinusList_nil]
  | cons y ys ih => rw [applyGammaMinusList_cons, ih, map_zero]

private lemma applyGammaMinusList_smul {R : Type*} [CommRing R] (ys : List R) (c : R)
    (Ψ : CompPartFock R) :
    applyGammaMinusList ys (c • Ψ) = c • applyGammaMinusList ys Ψ := by
  induction ys with
  | nil => rw [applyGammaMinusList_nil, applyGammaMinusList_nil]
  | cons y ys ih => rw [applyGammaMinusList_cons, applyGammaMinusList_cons, ih, map_smul]

private lemma applyGammaMinusList_sum {R ι : Type*} [CommRing R] (ys : List R) (s : Finset ι)
    (f : ι → CompPartFock R) :
    applyGammaMinusList ys (∑ i ∈ s, f i) = ∑ i ∈ s, applyGammaMinusList ys (f i) := by
  classical induction s using Finset.induction with
  | empty => simpa using applyGammaMinusList_zero ys
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, applyGammaMinusList_add, ih, Finset.sum_insert ha]

private lemma znStepChain_normal_form_sum (n : ℕ) (lam μ ν : YoungDiagram)
    {B : ℕ} (hB : znLegBound lam μ ν < B) :
    let τ := ν.transpose.edgeSeq
    let ys := znMinusArgs n τ B (2 * B + 1)
    let xs := znPlusArgs n τ B (2 * B + 1)
    znStepChain n τ B μ (2 * B + 1) lam.transpose =
      (znCommDen n τ (-(B : ℤ) - 1) B)⁻¹ *
        ∑ η ∈ μ.subdiagrams,
          znWindowProd n (-(B : ℤ)) B ^ η.card *
            MvPolynomial.eval (fun i ↦ ys.get i)
              (TauCeti.skewSchurPoly ys.length (PS n) η lam.transpose) *
            MvPolynomial.eval (fun i ↦ xs.get i)
              (TauCeti.skewSchurPoly xs.length (PS n) η μ) := by
  classical
  dsimp only
  set τ := ν.transpose.edgeSeq
  set ys := znMinusArgs n τ B (2 * B + 1)
  set xs := znPlusArgs n τ B (2 * B + 1)
  have hB_neg : τ B ≠ 1 := by
    have hbL := le_max_left (max (lam.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0))
    have hbL2 := le_max_right (lam.rowLen 0) (ν.colLen 0)
    rw [show τ B = -1 from YoungDiagram.edgeSeq_eq_neg_one_of_ge (by
      rw [YoungDiagram.rowLen_transpose, znLegBound_def] at *; omega)]; decide
  have htop : (B : ℤ) - ((2 * B + 1 : ℕ) : ℤ) = -(B : ℤ) - 1 := by push_cast; ring
  have htop1 : -(B : ℤ) - 1 + 1 = -(B : ℤ) := by ring
  rw [znStepChain_eq_normal_form n hB_neg μ (2 * B + 1), htop, htop1]
  have hplus : gammaPlusListProd xs (partKet (PS n) μ) =
      ∑ η ∈ μ.subdiagrams,
        (MvPolynomial.eval (fun i ↦ xs.get i) (TauCeti.skewSchurPoly xs.length (PS n) η μ)) •
          partKet (PS n) η := by
    ext ξ; rw [gammaPlusListProd_partKet_apply, Finsupp.finsetSum_apply]
    have hket (η : YoungDiagram) : (partKet (PS n) η) ξ = if η = ξ then 1 else 0 := by
      rw [← partInner_partKet_left ξ, partInner_partKet]; simp only [eq_comm]
    simp only [Finsupp.smul_apply, smul_eq_mul, hket, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']
    by_cases hξ : ξ ≤ μ
    · rw [ite_eq_left (YoungDiagram.mem_subdiagrams.mpr hξ)]
    · rw [ite_eq_right (fun hm ↦ hξ (YoungDiagram.mem_subdiagrams.mp hm)),
        TauCeti.skewSchurPoly_eq_zero_of_not_le hξ, map_zero]
  have hcomp : compWeightOp (znWindowProd n (-(B : ℤ)) B)
        (toCompPartFock (PS n) (gammaPlusListProd xs (partKet (PS n) μ))) =
      ∑ η ∈ μ.subdiagrams,
        (znWindowProd n (-(B : ℤ)) B ^ η.card *
          MvPolynomial.eval (fun i ↦ xs.get i) (TauCeti.skewSchurPoly xs.length (PS n) η μ)) •
          compKet (PS n) η := by
    rw [hplus, map_sum, map_sum]; refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [map_smul, map_smul]; funext ξ
    rw [Pi.smul_apply, Pi.smul_apply, compWeightOp_apply, toCompPartFock_apply]
    change _ * (_ * compKet (PS n) η ξ) = _ * compKet (PS n) η ξ
    rw [compKet_apply]; split_ifs with hξ
    · subst hξ; ring
    · simp
  rw [hcomp, applyGammaMinusList_sum]
  change (znCommDen n τ (-(B : ℤ) - 1) B)⁻¹ *
      (∑ η ∈ μ.subdiagrams, applyGammaMinusList ys
        ((znWindowProd n (-(B : ℤ)) B ^ η.card *
          MvPolynomial.eval (fun i ↦ xs.get i) (TauCeti.skewSchurPoly xs.length (PS n) η μ)) •
            compKet (PS n) η)) lam.transpose = _
  rw [Finset.sum_apply]; congr 1; refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [applyGammaMinusList_smul, Pi.smul_apply, smul_eq_mul, applyGammaMinusList_compKet_apply]
  ring

private lemma list_eq_of_pairwise_lt {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b bs =>
      have hab : a = b := by
        have ha : a = b ∨ a ∈ bs := List.mem_cons.mp ((hmem a).mp List.mem_cons_self)
        have hb : b = a ∨ b ∈ as := List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)
        rcases ha with rfl | ha; · rfl
        rcases hb with rfl | hb; · rfl
        have := List.rel_of_pairwise_cons h₁ hb; have := List.rel_of_pairwise_cons h₂ ha; omega
      subst hab; congr 1
      refine ih (List.Pairwise.of_cons h₁) (List.Pairwise.of_cons h₂) fun x ↦ ?_
      have hx := hmem x; simp only [List.mem_cons] at hx
      refine ⟨fun h ↦ (hx.mp (Or.inr h)).resolve_left (ne_of_gt (List.rel_of_pairwise_cons h₁ h)),
        fun h ↦ (hx.mpr (Or.inr h)).resolve_left (ne_of_gt (List.rel_of_pairwise_cons h₂ h))⟩

private lemma znMinusArgs_eq_map_range (n : ℕ) {ν : YoungDiagram} {B : ℕ}
    (hcol : ν.colLen 0 < B) (hrow : ν.rowLen 0 < B) :
    znMinusArgs n ν.transpose.edgeSeq B (2 * B + 1) =
      (List.range (B + 1)).map fun r : ℕ ↦
        znWindowProd n (-(B : ℤ)) ((r : ℤ) - (ν.rowLen r : ℤ)) := by
  have hB : ν.transpose.edgeSeq B ≠ 1 := by
    rw [YoungDiagram.edgeSeq_eq_neg_one_of_ge (by rw [YoungDiagram.rowLen_transpose]; omega)]
    decide
  rw [znMinusArgs_eq_filter_map n hB (2 * B + 1)]
  have hfilt : ((List.range (2 * B + 1 + 1)).filter fun j : ℕ ↦
        ν.transpose.edgeSeq ((B : ℤ) - ((2 * B + 1 : ℕ) : ℤ) + (j : ℤ)) ≠ 1) =
      (List.range (B + 1)).map fun r : ℕ ↦ ((r : ℤ) - (ν.rowLen r : ℤ) + (B : ℤ) + 1).toNat := by
    refine list_eq_of_pairwise_lt (List.pairwise_lt_range.filter _)
      (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {r₁ r₂} h ↦ by
        have hanti := ν.rowLen_anti r₁ r₂ h.le
        have hr1 := ν.rowLen_anti 0 r₁ (Nat.zero_le r₁)
        have hr2 := ν.rowLen_anti 0 r₂ (Nat.zero_le r₂); omega)) fun j ↦ ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map]
    refine ⟨fun ⟨hj, hne⟩ ↦ ?_, fun ⟨r, hr, heq⟩ ↦ ?_⟩
    · have hnm : (B : ℤ) - ((2 * B + 1 : ℕ) : ℤ) + (j : ℤ) ∉ ν.transpose.mayaBeadSet :=
        mt YoungDiagram.edgeSeq_eq_one_iff.mpr hne
      obtain ⟨r, hr_eq⟩ := YoungDiagram.notMem_mayaBeadSet_iff.mp hnm
      rw [YoungDiagram.colLen_transpose] at hr_eq
      have hr_lt : r < B + 1 := by
        by_contra hge
        have hzero : ν.rowLen r = 0 :=
          YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
        rw [hzero] at hr_eq; push_cast at hr_eq; omega
      exact ⟨r, hr_lt, by push_cast at hr_eq; omega⟩
    · have hr0 := ν.rowLen_anti 0 r (Nat.zero_le r)
      refine ⟨by omega, mt YoungDiagram.edgeSeq_eq_one_iff.mp ?_⟩
      rw [YoungDiagram.notMem_mayaBeadSet_iff]; refine ⟨r, ?_⟩
      rw [YoungDiagram.colLen_transpose]; subst heq; push_cast; omega
  rw [hfilt, List.map_map]; refine List.map_congr_left fun r _ ↦ ?_
  have hr0 := ν.rowLen_anti 0 r (Nat.zero_le r)
  dsimp only [Function.comp_apply]; congr 1 <;> push_cast <;> omega

private lemma znPlusArgs_eq_map_range_reverse (n : ℕ) {ν : YoungDiagram} {B : ℕ}
    (hcol : ν.colLen 0 < B) (hrow : ν.rowLen 0 < B) :
    znPlusArgs n ν.transpose.edgeSeq B (2 * B + 1) =
      (List.range (B + 1)).reverse.map fun r : ℕ ↦
        znWindowProd n ((ν.transpose.rowLen r : ℤ) - (r : ℤ)) B := by
  have hB : ν.transpose.edgeSeq B ≠ 1 := by
    rw [YoungDiagram.edgeSeq_eq_neg_one_of_ge (by rw [YoungDiagram.rowLen_transpose]; omega)]
    decide
  rw [znPlusArgs_eq_filter_map n hB (2 * B + 1)]
  have hfilt : ((List.range (2 * B + 1 + 1)).filter fun j : ℕ ↦
        ν.transpose.edgeSeq ((B : ℤ) - ((2 * B + 1 : ℕ) : ℤ) + (j : ℤ)) = 1) =
      (List.range (B + 1)).reverse.map fun r : ℕ ↦
        ((ν.transpose.rowLen r : ℤ) - (r : ℤ) + (B : ℤ)).toNat := by
    refine list_eq_of_pairwise_lt (List.pairwise_lt_range.filter _)
      (List.pairwise_map.mpr (by
        have hrev : (List.range (B + 1)).reverse.Pairwise (fun a b ↦ b < a) :=
          List.pairwise_reverse.mpr List.pairwise_lt_range
        refine hrev.imp_of_mem fun {r₁ r₂} hr₁ hr₂ h ↦ ?_
        rw [List.mem_reverse, List.mem_range] at hr₁ hr₂
        have hanti := ν.transpose.rowLen_anti r₂ r₁ h.le; omega)) fun j ↦ ?_
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map, List.mem_reverse]
    refine ⟨fun ⟨hj, h1⟩ ↦ ?_, fun ⟨r, hr, heq⟩ ↦ ?_⟩
    · obtain ⟨r, hr_eq⟩ := YoungDiagram.mem_mayaBeadSet_iff.mp
        (YoungDiagram.edgeSeq_eq_one_iff.mp h1)
      have hr_lt : r < B + 1 := by
        by_contra hge
        have hzero : ν.transpose.rowLen r = 0 :=
          YoungDiagram.rowLen_eq_zero_of_colLen_le
            (by rw [YoungDiagram.colLen_transpose]; omega)
        rw [hzero] at hr_eq; push_cast at hr_eq; omega
      exact ⟨r, hr_lt, by push_cast at hr_eq; omega⟩
    · have hr0 : ν.transpose.rowLen r ≤ ν.colLen 0 :=
        (ν.transpose.rowLen_anti 0 r (Nat.zero_le r)).trans_eq (YoungDiagram.rowLen_transpose ν 0)
      refine ⟨by omega, YoungDiagram.edgeSeq_eq_one_iff.mpr ?_⟩
      rw [YoungDiagram.mem_mayaBeadSet_iff]; refine ⟨r, ?_⟩
      subst heq; push_cast; omega
  rw [hfilt, List.map_map]; refine List.map_congr_left fun r hr ↦ ?_
  rw [List.mem_reverse, List.mem_range] at hr
  dsimp only [Function.comp_apply]; congr 1; push_cast; omega

/-- Product $\prod_{s=0}^{B} q_s$ in `MvPowerSeries (ZMod n) ℚ`. -/
noncomputable def znProdY (n B : ℕ) : MvPowerSeries (ZMod n) ℚ :=
  ∏ s ∈ Finset.range (B + 1), MvPowerSeries.X (s : ZMod n)

/-- Definitional expansion of `znProdY`. -/
theorem znProdY_def (n B : ℕ) :
    znProdY n B = ∏ s ∈ Finset.range (B + 1), MvPowerSeries.X (s : ZMod n) := by rfl

/-- Product $\prod_{s=0}^{B} q_{-s}$ in `MvPowerSeries (ZMod n) ℚ`. -/
noncomputable def znProdX (n B : ℕ) : MvPowerSeries (ZMod n) ℚ :=
  ∏ s ∈ Finset.range (B + 1), MvPowerSeries.X (-(s : ZMod n))

/-- Definitional expansion of `znProdX`. -/
theorem znProdX_def (n B : ℕ) :
    znProdX n B = ∏ s ∈ Finset.range (B + 1), MvPowerSeries.X (-(s : ZMod n)) := by rfl

private noncomputable def znScaleY (n : ℕ) (ν : YoungDiagram) (B : ℕ) : PS n :=
  ∏ s ∈ Finset.Ico (ν.rowLen 0) (B + 1), MvPowerSeries.X (s : ZMod n)

private noncomputable def znScaleX (n : ℕ) (ν : YoungDiagram) (B : ℕ) : PS n :=
  ∏ s ∈ Finset.Ico (ν.transpose.rowLen 0) (B + 1), MvPowerSeries.X (-(s : ZMod n))

/-- Image of `znProdY n B` in `FormalSeriesField (ZMod n)`. -/
theorem algebraMap_znProdY (n B : ℕ) :
    algebraMap (MvPowerSeries (ZMod n) ℚ) (FormalSeriesField (ZMod n)) (znProdY n B) =
      znBoldQ n B * znQ n 0 := by
  rw [znProdY_def, znBoldQ_of_nonneg n (Nat.cast_nonneg B), Int.toNat_natCast,
    show Finset.range (B + 1) = insert 0 (Finset.Icc 1 B) by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.prod_insert (by simp), map_mul, map_prod, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun s _ ↦ by rw [znQ_def, qVar_def]
  · rw [Nat.cast_zero, znQ_def, qVar_def]

/-- Image of `znProdX n B` in `FormalSeriesField (ZMod n)`. -/
theorem algebraMap_znProdX (n B : ℕ) :
    algebraMap (MvPowerSeries (ZMod n) ℚ) (FormalSeriesField (ZMod n)) (znProdX n B) =
      (znBoldQ n (-(B : ℤ) - 1))⁻¹ := by
  rw [znProdX_def, znBoldQ_of_neg n (by omega), inv_inv,
    show (-(-(B : ℤ) - 1)).toNat = B + 1 by omega, map_prod]
  exact Finset.prod_congr rfl fun s _ ↦ by rw [znQ_def, qVar_def]

private lemma znProdY_eq_mul_clearW (n : ℕ) {ν : YoungDiagram} {B : ℕ} (hrow : ν.rowLen 0 ≤ B) :
    znProdY n B = znScaleY n ν B * rename (Equiv.neg (ZMod n)) (znClearW n ν) := by
  rw [znProdY_def, znScaleY, znClearW_def, map_prod, mul_comm,
    show Finset.range (B + 1) = Finset.range (ν.rowLen 0) ∪ Finset.Ico (ν.rowLen 0) (B + 1) by
      ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun s h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]
  congr 1; refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [rename_X]; change MvPowerSeries.X (s : ZMod n) = MvPowerSeries.X (-(-(s : ZMod n)))
  rw [neg_neg]

private lemma znProdX_eq_mul_clearW (n : ℕ) {ν : YoungDiagram} {B : ℕ} (hcol : ν.colLen 0 ≤ B) :
    znProdX n B = znScaleX n ν B * znClearW n ν.transpose := by
  rw [znProdX_def, znScaleX, znClearW_def, mul_comm,
    show Finset.range (B + 1) =
        Finset.range (ν.transpose.rowLen 0) ∪ Finset.Ico (ν.transpose.rowLen 0) (B + 1) by
      rw [YoungDiagram.rowLen_transpose]
      ext s; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun s h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]

private lemma znProdY_mul_znProdX (n B : ℕ) :
    znProdY n B * znProdX n B = MvPowerSeries.X (0 : ZMod n) * znWindowProd n (-(B : ℤ)) B := by
  have hY : znProdY n B = ∏ v ∈ Finset.Icc (0 : ℤ) B, MvPowerSeries.X (v : ZMod n) :=
    Finset.prod_bij (fun s _ ↦ (s : ℤ))
      (fun s hs ↦ by rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun v hv ↦ ⟨v.toNat, by rw [Finset.mem_Icc] at hv; rw [Finset.mem_range]; omega,
        by rw [Finset.mem_Icc] at hv; omega⟩)
      (fun _ _ ↦ by push_cast; rfl)
  have hX : znProdX n B = ∏ v ∈ Finset.Icc (-(B : ℤ)) 0, MvPowerSeries.X (v : ZMod n) :=
    Finset.prod_bij (fun s _ ↦ -(s : ℤ))
      (fun s hs ↦ by rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun v hv ↦ ⟨(-v).toNat, by rw [Finset.mem_Icc] at hv; rw [Finset.mem_range]; omega,
        by rw [Finset.mem_Icc] at hv; omega⟩)
      (fun _ _ ↦ by push_cast; rfl)
  rw [hY, hX, znWindowProd_eq_prod_Icc_neg, neg_neg,
    show Finset.Icc (0 : ℤ) B = insert 0 (Finset.Icc (1 : ℤ) B) by
      ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp), Int.cast_zero, mul_assoc,
    mul_comm (∏ v ∈ Finset.Icc 1 (B : ℤ), _),
    ← Finset.prod_union (Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega),
    show Finset.Icc (-(B : ℤ)) 0 ∪ Finset.Icc (1 : ℤ) B = Finset.Icc (-(B : ℤ)) B by
      ext v; simp only [Finset.mem_union, Finset.mem_Icc]; omega]

private lemma znWindowProd_neg_eq_scaleY_mul_clearedVar (n : ℕ) {ν : YoungDiagram} {B : ℕ}
    (hrow : ν.rowLen 0 < B) (r : ℕ) :
    znWindowProd n (-(B : ℤ)) ((r : ℤ) - (ν.rowLen r : ℤ)) =
      znScaleY n ν B * rename (Equiv.neg (ZMod n)) (znClearedVar n ν r) := by
  apply algebraMap_injective_formalSeriesField (ZMod n)
  set u : ℤ := (r : ℤ) - (ν.rowLen r : ℤ)
  have hu_ge : -(B : ℤ) ≤ u := by have := ν.rowLen_anti 0 r (Nat.zero_le r); omega
  have hlhs : algebraMap (PS n) (FormalSeriesField (ZMod n)) (znWindowProd n (-(B : ℤ)) u) =
      (znBoldQ n B * znQ n 0) * znConjEquiv n (znBoldQ n u) := by
    rw [znWindowProd_eq_prod_Icc_neg, neg_neg, map_prod]
    have heq : (∏ v ∈ Finset.Icc (-u) B,
          algebraMap (PS n) (FormalSeriesField (ZMod n)) (MvPowerSeries.X (v : ZMod n))) =
        ∏ v ∈ Finset.Icc (-u - 1 + 1) B, znQ n (v : ZMod n) := by
      rw [show -u - 1 + 1 = -u by ring]
      exact Finset.prod_congr rfl fun v _ ↦ by rw [znQ_def, qVar_def]
    rw [heq, ← znBoldQ_div_znBoldQ_of_le n (by omega : -u - 1 ≤ B), div_eq_mul_inv,
      znBoldQ_neg_sub_one_inv, mul_assoc]
  have hprod := congrArg (algebraMap (PS n) (FormalSeriesField (ZMod n)))
    (znProdY_eq_mul_clearW n hrow.le)
  rw [algebraMap_znProdY, map_mul, ← renameFormalSeriesFieldEquiv_algebraMap,
    ← znConjEquiv_def] at hprod
  have hcv := congrArg (znConjEquiv n) (algebraMap_znClearedVar n ν r)
  rw [map_mul, znConjEquiv_def, renameFormalSeriesFieldEquiv_algebraMap] at hcv
  rw [hlhs, map_mul, hcv, ← znConjEquiv_def, hprod]
  dsimp only [u]; ring

private lemma znWindowProd_pos_eq_scaleX_mul_clearedVar (n : ℕ) {ν : YoungDiagram} {B : ℕ}
    (hcol : ν.colLen 0 < B) (r : ℕ) :
    znWindowProd n ((ν.transpose.rowLen r : ℤ) - (r : ℤ)) B =
      znScaleX n ν B * znClearedVar n ν.transpose r := by
  apply algebraMap_injective_formalSeriesField (ZMod n)
  set v : ℤ := (r : ℤ) - (ν.transpose.rowLen r : ℤ)
  have hv_ge : -(B : ℤ) ≤ v := by
    have := (ν.transpose.rowLen_anti 0 r (Nat.zero_le r)).trans_eq
      (YoungDiagram.rowLen_transpose ν 0)
    omega
  have hlhs : algebraMap (PS n) (FormalSeriesField (ZMod n)) (znWindowProd n (-v) B) =
      (znBoldQ n (-(B : ℤ) - 1))⁻¹ * znBoldQ n v := by
    rw [znWindowProd_eq_prod_Icc_neg, neg_neg, map_prod]
    have heq : (∏ w ∈ Finset.Icc (-(B : ℤ)) v,
          algebraMap (PS n) (FormalSeriesField (ZMod n)) (MvPowerSeries.X (w : ZMod n))) =
        ∏ w ∈ Finset.Icc (-(B : ℤ) - 1 + 1) v, znQ n (w : ZMod n) := by
      rw [show -(B : ℤ) - 1 + 1 = -(B : ℤ) by ring]
      exact Finset.prod_congr rfl fun w _ ↦ by rw [znQ_def, qVar_def]
    rw [heq, ← znBoldQ_div_znBoldQ_of_le n (by omega : -(B : ℤ) - 1 ≤ v), div_eq_mul_inv, mul_comm]
  have hprod := congrArg (algebraMap (PS n) (FormalSeriesField (ZMod n)))
    (znProdX_eq_mul_clearW n hcol.le)
  rw [algebraMap_znProdX, map_mul] at hprod
  rw [show (ν.transpose.rowLen r : ℤ) - (r : ℤ) = -v by dsimp only [v]; ring, hlhs, map_mul,
    algebraMap_znClearedVar, hprod]; ring

private lemma eval_skewSchurPoly_eq_aeval {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (inner outer : YoungDiagram) (f : Fin m → R) :
    MvPolynomial.eval f (TauCeti.skewSchurPoly m R inner outer) =
      MvPolynomial.aeval f (TauCeti.skewSchurPoly m ℚ inner outer) := by
  classical
  rw [TauCeti.eval_skewSchurPoly, TauCeti.skewSchurPoly_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

private lemma aeval_mul_skewSchurPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) (inner outer : YoungDiagram) (c : R) (f : Fin m → R) :
    MvPolynomial.aeval (fun i ↦ c * f i) (TauCeti.skewSchurPoly m ℚ inner outer) =
      c ^ (outer.card - inner.card) *
        MvPolynomial.aeval f (TauCeti.skewSchurPoly m ℚ inner outer) := by
  classical
  rw [TauCeti.skewSchurPoly_eq_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, T.sum_weight]

private lemma rename_aeval_skewSchurPoly {σ τ : Type*} (e : σ ≃ τ) (m : ℕ)
    (inner outer : YoungDiagram) (f : Fin m → MvPowerSeries σ ℚ) :
    rename e (MvPolynomial.aeval f (TauCeti.skewSchurPoly m ℚ inner outer)) =
      MvPolynomial.aeval (fun i ↦ rename e (f i)) (TauCeti.skewSchurPoly m ℚ inner outer) := by
  classical
  rw [TauCeti.skewSchurPoly_eq_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ map_pow _ _ _

private lemma eval_znMinusArgs_skewSchur (n : ℕ) {ν : YoungDiagram} {B : ℕ}
    (hcol : ν.colLen 0 < B) (hrow : ν.rowLen 0 < B) (inner outer : YoungDiagram) :
    let ys := znMinusArgs n ν.transpose.edgeSeq B (2 * B + 1)
    MvPolynomial.eval (fun i ↦ ys.get i) (TauCeti.skewSchurPoly ys.length (PS n) inner outer) =
      znScaleY n ν B ^ (outer.card - inner.card) *
        rename (Equiv.neg (ZMod n))
          (MvPolynomial.aeval (fun r : Fin (B + 1) ↦ znClearedVar n ν r.1)
            (TauCeti.skewSchurPoly (B + 1) ℚ inner outer)) := by
  dsimp only; set ys := znMinusArgs n ν.transpose.edgeSeq B (2 * B + 1)
  have hys : ys = (List.range (B + 1)).map fun r : ℕ ↦
      znWindowProd n (-(B : ℤ)) ((r : ℤ) - (ν.rowLen r : ℤ)) :=
    znMinusArgs_eq_map_range n hcol hrow
  have hlen : ys.length = B + 1 := by rw [hys, List.length_map, List.length_range]
  have hsym := congrArg (MvPolynomial.eval (fun r : Fin (B + 1) ↦
        znWindowProd n (-(B : ℤ)) ((r.1 : ℤ) - (ν.rowLen r.1 : ℤ))))
      (TauCeti.rename_skewSchurPoly (R := PS n) inner outer (finCongr hlen))
  rw [MvPolynomial.eval_rename] at hsym
  have hfn : (fun i : Fin ys.length ↦ ys.get i) =
      (fun r : Fin (B + 1) ↦ znWindowProd n (-(B : ℤ)) ((r.1 : ℤ) - (ν.rowLen r.1 : ℤ))) ∘
        finCongr hlen := by
    funext i; simp only [Function.comp_apply, List.get_eq_getElem, finCongr_apply, Fin.val_cast]
    have hi : i.1 < B + 1 := hlen ▸ i.isLt
    simp only [hys, List.getElem_map, List.getElem_range]
  rw [hfn, hsym, eval_skewSchurPoly_eq_aeval]
  simp_rw [znWindowProd_neg_eq_scaleY_mul_clearedVar n hrow]
  rw [aeval_mul_skewSchurPoly, rename_aeval_skewSchurPoly]

private lemma eval_znPlusArgs_skewSchur (n : ℕ) {ν : YoungDiagram} {B : ℕ}
    (hcol : ν.colLen 0 < B) (hrow : ν.rowLen 0 < B) (inner outer : YoungDiagram) :
    let xs := znPlusArgs n ν.transpose.edgeSeq B (2 * B + 1)
    MvPolynomial.eval (fun i ↦ xs.get i) (TauCeti.skewSchurPoly xs.length (PS n) inner outer) =
      znScaleX n ν B ^ (outer.card - inner.card) *
        MvPolynomial.aeval (fun r : Fin (B + 1) ↦ znClearedVar n ν.transpose r.1)
          (TauCeti.skewSchurPoly (B + 1) ℚ inner outer) := by
  dsimp only; set xs := znPlusArgs n ν.transpose.edgeSeq B (2 * B + 1)
  have hxs : xs = (List.range (B + 1)).reverse.map fun r : ℕ ↦
      znWindowProd n ((ν.transpose.rowLen r : ℤ) - (r : ℤ)) B :=
    znPlusArgs_eq_map_range_reverse n hcol hrow
  have hlen : xs.length = B + 1 := by
    rw [hxs, List.length_map, List.length_reverse, List.length_range]
  let eqv : Fin xs.length ≃ Fin (B + 1) := (finCongr hlen).trans Fin.revPerm
  have hsym := congrArg (MvPolynomial.eval (fun r : Fin (B + 1) ↦
        znWindowProd n ((ν.transpose.rowLen r.1 : ℤ) - (r.1 : ℤ)) B))
      (TauCeti.rename_skewSchurPoly (R := PS n) inner outer eqv)
  rw [MvPolynomial.eval_rename] at hsym
  have hfn : (fun i : Fin xs.length ↦ xs.get i) =
      (fun r : Fin (B + 1) ↦ znWindowProd n ((ν.transpose.rowLen r.1 : ℤ) - (r.1 : ℤ)) B) ∘ eqv :=
    funext fun i ↦ by
      simp only [Function.comp_apply, List.get_eq_getElem, eqv, Equiv.trans_apply, finCongr_apply,
        Fin.revPerm_apply, Fin.val_rev, Fin.val_cast]
      have hi : i.1 < B + 1 := hlen ▸ i.isLt
      simp only [hxs, List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
      have hidx : B + 1 - (i.1 + 1) = B + 1 - 1 - i.1 := by omega
      rw [hidx]
  rw [hfn, hsym, eval_skewSchurPoly_eq_aeval]
  simp_rw [znWindowProd_pos_eq_scaleX_mul_clearedVar n hcol]
  rw [aeval_mul_skewSchurPoly]

/-- Common clearing denominator in `MvPowerSeries (ZMod n) ℚ` for the skew-Schur sum. -/
noncomputable def znClearedDen (n : ℕ) (lam μ ν : YoungDiagram) : MvPowerSeries (ZMod n) ℚ :=
  MvPowerSeries.X (0 : ZMod n) ^ μ.card *
    rename (Equiv.neg (ZMod n)) (znClearW n ν) ^ lam.transpose.card *
    znClearW n ν.transpose ^ μ.card

/-- Definitional expansion of `znClearedDen`. -/
theorem znClearedDen_def (n : ℕ) (lam μ ν : YoungDiagram) :
    znClearedDen n lam μ ν =
      MvPowerSeries.X (0 : ZMod n) ^ μ.card *
        rename (Equiv.neg (ZMod n)) (znClearW n ν) ^ lam.transpose.card *
        znClearW n ν.transpose ^ μ.card := by rfl

/-- Cleared skew-Schur sum in `MvPowerSeries (ZMod n) ℚ`. -/
noncomputable def znSkewSumCleared (n : ℕ) (lam μ ν : YoungDiagram) : MvPowerSeries (ZMod n) ℚ :=
  ∑ η ∈ μ.subdiagrams,
    MvPowerSeries.X (0 : ZMod n) ^ (μ.card - η.card) *
      rename (Equiv.neg (ZMod n)) (znClearW n ν) ^ η.card *
      znClearW n ν.transpose ^ η.card *
      (rename (Equiv.neg (ZMod n)) (znSkewSchurCleared n lam.transpose η ν) *
        znSkewSchurCleared n μ η ν.transpose)

/-- Finite-window truncation of the cleared skew-Schur sum to `B + 1` variables. -/
noncomputable def znSkewSumTrunc (n : ℕ) (lam μ ν : YoungDiagram) (B : ℕ) :
    MvPowerSeries (ZMod n) ℚ :=
  ∑ η ∈ μ.subdiagrams,
    MvPowerSeries.X (0 : ZMod n) ^ (μ.card - η.card) *
      rename (Equiv.neg (ZMod n)) (znClearW n ν) ^ η.card *
      znClearW n ν.transpose ^ η.card *
      (rename (Equiv.neg (ZMod n))
          (MvPolynomial.aeval (fun r : Fin (B + 1) ↦ znClearedVar n ν r.1)
            (TauCeti.skewSchurPoly (B + 1) ℚ η lam.transpose)) *
        MvPolynomial.aeval (fun r : Fin (B + 1) ↦ znClearedVar n ν.transpose r.1)
          (TauCeti.skewSchurPoly (B + 1) ℚ η μ))

/-- Cleared finite-window transfer-chain identity matching `znStepChain` with `znSkewSumTrunc`. -/
theorem znClearedDen_mul_znStepChain_eq (n : ℕ) (lam μ ν : YoungDiagram)
    {B : ℕ} (hB : znLegBound lam μ ν < B) :
    znClearedDen n lam μ ν * znStepChain n ν.transpose.edgeSeq B μ (2 * B + 1) lam.transpose =
      (znProdY n B ^ lam.transpose.card * znProdX n B ^ μ.card) *
        ((znCommDen n ν.transpose.edgeSeq (-(B : ℤ) - 1) B)⁻¹ *
          znSkewSumTrunc n lam μ ν B) := by
  have hbL := le_max_left (max (lam.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0))
  have hbR := le_max_right (max (lam.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0))
  have hcol : ν.colLen 0 < B := by
    have := le_max_right (lam.rowLen 0) (ν.colLen 0); rw [znLegBound_def] at hB; omega
  have hrow : ν.rowLen 0 < B := by
    have := le_max_right (μ.colLen 0) (ν.rowLen 0); rw [znLegBound_def] at hB; omega
  rw [znStepChain_normal_form_sum n lam μ ν hB,
    mul_left_comm (znClearedDen n lam μ ν),
    mul_left_comm (znProdY n B ^ lam.transpose.card * znProdX n B ^ μ.card)]
  congr 1; rw [Finset.mul_sum, znSkewSumTrunc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  have hημ : η.card ≤ μ.card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp hη))
  rw [eval_znMinusArgs_skewSchur n hcol hrow, eval_znPlusArgs_skewSchur n hcol hrow]
  by_cases hηlam : η ≤ lam.transpose
  · have hηl : η.card ≤ lam.transpose.card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hηlam)
    set q0p : PS n := MvPowerSeries.X (0 : ZMod n)
    set WY : PS n := rename (Equiv.neg (ZMod n)) (znClearW n ν)
    set WX : PS n := znClearW n ν.transpose
    set S1 : PS n := rename (Equiv.neg (ZMod n))
      (MvPolynomial.aeval (fun r : Fin (B + 1) ↦ znClearedVar n ν r.1)
        (TauCeti.skewSchurPoly (B + 1) ℚ η lam.transpose))
    set S2 : PS n := MvPolynomial.aeval (fun r : Fin (B + 1) ↦ znClearedVar n ν.transpose r.1)
      (TauCeti.skewSchurPoly (B + 1) ℚ η μ)
    have hq0_split : q0p ^ μ.card = q0p ^ (μ.card - η.card) * q0p ^ η.card := by
      rw [← pow_add, Nat.sub_add_cancel hημ]
    have hWY_split : WY ^ lam.transpose.card =
        WY ^ η.card * WY ^ (lam.transpose.card - η.card) := by
      rw [← pow_add, Nat.add_sub_of_le hηl]
    have hWX_split : WX ^ μ.card = WX ^ η.card * WX ^ (μ.card - η.card) := by
      rw [← pow_add, Nat.add_sub_of_le hημ]
    have hPY_split : znProdY n B ^ lam.transpose.card =
        znProdY n B ^ η.card * znProdY n B ^ (lam.transpose.card - η.card) := by
      rw [← pow_add, Nat.add_sub_of_le hηl]
    have hPX_split : znProdX n B ^ μ.card =
        znProdX n B ^ η.card * znProdX n B ^ (μ.card - η.card) := by
      rw [← pow_add, Nat.add_sub_of_le hημ]
    have hPY_w := znProdY_eq_mul_clearW n hrow.le
    have hPX_w := znProdX_eq_mul_clearW n hcol.le
    have hYX := znProdY_mul_znProdX n B
    dsimp only [znClearedDen]
    change (q0p ^ μ.card * WY ^ lam.transpose.card * WX ^ μ.card) *
        (znWindowProd n (-(B : ℤ)) B ^ η.card *
          (znScaleY n ν B ^ (lam.transpose.card - η.card) * S1) *
          (znScaleX n ν B ^ (μ.card - η.card) * S2)) = _
    rw [hq0_split, hWY_split, hWX_split, hPY_split, hPX_split]
    calc (q0p ^ (μ.card - η.card) * q0p ^ η.card *
            (WY ^ η.card * WY ^ (lam.transpose.card - η.card)) *
            (WX ^ η.card * WX ^ (μ.card - η.card))) *
          (znWindowProd n (-(B : ℤ)) B ^ η.card *
            (znScaleY n ν B ^ (lam.transpose.card - η.card) * S1) *
            (znScaleX n ν B ^ (μ.card - η.card) * S2))
        = (q0p * znWindowProd n (-(B : ℤ)) B) ^ η.card *
          (znScaleY n ν B * WY) ^ (lam.transpose.card - η.card) *
          (znScaleX n ν B * WX) ^ (μ.card - η.card) *
          (q0p ^ (μ.card - η.card) * WY ^ η.card * WX ^ η.card * (S1 * S2)) := by
            simp only [mul_pow]; ring
      _ = (znProdY n B * znProdX n B) ^ η.card *
          znProdY n B ^ (lam.transpose.card - η.card) *
          znProdX n B ^ (μ.card - η.card) *
          (q0p ^ (μ.card - η.card) * WY ^ η.card * WX ^ η.card * (S1 * S2)) := by
            rw [← hYX, ← hPY_w, ← hPX_w]
      _ = _ := by rw [mul_pow]; ring
  · rw [TauCeti.skewSchurPoly_eq_zero_of_not_le hηlam, map_zero, map_zero]; ring

private lemma coeff_rename_eq_of_le {σ : Type*} (e : σ ≃ σ) {f₁ f₂ : MvPowerSeries σ ℚ} {K : ℕ}
    (hf : ∀ u : σ →₀ ℕ, u.degree ≤ K → coeff u f₁ = coeff u f₂)
    {d : σ →₀ ℕ} (hd : d.degree ≤ K) : coeff d (rename e f₁) = coeff d (rename e f₂) := by
  classical
  obtain ⟨d₀, rfl⟩ : ∃ d₀, Finsupp.embDomain e.toEmbedding d₀ = d :=
    ⟨d.comapDomain e e.injective.injOn, by
      ext c; obtain ⟨g, rfl⟩ := e.surjective c
      simp [Finsupp.embDomain_apply, Finsupp.comapDomain_apply]⟩
  have hdeg : (Finsupp.embDomain e.toEmbedding d₀).degree = d₀.degree := by
    rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.embDomain_eq_mapDomain,
      Finsupp.mapDomain_support_of_injective e.toEmbedding.injective,
      Finset.sum_image (fun _ _ _ _ h ↦ e.toEmbedding.injective h)]
    exact Finset.sum_congr rfl fun c _ ↦
      Finsupp.mapDomain_apply_of_injective e.toEmbedding.injective d₀ c
  rw [show rename e f₁ = rename e.toEmbedding f₁ from rfl,
    show rename e f₂ = rename e.toEmbedding f₂ from rfl,
    coeff_embDomain_rename, coeff_embDomain_rename]
  exact hf d₀ (hdeg ▸ hd)

/-- Coefficient stabilization of the truncated cleared skew-Schur sum `znSkewSumTrunc`. -/
theorem coeff_znSkewSumTrunc_eq (n : ℕ) (lam μ ν : YoungDiagram)
    {B K : ℕ} (hKB : K ≤ B) {d : ZMod n →₀ ℕ} (hd : d.degree ≤ K) :
    coeff d (znSkewSumTrunc n lam μ ν B) = coeff d (znSkewSumCleared n lam μ ν) := by
  rw [znSkewSumTrunc, znSkewSumCleared, map_sum, map_sum]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  refine coeff_mul_eq_of_le (fun _ _ ↦ rfl) (fun e he ↦ ?_) hd
  refine coeff_mul_eq_of_le (fun f hf ↦ coeff_rename_eq_of_le (Equiv.neg (ZMod n))
      (fun u hu ↦ (coeff_znSkewSchurCleared_eq n lam.transpose η ν (by omega)).symm) hf)
    (fun f hf ↦ (coeff_znSkewSchurCleared_eq n μ η ν.transpose (by omega)).symm) he

/-- Image of `znSkewSumCleared` in `FormalSeriesField (ZMod n)` as `znClearedDen` times the
field-valued skew-Schur sum. -/
theorem algebraMap_znSkewSumCleared (n : ℕ) (lam μ ν : YoungDiagram) :
    algebraMap (MvPowerSeries (ZMod n) ℚ) (FormalSeriesField (ZMod n))
        (znSkewSumCleared n lam μ ν) =
      algebraMap (MvPowerSeries (ZMod n) ℚ) (FormalSeriesField (ZMod n))
          (znClearedDen n lam μ ν) *
        ∑ η ∈ μ.subdiagrams, znQ n 0 ^ (-(η.card : ℤ)) *
          znConjEquiv n (znSkewSchurEval n lam.transpose η ν) *
          znSkewSchurEval n μ η ν.transpose := by
  rw [znSkewSumCleared, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  have hημ : η.card ≤ μ.card :=
    Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr (YoungDiagram.mem_subdiagrams.mp hη))
  by_cases hηlam : η ≤ lam.transpose
  · have hηl : η.card ≤ lam.transpose.card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hηlam)
    have hq0_ne : znQ n 0 ≠ 0 := znQ_ne_zero n 0
    have hWY_ne : znConjEquiv n (algebraMap (PS n) (FormalSeriesField (ZMod n))
        (znClearW n ν)) ≠ 0 :=
      (znConjEquiv n).map_ne_zero_iff.mpr (algebraMap_znClearW_ne_zero n ν)
    have hWX_ne : algebraMap (PS n) (FormalSeriesField (ZMod n)) (znClearW n ν.transpose) ≠ 0 :=
      algebraMap_znClearW_ne_zero n ν.transpose
    simp only [znClearedDen_def, znSkewSchurEval_def, map_div₀, map_mul, map_pow,
      znConjEquiv_def, renameFormalSeriesFieldEquiv_algebraMap, ← qVar_def, ← znQ_def]
    simp only [← renameFormalSeriesFieldEquiv_algebraMap (Equiv.neg (ZMod n)) (znClearW n ν),
      ← znConjEquiv_def]
    have hq0_pow : znQ n 0 ^ μ.card * znQ n 0 ^ (-(η.card : ℤ)) = znQ n 0 ^ (μ.card - η.card) := by
      rw [← zpow_natCast (znQ n 0), ← zpow_add₀ hq0_ne, ← zpow_natCast]; congr 1; omega
    have hWY_pow : znConjEquiv n (algebraMap (PS n) (FormalSeriesField (ZMod n))
          (znClearW n ν)) ^ lam.transpose.card =
        znConjEquiv n (algebraMap (PS n) (FormalSeriesField (ZMod n)) (znClearW n ν)) ^ η.card *
          znConjEquiv n (algebraMap (PS n) (FormalSeriesField (ZMod n))
            (znClearW n ν)) ^ (lam.transpose.card - η.card) := by
      rw [← pow_add, Nat.add_sub_of_le hηl]
    have hWX_pow : algebraMap (PS n) (FormalSeriesField (ZMod n))
          (znClearW n ν.transpose) ^ μ.card =
        algebraMap (PS n) (FormalSeriesField (ZMod n)) (znClearW n ν.transpose) ^ η.card *
          algebraMap (PS n) (FormalSeriesField (ZMod n))
            (znClearW n ν.transpose) ^ (μ.card - η.card) := by
      rw [← pow_add, Nat.add_sub_of_le hημ]
    rw [hWY_pow, hWX_pow]
    set A := znQ n 0 ^ (μ.card - η.card)
    set B1 := znConjEquiv n (algebraMap (PS n) (FormalSeriesField (ZMod n)) (znClearW n ν)) ^ η.card
    set B2 := znConjEquiv n (algebraMap (PS n) (FormalSeriesField (ZMod n))
      (znClearW n ν)) ^ (lam.transpose.card - η.card)
    set C1 := algebraMap (PS n) (FormalSeriesField (ZMod n)) (znClearW n ν.transpose) ^ η.card
    set C2 := algebraMap (PS n) (FormalSeriesField (ZMod n))
      (znClearW n ν.transpose) ^ (μ.card - η.card)
    have hB2_ne : B2 ≠ 0 := pow_ne_zero _ hWY_ne
    have hC2_ne : C2 ≠ 0 := pow_ne_zero _ hWX_ne
    calc A * B1 * C1 *
          (algebraMap (PS n) (FormalSeriesField (ZMod n))
              (rename (Equiv.neg (ZMod n)) (znSkewSchurCleared n lam.transpose η ν)) *
            algebraMap (PS n) (FormalSeriesField (ZMod n)) (znSkewSchurCleared n μ η ν.transpose))
        = (znQ n 0 ^ μ.card * znQ n 0 ^ (-(η.card : ℤ))) * (B1 * C1) *
            (algebraMap (PS n) (FormalSeriesField (ZMod n))
                (rename (Equiv.neg (ZMod n)) (znSkewSchurCleared n lam.transpose η ν)) *
              algebraMap (PS n) (FormalSeriesField (ZMod n))
                (znSkewSchurCleared n μ η ν.transpose)) := by
            rw [hq0_pow]; ring
      _ = _ := by field_simp [hB2_ne, hC2_ne]
  · have h0 : znSkewSchurCleared n lam.transpose η ν = 0 := by
      ext d
      rw [coeff_znSkewSchurCleared_eq n lam.transpose η ν (M := d.degree + 1) (Nat.lt_succ_self _),
        TauCeti.skewSchurPoly_eq_zero_of_not_le hηlam, map_zero, map_zero]
    rw [znSkewSchurEval_of_not_le n hηlam ν, h0, map_zero, map_zero, zero_mul, mul_zero,
      map_zero, mul_zero, zero_mul, mul_zero]

end NormalFormMatching

end Papers.arxiv_2512_24196
