module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Vargas-Montoya, "On the Algebraic
   Independence of $E$- and $G$-Functions, I: A $p$-adic Criterion", arXiv:2502.00768,
   https://arxiv.org/abs/2502.00768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00768.Antecedent

/-!
# Composite Passage Matrices, Integrality of $\mathcal{M}\mathcal{F}(K)$, and Minor Congruences

Formalization of Section 4.1 (proof of Theorem 3.1(i): $\mathcal{M}\mathcal{F}(K) \subseteq
1 + z \mathcal{O}_K⟦z⟧$) and Section 5.1 through Lemma 5.2 (`lemm_h_m` and `lemm_congruences`)
of Daniel Vargas-Montoya, *On the Algebraic Independence of $E$- and $G$-Functions, I: A $p$-adic
Criterion* (`arXiv:2502.00768v3`).

## Main declarations

- `psModNormLe`, `invOneAddZ`, `exists_E0K_of_forall_coeff_sub_le_pow`: congruence & Cauchy helpers.
- `compPassageE0K`, `iterFrobAntecedent_props` (**Corollary 1**, `prop_ant`): iterated antecedents.
- `inOneAddZInt_of_memMF` (**Theorem 5(i)**): integrality $f \in 1 + z \mathcal{O}_K⟦z⟧$.
- `levelGaugeE0K`, `exists_cartier_uniformPart_gauge` (**Lemma 3**, `lemm_h_m`): unit gauges.
- `minorProdE0K`, `minorProdE0K_props` (**Lemma 4**, `lemm_congruences`): $2 \times 2$ minors.

## Source correspondence

`arXiv:2502.00768v3`, Section 5.1 (`prop_ant`), Section 5.2 (`inOneAddZInt_of_memMF`),
and Section 6.1 (Lemmas 3–4).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00768

open Filter LaurentSeries
open scoped Topology IntermediateField Polynomial PowerSeries Matrix

/-! ### 0. Inductive helpers for iterated Frobenius antecedents -/
section IteratedFrobeniusAntecedent
private lemma cartier_iterate_eq_pow {R : Type*} [CommSemiring R] (p m : ℕ) (f : R⟦X⟧) :
    ((PowerSeries.cartier R p 0)^[m] f) = PowerSeries.cartier R (p ^ m) 0 f := by
  induction m generalizing f with
  | zero => ext k; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]; ext k
    simp [PowerSeries.coeff_cartier, pow_succ', mul_assoc]
private lemma matCartier_powDiag_conj (p : ℕ) {K : Type*} [CommRing K] {n : ℕ}
    (c₁ c₂ : K) (M : Matrix (Fin n) (Fin n) K⟦X⟧) :
    matCartier p ((powDiag c₁ n).map PowerSeries.C * M * (powDiag c₂ n).map PowerSeries.C) =
      (powDiag c₁ n).map PowerSeries.C * matCartier p M * (powDiag c₂ n).map PowerSeries.C := by
  refine Matrix.ext fun i j ↦ ?_
  have hC1 : ∀ (c : K) (g : K⟦X⟧), PowerSeries.cartier K p 0 (PowerSeries.C c * g) =
      PowerSeries.C c * PowerSeries.cartier K p 0 g := fun c g ↦ by
    ext d; simp [PowerSeries.coeff_cartier, PowerSeries.coeff_C_mul]
  have hC2 : ∀ (c : K) (g : K⟦X⟧), PowerSeries.cartier K p 0 (g * PowerSeries.C c) =
      PowerSeries.cartier K p 0 g * PowerSeries.C c := fun c g ↦ by rw [mul_comm g, hC1, mul_comm]
  rw [matCartier_apply, mul_powDiag_map (PowerSeries.C (R := K)),
    powDiag_map_mul (PowerSeries.C (R := K)), hC2, hC1,
    mul_powDiag_map (PowerSeries.C (R := K)), powDiag_map_mul (PowerSeries.C (R := K)),
    matCartier_apply]
private lemma iterFrobAntecedent_aux (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) (k : ℕ) :
    let ak := (frobAntecedentE0K p)^[k] a
    let ak_ps := fun j ↦ e0kToPS p K (ak j)
    IsMomAtZero ak_ps ∧ MemMK p K ((eulerCompanion ak).map Subtype.val) ∧
      (∀ f : K⟦X⟧, InOneAddZ K f →
        eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0 →
        eulerDiffEval (psEulerDeriv K) ak_ps (PowerSeries.cartier K (p ^ k) 0 f) = 0) ∧
      uniformPart (eulerCompanion ak_ps) =
        (powDiag (((p : K) ^ k)⁻¹) n).map PowerSeries.C *
          matCartier (p ^ k) (uniformPart (eulerCompanion (fun j ↦ e0kToPS p K (a j)))) *
          (powDiag ((p : K) ^ k) n).map PowerSeries.C := by
  induction k with
  | zero =>
    dsimp only; refine ⟨ha_mom, hA, fun f _ hf ↦ by
      have h1 : PowerSeries.cartier K 1 0 f = f := PowerSeries.ext fun d ↦ by simp
      rwa [Function.iterate_zero_apply, pow_zero, h1], ?_⟩
    have h2 : (powDiag (1 : K) n).map PowerSeries.C = (1 : Matrix (Fin n) (Fin n) K⟦X⟧) := by
      rw [powDiag_one]
      exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have h3 : ∀ M : Matrix (Fin n) (Fin n) K⟦X⟧, matCartier 1 M = M := fun M ↦
      Matrix.ext fun i j ↦ PowerSeries.ext fun d ↦ by simp [matCartier_apply]
    rw [Function.iterate_zero_apply, pow_zero, pow_zero, inv_one, h2, one_mul, mul_one, h3]
  | succ k ih =>
    obtain ⟨hmom_k, hmem_k, hsol_k, hunif_k⟩ := ih
    have hstep := frobAntecedent_step p K hmom_k hmem_k
    have hsucc_eq : (frobAntecedentE0K p)^[k + 1] a =
        frobAntecedentE0K p ((frobAntecedentE0K p)^[k] a) :=
      Function.iterate_succ_apply' (frobAntecedentE0K p) k a
    dsimp only; rw [hsucc_eq]
    refine ⟨hstep.2.1, hstep.2.2.2.2.1, fun f hf0 hf ↦ ?_, ?_⟩
    · rw [← cartier_iterate_eq_pow, Function.iterate_succ_apply', cartier_iterate_eq_pow]
      have hcart0 : InOneAddZ K (PowerSeries.cartier K (p ^ k) 0 f) := by
        rw [inOneAddZ_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_cartier, mul_zero, add_zero,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact (inOneAddZ_def K f).mp hf0
      exact hstep.2.2.1 _ hcart0 (hsol_k f hf0 hf)
    · rw [hstep.2.2.2.1, hunif_k, matCartier_powDiag_conj]
      have hcart_pow : ∀ M : Matrix (Fin n) (Fin n) K⟦X⟧,
          matCartier p (matCartier (p ^ k) M) = matCartier (p ^ (k + 1)) M := fun M ↦ by
        rw [← iterate_matCartier p k M, ← Function.iterate_succ_apply' (matCartier p) k M,
          iterate_matCartier]
      have hdiag_mul : ∀ (c₁ c₂ : K),
          (powDiag c₁ n).map PowerSeries.C * (powDiag c₂ n).map PowerSeries.C =
            (powDiag (c₁ * c₂) n).map PowerSeries.C := fun c₁ c₂ ↦ by
        rw [← (PowerSeries.C (R := K)).mapMatrix_apply,
          ← (PowerSeries.C (R := K)).mapMatrix_apply, ← map_mul, powDiag_mul]; rfl
      rw [hcart_pow]
      let YM := matCartier (p ^ (k + 1))
        (uniformPart (eulerCompanion (fun j ↦ e0kToPS p K (a j))))
      have hassoc : (powDiag (p : K)⁻¹ n).map PowerSeries.C *
          ((powDiag (((p : K) ^ k)⁻¹) n).map PowerSeries.C * YM *
            (powDiag ((p : K) ^ k) n).map PowerSeries.C) * (powDiag (p : K) n).map PowerSeries.C =
          ((powDiag (p : K)⁻¹ n).map PowerSeries.C *
            (powDiag (((p : K) ^ k)⁻¹) n).map PowerSeries.C) * YM *
          ((powDiag ((p : K) ^ k) n).map PowerSeries.C * (powDiag (p : K) n).map PowerSeries.C) :=
        by simp only [mul_assoc]
      rw [hassoc, hdiag_mul, hdiag_mul, mul_comm (p : K)⁻¹ _, ← mul_inv, ← pow_succ (p : K) k]
end IteratedFrobeniusAntecedent

/-! ### 1. Ultrametric power-series congruence helpers and Cauchy convergence in $E_{0, K}$ -/

section CongruenceHelpers

/-- Coefficientwise ultrametric congruence $\lVert [z^k](F - G) \rVert \le r$ for all $k \ge 0$. -/
def psModNormLe {K : Type*} [NormedField K] (r : ℝ) (F G : K⟦X⟧) : Prop :=
  ∀ k : ℕ, ‖(F - G).coeff k‖ ≤ r

theorem psModNormLe_iff {K : Type*} [NormedField K] (r : ℝ) (F G : K⟦X⟧) :
    psModNormLe r F G ↔ ∀ k : ℕ, ‖(F - G).coeff k‖ ≤ r := by rfl
theorem psModNormLe_refl {K : Type*} [NormedField K] {r : ℝ} (hr : 0 ≤ r)
    (F : K⟦X⟧) : psModNormLe r F F := fun _ ↦ by simp [hr]
theorem psModNormLe_symm {K : Type*} [NormedField K] {r : ℝ} {F G : K⟦X⟧}
    (h : psModNormLe r F G) : psModNormLe r G F := fun k ↦ by
  rw [← neg_sub, map_neg, norm_neg]; exact h k
theorem psModNormLe_trans {K : Type*} [NormedField K] [IsUltrametricDist K] {r : ℝ} {F G H : K⟦X⟧}
    (h₁ : psModNormLe r F G) (h₂ : psModNormLe r G H) : psModNormLe r F H := fun k ↦ by
  rw [show F - H = (F - G) + (G - H) by abel, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h₁ k) (h₂ k))
theorem psModNormLe_mono {K : Type*} [NormedField K] {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) {F G : K⟦X⟧} (h : psModNormLe r₁ F G) :
    psModNormLe r₂ F G := fun k ↦ (h k).trans hr
theorem psModNormLe_mul_left {K : Type*} [NormedField K] [IsUltrametricDist K] {r : ℝ} (hr : 0 ≤ r)
    {H F G : K⟦X⟧} (hH : ∀ k : ℕ, ‖H.coeff k‖ ≤ 1) (h : psModNormLe r F G) :
    psModNormLe r (H * F) (H * G) := fun k ↦ by
  rw [← mul_sub, PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun ij _ ↦ ?_
  rw [norm_mul]
  exact (mul_le_mul (hH ij.1) (h ij.2) (norm_nonneg _) zero_le_one).trans_eq (one_mul r)
theorem psModNormLe_mul_right {K : Type*} [NormedField K] [IsUltrametricDist K] {r : ℝ} (hr : 0 ≤ r)
    {F G H : K⟦X⟧} (h : psModNormLe r F G) (hH : ∀ k : ℕ, ‖H.coeff k‖ ≤ 1) :
    psModNormLe r (F * H) (G * H) := fun k ↦ by
  rw [mul_comm F H, mul_comm G H]; exact psModNormLe_mul_left hr hH h k
theorem psModNormLe_cartier {K : Type*} [NormedField K] (q : ℕ) {r : ℝ}
    {F G : K⟦X⟧} (h : psModNormLe r F G) :
    psModNormLe r (PowerSeries.cartier K q 0 F) (PowerSeries.cartier K q 0 G) := fun k ↦ by
  rw [← map_sub, PowerSeries.coeff_cartier]; exact h _
theorem psModNormLe_expand {K : Type*} [NormedField K] (q : ℕ) (hq : q ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) {F G : K⟦X⟧} (h : psModNormLe r F G) :
    psModNormLe r (PowerSeries.expand q hq F) (PowerSeries.expand q hq G) := fun k ↦ by
  rw [← map_sub, PowerSeries.coeff_expand]; split_ifs <;> [exact h _; (rw [norm_zero]; exact hr)]
theorem psModNormLe_iterate_psEulerDeriv {K : Type*} [NormedField K] [IsUltrametricDist K] (i : ℕ)
    {r : ℝ} (_hr : 0 ≤ r) {F G : K⟦X⟧} (h : psModNormLe r F G) :
    psModNormLe r ((psEulerDeriv K)^[i] F) ((psEulerDeriv K)^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    intro k; simp only [Function.iterate_succ_apply']
    rw [← map_sub (psEulerDeriv K), coeff_psEulerDeriv, norm_mul]
    exact (mul_le_mul (IsUltrametricDist.norm_natCast_le_one K k) (ih k)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul r)

theorem cartier_mul_expand {R : Type*} [CommRing R] {p : ℕ} (hp : p ≠ 0)
    (A d : R⟦X⟧) :
    PowerSeries.cartier R p 0 (A * PowerSeries.expand p hp d) =
      PowerSeries.cartier R p 0 A * d := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  ext k
  rw [PowerSeries.coeff_cartier, add_zero, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  let emb : ℕ × ℕ ↪ ℕ × ℕ :=
    ⟨fun ab ↦ (p * ab.1, p * ab.2), fun ⦃ab₁ ab₂⦄ h ↦ by
      have h1 := Prod.mk.inj h
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp_pos h1.1)
        (Nat.eq_of_mul_eq_mul_left hp_pos h1.2)⟩
  have hsub : (Finset.antidiagonal k).map emb ⊆ Finset.antidiagonal (p * k) := fun xy hxy ↦ by
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_map.mp hxy
    refine Finset.mem_antidiagonal.mpr ?_
    change p * ab.1 + p * ab.2 = p * k
    rw [← mul_add, Finset.mem_antidiagonal.mp hab]
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    change A.coeff (p * ab.1) * (PowerSeries.expand p hp d).coeff (p * ab.2) = _
    rw [PowerSeries.coeff_cartier, add_zero, PowerSeries.coeff_expand,
      ite_eq_left_iff.mpr fun h ↦ (h ⟨ab.2, rfl⟩).elim, Nat.mul_div_cancel_left ab.2 hp_pos]
  · intro xy hxy hnot
    by_cases hp2 : p ∣ xy.2
    · obtain ⟨b, hb⟩ := hp2
      have hsum : xy.1 + p * b = p * k := hb ▸ Finset.mem_antidiagonal.mp hxy
      obtain ⟨a, ha⟩ : p ∣ xy.1 :=
        (Nat.dvd_add_left (dvd_mul_right p b)).mp (hsum ▸ dvd_mul_right p k)
      exfalso
      apply hnot
      refine Finset.mem_map.mpr ⟨(a, b), Finset.mem_antidiagonal.mpr ?_, Prod.ext ha.symm hb.symm⟩
      exact Nat.eq_of_mul_eq_mul_left hp_pos (by linarith)
    · rw [PowerSeries.coeff_expand, ite_eq_right_iff.mpr fun h ↦ (hp2 h).elim, mul_zero]

/-- Multiplicative inverse of a series in $1 + z R⟦z⟧$ inside $R⟦z⟧$. -/
noncomputable def invOneAddZ {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : InOneAddZ R f) : R⟦X⟧ :=
  ↑(hf.isUnit.unit)⁻¹

theorem mul_invOneAddZ {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : InOneAddZ R f) :
    f * invOneAddZ hf = 1 := hf.isUnit.mul_val_inv

theorem invOneAddZ_mul {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : InOneAddZ R f) :
    invOneAddZ hf * f = 1 := hf.isUnit.val_inv_mul

theorem inOneAddZInt_invOneAddZ {K : Type*} [NormedField K] [IsUltrametricDist K]
    {f : K⟦X⟧} (hf : InOneAddZInt K f) : InOneAddZInt K (invOneAddZ hf.inOneAddZ) := by
  obtain ⟨hf0, hbd⟩ := (inOneAddZInt_def K f).mp hf
  let g := invOneAddZ hf.inOneAddZ
  have hmul : f * g = 1 := mul_invOneAddZ hf.inOneAddZ
  have hg0 : PowerSeries.constantCoeff g = 1 := by
    have hc := congrArg PowerSeries.constantCoeff hmul
    rwa [map_mul, hf0, one_mul, map_one] at hc
  rw [inOneAddZInt_def]
  refine ⟨hg0, fun k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | k
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, hg0, norm_one]
    · have hck := congrArg (PowerSeries.coeff (k + 1)) hmul
      have hmem0 : (0, k + 1) ∈ Finset.antidiagonal (k + 1) :=
        Finset.mem_antidiagonal.mpr (zero_add (k + 1))
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero k h).elim,
        ← Finset.insert_erase hmem0, Finset.sum_insert (Finset.notMem_erase _ _)] at hck
      dsimp only at hck
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hf0, one_mul, add_eq_zero_iff_eq_neg] at hck
      rw [hck, norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ab hab ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab)
      have hne := Finset.ne_of_mem_erase hab
      have hlt : ab.2 < k + 1 := by
        by_contra hge; exact hne (Prod.ext (by omega) (by omega))
      rw [norm_mul]
      exact (mul_le_mul (hbd ab.1) (ih ab.2 hlt) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem invOneAddZ_expand {R : Type*} [CommRing R] {q : ℕ} (hq : q ≠ 0)
    {f : R⟦X⟧} (hf : InOneAddZ R f) :
    invOneAddZ (show InOneAddZ R (PowerSeries.expand q hq f) by
      rw [inOneAddZ_def, PowerSeries.constantCoeff_expand]; exact (inOneAddZ_def R f).mp hf) =
      PowerSeries.expand q hq (invOneAddZ hf) := by
  have hf_exp : InOneAddZ R (PowerSeries.expand q hq f) := by
    rw [inOneAddZ_def, PowerSeries.constantCoeff_expand]; exact (inOneAddZ_def R f).mp hf
  calc invOneAddZ hf_exp
      = invOneAddZ hf_exp *
          (PowerSeries.expand q hq f * PowerSeries.expand q hq (invOneAddZ hf)) := by
          rw [← map_mul, mul_invOneAddZ, map_one, mul_one]
    _ = (invOneAddZ hf_exp * PowerSeries.expand q hq f) *
          PowerSeries.expand q hq (invOneAddZ hf) := by rw [mul_assoc]
    _ = PowerSeries.expand q hq (invOneAddZ hf) := by rw [invOneAddZ_mul, one_mul]

private lemma norm_e0k_le_of_forall_coeff_le {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] {g : E0K p K} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k : ℕ, ‖(e0kToPS p K g).coeff k‖ ≤ r) : ‖(g : EK p K)‖ ≤ r := by
  change ‖g.1.val‖ ≤ r
  refine AmiceRing.norm_le_iff.mpr fun n ↦ ?_
  by_cases hn : 0 ≤ n
  · rw [← Int.toNat_of_nonneg hn, ← coeff_e0kToPS]; exact h n.toNat
  · rw [← AnalyticElement.toAmice_apply, (mem_E0K_iff p K g.1).mp g.2 n (not_le.mp hn), norm_zero]
    exact hr

/-- Cauchy-completeness criterion in $E_{0, K}$: if a sequence $W_m \in E_{0, K}$ approximates
$F \in K⟦X⟧$ within $\rho^m$ ($\rho < 1$) on every coefficient for all $m \ge 1$, then $F$ is the
power-series expansion of a unique element of $E_{0, K}$. -/
theorem exists_E0K_of_forall_coeff_sub_le_pow {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {F : K⟦X⟧} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {W : ℕ → E0K p K}
    (hW : ∀ m : ℕ, 1 ≤ m → psModNormLe (ρ ^ m) (e0kToPS p K (W m)) F) :
    ∃! g : E0K p K, e0kToPS p K g = F := by
  have hlim_pow : Tendsto (fun m : ℕ ↦ ρ ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp (tendsto_add_atTop_nat 1)
  let seq : ℕ → EK p K := fun m ↦ (W (m + 1)).1
  have hdist_le : ∀ a b : ℕ, a ≤ b → ‖seq a - seq b‖ ≤ ρ ^ (a + 1) := fun a b hab ↦ by
    have hmod : psModNormLe (ρ ^ (a + 1)) (e0kToPS p K (W (a + 1))) (e0kToPS p K (W (b + 1))) :=
      psModNormLe_trans (hW (a + 1) (Nat.le_add_left 1 a))
        (psModNormLe_mono (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.add_le_add_right hab 1))
          (psModNormLe_symm (hW (b + 1) (Nat.le_add_left 1 b))))
    exact norm_e0k_le_of_forall_coeff_le (g := W (a + 1) - W (b + 1)) (pow_nonneg hρ0 _) fun k ↦ by
      rw [map_sub]; exact hmod k
  have hcauchy : CauchySeq seq := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := (hlim_pow.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    rw [dist_eq_norm]
    have hNa : ρ ^ (N + 1) < ε := hN
    have ha' : N ≤ a := ha
    have hb' : N ≤ b := hb
    rcases le_total a b with hab | hba
    · exact (hdist_le a b hab).trans_lt
        ((pow_le_pow_of_le_one hρ0 hρ1.le (Nat.add_le_add_right ha' 1)).trans_lt hNa)
    · rw [norm_sub_rev]
      exact (hdist_le b a hba).trans_lt
        ((pow_le_pow_of_le_one hρ0 hρ1.le (Nat.add_le_add_right hb' 1)).trans_lt hNa)
  obtain ⟨g_lim, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hclosed : IsClosed (E0K p K : Set (EK p K)) := Subalgebra.isClosed_topologicalClosure _
  have hg_mem : g_lim ∈ E0K p K :=
    hclosed.mem_of_tendsto hlim (Eventually.of_forall fun m ↦ (W (m + 1)).2)
  let g : E0K p K := ⟨g_lim, hg_mem⟩
  have hg_eq : e0kToPS p K g = F := by
    refine PowerSeries.ext fun k ↦ sub_eq_zero.mp (norm_le_zero_iff.mp ?_)
    have hlim0 : Tendsto (fun m : ℕ ↦ ‖g_lim - seq m‖ + ρ ^ (m + 1)) atTop (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := g_lim)).sub hlim).norm).add hlim_pow
    refine ge_of_tendsto hlim0 (Eventually.of_forall fun m ↦ ?_)
    have hsplit : e0kToPS p K g - F =
        e0kToPS p K (g - W (m + 1)) + (e0kToPS p K (W (m + 1)) - F) := by
      rw [map_sub, sub_add_sub_cancel]
    rw [← map_sub, hsplit, map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hW (m + 1) (Nat.le_add_left 1 m) k))
    rw [coeff_e0kToPS]
    exact AmiceRing.norm_coeff_le_norm (g_lim - seq m).val k
  exact ⟨g, hg_eq, fun g' hg' ↦ e0kToPS_injective p K (hg'.trans hg_eq.symm)⟩

end CongruenceHelpers

/-! ### 2. Composite passage matrices and Theorem 3.1(i) (`inOneAddZInt_of_memMF`) -/

section CompositePassageAndIntegrality

private lemma ekToEp_eq_analyticToPadicComplex_cg (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (f : EK p K) :
    ekToEp p K f = analyticToPadicComplex K f :=
  AnalyticElement.ext <| AmiceRing.ext fun m ↦ by
    rw [← AnalyticElement.toAmice_apply (analyticToPadicComplex K f),
      coeff_toAmice_analyticToPadicComplex, coeff_val_ekToEp, AnalyticElement.toAmice_apply]
    rfl

/-- Composite level-$m$ Frobenius passage matrix
$\widetilde{H}_m = Y_A (\Lambda_{p^m}(Y_A)(z^{p^m}))^{-1} D_{p^m} \in M_n(E_{0, K})$. -/
noncomputable def compPassageE0K (p : ℕ) [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] {n : ℕ} [NeZero n]
    (a : Fin n → E0K p K) : ℕ → Matrix (Fin n) (Fin n) (E0K p K)
  | 0 => 1
  | m + 1 =>
    compPassageE0K p a m *
      ((frobPassageE0K p ((frobAntecedentE0K p)^[m] a) :
          Matrix (Fin n) (Fin n) (E0K p K)).map
        (e0kExpand p K (p ^ m) (pow_ne_zero m (Fact.out : p.Prime).ne_zero)))

private lemma powDiag_map_C_mul_inv {K : Type*} [Field K] {n : ℕ} {c : K} (hc : c ≠ 0) :
    (powDiag c n).map PowerSeries.C * (powDiag c⁻¹ n).map PowerSeries.C = 1 ∧
      (powDiag c⁻¹ n).map PowerSeries.C * (powDiag c n).map PowerSeries.C = 1 := by
  constructor
  · rw [← (PowerSeries.C (R := K)).mapMatrix_apply, ← (PowerSeries.C (R := K)).mapMatrix_apply,
      ← map_mul, mul_powDiag_inv hc, map_one]
  · rw [← (PowerSeries.C (R := K)).mapMatrix_apply, ← (PowerSeries.C (R := K)).mapMatrix_apply,
      ← map_mul, powDiag_inv_mul hc, map_one]

private lemma inv_conj_of_mul_eq_one {R : Type*} [CommRing R] {n : ℕ}
    {D Dinv M : Matrix (Fin n) (Fin n) R} (hD : D * Dinv = 1) (hDi : Dinv * D = 1)
    (hM : IsUnit M.det) : (Dinv * M * D)⁻¹ = Dinv * M⁻¹ * D := by
  have hleft : (Dinv * M * D) * (Dinv * M⁻¹ * D) = 1 := by
    calc (Dinv * M * D) * (Dinv * M⁻¹ * D)
        = Dinv * (M * ((D * Dinv) * M⁻¹)) * D := by simp only [mul_assoc]
      _ = 1 := by rw [hD, one_mul, Matrix.mul_nonsing_inv _ hM, mul_one, hDi]
  have hmul2 := congrArg (fun X ↦ (Dinv * M * D)⁻¹ * X) hleft
  rw [mul_one, ← mul_assoc, Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hleft),
    one_mul] at hmul2; exact hmul2.symm
private lemma map_nonsing_inv_ringHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A.det) : (A⁻¹).map φ = (A.map φ)⁻¹ := by
  have hmul : A.map φ * (A⁻¹).map φ = 1 := by
    rw [← φ.mapMatrix_apply, ← φ.mapMatrix_apply, ← map_mul, Matrix.mul_nonsing_inv _ hA, map_one]
  have h2 := congrArg (fun X ↦ (A.map φ)⁻¹ * X) hmul
  rw [mul_one, ← mul_assoc,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hmul), one_mul] at h2; exact h2
private lemma compPassage_telescoping_alg {K : Type*} [Field K] {n : ℕ} {p : ℕ} (hp : p.Prime)
    (hpK_ne : (p : K) ≠ 0) (m : ℕ) {Y Ym : Matrix (Fin n) (Fin n) K⟦X⟧} (hY0 : matEvalZero Y = 1)
    (hYm0 : matEvalZero Ym = 1)
    (hYm : Ym = (powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C * matCartier (p ^ m) Y *
      (powDiag ((p : K) ^ m) n).map PowerSeries.C) :
    let hp_ne : p ≠ 0 := hp.ne_zero; let hpm : p ^ m ≠ 0 := pow_ne_zero m hp_ne
    let hpm1 : p ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hp_ne
    (Y * ((matCartier (p ^ m) Y).map (PowerSeries.expand (p ^ m) hpm))⁻¹ *
        (powDiag ((p : K) ^ m) n).map PowerSeries.C) *
      ((Ym * ((matCartier p Ym).map (PowerSeries.expand p hp_ne))⁻¹ *
          (powDiag (p : K) n).map PowerSeries.C).map (PowerSeries.expand (p ^ m) hpm)) =
      Y * ((matCartier (p ^ (m + 1)) Y).map (PowerSeries.expand (p ^ (m + 1)) hpm1))⁻¹ *
        (powDiag ((p : K) ^ (m + 1)) n).map PowerSeries.C := by
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hpm : p ^ m ≠ 0 := pow_ne_zero m hp_ne
  have hpm1 : p ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hp_ne
  obtain ⟨hD_mul, hD_inv_mul⟩ := powDiag_map_C_mul_inv (n := n) (pow_ne_zero m hpK_ne)
  let φm : K⟦X⟧ →+* K⟦X⟧ := (PowerSeries.expand (p ^ m) hpm).toRingHom
  let φ1 : K⟦X⟧ →+* K⟦X⟧ := (PowerSeries.expand p hp_ne).toRingHom
  have hexp_C : ∀ c : K,
      ((powDiag c n).map PowerSeries.C).map φm = (powDiag c n).map PowerSeries.C :=
    fun c ↦ Matrix.ext fun _ _ ↦ by simp [φm, PowerSeries.expand_C]
  have hexp_C1 : ∀ c : K,
      ((powDiag c n).map PowerSeries.C).map φ1 = (powDiag c n).map PowerSeries.C :=
    fun c ↦ Matrix.ext fun _ _ ↦ by simp [φ1, PowerSeries.expand_C]
  have hexp_comp : ∀ M : Matrix (Fin n) (Fin n) K⟦X⟧,
      (M.map (PowerSeries.expand p hp_ne)).map (PowerSeries.expand (p ^ m) hpm) =
        M.map (PowerSeries.expand (p ^ (m + 1)) hpm1) := fun M ↦ by
    refine Matrix.ext fun i j ↦ PowerSeries.ext fun k ↦ ?_
    simp only [Matrix.map_apply, PowerSeries.coeff_expand]
    by_cases hd1 : p ^ m ∣ k
    · obtain ⟨q₁, rfl⟩ := hd1
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨q₁, rfl⟩).elim,
        Nat.mul_div_cancel_left q₁ (pow_pos hp.pos m)]
      by_cases hd2 : p ∣ q₁
      · obtain ⟨q₂, rfl⟩ := hd2
        have hd12 : p ^ (m + 1) ∣ p ^ m * (p * q₂) := ⟨q₂, by rw [pow_succ]; ring⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨q₂, rfl⟩).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hd12).elim, Nat.mul_div_cancel_left q₂ hp.pos,
          show p ^ m * (p * q₂) = p ^ (m + 1) * q₂ by rw [pow_succ]; ring,
          Nat.mul_div_cancel_left q₂ (pow_pos hp.pos (m + 1))]
      · have hnd12 : ¬ p ^ (m + 1) ∣ p ^ m * q₁ := fun ⟨q₂, hq₂⟩ ↦
          hd2 ⟨q₂, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos m)
            (hq₂.trans (by rw [pow_succ]; ring))⟩
        rw [ite_eq_right_iff.mpr fun h ↦ (hd2 h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hnd12 h).elim]
    · have hnd12 : ¬ p ^ (m + 1) ∣ k :=
        fun ⟨q, hq⟩ ↦ hd1 ⟨p * q, hq.trans (by rw [pow_succ]; ring)⟩
      rw [ite_eq_right_iff.mpr fun h ↦ (hd1 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hnd12 h).elim]
  have hMm_det : IsUnit ((matCartier (p ^ m) Y).map (PowerSeries.expand (p ^ m) hpm)).det :=
    isUnit_det_of_isUnit_matEvalZero (by simp [hY0])
  have hMm1_det :
      IsUnit ((matCartier (p ^ (m + 1)) Y).map (PowerSeries.expand (p ^ (m + 1)) hpm1)).det :=
    isUnit_det_of_isUnit_matEvalZero (by simp [hY0])
  have hdet_inner : IsUnit ((matCartier p Ym).map φ1).det :=
    isUnit_det_of_isUnit_matEvalZero (by simp [φ1, hYm0])
  have hcart_Ym : matCartier p Ym = (powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C *
      matCartier (p ^ (m + 1)) Y * (powDiag ((p : K) ^ m) n).map PowerSeries.C := by
    rw [hYm, matCartier_powDiag_conj, ← iterate_matCartier p m Y,
      ← Function.iterate_succ_apply' (matCartier p), iterate_matCartier]
  have hYm_exp : Ym.map φm = (powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C *
      (matCartier (p ^ m) Y).map (PowerSeries.expand (p ^ m) hpm) *
      (powDiag ((p : K) ^ m) n).map PowerSeries.C := by
    rw [hYm, ← φm.mapMatrix_apply, map_mul, map_mul, φm.mapMatrix_apply,
      φm.mapMatrix_apply, φm.mapMatrix_apply, hexp_C, hexp_C]; rfl
  have hM1_exp : ((matCartier p Ym).map φ1).map φm =
      (powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C *
        (matCartier (p ^ (m + 1)) Y).map (PowerSeries.expand (p ^ (m + 1)) hpm1) *
        (powDiag ((p : K) ^ m) n).map PowerSeries.C := by
    rw [hcart_Ym, ← φ1.mapMatrix_apply, map_mul, map_mul, φ1.mapMatrix_apply,
      φ1.mapMatrix_apply, φ1.mapMatrix_apply, hexp_C1, hexp_C1,
      ← φm.mapMatrix_apply, map_mul, map_mul, φm.mapMatrix_apply,
      φm.mapMatrix_apply, φm.mapMatrix_apply, hexp_C, hexp_C]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (hexp_comp _)) rfl
  have hinv_exp : (((matCartier p Ym).map φ1)⁻¹).map φm =
      (powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C *
        ((matCartier (p ^ (m + 1)) Y).map (PowerSeries.expand (p ^ (m + 1)) hpm1))⁻¹ *
        (powDiag ((p : K) ^ m) n).map PowerSeries.C :=
    (map_nonsing_inv_ringHom φm hdet_inner).trans ((congrArg Inv.inv hM1_exp).trans
      (inv_conj_of_mul_eq_one hD_mul hD_inv_mul hMm1_det))
  change (Y * _ * _) * ((Ym * ((matCartier p Ym).map φ1)⁻¹ * _).map φm) = _
  rw [← φm.mapMatrix_apply, map_mul, map_mul, φm.mapMatrix_apply, φm.mapMatrix_apply,
    φm.mapMatrix_apply, hYm_exp, hinv_exp, hexp_C]
  have hDpm_Dp : (powDiag ((p : K) ^ m) n).map PowerSeries.C *
      (powDiag (p : K) n).map PowerSeries.C =
      (powDiag ((p : K) ^ (m + 1)) n).map PowerSeries.C := by
    rw [← (PowerSeries.C (R := K)).mapMatrix_apply, ← (PowerSeries.C (R := K)).mapMatrix_apply,
      ← map_mul, powDiag_mul, pow_succ, (PowerSeries.C (R := K)).mapMatrix_apply]
  calc (Y * ((matCartier (p ^ m) Y).map (PowerSeries.expand (p ^ m) hpm))⁻¹ *
          (powDiag ((p : K) ^ m) n).map PowerSeries.C) *
        (((powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C *
            (matCartier (p ^ m) Y).map (PowerSeries.expand (p ^ m) hpm) *
            (powDiag ((p : K) ^ m) n).map PowerSeries.C) *
          ((powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C *
            ((matCartier (p ^ (m + 1)) Y).map (PowerSeries.expand (p ^ (m + 1)) hpm1))⁻¹ *
            (powDiag ((p : K) ^ m) n).map PowerSeries.C) *
          (powDiag (p : K) n).map PowerSeries.C)
      = Y * (((matCartier (p ^ m) Y).map (PowerSeries.expand (p ^ m) hpm))⁻¹ *
          (((powDiag ((p : K) ^ m) n).map PowerSeries.C *
              (powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C) *
            (matCartier (p ^ m) Y).map (PowerSeries.expand (p ^ m) hpm))) *
        ((powDiag ((p : K) ^ m) n).map PowerSeries.C *
          (powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C) *
        ((matCartier (p ^ (m + 1)) Y).map (PowerSeries.expand (p ^ (m + 1)) hpm1))⁻¹ *
        ((powDiag ((p : K) ^ m) n).map PowerSeries.C *
          (powDiag (p : K) n).map PowerSeries.C) := by simp only [mul_assoc]
    _ = Y * ((matCartier (p ^ (m + 1)) Y).map (PowerSeries.expand (p ^ (m + 1)) hpm1))⁻¹ *
          (powDiag ((p : K) ^ (m + 1)) n).map PowerSeries.C := by
        rw [hD_mul, one_mul, Matrix.nonsing_inv_mul _ hMm_det, mul_one, mul_one, hDpm_Dp]

private lemma mat_e0kEulerDeriv_mul (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) (E0K p K)) :
    (M * N).map (e0kEulerDeriv p K) =
      M.map (e0kEulerDeriv p K) * N + M * N.map (e0kEulerDeriv p K) :=
  Matrix.ext fun i j ↦ Subtype.ext <| by
    have hsum : ∀ f : Fin n → E0K p K, ((∑ k, f k : E0K p K) : EK p K) = ∑ k, (f k : EK p K) :=
      fun f ↦ map_sum (E0K p K).val f Finset.univ
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, coe_e0kEulerDeriv,
      Subalgebra.coe_add, Subalgebra.coe_mul, hsum, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    exact congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _)

private lemma e0kEulerDeriv_e0kExpand (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (k : ℕ) (hk : k ≠ 0) (g : E0K p K) :
    e0kEulerDeriv p K (e0kExpand p K k hk g) =
      (k : K) • e0kExpand p K k hk (e0kEulerDeriv p K g) :=
  Subtype.ext <| by
    rw [coe_e0kEulerDeriv, coe_e0kExpand, eulerDeriv_expand, Subalgebra.coe_smul,
      coe_e0kExpand, coe_e0kEulerDeriv, Algebra.smul_def, map_natCast]

private lemma mat_ode_step_alg {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] {n : ℕ}
    (c d : K) (A Am_φ Am1_ψ Hm Gm_φ dHm dGm_φ : Matrix (Fin n) (Fin n) R)
    (h1 : dHm = A * Hm - c • (Hm * Am_φ))
    (h2 : dGm_φ = c • (Am_φ * Gm_φ - d • (Gm_φ * Am1_ψ))) :
    dHm * Gm_φ + Hm * dGm_φ = A * (Hm * Gm_φ) - (c * d) • ((Hm * Gm_φ) * Am1_ψ) := by
  rw [h1, h2, smul_sub, smul_smul, sub_mul, mul_sub, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    mul_assoc, mul_assoc, mul_assoc, sub_add_sub_cancel]

private lemma compPassageE0K_ode_step (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} (m : ℕ)
    (A Am Am1 Hm Gm : Matrix (Fin n) (Fin n) (E0K p K))
    (hpm' : p ^ m ≠ 0) (hp_ne : p ≠ 0) (hpm1 : p ^ (m + 1) ≠ 0)
    (hode_m : Hm.map (e0kEulerDeriv p K) =
      A * Hm - ((p : K) ^ m) • (Hm * Am.map (e0kExpand p K (p ^ m) hpm')))
    (hGm_ode : Gm.map (e0kEulerDeriv p K) =
      Am * Gm - (p : K) • (Gm * Am1.map (e0kExpand p K p hp_ne))) :
    (Hm * Gm.map (e0kExpand p K (p ^ m) hpm')).map (e0kEulerDeriv p K) =
      A * (Hm * Gm.map (e0kExpand p K (p ^ m) hpm')) -
        ((p : K) ^ (m + 1)) • ((Hm * Gm.map (e0kExpand p K (p ^ m) hpm')) *
          Am1.map (e0kExpand p K (p ^ (m + 1)) hpm1)) := by
  let φ := e0kExpand p K (p ^ m) hpm'
  have hderiv_exp : (Gm.map φ).map (e0kEulerDeriv p K) =
      ((p : K) ^ m) • (Gm.map (e0kEulerDeriv p K)).map φ :=
    Matrix.ext fun i j ↦ by
      rw [Matrix.map_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply,
        e0kEulerDeriv_e0kExpand, Nat.cast_pow]
  have hφ_smul : ∀ (c : K) (M : Matrix (Fin n) (Fin n) (E0K p K)),
      (c • M).map φ = c • M.map φ := fun c M ↦
    Matrix.ext fun i j ↦ e0kToPS_injective p K <| by
      rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply]
      dsimp only [φ]
      rw [e0kToPS_e0kExpand, map_smul, PowerSeries.expand_smul, map_smul, e0kToPS_e0kExpand]
  have hφ_comp : (Am1.map (e0kExpand p K p hp_ne)).map φ =
      Am1.map (e0kExpand p K (p ^ (m + 1)) hpm1) :=
    Matrix.ext fun i j ↦ e0kToPS_injective p K <| by
      simp only [Matrix.map_apply, φ, e0kToPS_e0kExpand]
      simpa only [pow_succ] using (PowerSeries.expand_mul (p ^ m) hpm' p hp_ne (e0kToPS p K _)).symm
  have hφ_sub : ∀ M N : Matrix (Fin n) (Fin n) (E0K p K), (M - N).map φ = M.map φ - N.map φ :=
    fun M N ↦ Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
  have hφ_mul : ∀ M N : Matrix (Fin n) (Fin n) (E0K p K), (M * N).map φ = M.map φ * N.map φ :=
    fun M N ↦ Matrix.ext fun i j ↦ by
      simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have hGm_map : (Gm.map (e0kEulerDeriv p K)).map φ =
      Am.map φ * Gm.map φ - (p : K) • (Gm.map φ * Am1.map (e0kExpand p K (p ^ (m + 1)) hpm1)) :=
    (congrArg (Matrix.map · φ) hGm_ode).trans <|
      (hφ_sub _ _).trans <| congrArg₂ (· - ·) (hφ_mul Am Gm) <|
        (hφ_smul (p : K) _).trans <| congrArg ((p : K) • ·) <|
          (hφ_mul Gm _).trans <| congrArg (Gm.map φ * ·) hφ_comp
  rw [mat_e0kEulerDeriv_mul, pow_succ]
  exact mat_ode_step_alg ((p : K) ^ m) (p : K) _ _ _ _ _ _ _ hode_m
    (hderiv_exp.trans (congrArg (((p : K) ^ m) • ·) hGm_map))

private lemma compPassageE0K_main (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) (m : ℕ) :
    let hpm : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
    let Y := uniformPart (eulerCompanion (fun j ↦ e0kToPS p K (a j)))
    let Hm := compPassageE0K p a m
    matNorm (Hm.map Subtype.val) ≤ 1 ∧
      matEvalZero (Hm.map (e0kToPS p K)) = powDiag ((p : K) ^ m) n ∧
      Hm.map (e0kToPS p K) =
        Y * ((matCartier (p ^ m) Y).map (PowerSeries.expand (p ^ m) hpm))⁻¹ *
          (powDiag ((p : K) ^ m) n).map PowerSeries.C ∧
      IsUnit Hm ∧
      Hm.map (e0kEulerDeriv p K) =
        eulerCompanion a * Hm -
          ((p : K) ^ m) • (Hm * (eulerCompanion ((frobAntecedentE0K p)^[m] a)).map
            (e0kExpand p K (p ^ m) hpm)) := by
  have hp : p.Prime := Fact.out
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
  let Y := uniformPart (eulerCompanion (fun j ↦ e0kToPS p K (a j)))
  have hC1_mat : (1 : Matrix (Fin n) (Fin n) K).map PowerSeries.C = 1 :=
    Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  induction m with
  | zero =>
    have h1_sub : (1 : Matrix (Fin n) (Fin n) (E0K p K)).map Subtype.val =
        (1 : Matrix (Fin n) (Fin n) (EK p K)) :=
      Matrix.ext fun i j ↦ by
        rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
    have h1_ps : (1 : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K) = 1 :=
      Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hexp1 : ∀ M : Matrix (Fin n) (Fin n) K⟦X⟧,
        M.map (PowerSeries.expand 1 one_ne_zero) = M := fun M ↦
      Matrix.ext fun i j ↦ by rw [Matrix.map_apply, PowerSeries.expand_one, AlgHom.id_apply]
    have hcart1 : matCartier 1 Y = Y :=
      Matrix.ext fun i j ↦ PowerSeries.ext fun d ↦ by simp [matCartier_apply]
    refine ⟨?_, ?_, ?_, isUnit_one, ?_⟩
    · rw [compPassageE0K, h1_sub]
      refine (matNorm_le_iff zero_le_one).mpr fun i j ↦ ?_
      rw [Matrix.one_apply]
      split_ifs <;> [exact norm_one.le; exact norm_zero.trans_le zero_le_one]
    · rw [compPassageE0K, h1_ps, pow_zero, powDiag_one, matEvalZero_one]
    · rw [compPassageE0K, h1_ps]
      simp only [pow_zero]
      rw [hcart1, hexp1, powDiag_one, hC1_mat, mul_one,
        Matrix.mul_nonsing_inv _ (isUnit_det_uniformPart _)]
    · have h1_der : (1 : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kEulerDeriv p K) = 0 :=
        Matrix.ext fun i j ↦ Subtype.ext <| by
          rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply, coe_e0kEulerDeriv]
          split_ifs <;> simp
      have he0k1 : ∀ M : Matrix (Fin n) (Fin n) (E0K p K),
          M.map (e0kExpand p K 1 one_ne_zero) = M := fun M ↦
        Matrix.ext fun i j ↦ e0kToPS_injective p K (by simp [PowerSeries.expand_one])
      simp only [compPassageE0K, pow_zero, Function.iterate_zero_apply, h1_der, mul_one, one_mul,
        one_smul, he0k1, sub_self]
  | succ m ih =>
    obtain ⟨hnorm_m, heval_m, hps_m, hunit_m, hode_m⟩ := ih
    have hpm' : p ^ m ≠ 0 := pow_ne_zero m hp_ne
    let am := (frobAntecedentE0K p)^[m] a
    let am_ps := fun j ↦ e0kToPS p K (am j)
    have hall_m := iterFrobAntecedent_aux p K ha_mom hA m
    have hstep := frobAntecedent_step p K hall_m.1 hall_m.2.1
    obtain ⟨Gm, hGm_def⟩ : ∃ Gm : Matrix (Fin n) (Fin n) (E0K p K),
        Gm = (frobPassageE0K p am : Matrix (Fin n) (Fin n) (E0K p K)) := ⟨_, rfl⟩
    have hGm_norm : matNorm (Gm.map Subtype.val) = 1 := hGm_def ▸ hstep.2.2.2.2.2.2.2.2.1
    have hGm_eval : matEvalZero (Gm.map (e0kToPS p K)) = powDiag (p : K) n :=
      hGm_def ▸ hstep.2.2.2.2.2.2.2.1
    have hGm_ps : Gm.map (e0kToPS p K) = uniformPart (eulerCompanion am_ps) *
        ((matCartier p (uniformPart (eulerCompanion am_ps))).map
          (PowerSeries.expand p hp_ne))⁻¹ *
        (powDiag (p : K) n).map PowerSeries.C := hGm_def ▸ hstep.2.2.2.2.2.2.1
    have hGm_ode : Gm.map (e0kEulerDeriv p K) = eulerCompanion am * Gm -
        (p : K) • (Gm * (eulerCompanion (frobAntecedentE0K p am)).map
          (e0kExpand p K p hp_ne)) := hGm_def ▸ hstep.2.2.2.2.2.2.2.2.2
    have hexp_norm : matNorm ((Gm.map (e0kExpand p K (p ^ m) hpm')).map Subtype.val) ≤ 1 :=
      (matNorm_le_iff zero_le_one).mpr fun i j ↦ by
        rw [Matrix.map_apply, Matrix.map_apply, coe_e0kExpand, AnalyticElement.norm_expand]
        exact (norm_entry_le_matNorm (Gm.map Subtype.val) i j).trans hGm_norm.le
    have hsucc_eq : compPassageE0K p a (m + 1) =
        compPassageE0K p a m * Gm.map (e0kExpand p K (p ^ m) hpm') := by rw [hGm_def]; rfl
    have hmul_sub : (compPassageE0K p a (m + 1)).map Subtype.val =
        (compPassageE0K p a m).map Subtype.val *
          (Gm.map (e0kExpand p K (p ^ m) hpm')).map Subtype.val :=
      hsucc_eq ▸ Matrix.ext fun i j ↦ by
        rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply]
        exact (map_sum (E0K p K).val _ Finset.univ).trans
          (Finset.sum_congr rfl fun x _ ↦ by rw [Matrix.map_apply, Matrix.map_apply]; rfl)
    have hmul_ps : (compPassageE0K p a (m + 1)).map (e0kToPS p K) =
        (compPassageE0K p a m).map (e0kToPS p K) *
          (Gm.map (e0kToPS p K)).map (PowerSeries.expand (p ^ m) hpm') := by
      rw [hsucc_eq]
      exact Matrix.ext fun i j ↦ by
        simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, e0kToPS_e0kExpand]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hmul_sub]
      exact (matNorm_mul_le _ _).trans
        ((mul_le_mul hnorm_m hexp_norm (matNorm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    · rw [hmul_ps, matEvalZero_mul, heval_m, matEvalZero_map_expand, hGm_eval, powDiag_mul,
        pow_succ]
    · rw [hmul_ps, hps_m, hGm_ps]
      exact compPassage_telescoping_alg hp hpK_ne m (matEvalZero_uniformPart _)
        (matEvalZero_uniformPart _) hall_m.2.2.2
    · rw [hsucc_eq, hGm_def]
      exact hunit_m.mul ((Units.isUnit (frobPassageE0K p am)).map
        (e0kExpand p K (p ^ m) hpm').mapMatrix)
    · rw [hsucc_eq, Function.iterate_succ_apply' (frobAntecedentE0K p) m a]
      exact compPassageE0K_ode_step p K m (eulerCompanion a) (eulerCompanion am)
        (eulerCompanion (frobAntecedentE0K p am)) (compPassageE0K p a m) Gm
        hpm' hp_ne (pow_ne_zero (m + 1) hp_ne) hode_m hGm_ode

/-- Structural properties of the composite passage matrix `compPassageE0K p a m`: unit norm bound,
constant term $D_{p^m}$, formal power-series telescoping formula, and exact first-row identity for
normalized solutions $f \in 1 + z K⟦z⟧$. -/
theorem compPassageE0K_props (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) (m : ℕ) :
    let hpm : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
    let a_ps := fun j ↦ e0kToPS p K (a j)
    let Hm := compPassageE0K p a m
    matNorm (Hm.map Subtype.val) ≤ 1 ∧
      matEvalZero (Hm.map (e0kToPS p K)) = powDiag ((p : K) ^ m) n ∧
      Hm.map (e0kToPS p K) =
        uniformPart (eulerCompanion a_ps) *
          ((matCartier (p ^ m) (uniformPart (eulerCompanion a_ps))).map
            (PowerSeries.expand (p ^ m) hpm))⁻¹ *
          (powDiag ((p : K) ^ m) n).map PowerSeries.C ∧
      (∀ f : K⟦X⟧, InOneAddZ K f → eulerDiffEval (psEulerDeriv K) a_ps f = 0 →
        f = ∑ ν : Fin n, e0kToPS p K (Hm 0 ν) *
          PowerSeries.expand (p ^ m) hpm
            ((psEulerDeriv K)^[(ν : ℕ)] (PowerSeries.cartier K (p ^ m) 0 f))) := by
  dsimp only
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpm : p ^ m ≠ 0 := pow_ne_zero m hp_ne
  have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
  have hmain := compPassageE0K_main p K ha_mom hA m
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, fun f hf0 hf ↦ ?_⟩
  obtain ⟨Y, hY_def⟩ : ∃ Y, Y = uniformPart (eulerCompanion (fun j ↦ e0kToPS p K (a j))) := ⟨_, rfl⟩
  have hf_eq : f = Y 0 0 := by
    rw [hY_def]
    have h := exists_eq_smul_of_mom_solution ha_mom hf
    rwa [(inOneAddZ_def K f).mp hf0, one_smul] at h
  obtain ⟨Mm, hMm_def⟩ :
      ∃ Mm, Mm = (matCartier (p ^ m) Y).map (PowerSeries.expand (p ^ m) hpm) := ⟨_, rfl⟩
  let Dpm := (powDiag ((p : K) ^ m) n).map PowerSeries.C
  let Dpminv := (powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C
  have hD_mul : Dpm * Dpminv = 1 := (powDiag_map_C_mul_inv (n := n) (pow_ne_zero m hpK_ne)).1
  have hMm_det : IsUnit Mm.det :=
    isUnit_det_of_isUnit_matEvalZero (by simp [hMm_def, hY_def, matEvalZero_uniformPart])
  have hY_eq : (compPassageE0K p a m).map (e0kToPS p K) * (Dpminv * Mm) = Y := by
    have hm2 : (compPassageE0K p a m).map (e0kToPS p K) = Y * Mm⁻¹ * Dpm := by
      rw [hMm_def, hY_def]; exact hmain.2.2.1
    rw [hm2]
    calc (Y * Mm⁻¹ * Dpm) * (Dpminv * Mm)
        = Y * (Mm⁻¹ * ((Dpm * Dpminv) * Mm)) := by simp only [mul_assoc]
      _ = Y := by rw [hD_mul, one_mul, Matrix.nonsing_inv_mul _ hMm_det, mul_one]
  conv_lhs => rw [hf_eq, ← hY_eq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Matrix.map_apply]
  congr 1
  have hd : (Dpminv * Mm) ν 0 = PowerSeries.C ((((p : K) ^ m)⁻¹) ^ (ν : ℕ)) * Mm ν 0 :=
    powDiag_map_mul (PowerSeries.C (R := K)) (((p : K) ^ m)⁻¹) Mm ν 0
  have hYν : Y ν 0 = (psEulerDeriv K)^[(ν : ℕ)] f := by
    rw [hf_eq, hY_def]; exact (iterate_psEulerDeriv_uniformPart_eulerCompanion_zero ha_mom ν).symm
  rw [hd, hMm_def, Matrix.map_apply, matCartier_apply, hYν,
    cartier_iterate_psEulerDeriv, Nat.cast_pow]
  have hsmul_exp : ∀ (c : K) (g : K⟦X⟧),
      PowerSeries.expand (p ^ m) hpm (c • g) = PowerSeries.C c * PowerSeries.expand (p ^ m) hpm g :=
    fun c g ↦ by rw [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.expand_C]
  rw [hsmul_exp, ← mul_assoc, ← map_mul, ← mul_pow,
    inv_mul_cancel₀ (pow_ne_zero m hpK_ne), one_pow, map_one, one_mul]

/-- **Corollary 1** (`prop_ant`, `arXiv:2502.00768v3`, lines 994–1016):
for every $m \ge 1$ and every MOM tuple $a \in (E_{0, K})^n$ ($n > 0$) with
$A = \mathrm{eulerCompanion}(a) \in \mathcal{M}_K$, the $m$-th iterated Frobenius antecedent
$a_m = (\mathrm{frobAntecedentE0K}\, p)^{[m]}(a)$ and composite passage matrix
$\widetilde{H}_m = \mathrm{compPassageE0K}\, p\, a\, m \in \mathrm{GL}_n(E_K) \cap M_n(E_{0, K})$
satisfy:
(a) $a_m$ is MOM at zero and annihilates $\Lambda_{p^m}(f)$ whenever $f \in 1 + z K⟦z⟧$ solves $a$;
(b) $Y_{A_m} = D_{p^{-m}} \Lambda_{p^m}(Y_A) D_{p^m}$;
(c) $A_m = \mathrm{eulerCompanion}(a_m) \in \mathcal{M}_K$ and $\lVert A_m \rVert \le 1$;
(d) $A$ and $p^m A_m(z^{p^m})$ are $E_K$-equivalent,
    $\widetilde{H}_m = Y_A (\Lambda_{p^m}(Y_A)(z^{p^m}))^{-1} D_{p^m} \in \mathrm{GL}_n(E_K) \cap
    M_n(E_{0, K})$, $\lVert \widetilde{H}_m \rVert = 1$, and
    $\delta \widetilde{H}_m = A \widetilde{H}_m - p^m \widetilde{H}_m A_m(z^{p^m})$. -/
theorem iterFrobAntecedent_props (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) {m : ℕ} (hm : 1 ≤ m) :
    let hpm : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
    let a_ps := fun j ↦ e0kToPS p K (a j)
    let a_m := (frobAntecedentE0K p)^[m] a; let a_m_ps := fun j ↦ e0kToPS p K (a_m j)
    let Hm := compPassageE0K p a m
    IsMomAtZero a_m_ps ∧
      (∀ f : K⟦X⟧, InOneAddZ K f →
        eulerDiffEval (psEulerDeriv K) a_ps f = 0 →
        eulerDiffEval (psEulerDeriv K) a_m_ps (PowerSeries.cartier K (p ^ m) 0 f) = 0) ∧
      uniformPart (eulerCompanion a_m_ps) =
        (powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C *
          matCartier (p ^ m) (uniformPart (eulerCompanion a_ps)) *
          (powDiag ((p : K) ^ m) n).map PowerSeries.C ∧
      MemMK p K ((eulerCompanion a_m).map Subtype.val) ∧
      matNorm ((eulerCompanion a_m).map Subtype.val) ≤ 1 ∧
      IsUnit (Hm.map Subtype.val) ∧
      Hm.map (e0kToPS p K) =
        uniformPart (eulerCompanion a_ps) *
          ((matCartier (p ^ m) (uniformPart (eulerCompanion a_ps))).map
            (PowerSeries.expand (p ^ m) hpm))⁻¹ *
          (powDiag ((p : K) ^ m) n).map PowerSeries.C ∧
      matEvalZero (Hm.map (e0kToPS p K)) = powDiag ((p : K) ^ m) n ∧
      matNorm (Hm.map Subtype.val) = 1 ∧
      Hm.map (e0kEulerDeriv p K) =
        eulerCompanion a * Hm -
          ((p : K) ^ m) • (Hm * (eulerCompanion a_m).map (e0kExpand p K (p ^ m) hpm)) ∧
      IsEKEquivalent p ((eulerCompanion a).map Subtype.val)
        ((p ^ m : EK p K) • ((eulerCompanion a_m).map Subtype.val).map
          (AnalyticElement.expand (p ^ m) hpm)) := by
  dsimp only
  have hpm : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_of_ne_zero (by omega : m ≠ 0)).ne'
  obtain ⟨hmom_k, hmem_k, _, _⟩ := iterFrobAntecedent_aux p K ha_mom hA k
  obtain ⟨hmom_s, hmem_s, hsol_s, hunif_s⟩ := iterFrobAntecedent_aux p K ha_mom hA (k + 1)
  have hstep := frobAntecedent_step p K hmom_k hmem_k
  have hnorm_le :
      matNorm ((eulerCompanion ((frobAntecedentE0K p)^[k + 1] a)).map Subtype.val) ≤ 1 := by
    rw [Function.iterate_succ_apply' (frobAntecedentE0K p) k a]; exact hstep.2.2.2.2.2.1
  obtain ⟨hH_le, hH_eval, hH_ps, hH_unit, hH_ode⟩ := compPassageE0K_main p K ha_mom hA (k + 1)
  have hH_unit_ek : IsUnit ((compPassageE0K p a (k + 1)).map Subtype.val) :=
    hH_unit.map (E0K p K).subtype.mapMatrix
  have hH_norm : matNorm ((compPassageE0K p a (k + 1)).map Subtype.val) = 1 := by
    refine le_antisymm hH_le ?_
    have hc00 := congr_fun (congr_fun hH_eval 0) 0
    rw [matEvalZero_apply, Matrix.map_apply, constantCoeff_e0kToPS, powDiag_apply,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Fin.val_zero, pow_zero] at hc00
    have hle0 := AmiceRing.norm_coeff_le_norm (compPassageE0K p a (k + 1) 0 0).1.val 0
    rw [hc00, norm_one] at hle0
    exact hle0.trans (norm_entry_le_matNorm ((compPassageE0K p a (k + 1)).map Subtype.val) 0 0)
  have hEK_equiv : IsEKEquivalent p ((eulerCompanion a).map Subtype.val)
      ((p ^ (k + 1) : EK p K) •
        ((eulerCompanion ((frobAntecedentE0K p)^[k + 1] a)).map Subtype.val).map
          (AnalyticElement.expand (p ^ (k + 1)) hpm)) := by
    rw [isEKEquivalent_iff, isDifferentialEquiv_iff]
    refine ⟨hH_unit_ek.unit, ?_⟩
    rw [hH_unit_ek.unit_spec]
    have hval := congrArg (fun M : Matrix (Fin n) (Fin n) (E0K p K) ↦ M.map Subtype.val) hH_ode
    refine (Matrix.ext fun i j ↦ ?_).trans (hval.trans (Matrix.ext fun i j ↦ ?_))
    · simp only [Matrix.map_apply, coe_e0kEulerDeriv]
    · have hsum : ∀ f : Fin n → E0K p K, ((∑ r, f r : E0K p K) : EK p K) = ∑ r, (f r : EK p K) :=
        fun f ↦ map_sum (E0K p K).val f Finset.univ
      rw [Matrix.map_apply, Matrix.sub_apply, Matrix.sub_apply, Subalgebra.coe_sub]
      congr 1
      · simp only [Matrix.mul_apply, Matrix.map_apply, hsum, Subalgebra.coe_mul]
      · rw [Matrix.smul_apply, Subalgebra.coe_smul, Algebra.smul_def, map_pow, map_natCast,
          Matrix.mul_apply, hsum, Finset.mul_sum, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun r _ ↦ by
          rw [Subalgebra.coe_mul, Matrix.map_apply, coe_e0kExpand, Matrix.map_apply,
            Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, smul_eq_mul, mul_left_comm]
  exact ⟨hmom_s, hsol_s, hunif_s, hmem_s, hnorm_le, hH_unit_ek, hH_ps, hH_eval, hH_norm, hH_ode,
    hEK_equiv⟩

/-- **Integrality over $\mathcal{M}_K$** (core of Theorem 3.1(i)): if $a \in (E_{0, K})^n$ is MOM
at zero with $\mathrm{eulerCompanion}(a) \in \mathcal{M}_K$ and $f \in 1 + z K⟦z⟧$ solves $a$,
then $f \in 1 + z \mathcal{O}_K⟦z⟧$ (`InOneAddZInt K f`). -/
theorem inOneAddZInt_of_memMK (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) {f : K⟦X⟧}
    (hf0 : InOneAddZ K f) (hf : eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0) :
    InOneAddZInt K f := by
  have hp : p.Prime := Fact.out
  rw [inOneAddZInt_def]
  refine ⟨(inOneAddZ_def K f).mp hf0, fun k ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, (inOneAddZ_def K f).mp hf0, norm_one]
  · have hlt_pow : k < p ^ k := Nat.lt_pow_self hp.one_lt
    have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    obtain ⟨hnorm, -, -, hf_sum⟩ := compPassageE0K_props p K ha_mom hA k
    have hentry_le : ‖(compPassageE0K p a k 0 0 : EK p K)‖ ≤ 1 :=
      (norm_entry_le_matNorm _ 0 0).trans hnorm
    have hcoeff_eq : f.coeff k = (e0kToPS p K (compPassageE0K p a k 0 0)).coeff k := by
      conv_lhs => rw [hf_sum f hf0 hf]
      rw [map_sum, Finset.sum_eq_single 0]
      · simp only [Fin.val_zero, Function.iterate_zero_apply, PowerSeries.coeff_mul]
        have hmem0 : (k, 0) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (add_zero k)
        rw [Finset.sum_eq_single (k, 0)]
        · dsimp only
          have hc0 : (PowerSeries.expand (p ^ k) hpk_ne
              (PowerSeries.cartier K (p ^ k) 0 f)).coeff 0 = 1 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand,
              ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_cartier,
              mul_zero, add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
            exact (inOneAddZ_def K f).mp hf0
          rw [hc0, mul_one]
        · intro ij hij hne
          have hsum := Finset.mem_antidiagonal.mp hij
          have hj_pos : 0 < ij.2 := by
            by_contra hj0; exact hne (Prod.ext (by omega) (by omega))
          have hnd : ¬ p ^ k ∣ ij.2 := Nat.not_dvd_of_pos_of_lt hj_pos (by omega)
          rw [PowerSeries.coeff_expand, ite_eq_right_iff.mpr fun h ↦ (hnd h).elim, mul_zero]
        · exact fun h ↦ (h hmem0).elim
      · intro ν _ hν0
        have hν_pos : 0 < (ν : ℕ) := Nat.pos_of_ne_zero fun h ↦ hν0 (Fin.ext h)
        rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun ij hij ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hij
        by_cases hj0 : ij.2 = 0
        · rw [hj0, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_expand]
          obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hν_pos.ne'
          rw [hr, Function.iterate_succ_apply', constantCoeff_psEulerDeriv, mul_zero]
        · have hnd : ¬ p ^ k ∣ ij.2 :=
            Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) (by omega)
          rw [PowerSeries.coeff_expand, ite_eq_right_iff.mpr fun h ↦ (hnd h).elim, mul_zero]
      · simp
    rw [hcoeff_eq]
    exact (norm_e0k_le_one_iff p K _).mp hentry_le k

private lemma frobeniusLift_id_iterate_eq_expand (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (hnorm_id : ∀ x : K, ‖RingHom.id K x‖ = ‖x‖) (h : ℕ) :
    ((AnalyticElement.frobeniusLift p (Fact.out : p.Prime).ne_zero (RingHom.id K) hnorm_id)^[h] :
      EK p K → EK p K) =
      AnalyticElement.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero) := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hcexp : ∀ (q : ℕ) (hq : q ≠ 0) (f : EK p K) (m : ℤ),
      (AnalyticElement.expand q hq f).val.coeff m =
        if (q : ℤ) ∣ m then f.val.coeff (m / (q : ℤ)) else 0 := fun q hq f m ↦ by
    rw [← AnalyticElement.toAmice_apply, AnalyticElement.coeff_toAmice_expand,
      AnalyticElement.toAmice_apply]
  induction h with
  | zero =>
    funext g; exact (AnalyticElement.ext <| AmiceRing.ext fun k ↦ by rw [hcexp]; simp).symm
  | succ d ih =>
    funext g; rw [Function.iterate_succ_apply', ih]
    change AnalyticElement.expand p hp_ne
      (AnalyticElement.expand (p ^ d) (pow_ne_zero d hp_ne) g) = _
    refine AnalyticElement.ext <| AmiceRing.ext fun k ↦ ?_
    have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp_ne
    have hpdZ : ((p ^ d : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero d hp_ne)
    conv_lhs => rw [hcexp]
    conv_rhs => rw [hcexp]
    by_cases hpk : (p : ℤ) ∣ k
    · obtain ⟨q₁, rfl⟩ := hpk
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨q₁, rfl⟩).elim, Int.mul_ediv_cancel_left q₁ hpZ, hcexp]
      by_cases hpd : ((p ^ d : ℕ) : ℤ) ∣ q₁
      · obtain ⟨q₂, rfl⟩ := hpd
        have hd12 : ((p ^ (d + 1) : ℕ) : ℤ) ∣ (p : ℤ) * (((p ^ d : ℕ) : ℤ) * q₂) :=
          ⟨q₂, by push_cast; rw [pow_succ]; ring⟩
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨q₂, rfl⟩).elim,
          ite_eq_left_iff.mpr fun hc ↦ (hc hd12).elim, Int.mul_ediv_cancel_left q₂ hpdZ,
          show (p : ℤ) * (((p ^ d : ℕ) : ℤ) * q₂) = ((p ^ (d + 1) : ℕ) : ℤ) * q₂ by
            push_cast; rw [pow_succ]; ring,
          Int.mul_ediv_cancel_left q₂ (Int.natCast_ne_zero.mpr (pow_ne_zero (d + 1) hp_ne))]
      · have hnd12 : ¬ ((p ^ (d + 1) : ℕ) : ℤ) ∣ (p : ℤ) * q₁ := fun ⟨q₂, hq₂⟩ ↦
          hpd ⟨q₂, mul_left_cancel₀ hpZ (hq₂.trans (by push_cast; rw [pow_succ]; ring))⟩
        rw [ite_eq_right_iff.mpr fun hc ↦ (hpd hc).elim,
          ite_eq_right_iff.mpr fun hc ↦ (hnd12 hc).elim]
    · have hnd12 : ¬ ((p ^ (d + 1) : ℕ) : ℤ) ∣ k := fun ⟨q, hq⟩ ↦
        hpk ⟨((p ^ d : ℕ) : ℤ) * q, hq.trans (by push_cast; rw [pow_succ]; ring)⟩
      rw [ite_eq_right_iff.mpr fun hc ↦ (hpk hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hnd12 hc).elim]

/-- Strong identity-Frobenius equivalence of a MOM companion matrix over $E_{0, K}$ implies
membership in $\mathcal{M}_K$ (by Dwork's Frobenius radius-boosting). -/
theorem memMK_eulerCompanion_of_strongFrobeniusIdPeriod (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ}
    {a : Fin n → E0K p K} {h : ℕ} (hh : 0 < h)
    (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hstrong : IsEpEquivalent p (eulerCompanion (fun j ↦ (a j : EK p K)))
      ((p ^ h : EK p K) • (eulerCompanion (fun j ↦ (a j : EK p K))).map
        (AnalyticElement.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero)))) :
    MemMK p K ((eulerCompanion a).map Subtype.val) := by
  have hp : p.Prime := Fact.out
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hph_ne : p ^ h ≠ 0 := pow_ne_zero h hp_ne
  obtain ⟨H, hH⟩ := (isDifferentialEquiv_iff _ _ _).mp ((isEpEquivalent_iff p _ _).mp hstrong)
  let A_EK : Matrix (Fin n) (Fin n) (EK p K) := eulerCompanion (fun j ↦ (a j : EK p K))
  have hA_sub : (eulerCompanion a).map Subtype.val = A_EK :=
    Matrix.ext fun i j ↦ by
      dsimp only [A_EK]; rw [Matrix.map_apply, eulerCompanion_apply, eulerCompanion_apply]
      split_ifs <;> simp
  have hnorm_id : ∀ x : K, ‖RingHom.id K x‖ = ‖x‖ := fun _ ↦ rfl
  have hiter_id := frobeniusLift_id_iterate_eq_expand p K hnorm_id h
  have hH_transfer : (H : Matrix (Fin n) (Fin n) (Ep p)).map AnalyticElement.eulerDeriv =
      A_EK.map (analyticToPadicComplex K) * (H : Matrix (Fin n) (Fin n) (Ep p)) -
        ((p : AnalyticElement ℂ_[p]) ^ h) •
          ((H : Matrix (Fin n) (Fin n) (Ep p)) *
            (A_EK.map ((AnalyticElement.frobeniusLift p hp_ne (RingHom.id K) hnorm_id)^[h])).map
              (analyticToPadicComplex K)) := by
    have hek : (ekToEp p K : EK p K → Ep p) = analyticToPadicComplex K :=
      funext fun f ↦ ekToEp_eq_analyticToPadicComplex_cg p K f
    rw [hiter_id, ← hek]
    have hsmul_map : (((p ^ h : EK p K) • A_EK.map (AnalyticElement.expand (p ^ h) hph_ne)).map
        (ekToEp p K)) =
        ((p : AnalyticElement ℂ_[p]) ^ h) •
          ((A_EK.map (AnalyticElement.expand (p ^ h) hph_ne)).map (ekToEp p K)) :=
      Matrix.ext fun i j ↦ by
        change ekToEp p K ((p : EK p K) ^ h * _) = (p : Ep p) ^ h * ekToEp p K _
        rw [map_mul, map_pow, map_natCast]
    rw [hsmul_map] at hH
    rw [hH, mul_smul_comm]
  have hsol := hasGenericDiscSolution_of_frobeniusEquiv hh (RingHom.id K) hnorm_id hH_transfer
  rw [memMK_iff, hA_sub]
  refine ⟨fun i j ↦ by rw [← hA_sub, Matrix.map_apply]; exact (eulerCompanion a i j).2, ?_, hsol⟩
  have heval : A_EK.map analyticEvalZero =
      matEvalZero (eulerCompanion fun j ↦ e0kToPS p K (a j)) :=
    Matrix.ext fun i j ↦ by
      rw [← hA_sub, Matrix.map_apply, Matrix.map_apply, matEvalZero_apply, eulerCompanion_apply,
        eulerCompanion_apply]
      split_ifs
      · simp [analyticEvalZero_apply, AnalyticElement.toAmice_apply]
      · simp [analyticEvalZero_apply, AnalyticElement.toAmice_apply]
      · rw [Subalgebra.coe_neg, analyticEvalZero_apply, AnalyticElement.toAmice_apply,
          AnalyticElement.val_neg, AmiceRing.coeff_neg, map_neg, constantCoeff_e0kToPS]
  rw [heval]
  exact matEvalZero_eulerCompanion_pow_eq_zero ha_mom

/-- **Theorem 3.1(i)** (`theo_analytic_element`(i)): every formal power series
$f \in \mathcal{M}\mathcal{F}(K)$ belongs to $1 + z \mathcal{O}_K⟦z⟧$. -/
theorem inOneAddZInt_of_memMF (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {f : K⟦X⟧} (hf : MemMF p K f) :
    InOneAddZInt K f := by
  obtain ⟨hf0, n, hn, a, h, hh, ha_mom, hstrong, _, hf_sol⟩ := (memMF_iff p K f).mp hf
  let _ : NeZero n := hn; exact inOneAddZInt_of_memMK p K ha_mom
    (memMK_eulerCompanion_of_strongFrobeniusIdPeriod p K hh ha_mom hstrong) hf0 hf_sol
end CompositePassageAndIntegrality

/-! ### 3. Lemma 5.1 (`lemm_h_m`) and Lemma 5.2 (`lemm_congruences`) -/
section LevelGaugesAndMinorCongruences
private lemma norm_eulerCompanion_le_one_of_memMK_cg (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    (a : Fin n → E0K p K) (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) :
    matNorm ((eulerCompanion a).map Subtype.val) ≤ 1 := by
  have heq : ((eulerCompanion a).map Subtype.val).map (analyticToPadicComplex K) =
      eulerCompanion (fun j ↦ analyticToPadicComplex K (a j).1) :=
    Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, eulerCompanion_apply]; split_ifs <;> simp
  have hsol := heq ▸ ((memMK_iff p K _).mp hA).2.2
  have hbd := norm_eulerCompanion_le_one_of_hasGenericDiscSolution (NeZero.pos n) hsol
  have hcomp : (eulerCompanion a).map Subtype.val = eulerCompanion (fun j ↦ (a j : EK p K)) :=
    Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, eulerCompanion_apply]; split_ifs <;> simp
  rw [hcomp, matNorm_eulerCompanion_le_one_iff]
  intro j; rw [← norm_analyticToPadicComplex K (a j).1]; exact hbd j

/-- Level-$l$ analytic-element unit gauge $H_l \in \mathrm{GL}_n(E_{0, K})$ attached to the $l$-th
iterated Frobenius antecedent of a MOM tuple $a \in (E_{0, K})^n$ (defaulting to `1` outside). -/
noncomputable def levelGaugeE0K (p : ℕ) [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] {n : ℕ} [NeZero n]
    (a : Fin n → E0K p K) (l : ℕ) : (Matrix (Fin n) (Fin n) (E0K p K))ˣ := by
  classical
  let al := (frobAntecedentE0K p)^[l] a
  exact if h : IsMomAtZero (fun j ↦ e0kToPS p K (al j)) ∧
      MemMK p K ((eulerCompanion al).map Subtype.val) then
    let spec := exists_frobBase_and_gauges_of_memMK p K (eulerCompanion al) h.2
      (norm_eulerCompanion_le_one_of_memMK_cg p K al h.2)
    ⟨spec.choose_spec.choose, spec.choose,
      spec.choose_spec.choose_spec.choose_spec.2.1,
      spec.choose_spec.choose_spec.choose_spec.1⟩
  else 1

private lemma levelGaugeE0K_unpack (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) (m : ℕ) :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    let am := (frobAntecedentE0K p)^[m] a
    let am_ps := fun j ↦ e0kToPS p K (am j)
    let Hm := levelGaugeE0K p a m
    IsMomAtZero am_ps ∧ MemMK p K ((eulerCompanion am).map Subtype.val) ∧
      uniformPart (eulerCompanion am_ps) =
        (powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C *
          matCartier (p ^ m) (uniformPart (eulerCompanion (fun j ↦ e0kToPS p K (a j)))) *
          (powDiag ((p : K) ^ m) n).map PowerSeries.C ∧
      matNorm ((Hm : Matrix (Fin n) (Fin n) (E0K p K)).map Subtype.val) ≤ 1 ∧
      matNorm ((↑Hm⁻¹ : Matrix (Fin n) (Fin n) (E0K p K)).map Subtype.val) ≤ 1 ∧
      (Hm : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K) =
        uniformPart (eulerCompanion am_ps) *
          ((matCartier p (uniformPart (eulerCompanion am_ps))).map
            (PowerSeries.expand p hp_ne))⁻¹ ∧
      (↑Hm⁻¹ : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K) =
        (matCartier p (uniformPart (eulerCompanion am_ps))).map (PowerSeries.expand p hp_ne) *
          (uniformPart (eulerCompanion am_ps))⁻¹ := by
  dsimp only; have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let Y := uniformPart (eulerCompanion (fun j ↦ e0kToPS p K (a j)))
  let am := (frobAntecedentE0K p)^[m] a; let am_ps := fun j ↦ e0kToPS p K (am j)
  have hall_m := iterFrobAntecedent_aux p K ha_mom hA m
  have hcomp_am : (eulerCompanion am).map (e0kToPS p K) = eulerCompanion am_ps :=
    Matrix.ext fun i j ↦ by
      simp only [Matrix.map_apply, eulerCompanion_apply]; split_ifs <;> simp [am_ps]
  have hcond : IsMomAtZero am_ps ∧ MemMK p K ((eulerCompanion am).map Subtype.val) :=
    ⟨hall_m.1, hall_m.2.1⟩
  obtain ⟨G₀, H₀, hG_le, hH_le, hG_ps0, hH_ps0, hHm_val, hHm_inv⟩ :
      ∃ G₀ H₀ : Matrix (Fin n) (Fin n) (E0K p K),
        matNorm (G₀.map Subtype.val) ≤ 1 ∧ matNorm (H₀.map Subtype.val) ≤ 1 ∧
        G₀.map (e0kToPS p K) =
          (matCartier p (uniformPart ((eulerCompanion am).map (e0kToPS p K)))).map
            (PowerSeries.expand p hp_ne) *
            (uniformPart ((eulerCompanion am).map (e0kToPS p K)))⁻¹ ∧
        H₀.map (e0kToPS p K) =
          uniformPart ((eulerCompanion am).map (e0kToPS p K)) *
            ((matCartier p (uniformPart ((eulerCompanion am).map (e0kToPS p K)))).map
              (PowerSeries.expand p hp_ne))⁻¹ ∧
        (levelGaugeE0K p a m : Matrix (Fin n) (Fin n) (E0K p K)) = H₀ ∧
        (↑(levelGaugeE0K p a m)⁻¹ : Matrix (Fin n) (Fin n) (E0K p K)) = G₀ := by
    let spec := exists_frobBase_and_gauges_of_memMK p K (eulerCompanion am) hcond.2
      (norm_eulerCompanion_le_one_of_memMK_cg p K am hcond.2)
    have hprops := spec.choose_spec.choose_spec.choose_spec
    refine ⟨spec.choose, spec.choose_spec.choose, hprops.2.2.1, hprops.2.2.2.1,
      hprops.2.2.2.2.1, hprops.2.2.2.2.2.1, ?_, ?_⟩
    · unfold levelGaugeE0K; dsimp only; split_ifs with h' <;> [rfl; exact (h' hcond).elim]
    · unfold levelGaugeE0K; dsimp only; split_ifs with h' <;> [rfl; exact (h' hcond).elim]
  refine ⟨hall_m.1, hall_m.2.1, hall_m.2.2.2, hHm_val.symm ▸ hH_le, hHm_inv.symm ▸ hG_le, ?_, ?_⟩
  · exact (congrArg (fun M ↦ M.map (e0kToPS p K)) hHm_val).trans (hH_ps0.trans (congrArg (fun X ↦
      uniformPart X * ((matCartier p (uniformPart X)).map (PowerSeries.expand p hp_ne))⁻¹)
      hcomp_am))
  · exact (congrArg (fun M ↦ M.map (e0kToPS p K)) hHm_inv).trans (hG_ps0.trans (congrArg (fun X ↦
      (matCartier p (uniformPart X)).map (PowerSeries.expand p hp_ne) * (uniformPart X)⁻¹)
      hcomp_am))

/-- Properties of `levelGaugeE0K p a m` for every $m \ge 0$ (covering **Lemma 5.1**, `lemm_h_m`,
for $m > 0$ and the base case $m = 0$). -/
theorem levelGaugeE0K_props (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) (m : ℕ) :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    let Y := uniformPart (eulerCompanion (fun j ↦ e0kToPS p K (a j)))
    let Hm := levelGaugeE0K p a m
    matNorm ((Hm : Matrix (Fin n) (Fin n) (E0K p K)).map Subtype.val) = 1 ∧
      matNorm ((↑Hm⁻¹ : Matrix (Fin n) (Fin n) (E0K p K)).map Subtype.val) = 1 ∧
      matEvalZero ((Hm : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K)) = 1 ∧
      matEvalZero ((↑Hm⁻¹ : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K)) = 1 ∧
      ‖((Hm : Matrix (Fin n) (Fin n) (E0K p K)) 0 0 : EK p K)‖ = 1 ∧
      ‖((↑Hm⁻¹ : Matrix (Fin n) (Fin n) (E0K p K)) 0 0 : EK p K)‖ = 1 ∧
      matCartier (p ^ m) Y *
          ((matCartier (p ^ (m + 1)) Y).map (PowerSeries.expand p hp_ne))⁻¹ =
        (powDiag ((p : K) ^ m) n).map PowerSeries.C *
          (Hm : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K) *
          (powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C := by
  dsimp only
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
  let Y := uniformPart (eulerCompanion (fun j ↦ e0kToPS p K (a j)))
  let am_ps := fun j ↦ e0kToPS p K (((frobAntecedentE0K p)^[m] a) j)
  obtain ⟨_, _, hunif_m, hH_le, hG_le, hH_ps, hG_ps⟩ := levelGaugeE0K_unpack p K ha_mom hA m
  obtain ⟨H₀, hH₀_def⟩ : ∃ H₀ : Matrix (Fin n) (Fin n) (E0K p K),
      H₀ = (levelGaugeE0K p a m : Matrix (Fin n) (Fin n) (E0K p K)) := ⟨_, rfl⟩
  obtain ⟨G₀, hG₀_def⟩ : ∃ G₀ : Matrix (Fin n) (Fin n) (E0K p K),
      G₀ = (↑(levelGaugeE0K p a m)⁻¹ : Matrix (Fin n) (Fin n) (E0K p K)) := ⟨_, rfl⟩
  rw [← hH₀_def] at hH_le hH_ps ⊢; rw [← hG₀_def] at hG_le hG_ps ⊢
  have hG₀_eval : matEvalZero (G₀.map (e0kToPS p K)) = 1 := by
    have hinv0 : matEvalZero ((uniformPart (eulerCompanion am_ps))⁻¹) = 1 := by
      simpa [matEvalZero_uniformPart] using congrArg matEvalZero
        (Matrix.mul_nonsing_inv _ (isUnit_det_uniformPart (eulerCompanion am_ps)))
    rw [hG_ps, matEvalZero_mul, matEvalZero_map_expand, matEvalZero_matCartier,
      matEvalZero_uniformPart, hinv0, mul_one]
  have hH₀_eval : matEvalZero (H₀.map (e0kToPS p K)) = 1 := by
    have hinv0 : matEvalZero (((matCartier p (uniformPart (eulerCompanion am_ps))).map
        (PowerSeries.expand p hp_ne))⁻¹) = 1 := by
      simpa [matEvalZero_uniformPart] using congrArg matEvalZero (Matrix.mul_nonsing_inv _
        (isUnit_det_map_expand_matCartier_uniformPart p hp_ne (eulerCompanion am_ps)))
    rw [hH_ps, matEvalZero_mul, matEvalZero_uniformPart, hinv0, one_mul]
  have hnorm_of_eval : ∀ (M : Matrix (Fin n) (Fin n) (E0K p K)),
      matNorm (M.map Subtype.val) ≤ 1 → matEvalZero (M.map (e0kToPS p K)) = 1 →
      ‖(M 0 0 : EK p K)‖ = 1 ∧ matNorm (M.map Subtype.val) = 1 := fun M hle hev ↦ by
    have hc00 := congr_fun (congr_fun hev 0) 0
    rw [matEvalZero_apply, Matrix.map_apply, constantCoeff_e0kToPS, Matrix.one_apply_eq] at hc00
    have hge00 : 1 ≤ ‖(M 0 0 : EK p K)‖ := by
      have h0 := AmiceRing.norm_coeff_le_norm (M 0 0).1.val 0; rwa [hc00, norm_one] at h0
    have hle00 : ‖(M 0 0 : EK p K)‖ ≤ 1 := (norm_entry_le_matNorm (M.map Subtype.val) 0 0).trans hle
    exact ⟨le_antisymm hle00 hge00,
      le_antisymm hle (hge00.trans (norm_entry_le_matNorm (M.map Subtype.val) 0 0))⟩
  obtain ⟨hH00_norm, hH_norm⟩ := hnorm_of_eval H₀ hH_le hH₀_eval
  obtain ⟨hG00_norm, hG_norm⟩ := hnorm_of_eval G₀ hG_le hG₀_eval
  refine ⟨hH_norm, hG_norm, hH₀_eval, hG₀_eval, hH00_norm, hG00_norm, ?_⟩
  let Dpm := (powDiag ((p : K) ^ m) n).map PowerSeries.C
  let Dpminv := (powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C
  obtain ⟨hD_mul, hD_inv_mul⟩ := powDiag_map_C_mul_inv (n := n) (pow_ne_zero m hpK_ne)
  have hcart_Ym : matCartier p (uniformPart (eulerCompanion am_ps)) =
      Dpminv * matCartier (p ^ (m + 1)) Y * Dpm := by
    rw [hunif_m, matCartier_powDiag_conj, ← iterate_matCartier p m Y,
      ← Function.iterate_succ_apply' (matCartier p), iterate_matCartier]
  let φ1 : K⟦X⟧ →+* K⟦X⟧ := (PowerSeries.expand p hp_ne).toRingHom
  let M1 := (matCartier (p ^ (m + 1)) Y).map (PowerSeries.expand p hp_ne)
  have hM1_det : IsUnit M1.det :=
    isUnit_det_of_isUnit_matEvalZero (by simp [M1, Y, matEvalZero_uniformPart])
  have hexp_C1 : ∀ c : K,
      ((powDiag c n).map PowerSeries.C).map φ1 = (powDiag c n).map PowerSeries.C :=
    fun c ↦ Matrix.ext fun _ _ ↦ by simp [φ1, PowerSeries.expand_C]
  have hM1_exp : (matCartier p (uniformPart (eulerCompanion am_ps))).map
      (PowerSeries.expand p hp_ne) = Dpminv * M1 * Dpm := by
    change (matCartier p (uniformPart (eulerCompanion am_ps))).map φ1 = Dpminv * M1 * Dpm
    rw [hcart_Ym]; dsimp only [Dpminv, Dpm]
    rw [← φ1.mapMatrix_apply, map_mul, map_mul, φ1.mapMatrix_apply,
      φ1.mapMatrix_apply, φ1.mapMatrix_apply, hexp_C1, hexp_C1]
    rfl
  rw [hH_ps, hM1_exp, hunif_m, inv_conj_of_mul_eq_one hD_mul hD_inv_mul hM1_det]
  change matCartier (p ^ m) Y * M1⁻¹ =
    Dpm * ((Dpminv * matCartier (p ^ m) Y * Dpm) * (Dpminv * M1⁻¹ * Dpm)) * Dpminv
  calc matCartier (p ^ m) Y * M1⁻¹
      = (Dpm * Dpminv) * matCartier (p ^ m) Y * (Dpm * Dpminv) * M1⁻¹ * (Dpm * Dpminv) := by
          rw [hD_mul, one_mul, mul_one, mul_one]
    _ = Dpm * ((Dpminv * matCartier (p ^ m) Y * Dpm) * (Dpminv * M1⁻¹ * Dpm)) * Dpminv := by
          simp only [mul_assoc]

/-- **Lemma 3** (`lemm_h_m`, `arXiv:2502.00768v3`, lines 1127–1143): existential formulation of
`levelGaugeE0K_props` for integers $m > 0$. -/
theorem exists_cartier_uniformPart_gauge (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) {m : ℕ} (_ : 0 < m) :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    let Y := uniformPart (eulerCompanion (fun j ↦ e0kToPS p K (a j)))
    ∃ Hm : (Matrix (Fin n) (Fin n) (E0K p K))ˣ,
      matNorm ((Hm : Matrix (Fin n) (Fin n) (E0K p K)).map Subtype.val) = 1 ∧
      matNorm ((↑Hm⁻¹ : Matrix (Fin n) (Fin n) (E0K p K)).map Subtype.val) = 1 ∧
      matEvalZero ((Hm : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K)) = 1 ∧
      matEvalZero ((↑Hm⁻¹ : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K)) = 1 ∧
      ‖((Hm : Matrix (Fin n) (Fin n) (E0K p K)) 0 0 : EK p K)‖ = 1 ∧
      ‖((↑Hm⁻¹ : Matrix (Fin n) (Fin n) (E0K p K)) 0 0 : EK p K)‖ = 1 ∧
      matCartier (p ^ m) Y *
          ((matCartier (p ^ (m + 1)) Y).map (PowerSeries.expand p hp_ne))⁻¹ =
        (powDiag ((p : K) ^ m) n).map PowerSeries.C *
          (Hm : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K) *
          (powDiag (((p : K) ^ m)⁻¹) n).map PowerSeries.C :=
  ⟨levelGaugeE0K p a m, levelGaugeE0K_props p K ha_mom hA m⟩

/-- Ordered product $\prod_{l=1}^{m-1} [H_l(z^{p^l}) D_p] \in M_n(E_{0, K})$ from Lemma 5.2. -/
noncomputable def minorProdE0K (p : ℕ) [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] {n : ℕ} [NeZero n]
    (a : Fin n → E0K p K) (m : ℕ) : Matrix (Fin n) (Fin n) (E0K p K) :=
  ((List.Ico 1 m).map fun l ↦
    ((levelGaugeE0K p a l : Matrix (Fin n) (Fin n) (E0K p K)).map
      (e0kExpand p K (p ^ l) (pow_ne_zero l (Fact.out : p.Prime).ne_zero))) *
      (powDiag (p : K) n).map (algebraMap K (E0K p K))).prod

theorem compPassageE0K_eq_mul_minorProdE0K (p : ℕ) [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) {m : ℕ} (hm : 1 ≤ m) :
    compPassageE0K p a m =
      ((levelGaugeE0K p a 0 : Matrix (Fin n) (Fin n) (E0K p K)) *
        (powDiag (p : K) n).map (algebraMap K (E0K p K))) * minorProdE0K p a m := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let Dp : Matrix (Fin n) (Fin n) (E0K p K) := (powDiag (p : K) n).map (algebraMap K (E0K p K))
  have hDp_ps : Dp.map (e0kToPS p K) = (powDiag (p : K) n).map PowerSeries.C :=
    Matrix.ext fun i j ↦ by simp [Dp, AlgHom.commutes]
  have hDp_exp : ∀ (l : ℕ) (hpl : p ^ l ≠ 0), Dp.map (e0kExpand p K (p ^ l) hpl) = Dp :=
    fun l hpl ↦ Matrix.ext fun i j ↦ e0kToPS_injective p K <| by
      simp [Dp, e0kToPS_e0kExpand, AlgHom.commutes, PowerSeries.expand_C]
  have hstep_eq : ∀ l : ℕ,
      (frobPassageE0K p ((frobAntecedentE0K p)^[l] a) : Matrix (Fin n) (Fin n) (E0K p K)) =
        (levelGaugeE0K p a l : Matrix (Fin n) (Fin n) (E0K p K)) * Dp := fun l ↦ by
    obtain ⟨hmom_l, hmem_l, -, -, -, hH_ps, -⟩ := levelGaugeE0K_unpack p K ha_mom hA l
    have hps_lhs := (frobAntecedent_step p K hmom_l hmem_l).2.2.2.2.2.2.1
    have hm_ps : ((levelGaugeE0K p a l : Matrix _ _ _) * Dp).map (e0kToPS p K) =
        (levelGaugeE0K p a l : Matrix _ _ _).map (e0kToPS p K) * Dp.map (e0kToPS p K) :=
      Matrix.ext fun r c ↦ by simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    have hps_eq := hps_lhs.trans (hm_ps.trans (congrArg₂ (· * ·) hH_ps hDp_ps)).symm
    exact Matrix.ext fun i j ↦ e0kToPS_injective p K <| by
      simpa only [Matrix.map_apply] using congr_fun (congr_fun hps_eq i) j
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  induction d with
  | zero =>
    have hexp1 : ∀ g : E0K p K, e0kExpand p K 1 one_ne_zero g = g := fun g ↦
      e0kToPS_injective p K (by rw [e0kToPS_e0kExpand, PowerSeries.expand_one, AlgHom.id_apply])
    have hmap1 : ∀ M : Matrix (Fin n) (Fin n) (E0K p K),
        M.map (e0kExpand p K 1 one_ne_zero) = M := fun M ↦ Matrix.ext fun i j ↦ hexp1 (M i j)
    have hmin1 : minorProdE0K p a 1 = 1 := by simp [minorProdE0K]
    simp only [compPassageE0K, one_mul, pow_zero, hmap1, Function.iterate_zero_apply,
      hmin1, mul_one]
    simpa using hstep_eq 0
  | succ d ih =>
    have h1d : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
    have hIco : List.Ico 1 (d + 2) = List.Ico 1 (d + 1) ++ [d + 1] := by
      rw [← List.Ico.append_consecutive h1d (Nat.le_succ (d + 1)),
        List.Ico.eq_cons (Nat.lt_succ_self (d + 1)), List.Ico.eq_nil_of_le le_rfl]
    have hmin_succ : minorProdE0K p a (d + 2) = minorProdE0K p a (d + 1) *
        (((levelGaugeE0K p a (d + 1) : Matrix (Fin n) (Fin n) (E0K p K)).map
          (e0kExpand p K (p ^ (d + 1)) (pow_ne_zero (d + 1) hp_ne))) * Dp) := by
      simp only [minorProdE0K, hIco, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, Dp]
    have hmap_mul : ∀ (M N : Matrix (Fin n) (Fin n) (E0K p K)) (q : ℕ) (hq : q ≠ 0),
        (M * N).map (e0kExpand p K q hq) =
          M.map (e0kExpand p K q hq) * N.map (e0kExpand p K q hq) := fun M N q hq ↦
      Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    change compPassageE0K p a (d + 1) *
        ((frobPassageE0K p ((frobAntecedentE0K p)^[d + 1] a) : Matrix _ _ _).map
          (e0kExpand p K (p ^ (d + 1)) (pow_ne_zero (d + 1) hp_ne))) = _
    rw [ih h1d, hstep_eq (d + 1), hmap_mul, hDp_exp, hmin_succ, mul_assoc]

private noncomputable def minorProdOverRing {R : Type*} [CommRing R] {n : ℕ} (p : ℕ)
    (rMat : ℕ → Matrix (Fin n) (Fin n) R⟦X⟧) (k : ℕ) : Matrix (Fin n) (Fin n) R⟦X⟧ :=
  minorProdMat (p : R) rMat k

private lemma minorProdOverRing_props {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {p : ℕ} (hp_ne : p ≠ 0) (rMat : ℕ → Matrix (Fin n) (Fin n) R⟦X⟧)
    (hrMat_eval : ∀ l : ℕ, matEvalZero (rMat l) = 1)
    (hrMat_exp : ∀ l, 1 ≤ l → ∀ i j : Fin n, rMat l i j ∈ Set.range (PowerSeries.expand p hp_ne))
    (m : ℕ) :
    (∀ μ ν : Fin n, minorProdOverRing p rMat m μ ν ∈ Set.range (PowerSeries.expand p hp_ne)) ∧
      PowerSeries.constantCoeff (minorProdOverRing p rMat m 0 0) = 1 ∧
      (2 ≤ m → ∀ {μ ν : Fin n}, 0 < (μ : ℕ) → 0 < (ν : ℕ) →
        (p : R⟦X⟧) ^ (m - 1) ∣
          (minorProdOverRing p rMat m μ 0 * minorProdOverRing p rMat m 0 ν -
            minorProdOverRing p rMat m 0 0 * minorProdOverRing p rMat m μ ν)) :=
  ⟨minorProdMat_entry_mem_range_expand (p : R) p hp_ne (fun l hl _ ↦ hrMat_exp l hl),
    constantCoeff_minorProdMat_zero_zero (p : R) (fun l _ _ ↦ hrMat_eval l),
    fun hm2 {_ _} hμ hν ↦ natCast_pow_dvd_minorProdMat_minor p hm2 (fun l _ _ ↦ hrMat_eval l) hμ hν⟩

private lemma expand_pow_eq_comp {S : Type*} [CommRing S] {p l : ℕ} (hp : p.Prime) (hl1 : 1 ≤ l)
    (u : S⟦X⟧) :
    PowerSeries.expand p hp.ne_zero (PowerSeries.expand (p ^ (l - 1))
      (pow_ne_zero (l - 1) hp.ne_zero) u) =
      PowerSeries.expand (p ^ l) (pow_ne_zero l hp.ne_zero) u := by
  have hl_eq : p ^ l = p * p ^ (l - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hl1, pow_succ']
  refine PowerSeries.ext fun k ↦ ?_
  conv_lhs => rw [PowerSeries.coeff_expand]
  conv_rhs => rw [PowerSeries.coeff_expand]
  by_cases hpk : p ∣ k
  · obtain ⟨q₁, rfl⟩ := hpk
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨q₁, rfl⟩).elim, Nat.mul_div_cancel_left q₁ hp.pos,
      PowerSeries.coeff_expand]
    by_cases hqd : p ^ (l - 1) ∣ q₁
    · obtain ⟨q₂, rfl⟩ := hqd
      have hpld : p ^ l ∣ p * (p ^ (l - 1) * q₂) := ⟨q₂, by rw [hl_eq]; ring⟩
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨q₂, rfl⟩).elim, ite_eq_left_iff.mpr fun h ↦ (h hpld).elim,
        Nat.mul_div_cancel_left q₂ (pow_pos hp.pos (l - 1)),
        show p * (p ^ (l - 1) * q₂) = p ^ l * q₂ by rw [hl_eq]; ring,
        Nat.mul_div_cancel_left q₂ (pow_pos hp.pos l)]
    · have hnpld : ¬ p ^ l ∣ p * q₁ := fun ⟨q₂, hq₂⟩ ↦
        hqd ⟨q₂, Nat.eq_of_mul_eq_mul_left hp.pos (hq₂.trans (by rw [hl_eq]; ring))⟩
      rw [ite_eq_right_iff.mpr fun h ↦ (hqd h).elim, ite_eq_right_iff.mpr fun h ↦ (hnpld h).elim]
  · have hnpld : ¬ p ^ l ∣ k :=
      fun ⟨q, hq⟩ ↦ hpk ⟨p ^ (l - 1) * q, hq.trans (by rw [hl_eq]; ring)⟩
    rw [ite_eq_right_iff.mpr fun h ↦ (hpk h).elim, ite_eq_right_iff.mpr fun h ↦ (hnpld h).elim]
private lemma powDiag_map_C_map_intSubring {L : Type*} [NormedField L] [IsUltrametricDist L]
    (p n : ℕ) : (((powDiag (p : intSubring L) n).map PowerSeries.C).map
      (PowerSeries.map (intSubring L).subtype)) = (powDiag (p : L) n).map PowerSeries.C :=
  Matrix.ext fun i j ↦ by
    have hinner : ((powDiag (p : intSubring L) n).map PowerSeries.C) i j =
        PowerSeries.C (powDiag (p : intSubring L) n i j) := Matrix.map_apply
    conv_lhs => rw [Matrix.map_apply, hinner]
    conv_rhs => rw [Matrix.map_apply]
    rw [powDiag_apply, powDiag_apply]; split_ifs
    · rw [PowerSeries.map_C, map_pow, map_natCast]
    · rw [map_zero, map_zero, map_zero]
private lemma exists_rMat_intSubring_of_gauges (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ}
    {H : ℕ → Matrix (Fin n) (Fin n) (E0K p K)}
    (hH_norm : ∀ l : ℕ, matNorm ((H l).map Subtype.val) = 1)
    (hH_eval : ∀ l : ℕ, matEvalZero ((H l).map (e0kToPS p K)) = 1) :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    ∃ rMat : ℕ → Matrix (Fin n) (Fin n) (intSubring K)⟦X⟧,
      (∀ l : ℕ, (rMat l).map (PowerSeries.map (intSubring K).subtype) =
        ((H l).map (e0kExpand p K (p ^ l) (pow_ne_zero l hp_ne))).map (e0kToPS p K)) ∧
      (∀ l : ℕ, matEvalZero (rMat l) = 1) ∧
      (∀ l, 1 ≤ l → ∀ i j : Fin n, rMat l i j ∈ Set.range (PowerSeries.expand p hp_ne)) := by
  dsimp only; have hp : p.Prime := Fact.out; have hp_ne : p ≠ 0 := hp.ne_zero
  let R := intSubring K
  have hH_bd : ∀ (l : ℕ) (i j : Fin n) (k : ℕ), ‖(e0kToPS p K (H l i j)).coeff k‖ ≤ 1 :=
    fun l i j k ↦ (norm_e0k_le_one_iff p K (H l i j)).mp
      ((norm_entry_le_matNorm ((H l).map Subtype.val) i j).trans (hH_norm l).le) k
  let entry (l : ℕ) (i j : Fin n) (k : ℕ) : R :=
    ⟨(e0kToPS p K (H l i j)).coeff k, mem_intSubring_iff.mpr (hH_bd l i j k)⟩
  obtain ⟨baseMat, hbase_coeff⟩ : ∃ baseMat : ℕ → Matrix (Fin n) (Fin n) R⟦X⟧,
      ∀ l i j k, ((baseMat l i j).coeff k).1 = (e0kToPS p K (H l i j)).coeff k :=
    ⟨fun l ↦ Matrix.of fun i j ↦ PowerSeries.mk (entry l i j), fun l i j k ↦
      (congrArg (fun u : R⟦X⟧ ↦ (u.coeff k).1)
        (Matrix.of_apply (fun i j ↦ PowerSeries.mk (entry l i j)) i j)).trans
        (congrArg Subtype.val (PowerSeries.coeff_mk k (entry l i j)))⟩
  obtain ⟨rMat, hrMat_def⟩ : ∃ rMat : ℕ → Matrix (Fin n) (Fin n) R⟦X⟧,
      ∀ l, rMat l = (baseMat l).map (PowerSeries.expand (p ^ l) (pow_ne_zero l hp_ne)) :=
    ⟨_, fun _ ↦ rfl⟩
  refine ⟨rMat, fun l ↦ Matrix.ext fun i j ↦ PowerSeries.ext fun k ↦ ?_, fun l ↦ ?_,
    fun l hl1 i j ↦ ⟨PowerSeries.expand (p ^ (l - 1)) (pow_ne_zero (l - 1) hp_ne) (baseMat l i j),
      (expand_pow_eq_comp hp hl1 (baseMat l i j)).trans
        (Matrix.map_apply.symm.trans (congr_fun (congr_fun (hrMat_def l).symm i) j))⟩⟩
  · rw [Matrix.map_apply, hrMat_def, Matrix.map_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_expand, Matrix.map_apply, Matrix.map_apply, e0kToPS_e0kExpand,
      PowerSeries.coeff_expand]
    split_ifs <;> [exact hbase_coeff l i j _; exact map_zero _]
  · rw [hrMat_def, matEvalZero_map_expand]; refine Matrix.ext fun i j ↦ Subtype.ext ?_
    have hev := congr_fun (congr_fun (hH_eval l) i) j
    rw [matEvalZero_apply, Matrix.map_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hev
    have hc0 : (matEvalZero (baseMat l) i j).1 = ((baseMat l i j).coeff 0).1 :=
      congrArg Subtype.val ((matEvalZero_apply (baseMat l) i j).trans
        (PowerSeries.coeff_zero_eq_constantCoeff_apply (baseMat l i j)).symm)
    rw [hc0, hbase_coeff, hev, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl
private lemma prodH_map_eq_minorProdOverRing (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ}
    {H : ℕ → Matrix (Fin n) (Fin n) (E0K p K)} {Dp : Matrix (Fin n) (Fin n) (E0K p K)}
    {rMat : ℕ → Matrix (Fin n) (Fin n) (intSubring K)⟦X⟧}
    (hDp : Dp.map (e0kToPS p K) = (powDiag (p : K) n).map PowerSeries.C)
    (hrMat_map : ∀ l : ℕ, (rMat l).map (PowerSeries.map (intSubring K).subtype) =
      ((H l).map (e0kExpand p K (p ^ l) (pow_ne_zero l (Fact.out : p.Prime).ne_zero))).map
        (e0kToPS p K)) (m : ℕ) :
    (((List.Ico 1 m).map fun l ↦
        (H l).map (e0kExpand p K (p ^ l) (pow_ne_zero l (Fact.out : p.Prime).ne_zero)) *
          Dp).prod).map (e0kToPS p K) =
      (minorProdOverRing p rMat m).map (PowerSeries.map (intSubring K).subtype) := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let R := intSubring K; let ιR : R⟦X⟧ →+* K⟦X⟧ := PowerSeries.map (intSubring K).subtype
  have hmap_mul_e0k : ∀ A B : Matrix (Fin n) (Fin n) (E0K p K),
      (A * B).map (e0kToPS p K) = A.map (e0kToPS p K) * B.map (e0kToPS p K) := fun A B ↦
    Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have hmap_mul_ιR : ∀ A B : Matrix (Fin n) (Fin n) R⟦X⟧,
      (A * B).map ιR = A.map ιR * B.map ιR := fun A B ↦
    Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
  have h1_eq : (1 : Matrix (Fin n) (Fin n) (E0K p K)).map (e0kToPS p K) =
      (1 : Matrix (Fin n) (Fin n) R⟦X⟧).map ιR := Matrix.ext fun i j ↦ by
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> [rw [map_one, map_one]; rw [map_zero, map_zero]]
  induction m with
  | zero =>
    rw [List.Ico.eq_nil_of_le (Nat.zero_le 1), List.map_nil, List.prod_nil,
      minorProdOverRing, minorProdMat_le_one (p : R) rMat (Nat.zero_le 1), h1_eq]
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rw [List.Ico.eq_nil_of_le le_rfl, List.map_nil, List.prod_nil,
        minorProdOverRing, minorProdMat_le_one (p : R) rMat le_rfl, h1_eq]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hIco : List.Ico 1 (k + 1) = List.Ico 1 k ++ [k] := by
        rw [← List.Ico.append_consecutive hk1 (Nat.le_succ k),
          List.Ico.eq_cons (Nat.lt_succ_self k), List.Ico.eq_nil_of_le le_rfl]
      have h2 : minorProdOverRing p rMat (k + 1) = minorProdOverRing p rMat k *
          (rMat k * (powDiag (p : R) n).map PowerSeries.C) :=
        minorProdMat_succ (p : R) rMat hk1
      conv_lhs => rw [hIco, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, hmap_mul_e0k, hmap_mul_e0k]
      conv_rhs => rw [h2, hmap_mul_ιR, hmap_mul_ιR]
      exact congrArg₂ (· * ·) ih (congrArg₂ (· * ·) (hrMat_map k).symm
        (hDp.trans (powDiag_map_C_map_intSubring p n).symm))

private lemma minorProd_e0k_end_props (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {S : Matrix (Fin n) (Fin n) (E0K p K)} {m : ℕ}
    {rMat : ℕ → Matrix (Fin n) (Fin n) (intSubring K)⟦X⟧}
    (hS_map : S.map (e0kToPS p K) =
      (minorProdOverRing p rMat m).map (PowerSeries.map (intSubring K).subtype))
    (hrMat_eval : ∀ l : ℕ, matEvalZero (rMat l) = 1)
    (hrMat_exp : ∀ l, 1 ≤ l → ∀ i j : Fin n,
      rMat l i j ∈ Set.range (PowerSeries.expand p (Fact.out : p.Prime).ne_zero)) :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    ‖(S 0 0 : EK p K)‖ = 1 ∧
      PowerSeries.constantCoeff (e0kToPS p K (S 0 0)) = 1 ∧
      (S 0 0 : EK p K)⁻¹ ∈ E0K p K ∧
      (∀ μ ν : Fin n, ∃ g : (intSubring K)⟦X⟧,
        e0kToPS p K (S μ ν) =
          PowerSeries.expand p hp_ne (PowerSeries.map (intSubring K).subtype g)) ∧
      (∃ g₀ : (intSubring K)⟦X⟧, PowerSeries.constantCoeff g₀ = 1 ∧
        e0kToPS p K (S 0 0) =
          PowerSeries.expand p hp_ne (PowerSeries.map (intSubring K).subtype g₀)) ∧
      (2 ≤ m → ∀ {μ ν : Fin n}, 0 < (μ : ℕ) → 0 < (ν : ℕ) →
        ∃ Q : (intSubring K)⟦X⟧,
          e0kToPS p K (S μ 0 * S 0 ν - S 0 0 * S μ ν) =
            ((p : K) ^ (m - 1)) • PowerSeries.map (intSubring K).subtype Q) := by
  dsimp only; have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let R := intSubring K; let ιR : R⟦X⟧ →+* K⟦X⟧ := PowerSeries.map (intSubring K).subtype
  obtain ⟨hR_exp, hc00_R, hdvd_m⟩ := minorProdOverRing_props hp_ne rMat hrMat_eval hrMat_exp m
  have hexp_ιR : ∀ g : R⟦X⟧, ιR (PowerSeries.expand p hp_ne g) =
      PowerSeries.expand p hp_ne (ιR g) := fun g ↦ PowerSeries.ext fun k ↦ by
    simp only [ιR, PowerSeries.coeff_map, PowerSeries.coeff_expand]; split_ifs <;> rfl
  have hmap_entry : ∀ r c : Fin n, e0kToPS p K (S r c) = ιR (minorProdOverRing p rMat m r c) :=
    fun r c ↦ by simpa only [Matrix.map_apply] using congr_fun (congr_fun hS_map r) c
  have hS_entry : ∀ μ ν : Fin n, ∃ g : R⟦X⟧,
      e0kToPS p K (S μ ν) = PowerSeries.expand p hp_ne (ιR g) := fun μ ν ↦ by
    obtain ⟨g, hg⟩ := hR_exp μ ν; exact ⟨g, by rw [hmap_entry, ← hg, hexp_ιR]⟩
  have hc00 : PowerSeries.constantCoeff (e0kToPS p K (S 0 0)) = 1 := by
    rw [hmap_entry, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hc00_R]; rfl
  have hS00_le : ‖(S 0 0 : EK p K)‖ ≤ 1 := (norm_e0k_le_one_iff p K (S 0 0)).mpr fun k ↦ by
    rw [hmap_entry]; exact mem_intSubring_iff.mp ((minorProdOverRing p rMat m 0 0).coeff k).2
  have hinv_props := inv_mem_E0K_of_norm_constantCoeff_eq_one p hS00_le (by rw [hc00, norm_one])
  obtain ⟨g₀, hg₀⟩ := hR_exp 0 0
  have hg₀_cc : PowerSeries.constantCoeff g₀ = 1 := by
    have hc := hc00_R; rwa [← hg₀, PowerSeries.constantCoeff_expand] at hc
  refine ⟨hinv_props.2.1, hc00, hinv_props.2.2, hS_entry,
    ⟨g₀, hg₀_cc, by rw [hmap_entry, ← hg₀, hexp_ιR]⟩, fun hm2 μ ν hμ hν ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := hdvd_m hm2 hμ hν; refine ⟨Q, ?_⟩
  rw [map_sub, map_mul, map_mul, hmap_entry, hmap_entry, hmap_entry, hmap_entry, ← map_mul,
    ← map_mul, ← map_sub, hQ, map_mul, map_pow, map_natCast, PowerSeries.smul_eq_C_mul,
    map_pow, map_natCast]

/-- **Lemma 4** (`lemm_congruences`, `arXiv:2502.00768v3`, lines 1145–1225): for every $m \ge 1$
(and $m \ge 2$ in part (ii)), the product $S = \mathrm{minorProdE0K}(p, a, m) =
\prod_{l=1}^{m-1}[H_l(z^{p^l}) D_p] \in M_n(E_{0, K})$ satisfies:
(i) $\lVert S_{0, 0} \rVert = 1$, $S_{0, 0}(0) = 1$, $S_{0, 0}^{-1} \in E_{0, K}$, every entry
    $S_{\mu, \nu}$ lies in $\mathcal{O}_K⟦z^p⟧$, and $S_{0, 0} \in 1 + z^p \mathcal{O}_K⟦z^p⟧$;
(ii) when $m \ge 2$ and $\mu, \nu > 0$, $S_{\mu, 0} S_{0, \nu} - S_{0, 0} S_{\mu, \nu} \in
     p^{m - 1} \mathcal{O}_K⟦z⟧$. -/
theorem minorProdE0K_props (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {n : ℕ} [NeZero n]
    {a : Fin n → E0K p K} (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (hA : MemMK p K ((eulerCompanion a).map Subtype.val)) (m : ℕ) :
    let hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero; let S := minorProdE0K p a m
    ‖(S 0 0 : EK p K)‖ = 1 ∧
      PowerSeries.constantCoeff (e0kToPS p K (S 0 0)) = 1 ∧
      (S 0 0 : EK p K)⁻¹ ∈ E0K p K ∧
      (∀ μ ν : Fin n, ∃ g : (intSubring K)⟦X⟧,
        e0kToPS p K (S μ ν) =
          PowerSeries.expand p hp_ne (PowerSeries.map (intSubring K).subtype g)) ∧
      (∃ g₀ : (intSubring K)⟦X⟧, PowerSeries.constantCoeff g₀ = 1 ∧
        e0kToPS p K (S 0 0) =
          PowerSeries.expand p hp_ne (PowerSeries.map (intSubring K).subtype g₀)) ∧
      (2 ≤ m → ∀ {μ ν : Fin n}, 0 < (μ : ℕ) → 0 < (ν : ℕ) →
        ∃ Q : (intSubring K)⟦X⟧,
          e0kToPS p K (S μ 0 * S 0 ν - S 0 0 * S μ ν) =
            ((p : K) ^ (m - 1)) • PowerSeries.map (intSubring K).subtype Q) := by
  dsimp only
  have hDp : ((powDiag (p : K) n).map (algebraMap K (E0K p K))).map (e0kToPS p K) =
      (powDiag (p : K) n).map PowerSeries.C := Matrix.ext fun i j ↦ by simp [AlgHom.commutes]
  obtain ⟨rMat, hrMat_map, hrMat_eval, hrMat_exp⟩ :=
    exists_rMat_intSubring_of_gauges p K
      (H := fun l ↦ (levelGaugeE0K p a l : Matrix (Fin n) (Fin n) (E0K p K)))
      (fun l ↦ (levelGaugeE0K_props p K ha_mom hA l).1)
      (fun l ↦ (levelGaugeE0K_props p K ha_mom hA l).2.2.1)
  exact minorProd_e0k_end_props p K (prodH_map_eq_minorProdOverRing p K hDp hrMat_map m)
    hrMat_eval hrMat_exp
end LevelGaugesAndMinorCongruences
end Papers.arxiv_2502_00768
