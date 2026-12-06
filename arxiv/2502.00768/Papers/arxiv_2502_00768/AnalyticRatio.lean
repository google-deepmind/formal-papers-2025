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

public import Papers.arxiv_2502_00768.RationalCongruence

/-!
# Analytic-Element Frobenius Ratios and Logarithmic Derivatives for $\mathcal{M}\mathcal{F}(K)$

Formalization of Theorem 5 (`theo_analytic_element`) and the (ii) $\Rightarrow$ (iii) step
(`rem_2implica3`) from Sections 3 and 6 of `arXiv:2502.00768v3`.

## Main declarations

- `logDeriv_mem_E0K_of_frobenius_ratio_mem_E0K` (`rem_2implica3`): Section 6.2, showing that for
  $f \in 1 + z \mathcal{O}_K⟦z⟧$ and $h > 0$, $f(z) / f(z^{p^h}) \in E_{0, K}$ implies
  $f'(z) / f(z) \in E_{0, K}$.
- `frobenius_ratio_mem_E0K_of_strongFrobeniusIdPeriod`: period-explicit Theorem 5(ii),
  establishing $f(z) / f(z^{p^h}) \in E_{0, K}$.
- `memMF_analytic_props` (`theo_analytic_element`): Theorem 5(i)–(iii) for $f \in
  \mathcal{M}\mathcal{F}(K)$ over any Frobenius field $K$.
-/

public section

namespace Papers.arxiv_2502_00768

open Filter LaurentSeries
open scoped Topology IntermediateField Polynomial PowerSeries Matrix

section MainAnalyticElementTheorem

/-- **Section 6.2, (ii) $\Rightarrow$ (iii)** (`rem_2implica3`, `arXiv:2502.00768v3`):
for any series $f \in 1 + z \mathcal{O}_K⟦z⟧$ and integer $h > 0$, if the Frobenius ratio
$f(z) / f(z^{p^h})$ belongs to $E_{0, K}$, then the logarithmic derivative $f'(z) / f(z)$ belongs
to $E_{0, K}$. -/
theorem logDeriv_mem_E0K_of_frobenius_ratio_mem_E0K (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] {f : K⟦X⟧}
    (hf : InOneAddZInt K f) {h : ℕ} (hh : 0 < h)
    (hratio :
      let hph_ne : p ^ h ≠ 0 := pow_ne_zero h (Fact.out : p.Prime).ne_zero
      let hf_exp : InOneAddZ K (PowerSeries.expand (p ^ h) hph_ne f) :=
        (hf.expand (p ^ h) hph_ne).inOneAddZ
      f * invOneAddZ hf_exp ∈ Set.range (e0kToPS p K)) :
    PowerSeries.derivative f * invOneAddZ hf.inOneAddZ ∈ Set.range (e0kToPS p K) := by
  have hp : p.Prime := Fact.out
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hph_ne : p ^ h ≠ 0 := pow_ne_zero h hp_ne
  obtain ⟨H, hH⟩ := hratio
  have hf_exp_int : InOneAddZInt K (PowerSeries.expand (p ^ h) hph_ne f) :=
    hf.expand (p ^ h) hph_ne
  have hH_int : InOneAddZInt K (e0kToPS p K H) := by
    rw [hH]; exact hf.mul (inOneAddZInt_invOneAddZ hf_exp_int)
  have hH_le : ‖(H : EK p K)‖ ≤ 1 :=
    (norm_e0k_le_one_iff p K H).mpr ((inOneAddZInt_def K _).mp hH_int).2
  have hH_cc : PowerSeries.constantCoeff (e0kToPS p K H) = 1 :=
    ((inOneAddZInt_def K _).mp hH_int).1
  have hH_inv_props := inv_mem_E0K_of_norm_constantCoeff_eq_one p hH_le (by rw [hH_cc, norm_one])
  set H_inv : E0K p K := ⟨(H : EK p K)⁻¹, hH_inv_props.2.2⟩ with hH_inv_def
  have hH_mul_inv : H * H_inv = 1 :=
    Subtype.ext (by rw [hH_inv_def]; exact mul_inv_cancel₀ hH_inv_props.1)
  let Hm_seq : ℕ → E0K p K := fun m ↦
    Nat.rec 1 (fun l acc ↦ acc * e0kExpand p K (p ^ (l * h)) (pow_ne_zero (l * h) hp_ne) H) m
  let Hminv_seq : ℕ → E0K p K := fun m ↦
    Nat.rec 1 (fun l acc ↦ acc * e0kExpand p K (p ^ (l * h)) (pow_ne_zero (l * h) hp_ne) H_inv) m
  have hHm_zero : Hm_seq 0 = 1 := rfl
  have hHm_props : ∀ m : ℕ,
      Hm_seq m * Hminv_seq m = 1 ∧
      e0kToPS p K (Hm_seq m) *
          PowerSeries.expand (p ^ (m * h)) (pow_ne_zero (m * h) hp_ne) f = f := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨mul_one 1, ?_⟩
      have hexp1 : PowerSeries.expand 1 one_ne_zero f = f := by
        rw [PowerSeries.expand_one, AlgHom.id_apply]
      simp only [Nat.zero_mul, pow_zero, hHm_zero, map_one, one_mul, hexp1]
    | succ m ih =>
      have hpmh : p ^ (m * h) ≠ 0 := pow_ne_zero (m * h) hp_ne
      have hexp_H_inv : e0kExpand p K (p ^ (m * h)) hpmh H *
          e0kExpand p K (p ^ (m * h)) hpmh H_inv = 1 := by
        rw [← map_mul, hH_mul_inv, map_one]
      refine ⟨?_, ?_⟩
      · change (Hm_seq m * e0kExpand p K (p ^ (m * h)) hpmh H) *
          (Hminv_seq m * e0kExpand p K (p ^ (m * h)) hpmh H_inv) = 1
        calc (Hm_seq m * _) * (Hminv_seq m * _)
            = (Hm_seq m * Hminv_seq m) *
                (e0kExpand p K (p ^ (m * h)) hpmh H *
                  e0kExpand p K (p ^ (m * h)) hpmh H_inv) := mul_mul_mul_comm _ _ _ _
          _ = 1 := by rw [ih.1, hexp_H_inv, one_mul]
      · change e0kToPS p K (Hm_seq m * e0kExpand p K (p ^ (m * h)) hpmh H) *
            PowerSeries.expand (p ^ ((m + 1) * h)) (pow_ne_zero ((m + 1) * h) hp_ne) f = f
        have hH_mul : e0kToPS p K H * PowerSeries.expand (p ^ h) hph_ne f = f := by
          rw [hH, mul_assoc, invOneAddZ_mul hf_exp_int.inOneAddZ, mul_one]
        have hH_exp_mul := congrArg (PowerSeries.expand (p ^ (m * h)) hpmh) hH_mul
        have hexp_comp : PowerSeries.expand (p ^ (m * h)) hpmh
            (PowerSeries.expand (p ^ h) hph_ne f) =
            PowerSeries.expand (p ^ ((m + 1) * h)) (pow_ne_zero ((m + 1) * h) hp_ne) f := by
          ext d; simp only [PowerSeries.coeff_expand]
          have hmh : p ^ ((m + 1) * h) = p ^ (m * h) * p ^ h := by rw [add_mul, one_mul, pow_add]
          by_cases hd1 : p ^ (m * h) ∣ d
          · obtain ⟨q₁, rfl⟩ := hd1
            rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨q₁, rfl⟩).elim,
              Nat.mul_div_cancel_left q₁ (pow_pos hp.pos (m * h))]
            by_cases hd2 : p ^ h ∣ q₁
            · obtain ⟨q₂, rfl⟩ := hd2
              have hd12 : p ^ ((m + 1) * h) ∣ p ^ (m * h) * (p ^ h * q₂) :=
                ⟨q₂, by rw [hmh]; ring⟩
              rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨q₂, rfl⟩).elim,
                ite_eq_left_iff.mpr fun hc ↦ (hc hd12).elim,
                Nat.mul_div_cancel_left q₂ (pow_pos hp.pos h),
                show p ^ (m * h) * (p ^ h * q₂) = p ^ ((m + 1) * h) * q₂ by rw [hmh]; ring,
                Nat.mul_div_cancel_left q₂ (pow_pos hp.pos ((m + 1) * h))]
            · have hnd12 : ¬ p ^ ((m + 1) * h) ∣ p ^ (m * h) * q₁ := fun ⟨q₂, hq₂⟩ ↦
                hd2 ⟨q₂, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (m * h))
                  (hq₂.trans (by rw [hmh]; ring))⟩
              simp [hd2, hnd12]
          · have hnd12 : ¬ p ^ ((m + 1) * h) ∣ d := fun ⟨q, hq⟩ ↦
              hd1 ⟨p ^ h * q, hq.trans (by rw [hmh]; ring)⟩
            simp [hd1, hnd12]
        rw [map_mul, hexp_comp] at hH_exp_mul
        rw [map_mul, e0kToPS_e0kExpand, mul_assoc, hH_exp_mul, ih.2]
  let L_seq : ℕ → E0K p K := fun m ↦
    ⟨AnalyticElement.deriv (Hm_seq m).1, deriv_mem_E0K p (Hm_seq m).2⟩ * Hminv_seq m
  let ρ : ℝ := ‖(p : K)‖ ^ h
  have hρ0 : 0 ≤ ρ := pow_nonneg (norm_nonneg _) h
  have hρ1 : ρ < 1 := by
    have hp_lt : ‖(p : K)‖ < 1 := by
      have h1 : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
        rw [← map_natCast (algebraMap ℚ_[p] K) p, norm_algebraMap' K]; exact Padic.norm_p
      rw [h1]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    exact pow_lt_one₀ (norm_nonneg _) hp_lt hh.ne'
  obtain ⟨D_f, hD_f, -⟩ := exists_E0K_of_forall_coeff_sub_le_pow K hρ0 hρ1
    (F := PowerSeries.derivative f * invOneAddZ hf.inOneAddZ) (W := L_seq)
    fun m _ ↦ by
      have hpmh : p ^ (m * h) ≠ 0 := pow_ne_zero (m * h) hp_ne
      obtain ⟨hunit_m, hprod_m⟩ := hHm_props m
      let fm_exp := PowerSeries.expand (p ^ (m * h)) hpmh f
      have hfm_int : InOneAddZInt K fm_exp := hf.expand (p ^ (m * h)) hpmh
      have hder := congrArg PowerSeries.derivative hprod_m
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hder
      have hinv_eq : invOneAddZ hf.inOneAddZ =
          e0kToPS p K (Hminv_seq m) * invOneAddZ hfm_int.inOneAddZ := by
        apply mul_left_cancel₀ hf.inOneAddZ.isUnit.ne_zero
        rw [mul_invOneAddZ]
        conv_rhs => lhs; rw [← hprod_m]
        symm
        calc (e0kToPS p K (Hm_seq m) * fm_exp) *
              (e0kToPS p K (Hminv_seq m) * invOneAddZ hfm_int.inOneAddZ)
            = (e0kToPS p K (Hm_seq m) * e0kToPS p K (Hminv_seq m)) *
                (fm_exp * invOneAddZ hfm_int.inOneAddZ) := by ring
          _ = 1 := by rw [← map_mul, hunit_m, map_one, mul_invOneAddZ, one_mul]
      have hdiff : e0kToPS p K (L_seq m) - PowerSeries.derivative f * invOneAddZ hf.inOneAddZ =
          -(PowerSeries.derivative fm_exp * invOneAddZ hfm_int.inOneAddZ) := by
        dsimp only [L_seq]
        rw [map_mul, e0kToPS_deriv, ← hder, hinv_eq]
        have hunit_ps : e0kToPS p K (Hm_seq m) * e0kToPS p K (Hminv_seq m) = 1 := by
          rw [← map_mul, hunit_m, map_one]
        calc PowerSeries.derivative (e0kToPS p K (Hm_seq m)) * e0kToPS p K (Hminv_seq m) -
              (e0kToPS p K (Hm_seq m) * PowerSeries.derivative fm_exp +
                fm_exp * PowerSeries.derivative (e0kToPS p K (Hm_seq m))) *
                (e0kToPS p K (Hminv_seq m) * invOneAddZ hfm_int.inOneAddZ)
            = PowerSeries.derivative (e0kToPS p K (Hm_seq m)) * e0kToPS p K (Hminv_seq m) *
                (1 - fm_exp * invOneAddZ hfm_int.inOneAddZ) -
              (e0kToPS p K (Hm_seq m) * e0kToPS p K (Hminv_seq m)) *
                (PowerSeries.derivative fm_exp * invOneAddZ hfm_int.inOneAddZ) := by ring
          _ = -(PowerSeries.derivative fm_exp * invOneAddZ hfm_int.inOneAddZ) := by
                rw [mul_invOneAddZ, sub_self, mul_zero, hunit_ps, one_mul, zero_sub]
      refine (psModNormLe_iff _ _ _).mpr fun d ↦ ?_
      rw [hdiff, map_neg, norm_neg, PowerSeries.coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hρ0 m) fun ab _ ↦ ?_
      rw [norm_mul]
      have hinv_bd : ‖(invOneAddZ hfm_int.inOneAddZ).coeff ab.2‖ ≤ 1 :=
        ((inOneAddZInt_def K _).mp (inOneAddZInt_invOneAddZ hfm_int)).2 ab.2
      have hder_bd : ‖(PowerSeries.derivative fm_exp).coeff ab.1‖ ≤ ρ ^ m := by
        dsimp only [fm_exp, ρ]
        rw [← pow_mul, mul_comm h m, PowerSeries.coeff_derivative, PowerSeries.coeff_expand]
        by_cases hdvd : p ^ (m * h) ∣ ab.1 + 1
        · obtain ⟨q, hq⟩ := hdvd
          rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨q, hq⟩).elim,
            show ((ab.1 : K) + 1) = (((ab.1 + 1 : ℕ) : K)) by push_cast; ring,
            hq, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_mul, norm_pow]
          have hfc_bd : ‖f.coeff (p ^ (m * h) * q / p ^ (m * h))‖ ≤ 1 :=
            ((inOneAddZInt_def K f).mp hf).2 _
          have hq_bd : ‖(q : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K q
          calc ‖f.coeff _‖ * (‖(p : K)‖ ^ (m * h) * ‖(q : K)‖)
              ≤ 1 * (‖(p : K)‖ ^ (m * h) * 1) :=
                mul_le_mul hfc_bd
                  (mul_le_mul_of_nonneg_left hq_bd (pow_nonneg (norm_nonneg _) _))
                  (by positivity) zero_le_one
            _ = ‖(p : K)‖ ^ (m * h) := by ring
        · rw [ite_eq_right_iff.mpr fun hc ↦ (hdvd hc).elim, zero_mul, norm_zero]
          exact pow_nonneg (norm_nonneg _) _
      exact (mul_le_mul hder_bd hinv_bd (norm_nonneg _) (pow_nonneg hρ0 m)).trans_eq (mul_one _)
  exact ⟨D_f, hD_f⟩

private lemma exists_B_frob_mod (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (hK : IsFrobeniusField p K)
    {π : K} (hπ : IsUniformizer π) {n : ℕ} [NeZero n] {a : Fin n → E0K p K} {h : ℕ} (hh : 0 < h)
    (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (ha_norm : ∀ j : Fin n, ‖(a j : EK p K)‖ ≤ 1)
    (hstrong : IsEpEquivalent p (eulerCompanion (fun j ↦ (a j : EK p K)))
      ((p ^ h : EK p K) • (eulerCompanion (fun j ↦ (a j : EK p K))).map
        (AnalyticElement.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero))))
    (hA_mem : MemMK p K ((eulerCompanion a).map Subtype.val))
    {f : K⟦X⟧} (hf0 : InOneAddZ K f) (hf_int : InOneAddZInt K f)
    (hf : eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ (Bk Bkinv : E0K p K),
      Bk * Bkinv = 1 ∧ ‖(Bk : EK p K)‖ = 1 ∧ ‖(Bkinv : EK p K)‖ = 1 ∧
      psModNormLe (‖π‖ ^ (k * h))
        (e0kToPS p K Bk *
          PowerSeries.expand (p ^ (k * h))
            (pow_ne_zero (k * h) (Fact.out : p.Prime).ne_zero) f) f := by
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hkh_pos : 0 < k * h := mul_pos hk hh
  have hpkh_ne : p ^ (k * h) ≠ 0 := pow_ne_zero (k * h) hp_ne
  obtain ⟨Rkh, hRkh⟩ := iter_cartier_ratio_mem_E0K p K ha_mom hA_mem hf0 hf hkh_pos
  obtain ⟨Q, hQ, hQ_norm, hQ_congr⟩ :=
    exists_K0Subalgebra_iter_cartier_div_congr p K hK hπ hh ha_mom ha_norm hstrong hf0 hf k
  let Q_E0K : E0K p K := ⟨AnalyticElement.ofRatFunc Q, ofRatFunc_mem_E0K p hQ⟩
  obtain ⟨Bk, hBk_def⟩ :
      ∃ Bk : E0K p K, Bk = Rkh * e0kExpand p K (p ^ (k * h)) hpkh_ne Q_E0K := ⟨_, rfl⟩
  let gkh := PowerSeries.expand (p ^ (k * h)) hpkh_ne (PowerSeries.cartier K (p ^ (k * h)) 0 f)
  have hgkh_int : InOneAddZInt K gkh :=
    (hf_int.cartier (p ^ (k * h))).expand (p ^ (k * h)) hpkh_ne
  have hRkh_int : InOneAddZInt K (e0kToPS p K Rkh) := by
    rw [hRkh]; exact hf_int.mul (inOneAddZInt_invOneAddZ hgkh_int)
  have hRkh_bd : ∀ d : ℕ, ‖(e0kToPS p K Rkh).coeff d‖ ≤ 1 :=
    ((inOneAddZInt_def K _).mp hRkh_int).2
  have hQ_mod : psModNormLe (‖π‖ ^ (k * h))
      (e0kToPS p K Q_E0K) (PowerSeries.cartier K (p ^ (k * h)) 0 f * invOneAddZ hf0) :=
    (psModNormLe_iff _ _ _).mpr fun d ↦
      (hπ.exists_mem_intSubring_mul_iff (k * h) _).mp (hQ_congr d)
  have hQexp_mod := psModNormLe_expand (p ^ (k * h)) hpkh_ne
    (pow_nonneg hπ.norm_pos.le (k * h)) hQ_mod
  rw [map_mul, ← invOneAddZ_expand hpkh_ne hf0, ← e0kToPS_e0kExpand] at hQexp_mod
  have hfkh_int : InOneAddZInt K (PowerSeries.expand (p ^ (k * h)) hpkh_ne f) :=
    hf_int.expand (p ^ (k * h)) hpkh_ne
  have hBk_mod1 := psModNormLe_mul_left (pow_nonneg hπ.norm_pos.le (k * h)) hRkh_bd hQexp_mod
  have hBk_mod := psModNormLe_mul_right (pow_nonneg hπ.norm_pos.le (k * h)) hBk_mod1
    ((inOneAddZInt_def K _).mp hfkh_int).2
  have hrhs_eq : e0kToPS p K Rkh * (gkh * invOneAddZ hfkh_int.inOneAddZ) *
      PowerSeries.expand (p ^ (k * h)) hpkh_ne f = f := by
    rw [hRkh]
    calc (f * invOneAddZ hgkh_int.inOneAddZ) * (gkh * invOneAddZ hfkh_int.inOneAddZ) *
          PowerSeries.expand (p ^ (k * h)) hpkh_ne f
        = f * (invOneAddZ hgkh_int.inOneAddZ * gkh) *
            (invOneAddZ hfkh_int.inOneAddZ * PowerSeries.expand (p ^ (k * h)) hpkh_ne f) := by ring
      _ = f := by rw [invOneAddZ_mul, invOneAddZ_mul, mul_one, mul_one]
  rw [hrhs_eq, ← map_mul, ← hBk_def] at hBk_mod
  have hpow_lt1 : ‖π‖ ^ (k * h) < 1 := pow_lt_one₀ hπ.norm_pos.le hπ.norm_lt_one hkh_pos.ne'
  have hBk_le : ‖(Bk : EK p K)‖ ≤ 1 := by
    rw [hBk_def, Subalgebra.coe_mul, coe_e0kExpand, norm_mul, AnalyticElement.norm_expand]
    have hQ1 : ‖(Q_E0K : EK p K)‖ = 1 := hQ_norm
    rw [hQ1, mul_one]
    exact (norm_e0k_le_one_iff p K Rkh).mpr hRkh_bd
  have hBk_cc : ‖PowerSeries.constantCoeff (e0kToPS p K Bk)‖ = 1 := by
    have hc0 := (psModNormLe_iff _ _ _).mp hBk_mod 0
    rw [map_sub, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton] at hc0
    dsimp only at hc0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, ((inOneAddZInt_def K _).mp hfkh_int).1, mul_one,
      (inOneAddZ_def K f).mp hf0] at hc0
    have hle1 : ‖PowerSeries.constantCoeff (e0kToPS p K Bk)‖ ≤ 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (norm_e0k_le_one_iff p K Bk).mp hBk_le 0
    refine le_antisymm hle1 ?_
    have h1 := (norm_one (α := K)).symm.trans_le <|
      (show ‖(1 : K)‖ = ‖PowerSeries.constantCoeff (e0kToPS p K Bk) -
          (PowerSeries.constantCoeff (e0kToPS p K Bk) - 1)‖ by congr 1; ring).trans_le <|
        (norm_sub_le_max_ultrametric _ _).trans (max_le_max le_rfl hc0)
    exact (le_max_iff.mp h1).resolve_right hpow_lt1.not_ge
  have hinv_Bk := inv_mem_E0K_of_norm_constantCoeff_eq_one p hBk_le hBk_cc
  let Bkinv : E0K p K := ⟨(Bk : EK p K)⁻¹, hinv_Bk.2.2⟩
  refine ⟨Bk, Bkinv, Subtype.ext (mul_inv_cancel₀ hinv_Bk.1), hinv_Bk.2.1, ?_, hBk_mod⟩
  change ‖(Bk : EK p K)⁻¹‖ = 1
  rw [norm_inv, hinv_Bk.2.1, inv_one]

/-- **Theorem 3.1(ii)** (period-explicit form): over a Frobenius field $K$, if $f \in 1 + z K⟦z⟧$
solves a MOM tuple $a \in (E_{0, K})^n$ with $\lVert a_j \rVert \le 1$ and strong Frobenius
structure of period $h > 0$, then $f(z) / f(z^{p^h}) \in E_{0, K}$. -/
theorem frobenius_ratio_mem_E0K_of_strongFrobeniusIdPeriod (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (hK : IsFrobeniusField p K)
    {n : ℕ} [NeZero n] {a : Fin n → E0K p K} {h : ℕ} (hh : 0 < h)
    (ha_mom : IsMomAtZero (fun j ↦ e0kToPS p K (a j)))
    (ha_norm : ∀ j : Fin n, ‖(a j : EK p K)‖ ≤ 1)
    (hstrong : IsEpEquivalent p (eulerCompanion (fun j ↦ (a j : EK p K)))
      ((p ^ h : EK p K) • (eulerCompanion (fun j ↦ (a j : EK p K))).map
        (AnalyticElement.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero))))
    {f : K⟦X⟧} (hf0 : InOneAddZ K f)
    (hf : eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0) :
    let hph_ne : p ^ h ≠ 0 := pow_ne_zero h (Fact.out : p.Prime).ne_zero
    have hf_exp0 : InOneAddZ K (PowerSeries.expand (p ^ h) hph_ne f) := by
      rw [inOneAddZ_def, PowerSeries.constantCoeff_expand]; exact (inOneAddZ_def K f).mp hf0
    f * invOneAddZ hf_exp0 ∈ Set.range (e0kToPS p K) := by
  have hp : p.Prime := Fact.out
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hph_ne : p ^ h ≠ 0 := pow_ne_zero h hp_ne
  have _ : FiniteDimensional ℚ_[p] K := ((isFrobeniusField_iff K).mp hK).1
  dsimp only
  obtain ⟨π, hπ⟩ := exists_isUniformizer p K
  have hf_memMF : MemMF p K f :=
    (memMF_iff p K f).mpr ⟨hf0, n, inferInstance, a, h, hh, ha_mom, hstrong, ha_norm, hf⟩
  have hf_int : InOneAddZInt K f := inOneAddZInt_of_memMF p K hf_memMF
  have hf_exp0 : InOneAddZ K (PowerSeries.expand (p ^ h) hph_ne f) :=
    (hf_int.expand (p ^ h) hph_ne).inOneAddZ
  have hA_mem : MemMK p K ((eulerCompanion a).map Subtype.val) :=
    memMK_eulerCompanion_of_strongFrobeniusIdPeriod p K hh ha_mom hstrong
  choose B_seq Binv_seq hB_props using fun k : {k : ℕ // 1 ≤ k} ↦
    exists_B_frob_mod p K hK hπ hh ha_mom ha_norm hstrong hA_mem hf0 hf_int hf k.2
  let Θ : ℕ → E0K p K := fun k ↦
    if h_k : 1 ≤ k then
      B_seq ⟨k + 1, by omega⟩ * e0kExpand p K (p ^ h) hph_ne (Binv_seq ⟨k, h_k⟩)
    else 1
  let ρ : ℝ := ‖π‖ ^ h
  have hρ0 : 0 ≤ ρ := pow_nonneg hπ.norm_pos.le h
  have hρ1 : ρ < 1 := pow_lt_one₀ hπ.norm_pos.le hπ.norm_lt_one hh.ne'
  obtain ⟨H_ratio, hH_ratio, -⟩ := exists_E0K_of_forall_coeff_sub_le_pow K hρ0 hρ1 (W := Θ)
    fun k hk ↦ by
      have hΘ : Θ k =
          B_seq ⟨k + 1, by omega⟩ * e0kExpand p K (p ^ h) hph_ne (Binv_seq ⟨k, hk⟩) := by
        simp only [Θ, hk, ↓reduceDIte]
      dsimp only [ρ]
      rw [hΘ, ← pow_mul, mul_comm h k]
      obtain ⟨hunit_k, -, hinv_norm_k, hmod_k⟩ := hB_props ⟨k, hk⟩
      obtain ⟨-, -, -, hmod_k1⟩ := hB_props ⟨k + 1, by omega⟩
      have hexp_k := psModNormLe_expand (p ^ h) hph_ne
        (pow_nonneg hπ.norm_pos.le (k * h)) hmod_k
      have hexp_comp : PowerSeries.expand (p ^ h) hph_ne
          (PowerSeries.expand (p ^ (k * h)) (pow_ne_zero (k * h) hp_ne) f) =
          PowerSeries.expand (p ^ ((k + 1) * h)) (pow_ne_zero ((k + 1) * h) hp_ne) f := by
        ext d; simp only [PowerSeries.coeff_expand]
        have hmh : p ^ ((k + 1) * h) = p ^ h * p ^ (k * h) := by
          rw [add_mul, one_mul, pow_add, mul_comm]
        by_cases hd1 : p ^ h ∣ d
        · obtain ⟨q₁, rfl⟩ := hd1
          rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨q₁, rfl⟩).elim,
            Nat.mul_div_cancel_left q₁ (pow_pos hp.pos h)]
          by_cases hd2 : p ^ (k * h) ∣ q₁
          · obtain ⟨q₂, rfl⟩ := hd2
            have hd12 : p ^ ((k + 1) * h) ∣ p ^ h * (p ^ (k * h) * q₂) :=
              ⟨q₂, by rw [hmh]; ring⟩
            rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨q₂, rfl⟩).elim,
              ite_eq_left_iff.mpr fun hc ↦ (hc hd12).elim,
              Nat.mul_div_cancel_left q₂ (pow_pos hp.pos (k * h)),
              show p ^ h * (p ^ (k * h) * q₂) = p ^ ((k + 1) * h) * q₂ by rw [hmh]; ring,
              Nat.mul_div_cancel_left q₂ (pow_pos hp.pos ((k + 1) * h))]
          · have hnd12 : ¬ p ^ ((k + 1) * h) ∣ p ^ h * q₁ := fun ⟨q₂, hq₂⟩ ↦
              hd2 ⟨q₂, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos h)
                (hq₂.trans (by rw [hmh]; ring))⟩
            simp [hd2, hnd12]
        · have hnd12 : ¬ p ^ ((k + 1) * h) ∣ d := fun ⟨q, hq⟩ ↦
            hd1 ⟨p ^ (k * h) * q, hq.trans (by rw [hmh]; ring)⟩
          simp [hd1, hnd12]
      rw [map_mul, hexp_comp, ← e0kToPS_e0kExpand] at hexp_k
      have hBinv_exp_bd : ∀ d : ℕ,
          ‖(e0kToPS p K (e0kExpand p K (p ^ h) hph_ne (Binv_seq ⟨k, hk⟩))).coeff d‖ ≤ 1 := by
        apply (norm_e0k_le_one_iff p K _).mp
        rw [coe_e0kExpand, AnalyticElement.norm_expand]; exact hinv_norm_k.le
      have hexp_inv :=
        psModNormLe_mul_left (pow_nonneg hπ.norm_pos.le (k * h)) hBinv_exp_bd hexp_k
      have hcancel : e0kToPS p K (e0kExpand p K (p ^ h) hph_ne (Binv_seq ⟨k, hk⟩)) *
          (e0kToPS p K (e0kExpand p K (p ^ h) hph_ne (B_seq ⟨k, hk⟩)) *
            PowerSeries.expand (p ^ ((k + 1) * h)) (pow_ne_zero ((k + 1) * h) hp_ne) f) =
          PowerSeries.expand (p ^ ((k + 1) * h)) (pow_ne_zero ((k + 1) * h) hp_ne) f := by
        rw [← mul_assoc, ← map_mul, ← map_mul, mul_comm (Binv_seq ⟨k, hk⟩), hunit_k, map_one,
          map_one, one_mul]
      rw [hcancel] at hexp_inv
      have hBk1_bd : ∀ d : ℕ, ‖(e0kToPS p K (B_seq ⟨k + 1, by omega⟩)).coeff d‖ ≤ 1 :=
        (norm_e0k_le_one_iff p K _).mp (hB_props ⟨k + 1, by omega⟩).2.1.le
      have hmul_Bk1 := psModNormLe_mul_left (pow_nonneg hπ.norm_pos.le (k * h)) hBk1_bd hexp_inv
      rw [← mul_assoc, ← map_mul] at hmul_Bk1
      have hmod_k1_weak : psModNormLe (‖π‖ ^ (k * h))
          (e0kToPS p K (B_seq ⟨k + 1, by omega⟩) *
            PowerSeries.expand (p ^ ((k + 1) * h)) (pow_ne_zero ((k + 1) * h) hp_ne) f) f :=
        psModNormLe_mono
          (pow_le_pow_of_le_one hπ.norm_pos.le hπ.norm_lt_one.le (by nlinarith)) hmod_k1
      have hcomb := psModNormLe_trans (psModNormLe_symm hmul_Bk1) hmod_k1_weak
      have hdiv_mod := psModNormLe_mul_right (pow_nonneg hπ.norm_pos.le (k * h)) hcomb
        ((inOneAddZInt_def K _).mp (inOneAddZInt_invOneAddZ (hf_int.expand (p ^ h) hph_ne))).2
      rwa [mul_assoc, mul_invOneAddZ hf_exp0, mul_one] at hdiv_mod
  exact ⟨H_ratio, hH_ratio⟩

/-- **Theorem 5** (`theo_analytic_element`, `arXiv:2502.00768v3`, lines 448–460):
let $K$ be a Frobenius field and let $f(z) \in \mathcal{M}\mathcal{F}(K)$. Then:
(i) $f(z) \in 1 + z \mathcal{O}_K⟦z⟧$;
(ii) there exists an integer $h > 0$ (any strong-Frobenius period of a witnessing MOM operator)
     such that $f(z) / f(z^{p^h}) \in E_{0, K}$;
(iii) $f'(z) / f(z) \in E_{0, K}$. -/
theorem memMF_analytic_props (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) (hK : IsFrobeniusField p K) {f : K⟦X⟧} :
    let _ : CompleteSpace K :=
      have _ : FiniteDimensional ℚ_[p] K := ((isFrobeniusField_iff K).mp hK).1
      completeSpace_of_finiteDimensional p K
    ∀ (hf : MemMF p K f),
      InOneAddZInt K f ∧
      (∃ h : ℕ, ∃ _ : 0 < h,
        let hph_ne : p ^ h ≠ 0 := pow_ne_zero h (Fact.out : p.Prime).ne_zero
        have hf_exp0 : InOneAddZ K (PowerSeries.expand (p ^ h) hph_ne f) := by
          rw [inOneAddZ_def, PowerSeries.constantCoeff_expand]
          exact (inOneAddZ_def K f).mp ((memMF_iff p K f).mp hf).1
        f * invOneAddZ hf_exp0 ∈ Set.range (e0kToPS p K)) ∧
      (∀ (hf0 : InOneAddZ K f),
        PowerSeries.derivative f * invOneAddZ hf0 ∈ Set.range (e0kToPS p K)) := by
  have _ : FiniteDimensional ℚ_[p] K := ((isFrobeniusField_iff K).mp hK).1
  let _ : CompleteSpace K := completeSpace_of_finiteDimensional p K
  dsimp only
  intro hf
  have hf_int : InOneAddZInt K f := inOneAddZInt_of_memMF p K hf
  obtain ⟨hf0, n, hn, a, h, hh, ha_mom, hstrong, ha_norm, hf_sol⟩ := (memMF_iff p K f).mp hf
  let _ : NeZero n := hn
  have hratio := frobenius_ratio_mem_E0K_of_strongFrobeniusIdPeriod p K hK hh ha_mom ha_norm
    hstrong hf0 hf_sol
  have hdlog := logDeriv_mem_E0K_of_frobenius_ratio_mem_E0K p K hf_int hh hratio
  exact ⟨hf_int, ⟨h, hh, hratio⟩, fun _ ↦ hdlog⟩

end MainAnalyticElementTheorem

end Papers.arxiv_2502_00768
