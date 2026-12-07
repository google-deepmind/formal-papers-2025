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

public import Papers.arxiv_2512_24196.MacMahonRatios
public import Papers.arxiv_2512_24196.StaircaseTransfer
public import Papers.arxiv_2512_24196.AntidiagStaircase
public import Papers.arxiv_2512_24196.DiagStaircase
public import Papers.arxiv_2512_24196.Z4OneLeg

/-!
# 1-Leg DT $\mathbb{Z}_2 \times \mathbb{Z}_2$-Vertex Formulas and Main Results (§4.4, §1)

Formalization of Section 4.4, Section 1 (Theorems 1.1–1.2), and Theorem 2.20 of Yijie Lin, *"On the
1-leg Donaldson-Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), proved
completely under standard Lean axioms:

1. **Zero-leg specializations**:
   - **Remark 4.31 (`\label{another-proof-GFPP}`, lines 2731–2738)**: `remark4_31_pyramid_genFun`
     proving $Z_{\mathfrak{P}} = Z_{\mathfrak{RP}_-(\emptyset)} = Z_{\mathfrak{RP}_+(\emptyset)} =
     \mathrm{pyramidZeroLegFormula}(q_0, q_a, q_b, q_c)$.
   - **Theorem 2.20 (`\label{Z2Z2-nolegs}`, lines 532–537)**: `theorem2_20_dtZ2Z2Vertex_nolegs`
     proving Bryan–Young's zero-leg $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex formula unconditionally.
   - **Remark 4.33 (lines 2769–2776)**: `remark4_33_z2z2_z4_nolegs`.
2. **Theorems 1.1 & 4.32 (`\label{Z2Z2-Z4}`, lines 175–197, 2742–2767) and Theorems 1.2 & 4.35
   (`\label{Z2Z2-1-leg}`, lines 200–213, 2876–2891)**:
   - Verbatim third-leg identities (`theorem4_32_z2z2_z4_leg3`, `theorem4_35_z2z2_one_leg_leg3`)
     valid for all $m \in \mathbb{N}$.
   - Sharp cyclically repaired first-leg and second-leg identities following Remark 2.19
     (`theorem4_32_z2z2_z4_repaired`, `theorem4_35_z2z2_one_leg_repaired`).
   - Standard-Lean-axioms disproofs of the verbatim printed first-leg and second-leg equations for
     every $m \ge 1$ (`theorem4_32_leg1_printed_counterexample`,
     `theorem4_32_leg2_printed_counterexample`, `theorem4_35_leg1_printed_counterexample`,
     `theorem4_35_leg2_printed_counterexample`).
3. **Corollary 4.36 (`\label{GF-RPC-withleg}`, lines 2893–2911)** (`corollary4_36_rpc_withleg`) and
   standing-hypothesis non-vacuity (`oneLegVertex_nonvacuity`).

## Formalization Notes

In Theorems 1.1/4.32 (lines 179–181, 188–189, 2746–2748, 2755–2756) and Theorems 1.2/4.35 (lines
203–204, 2879–2880), the first-leg and second-leg equations double-apply the cyclic variable shift
of Remark 2.19 (permuting the variables on both the left-hand side and the right-hand side). All
four printed equations are disproved here for every $m \ge 1$, while the verbatim third-leg
equations, the exact Remark 2.19 cyclic repairs for the first and second legs, and Corollary 4.36
are proved unconditionally; see `Papers/arxiv_2512_24196/README.md`.
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

/-! ### 2. Remark 4.31, Theorem 2.20, and Remark 4.33 (Zero-Leg Formulas) -/

section ZeroLegFormulas

private lemma z4InZ2Z2_bot : z4InZ2Z2 ⊥ = z4ZeroLegFormula q0 qb qc qa := by
  have h := (lemma4_34_z4_one_leg 0).1 (Or.inl rfl)
  simp only [staircase_zero_eq_bot, Nat.zero_add] at h
  have h12 : (1 / 2 : ℕ) = 0 := rfl
  rw [h12, Nat.cast_zero] at h
  rw [macMahonTildeSub_one_idx qc qProd 0, macMahonTildeSub_zero_idx qa qProd 0,
    macMahonTildeSub_zero_idx qb qProd 0, macMahonTildeSub_zero_idx (qa * qb * qc) qProd 0] at h
  have hm_nz : ∀ e1 e2 e3 e4 : ℤ, ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4) →
      macMahon (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) qProd ≠ 0 := fun e1 e2 e3 e4 hne ↦
    macMahon_ne_zero (isFormalQPair_z2z2_monomial e1 e2 e3 e4) fun k _ ↦ by
      simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq hne k
  have hsub0 (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (hne : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) : macMahonTildeSub0 x qProd 0 = 1 := by
    subst hx; rw [macMahonTildeSub0_def, zpow_zero, zpow_zero, mul_one, mul_one]
    exact div_self (hm_nz e1 e2 e3 e4 hne)
  have hsub1 (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (hne : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) : macMahonTildeSub1 x qProd 0 = 1 := by
    subst hx; rw [macMahonTildeSub1_def, zpow_zero, zpow_zero, mul_one, mul_one]
    have hinv : (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)⁻¹ =
        qa ^ (-e1) * qb ^ (-e2) * qc ^ (-e3) * q0 ^ (-e4) := by
      simp only [mul_inv_rev, zpow_neg]; ring
    rw [hinv]; exact div_self (hm_nz (-e1) (-e2) (-e3) (-e4) (by omega))
  rw [hsub1 0 0 1 0 qc (by simp) (by omega), hsub0 1 0 0 0 qa (by simp) (by omega),
    hsub0 0 1 0 0 qb (by simp) (by omega),
    hsub0 1 1 1 0 (qa * qb * qc) (by simp) (by omega)] at h
  simpa using h

/-- **Remark 4.31 (`\label{another-proof-GFPP}`, lines 2731–2738)**: alternative proof of
Bryan–Young's generating function for pyramid partitions from $m = 0$ of Lemma 4.30 and
Remark 4.3: $Z_{\mathfrak{P}} = Z_{\mathfrak{RP}_-(\emptyset)} = Z_{\mathfrak{RP}_+(\emptyset)}
= \mathrm{pyramidZeroLegFormula}(q_0, q_a, q_b, q_c)$. -/
theorem remark4_31_pyramid_genFun :
    pyramidGenFun = rpcGenFunMinus ⊥ ∧
    rpcGenFunMinus ⊥ = rpcGenFunPlus ⊥ ∧
    rpcGenFunPlus ⊥ = pyramidZeroLegFormula q0 qa qb qc := by
  obtain ⟨hp, hm⟩ := remark4_3_rpcGenFun_bot
  have h430 := lemma4_30_mod4_0 (m := 0) rfl
  simp only [staircase_zero_eq_bot, Nat.zero_add] at h430
  have h12 : (1 / 2 : ℕ) = 0 := rfl
  rw [h12, Nat.cast_zero] at h430
  rw [macMahonHatSub_zero_idx qa qProd 0, macMahonHatSub_zero_idx qb qProd 0,
    macMahonHatSub_one_idx qc qProd 0, macMahonHatSub_zero_idx (qa * qb * qc) qProd 0] at h430
  have hm_nz : ∀ e1 e2 e3 e4 : ℤ, ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4) →
      macMahon (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) qProd ≠ 0 := fun e1 e2 e3 e4 hne ↦
    macMahon_ne_zero (isFormalQPair_z2z2_monomial e1 e2 e3 e4) fun k _ ↦ by
      simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq hne k
  have hhs0 (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (hne : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) : macMahonHatSub0 x qProd 0 = 1 := by
    subst hx
    simp only [macMahonHatSub0_def, macMahonTildeSub0_def, zpow_zero, mul_one]
    rw [div_self (hm_nz e1 e2 e3 e4 hne),
      div_self (macMahon_ne_zero (isFormalQPair_neg (isFormalQPair_z2z2_monomial e1 e2 e3 e4))
        (fun k _ ↦ by
          simpa [zpow_natCast] using neg_z2z2_monomial_mul_qProd_zpow_ne_one e1 e2 e3 e4 (k : ℤ))),
      mul_one]
  have hhs1 (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (hne : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) : macMahonHatSub1 x qProd 0 = 1 := by
    subst hx
    have hinv : (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)⁻¹ =
        qa ^ (-e1) * qb ^ (-e2) * qc ^ (-e3) * q0 ^ (-e4) := by
      simp only [mul_inv_rev, zpow_neg]; ring
    simp only [macMahonHatSub1_def, macMahonTildeSub1_def, zpow_zero, mul_one, inv_neg]
    rw [hinv, div_self (hm_nz (-e1) (-e2) (-e3) (-e4) (by omega)),
      div_self (macMahon_ne_zero
        (isFormalQPair_neg (isFormalQPair_z2z2_monomial (-e1) (-e2) (-e3) (-e4)))
        (fun k _ ↦ by
          simpa [zpow_natCast] using
            neg_z2z2_monomial_mul_qProd_zpow_ne_one (-e1) (-e2) (-e3) (-e4) (k : ℤ))),
      mul_one]
  rw [z4InZ2Z2_bot, hhs0 1 0 0 0 qa (by simp) (by omega), hhs0 0 1 0 0 qb (by simp) (by omega),
    hhs1 0 0 1 0 qc (by simp) (by omega), hhs0 1 1 1 0 (qa * qb * qc) (by simp) (by omega),
    mul_one, mul_one, mul_one, div_one] at h430
  obtain ⟨ha, hb, hc, habc, -, -, -, -⟩ := z2z2_nonvanishing_for_cancel 0
  have hq : q0 * qa * qb * qc = qProd := by rw [qProd_def]; ring
  have hpy := z4ZeroLegFormula_mul_hat_eq_pyramid (hq.symm ▸ ha) (hq.symm ▸ hb)
    (hq.symm ▸ hc) (hq.symm ▸ habc)
  dsimp only at hpy; rw [hq] at hpy
  have hrpc : rpcGenFunMinus ⊥ = pyramidZeroLegFormula q0 qa qb qc := by
    rw [h430, ← hpy]; ring
  exact ⟨hm.symm, by rw [hm, hp], by rw [hp, ← hm, hrpc]⟩

/-- **Theorem 2.20 (`\label{Z2Z2-nolegs}`, lines 532–537, Bryan–Young Theorem 1.5)**:
unconditional proof of the zero-leg DT $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex formula
$V_{\emptyset\emptyset\emptyset}^{\mathbb{Z}_2\times\mathbb{Z}_2}(q_0, q_a, q_b, q_c) =
\mathbf{M}(1, q)^4 \cdot \frac{\widetilde{\mathbf{M}}(q_a q_b, q)\widetilde{\mathbf{M}}(q_a q_c, q)
\widetilde{\mathbf{M}}(q_b q_c, q)}{\widetilde{\mathbf{M}}(-q_a, q)\widetilde{\mathbf{M}}(-q_b, q)
\widetilde{\mathbf{M}}(-q_c, q)\widetilde{\mathbf{M}}(-q_a q_b q_c, q)}$. -/
theorem theorem2_20_dtZ2Z2Vertex_nolegs :
    dtZ2Z2Vertex ⊥ ⊥ ⊥ = z2z2ZeroLegFormula q0 qa qb qc := by
  have h423 := lemma4_23_mod4_0 (m := 0) rfl
  simp only [staircase_zero_eq_bot, Nat.zero_add] at h423
  have h12 : (2 * ((1 / 2 : ℕ) : ℤ)) = 0 := rfl
  rw [h12, macMahonTildeSub_zero_idx] at h423
  have hsub0 : macMahonTildeSub0 (qa * qb) qProd 0 = 1 := by
    rw [macMahonTildeSub0_def, zpow_zero, zpow_zero, mul_one, mul_one]
    have hm := macMahon_ne_zero (isFormalQPair_z2z2_monomial 1 1 0 0) fun k _ ↦ by
      simpa [zpow_natCast] using
        z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq (e1 := 1) (e2 := 1) (e3 := 0) (e4 := 0)
          (by omega) k
    simp only [zpow_one, zpow_zero, mul_one] at hm
    exact div_self hm
  have hpy := remark4_31_pyramid_genFun.2.2
  have hswap : renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2) (rpcGenFunPlus ⊥) =
      pyramidZeroLegFormula q0 qa qb qc := by
    rw [hpy]
    let f := renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2)
    have hf := isMacMahonHom_renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2)
    have hfq : f qProd = qProd := swapAB_qProd
    have h1 : f (macMahon 1 qProd) = macMahon 1 qProd := by
      have hnp1 : NonPole (1 : FormalSeriesField Z2Z2) qProd := fun k hk ↦ by
        rw [one_mul, ← zpow_natCast]; exact qProd_zpow_ne_one (by omega)
      simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_one, hfq] using
        hf.map_macMahon (by simpa using isFormalQPair_z2z2_monomial 0 0 0 0) hnp1
    have hmt (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
        (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) :
        f (macMahonTilde x qProd) = macMahonTilde (f x) qProd ∧
        f (macMahonTilde (-x) qProd) = macMahonTilde (-f x) qProd := by
      subst hx; exact rename_z2z2_macMahonTilde swapABEquiv e1 e2 e3 e4 h hfq
    have hq : q0 * qa * qb * qc = qProd := by rw [qProd_def]; ring
    simp only [pyramidZeroLegFormula_def, hq, map_mul, map_div₀, map_pow]
    rw [h1, (hmt 1 0 1 0 (qa * qc) (by simp) (by omega)).1,
      (hmt 0 1 1 0 (qb * qc) (by simp) (by omega)).1,
      (hmt 1 0 0 0 qa (by simp) (by omega)).2,
      (hmt 0 1 0 0 qb (by simp) (by omega)).2,
      (hmt 0 0 1 0 qc (by simp) (by omega)).2,
      (hmt 1 1 1 0 (qa * qb * qc) (by simp) (by omega)).2]
    simp only [f, map_mul, swapAB_qa, swapAB_qb, swapAB_qc,
      show qb * qa * qc = qa * qb * qc by ring]; ring
  rw [h423, hsub0, mul_one, hswap]
  have hq : q0 * qa * qb * qc = qProd := by rw [qProd_def]; ring
  simp only [pyramidZeroLegFormula_def, z2z2ZeroLegFormula_def, hq]; ring

/-- **Remark 4.33 (lines 2769–2776)**: zero-leg ($m = 0$) case of Theorem 4.32 relating
$V_{\emptyset\emptyset\emptyset}^{\mathbb{Z}_2\times\mathbb{Z}_2}(q_0, q_a, q_b, q_c)$ and
$V_{\emptyset\emptyset\emptyset}^{\mathbb{Z}_4}(q_0, q_b, q_c, q_a)$. -/
theorem remark4_33_z2z2_z4_nolegs :
    dtZ2Z2Vertex ⊥ ⊥ ⊥ =
      z4InZ2Z2 ⊥ * macMahonHat qa qProd * macMahonHat qb qProd * macMahonHat qc qProd *
        macMahonHat (qa * qb * qc) qProd * macMahonTilde (qa * qb) qProd := by
  obtain ⟨ha, hb, hc, habc, -, -, -, -⟩ := z2z2_nonvanishing_for_cancel 0
  have hq : q0 * qa * qb * qc = qProd := by rw [qProd_def]; ring
  have hrel := z4ZeroLegFormula_mul_hat_tilde_eq_z2z2 (hq.symm ▸ ha) (hq.symm ▸ hb)
    (hq.symm ▸ hc) (hq.symm ▸ habc)
  dsimp only at hrel; rw [hq] at hrel
  rw [theorem2_20_dtZ2Z2Vertex_nolegs, z4InZ2Z2_bot, ← hrel]; ring

end ZeroLegFormulas

/-! ### 3. Theorems 1.1 & 4.32, Theorems 1.2 & 4.35, Repairs, and Disproofs -/

section MainTheorems

/-- **Theorems 1.1 & 4.32, third-leg equations (`\label{Z2Z2-Z4}`, lines 182–184, 190,
2749–2751, 2757)**: verbatim third-leg relation between
$V^{\mathbb{Z}_2\times\mathbb{Z}_2}_{\emptyset\emptyset\nu}$ and
$V^{\mathbb{Z}_4}_{\emptyset\emptyset\nu}$ for all staircase partitions $\nu = (m, \dots, 1)$
($m \in \mathbb{N}$). -/
theorem theorem4_32_z2z2_z4_leg3 (m : ℕ) :
    ((m % 4 = 0 ∨ m % 4 = 3) →
      dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m) =
        z4InZ2Z2 (YoungDiagram.staircase m) * phiRatio qa qb qc qProd m) ∧
    ((m % 4 = 1 ∨ m % 4 = 2) →
      dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m) =
        renameFormalSeriesFieldEquiv swap0CEquiv (z4InZ2Z2 (YoungDiagram.staircase m)) *
          phiRatio qa qb qc qProd m) := by
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have h423 := (lemma4_23_dtZ2Z2_eq_rpcPlus m).1 hm
    have h430 := (lemma4_30_rpcMinus_eq_z4 m).1 hm
    rw [lemma4_8_rpcGenFunPlus_eq_minus_staircase, h430] at h423
    have hhat (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
        (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (idx : ℕ) (l : ℤ) :
        renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2) (macMahonHat x qProd) =
          macMahonHat (renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2) x) qProd ∧
        renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2)
            (macMahonHatSub idx x qProd l) =
          macMahonHatSub idx
            (renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2) x) qProd l := by
      subst hx
      exact rename_z2z2_macMahonHat_and_subs swapABEquiv e1 e2 e3 e4 h idx l swapAB_qProd
    simp only [map_div₀, map_mul] at h423
    rw [lemma4_34_z4_one_leg_swap_ab m] at h423
    rw [(hhat 1 0 0 0 qa (by simp) (by omega) 0 0).1,
      (hhat 0 1 0 0 qb (by simp) (by omega) 0 0).1,
      (hhat 0 0 1 0 qc (by simp) (by omega) 0 0).1,
      (hhat 1 1 1 0 (qa * qb * qc) (by simp) (by omega) 0 0).1,
      (hhat 1 0 0 0 qa (by simp) (by omega) m _).2,
      (hhat 0 1 0 0 qb (by simp) (by omega) m _).2,
      (hhat 0 0 1 0 qc (by simp) (by omega) (m + 1) _).2,
      (hhat 1 1 1 0 (qa * qb * qc) (by simp) (by omega) m _).2] at h423
    simp only [map_mul, swapAB_qa, swapAB_qb, swapAB_qc,
      show qb * qa * qc = qa * qb * qc by ring] at h423
    rw [h423, phiRatio_def]; ring
  · have h423 := (lemma4_23_dtZ2Z2_eq_rpcPlus m).2 hm
    have h430 := (lemma4_30_rpcMinus_eq_z4 m).2 hm
    rw [lemma4_8_rpcGenFunPlus_eq_minus_staircase, h430] at h423
    have hhat (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
        (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (idx : ℕ) (l : ℤ) :
        renameFormalSeriesFieldEquiv swap0CEquiv (macMahonHat x qProd) =
          macMahonHat (renameFormalSeriesFieldEquiv swap0CEquiv x) qProd ∧
        renameFormalSeriesFieldEquiv swap0CEquiv (macMahonHatSub idx x qProd l) =
          macMahonHatSub idx (renameFormalSeriesFieldEquiv swap0CEquiv x) qProd l := by
      subst hx
      exact rename_z2z2_macMahonHat_and_subs swap0CEquiv e1 e2 e3 e4 h idx l swap0C_qProd
    simp only [map_div₀, map_mul] at h423
    rw [(hhat 1 0 0 0 qa (by simp) (by omega) 0 0).1,
      (hhat 0 1 0 0 qb (by simp) (by omega) 0 0).1,
      (hhat 0 0 0 1 q0 (by simp) (by omega) 0 0).1,
      (hhat 1 1 0 1 (qa * qb * q0) (by simp) (by omega) 0 0).1,
      (hhat 1 0 0 0 qa (by simp) (by omega) m _).2,
      (hhat 0 1 0 0 qb (by simp) (by omega) m _).2,
      (hhat 0 0 0 1 q0 (by simp) (by omega) (m + 1) _).2,
      (hhat 1 1 0 1 (qa * qb * q0) (by simp) (by omega) m _).2] at h423
    simp only [map_mul, swap0C_q0, swap0C_qa, swap0C_qb] at h423
    rw [h423, phiRatio_def]; ring

private lemma rename_cycle_phiRatio (e : Z2Z2 ≃ Z2Z2)
    (hfq : renameFormalSeriesFieldEquiv e qProd = qProd) (m : ℕ) :
    let f := renameFormalSeriesFieldEquiv e
    f (phiRatio qa qb qc qProd m) = phiRatio (f qa) (f qb) (f qc) qProd m := by
  intro f
  dsimp only [f]
  have hhat (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (idx : ℕ) (l : ℤ) :
      renameFormalSeriesFieldEquiv e (macMahonHat x qProd) =
        macMahonHat (renameFormalSeriesFieldEquiv e x) qProd ∧
      renameFormalSeriesFieldEquiv e (macMahonHatSub idx x qProd l) =
        macMahonHatSub idx (renameFormalSeriesFieldEquiv e x) qProd l := by
    subst hx; exact rename_z2z2_macMahonHat_and_subs e e1 e2 e3 e4 h idx l hfq
  have hmt := (rename_z2z2_macMahonTilde e 1 1 0 0 (by omega) hfq).1
  have hts := rename_z2z2_macMahonTildeSub e 1 1 0 0 (by omega) m (2 * (((m + 1) / 2 : ℕ) : ℤ)) hfq
  simp only [zpow_one, zpow_zero, mul_one] at hmt hts
  rw [phiRatio_def, phiRatio_def]
  simp only [map_div₀, map_mul]
  rw [(hhat 1 0 0 0 qa (by simp) (by omega) 0 0).1,
    (hhat 0 1 0 0 qb (by simp) (by omega) 0 0).1,
    (hhat 0 0 1 0 qc (by simp) (by omega) 0 0).1,
    (hhat 1 1 1 0 (qa * qb * qc) (by simp) (by omega) 0 0).1,
    (hhat 1 0 0 0 qa (by simp) (by omega) m _).2,
    (hhat 0 1 0 0 qb (by simp) (by omega) m _).2,
    (hhat 0 0 1 0 qc (by simp) (by omega) (m + 1) _).2,
    (hhat 1 1 1 0 (qa * qb * qc) (by simp) (by omega) m _).2,
    hmt, hts]
  simp only [map_mul]

/-- **Theorems 1.1 & 4.32, sharp cyclic repairs for all three legs**:
using Remark 2.19 (`dtZ2Z2Vertex_cyclic_symmetry`), both the permuted-LHS form (keeping
unpermuted RHS) and the unpermuted-LHS form (applying $\sigma_1^{-1}$ to the first leg and
$\sigma_1$ to the second leg) hold for all $m \in \mathbb{N}$. -/
theorem theorem4_32_z2z2_z4_repaired (m : ℕ) :
    let σ₁ := renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2)
    let σ₂ := renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm
    ((m % 4 = 0 ∨ m % 4 = 3) →
      σ₁ (dtZ2Z2Vertex (YoungDiagram.staircase m) ⊥ ⊥) =
        z4InZ2Z2 (YoungDiagram.staircase m) * phiRatio qa qb qc qProd m ∧
      σ₂ (dtZ2Z2Vertex ⊥ (YoungDiagram.staircase m) ⊥) =
        z4InZ2Z2 (YoungDiagram.staircase m) * phiRatio qa qb qc qProd m ∧
      dtZ2Z2Vertex (YoungDiagram.staircase m) ⊥ ⊥ =
        σ₂ (z4InZ2Z2 (YoungDiagram.staircase m)) * phiRatio qb qc qa qProd m ∧
      dtZ2Z2Vertex ⊥ (YoungDiagram.staircase m) ⊥ =
        σ₁ (z4InZ2Z2 (YoungDiagram.staircase m)) * phiRatio qc qa qb qProd m) ∧
    ((m % 4 = 1 ∨ m % 4 = 2) →
      σ₁ (dtZ2Z2Vertex (YoungDiagram.staircase m) ⊥ ⊥) =
        renameFormalSeriesFieldEquiv swap0CEquiv (z4InZ2Z2 (YoungDiagram.staircase m)) *
          phiRatio qa qb qc qProd m ∧
      σ₂ (dtZ2Z2Vertex ⊥ (YoungDiagram.staircase m) ⊥) =
        renameFormalSeriesFieldEquiv swap0CEquiv (z4InZ2Z2 (YoungDiagram.staircase m)) *
          phiRatio qa qb qc qProd m ∧
      dtZ2Z2Vertex (YoungDiagram.staircase m) ⊥ ⊥ =
        σ₂ (renameFormalSeriesFieldEquiv swap0CEquiv (z4InZ2Z2 (YoungDiagram.staircase m))) *
          phiRatio qb qc qa qProd m ∧
      dtZ2Z2Vertex ⊥ (YoungDiagram.staircase m) ⊥ =
        σ₁ (renameFormalSeriesFieldEquiv swap0CEquiv (z4InZ2Z2 (YoungDiagram.staircase m))) *
          phiRatio qc qa qb qProd m) := by
  intro σ₁ σ₂
  obtain ⟨-, -, hsym1, hsym2⟩ := dtZ2Z2Vertex_cyclic_symmetry ⊥ ⊥ (YoungDiagram.staircase m)
  have hphi1 : σ₁ (phiRatio qa qb qc qProd m) = phiRatio qc qa qb qProd m := by
    simpa only [σ₁, cycle_qa, cycle_qb, cycle_qc] using
      rename_cycle_phiRatio z2z2CycleEquiv cycle_qProd m
  have hphi2 : σ₂ (phiRatio qa qb qc qProd m) = phiRatio qb qc qa qProd m := by
    simpa only [σ₂, cycle_symm_qa, cycle_symm_qb, cycle_symm_qc] using
      rename_cycle_phiRatio (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm cycle_symm_qProd m
  have hinv1 (x : FormalSeriesField Z2Z2) : σ₂ (σ₁ x) = x :=
    (renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2)).symm_apply_apply x
  have hinv2 (x : FormalSeriesField Z2Z2) : σ₁ (σ₂ x) = x :=
    (renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2)).apply_symm_apply x
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have h3 := (theorem4_32_z2z2_z4_leg3 m).1 hm
    refine ⟨hsym1.symm.trans h3, hsym2.symm.trans h3, ?_, ?_⟩
    · have := congrArg σ₂ (hsym1.symm.trans h3)
      rw [hinv1, map_mul, hphi2] at this; exact this
    · have := congrArg σ₁ (hsym2.symm.trans h3)
      rw [hinv2, map_mul, hphi1] at this; exact this
  · have h3 := (theorem4_32_z2z2_z4_leg3 m).2 hm
    refine ⟨hsym1.symm.trans h3, hsym2.symm.trans h3, ?_, ?_⟩
    · have := congrArg σ₂ (hsym1.symm.trans h3)
      rw [hinv1, map_mul, hphi2] at this; exact this
    · have := congrArg σ₁ (hsym2.symm.trans h3)
      rw [hinv2, map_mul, hphi1] at this; exact this

/-- **Theorems 1.2 & 4.35, third-leg equation (`\label{Z2Z2-1-leg}`, lines 205, 2881)**:
explicit formula for the $1$-leg DT $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex
$V^{\mathbb{Z}_2\times\mathbb{Z}_2}_{\emptyset\emptyset\nu}(q_0, q_a, q_b, q_c) =
V^{\mathbb{Z}_2\times\mathbb{Z}_2}_{\emptyset\emptyset\emptyset}(q_0, q_a, q_b, q_c) \cdot
\Upsilon(q_a, q_b, q_c, q; m)$ for every staircase partition $\nu = (m, m - 1, \dots, 1)$
($m \in \mathbb{N}$). -/
theorem theorem4_35_z2z2_one_leg_leg3 (m : ℕ) :
    dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m) =
      dtZ2Z2Vertex ⊥ ⊥ ⊥ * upsilonRatio qa qb qc qProd m := by
  obtain ⟨ha, hb, hc, habc, hsa, hsb, hsc, hsabc⟩ := z2z2_nonvanishing_for_cancel m
  have hq : q0 * qa * qb * qc = qProd := by rw [qProd_def]; ring
  have hcancel := thm435_phi_cancel m (hq.symm ▸ ha) (hq.symm ▸ hb) (hq.symm ▸ hc)
    (hq.symm ▸ habc) (hq.symm ▸ hsa) (hq.symm ▸ hsb) (hq.symm ▸ hsc) (hq.symm ▸ hsabc)
  dsimp only at hcancel; rw [hq] at hcancel
  have hmod : (m % 4 = 0 ∨ m % 4 = 3) ∨ (m % 4 = 1 ∨ m % 4 = 2) := by omega
  rcases hmod with hm | hm
  · rw [(theorem4_32_z2z2_z4_leg3 m).1 hm, (lemma4_34_z4_one_leg m).1 hm, hcancel,
      theorem2_20_dtZ2Z2Vertex_nolegs]
  · rw [(theorem4_32_z2z2_z4_leg3 m).2 hm, (lemma4_34_z4_one_leg m).2 hm]
    let f := renameFormalSeriesFieldEquiv swap0CEquiv
    have hfq : f qProd = qProd := swap0C_qProd
    have hts (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
        (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (idx : ℕ) (l : ℤ) :
        f (macMahonTildeSub idx x qProd l) = macMahonTildeSub idx (f x) qProd l := by
      subst hx; exact rename_z2z2_macMahonTildeSub swap0CEquiv e1 e2 e3 e4 h idx l hfq
    obtain ⟨-, hz2⟩ := rename_z2z2_z4ZeroLegFormula swap0CEquiv hfq
    simp only [map_mul]
    rw [hz2, hts 0 0 0 1 q0 (by simp) (by omega), hts 1 0 0 0 qa (by simp) (by omega),
      hts 0 1 0 0 qb (by simp) (by omega), hts 1 1 0 1 (qa * qb * q0) (by simp) (by omega)]
    simp only [f, map_mul, swap0C_q0, swap0C_qa, swap0C_qb, swap0C_qc]
    rw [← z4ZeroLegFormula_swap_ab, hcancel, theorem2_20_dtZ2Z2Vertex_nolegs]

private lemma rename_cycle_upsilonRatio (e : Z2Z2 ≃ Z2Z2)
    (hfq : renameFormalSeriesFieldEquiv e qProd = qProd) (m : ℕ) :
    let f := renameFormalSeriesFieldEquiv e
    f (upsilonRatio qa qb qc qProd m) = upsilonRatio (f qa) (f qb) (f qc) qProd m := by
  intro f
  have hts (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (idx : ℕ) (l : ℤ) :
      f (macMahonTildeSub idx x qProd l) = macMahonTildeSub idx (f x) qProd l := by
    subst hx; exact rename_z2z2_macMahonTildeSub e e1 e2 e3 e4 h idx l hfq
  have hts_neg (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
      (idx : ℕ) (l : ℤ) :
      f (macMahonTildeSub idx (-x) qProd l) = macMahonTildeSub idx (-f x) qProd l := by
    subst hx
    have hf := isMacMahonHom_renameFormalSeriesFieldEquiv e
    have hx := isFormalQPair_z2z2_monomial e1 e2 e3 e4
    have hinv_eq : (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)⁻¹ =
        qa ^ (-e1) * qb ^ (-e2) * qc ^ (-e3) * q0 ^ (-e4) := by
      simp only [mul_inv_rev, zpow_neg]; ring
    have hxinv : IsFormalQPair (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)⁻¹ qProd :=
      hinv_eq ▸ isFormalQPair_z2z2_monomial (-e1) (-e2) (-e3) (-e4)
    have hnp_neg (a1 a2 a3 a4 : ℤ) :
        NonPole (-(qa ^ a1 * qb ^ a2 * qc ^ a3 * q0 ^ a4)) qProd := fun k _ ↦ by
      simpa [zpow_natCast] using neg_z2z2_monomial_mul_qProd_zpow_ne_one a1 a2 a3 a4 (k : ℤ)
    have hmul (a1 a2 a3 a4 n : ℤ) :
        (qa ^ a1 * qb ^ a2 * qc ^ a3 * q0 ^ a4) * qProd ^ n =
          qa ^ (a1 + n) * qb ^ (a2 + n) * qc ^ (a3 + n) * q0 ^ (a4 + n) := by
      rw [qProd_def, mul_zpow, mul_zpow, mul_zpow, zpow_add₀ qa_ne_zero, zpow_add₀ qb_ne_zero,
        zpow_add₀ qc_ne_zero, zpow_add₀ q0_ne_zero]; ring
    rw [macMahonTildeSub_def, macMahonTildeSub_def]; split_ifs
    · simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hfq, map_neg] using
        hf.map_macMahonTildeSub0 l (isFormalQPair_neg hx)
          (by rw [inv_neg]; exact isFormalQPair_neg hxinv)
          (hnp_neg e1 e2 e3 e4) (by rw [neg_mul, hmul]; exact hnp_neg _ _ _ _)
    · simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hfq, map_neg] using
        hf.map_macMahonTildeSub1 l (isFormalQPair_neg hx)
          (by rw [inv_neg]; exact isFormalQPair_neg hxinv)
          (by rw [inv_neg, hinv_eq]; exact hnp_neg (-e1) (-e2) (-e3) (-e4))
          (by rw [inv_neg, neg_mul, hinv_eq, hmul]; exact hnp_neg _ _ _ _)
  rw [upsilonRatio_def, upsilonRatio_def]
  simp only [map_div₀, map_mul, map_inv₀]
  rw [hts 1 1 0 0 (qa * qb) (by simp) (by omega), hts_neg 0 0 1 0 qc (by simp),
    hts_neg 1 0 0 0 qa (by simp), hts_neg 0 1 0 0 qb (by simp),
    hts_neg 1 1 1 0 (qa * qb * qc) (by simp)]
  simp only [map_mul]

/-- **Theorems 1.2 & 4.35, sharp cyclic repairs for all three legs**:
using Remark 2.19 (`dtZ2Z2Vertex_cyclic_symmetry`), both the permuted-LHS form (keeping unpermuted
$\Upsilon(q_a, q_b, q_c, q; m)$) and the unpermuted-LHS form (applying $\sigma_1^{-1}$ to the
first leg and $\sigma_1$ to the second leg) hold for all $m \in \mathbb{N}$. -/
theorem theorem4_35_z2z2_one_leg_repaired (m : ℕ) :
    let σ₁ := renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2)
    let σ₂ := renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm
    σ₁ (dtZ2Z2Vertex (YoungDiagram.staircase m) ⊥ ⊥) =
      σ₁ (dtZ2Z2Vertex ⊥ ⊥ ⊥) * upsilonRatio qa qb qc qProd m ∧
    σ₂ (dtZ2Z2Vertex ⊥ (YoungDiagram.staircase m) ⊥) =
      σ₂ (dtZ2Z2Vertex ⊥ ⊥ ⊥) * upsilonRatio qa qb qc qProd m ∧
    dtZ2Z2Vertex (YoungDiagram.staircase m) ⊥ ⊥ =
      dtZ2Z2Vertex ⊥ ⊥ ⊥ * upsilonRatio qb qc qa qProd m ∧
    dtZ2Z2Vertex ⊥ (YoungDiagram.staircase m) ⊥ =
      dtZ2Z2Vertex ⊥ ⊥ ⊥ * upsilonRatio qc qa qb qProd m := by
  intro σ₁ σ₂
  obtain ⟨-, -, hsym1, hsym2⟩ := dtZ2Z2Vertex_cyclic_symmetry ⊥ ⊥ (YoungDiagram.staircase m)
  obtain ⟨-, -, hbot1, hbot2⟩ := dtZ2Z2Vertex_cyclic_symmetry ⊥ ⊥ ⊥
  have h3 := theorem4_35_z2z2_one_leg_leg3 m
  have hup1 : σ₁ (upsilonRatio qa qb qc qProd m) = upsilonRatio qc qa qb qProd m := by
    simpa only [σ₁, cycle_qa, cycle_qb, cycle_qc] using
      rename_cycle_upsilonRatio z2z2CycleEquiv cycle_qProd m
  have hup2 : σ₂ (upsilonRatio qa qb qc qProd m) = upsilonRatio qb qc qa qProd m := by
    simpa only [σ₂, cycle_symm_qa, cycle_symm_qb, cycle_symm_qc] using
      rename_cycle_upsilonRatio (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm cycle_symm_qProd m
  have hinv1 (x : FormalSeriesField Z2Z2) : σ₂ (σ₁ x) = x :=
    (renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2)).symm_apply_apply x
  have hinv2 (x : FormalSeriesField Z2Z2) : σ₁ (σ₂ x) = x :=
    (renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2)).apply_symm_apply x
  refine ⟨by rw [← hsym1, ← hbot1, h3], by rw [← hsym2, ← hbot2, h3], ?_, ?_⟩
  · have h := congrArg σ₂ (hsym1.symm.trans h3)
    rw [hinv1, map_mul, hup2,
      show σ₂ (dtZ2Z2Vertex ⊥ ⊥ ⊥) = dtZ2Z2Vertex ⊥ ⊥ ⊥ from hbot2.symm] at h
    exact h
  · have h := congrArg σ₁ (hsym2.symm.trans h3)
    rw [hinv2, map_mul, hup1,
      show σ₁ (dtZ2Z2Vertex ⊥ ⊥ ⊥) = dtZ2Z2Vertex ⊥ ⊥ ⊥ from hbot1.symm] at h
    exact h

/-- Degree-1 extra-box count of `extraPartitionSeries z2z2Coloring ⊥ ⊥ (YoungDiagram.staircase m)`:
for every $m \ge 1$, the coefficients of $q_a$ and $q_c$ differ (when $m$ is odd, the $q_a$
coefficient is positive while the $q_c$ coefficient is $0$; when $m$ is even, the $q_c$ coefficient
is positive while the $q_a$ and $q_b$ coefficients are $0$). -/
private lemma coeff_single_extraPartitionSeries_staircase_ne {m : ℕ} (hm : 1 ≤ m) :
    coeff (Finsupp.single colorA 1)
        (extraPartitionSeries z2z2Coloring ⊥ ⊥ (YoungDiagram.staircase m)) ≠
      coeff (Finsupp.single colorC 1)
        (extraPartitionSeries z2z2Coloring ⊥ ⊥ (YoungDiagram.staircase m)) ∧
    coeff (Finsupp.single colorB 1)
        (extraPartitionSeries z2z2Coloring ⊥ ⊥ (YoungDiagram.staircase m)) ≠
      coeff (Finsupp.single colorC 1)
        (extraPartitionSeries z2z2Coloring ⊥ ⊥ (YoungDiagram.staircase m)) := by
  let ν := YoungDiagram.staircase m
  -- An asymptotic 3D partition with single extra box `(i, m - i, 0)` of color `g`:
  have hsingle_char (g : Z2Z2) (π : Asymptotic3DPartition ⊥ ⊥ ν) :
      π.extraColorFinsupp z2z2Coloring = Finsupp.single g 1 →
      ∃ i : ℕ, i ≤ m ∧ z2z2Coloring (i, m - i, 0) = g := by
    intro hcnt
    have hcard : π.extraCells.card = 1 := by
      have hdeg := congrArg Finsupp.degree hcnt
      rw [Finsupp.degree_single, π.degree_extraColorFinsupp] at hdeg
      exact hdeg
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hx_mem : x ∈ π.extraCells := by rw [hx]; simp
    have hx_not_leg : ¬ ν.memBCY (x.1, x.2.1) := by
      have hnot := (Asymptotic3DPartition.mem_extraCells.mp hx_mem).2
      rw [Asymptotic3DPartition.mem_legUnion] at hnot
      exact fun h ↦ hnot (Or.inr (Or.inr (YoungDiagram.memBCY_iff.mp h)))
    have hx_sum : m ≤ x.1 + x.2.1 := by
      rw [YoungDiagram.memBCY_iff, YoungDiagram.rowLen_staircase] at hx_not_leg
      dsimp only at hx_not_leg; omega
    have hx_color : z2z2Coloring x = g := by
      have h1 := congrArg (fun f : Z2Z2 →₀ ℕ ↦ f (z2z2Coloring x)) hcnt
      rw [Asymptotic3DPartition.extraColorFinsupp_apply_eq_card_filter, hx] at h1
      by_cases hgx : z2z2Coloring x = g
      · exact hgx
      · exfalso
        rw [Finsupp.single_apply] at h1
        simp only [Ne.symm hgx, ite_false] at h1
        have hx_in : x ∈ Finset.filter (fun y ↦ z2z2Coloring y = z2z2Coloring x) {x} :=
          Finset.mem_filter.mpr ⟨Finset.mem_singleton_self x, rfl⟩
        have hpos : 0 < (Finset.filter (fun y ↦ z2z2Coloring y = z2z2Coloring x) {x}).card :=
          Finset.card_pos.mpr ⟨x, hx_in⟩
        omega
    -- Minimality of `x` in `extraCells`: decreasing any coordinate enters `leg3`:
    have hx_k : x.2.2 = 0 := by
      by_contra hk
      have hle : (x.1, x.2.1, x.2.2 - 1) ≤ x :=
        Prod.mk_le_mk.mpr ⟨le_rfl, Prod.mk_le_mk.mpr ⟨le_rfl, Nat.sub_le _ _⟩⟩
      have hmem : (x.1, x.2.1, x.2.2 - 1) ∈ π :=
        π.mem_of_le hle (Asymptotic3DPartition.mem_extraCells.mp hx_mem).1
      have hnot_leg' : (x.1, x.2.1, x.2.2 - 1) ∉ Asymptotic3DPartition.legUnion ⊥ ⊥ ν := by
        rw [Asymptotic3DPartition.mem_legUnion]; push Not
        refine ⟨by simp, by simp, ?_⟩
        rw [YoungDiagram.rowLen_staircase]; dsimp only; omega
      have hmem_ex : (x.1, x.2.1, x.2.2 - 1) ∈ π.extraCells :=
        Asymptotic3DPartition.mem_extraCells.mpr ⟨hmem, hnot_leg'⟩
      rw [hx, Finset.mem_singleton] at hmem_ex
      have := congrArg (fun t : ℕ × ℕ × ℕ ↦ t.2.2) hmem_ex
      dsimp only at this; omega
    have hx_sum_eq : x.1 + x.2.1 = m := by
      by_contra hne
      have hgt : m < x.1 + x.2.1 := by omega
      have hdecr : (0 < x.1 ∧ m ≤ (x.1 - 1) + x.2.1) ∨ (0 < x.2.1 ∧ m ≤ x.1 + (x.2.1 - 1)) := by
        omega
      rcases hdecr with ⟨h1, hs⟩ | ⟨h2, hs⟩
      · have hmem : (x.1 - 1, x.2.1, x.2.2) ∈ π :=
          π.mem_of_le (Prod.mk_le_mk.mpr ⟨Nat.sub_le _ _, Prod.mk_le_mk.mpr ⟨le_rfl, le_rfl⟩⟩)
            (Asymptotic3DPartition.mem_extraCells.mp hx_mem).1
        have hnot_leg' : (x.1 - 1, x.2.1, x.2.2) ∉ Asymptotic3DPartition.legUnion ⊥ ⊥ ν := by
          rw [Asymptotic3DPartition.mem_legUnion]; push Not
          refine ⟨by simp, by simp, ?_⟩
          rw [YoungDiagram.rowLen_staircase]; dsimp only; omega
        have hmem_ex : (x.1 - 1, x.2.1, x.2.2) ∈ π.extraCells :=
          Asymptotic3DPartition.mem_extraCells.mpr ⟨hmem, hnot_leg'⟩
        rw [hx, Finset.mem_singleton] at hmem_ex
        have := congrArg Prod.fst hmem_ex
        dsimp only at this; omega
      · have hmem : (x.1, x.2.1 - 1, x.2.2) ∈ π :=
          π.mem_of_le (Prod.mk_le_mk.mpr ⟨le_rfl, Prod.mk_le_mk.mpr ⟨Nat.sub_le _ _, le_rfl⟩⟩)
            (Asymptotic3DPartition.mem_extraCells.mp hx_mem).1
        have hnot_leg' : (x.1, x.2.1 - 1, x.2.2) ∉ Asymptotic3DPartition.legUnion ⊥ ⊥ ν := by
          rw [Asymptotic3DPartition.mem_legUnion]; push Not
          refine ⟨by simp, by simp, ?_⟩
          rw [YoungDiagram.rowLen_staircase]; dsimp only; omega
        have hmem_ex : (x.1, x.2.1 - 1, x.2.2) ∈ π.extraCells :=
          Asymptotic3DPartition.mem_extraCells.mpr ⟨hmem, hnot_leg'⟩
        rw [hx, Finset.mem_singleton] at hmem_ex
        have := congrArg (fun t : ℕ × ℕ × ℕ ↦ t.2.1) hmem_ex
        dsimp only at this; omega
    refine ⟨x.1, by omega, ?_⟩
    rw [← hx_color]; congr 1; ext <;> dsimp only <;> omega
  -- Construct a concrete 1-box extra partition at `(i, m - i, 0)` for any `i ≤ m`
  have hmk_one (i : ℕ) (hi : i ≤ m) :
      ∃ π : Asymptotic3DPartition ⊥ ⊥ ν,
        π.extraColorFinsupp z2z2Coloring = Finsupp.single (z2z2Coloring (i, m - i, 0)) 1 := by
    let S : Set (ℕ × ℕ × ℕ) := insert (i, m - i, 0) (Asymptotic3DPartition.legUnion ⊥ ⊥ ν)
    have hlow : IsLowerSet S := by
      intro a b hba ha
      rcases ha with rfl | hal
      · by_cases heq : b = (i, m - i, 0)
        · exact Or.inl heq
        · refine Or.inr ?_
          rw [Asymptotic3DPartition.mem_legUnion]
          refine Or.inr (Or.inr ?_)
          rw [YoungDiagram.rowLen_staircase]
          have h1 : b.1 ≤ i := hba.1
          have h2 : b.2.1 ≤ m - i := hba.2.1
          have h3 : b.2.2 ≤ 0 := hba.2.2
          have hne_pair : b.1 < i ∨ b.2.1 < m - i := by
            by_contra h; push Not at h
            exact heq (Prod.ext (le_antisymm h1 h.1)
              (Prod.ext (le_antisymm h2 h.2) (Nat.eq_zero_of_le_zero h3)))
          omega
      · exact Or.inr ((Asymptotic3DPartition.isLowerSet_legUnion ⊥ ⊥ ν) hba hal)
    have hnot : (i, m - i, 0) ∉ Asymptotic3DPartition.legUnion ⊥ ⊥ ν := by
      rw [Asymptotic3DPartition.mem_legUnion]; push Not
      refine ⟨by simp, by simp, ?_⟩
      rw [YoungDiagram.rowLen_staircase]; dsimp only; omega
    have hfin : (S \ Asymptotic3DPartition.legUnion ⊥ ⊥ ν).Finite := by
      have hdiff : S \ Asymptotic3DPartition.legUnion ⊥ ⊥ ν = {(i, m - i, 0)} := by
        ext x; simp only [S, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, hnl⟩ ↦ hx.resolve_right hnl, fun h ↦ ⟨Or.inl h, h ▸ hnot⟩⟩
      rw [hdiff]; exact Set.finite_singleton _
    let π : Asymptotic3DPartition ⊥ ⊥ ν :=
      { cells := S
        isLowerSet := hlow
        leg1_subset := fun _ hx ↦ by simp at hx
        leg2_subset := fun _ hx ↦ by simp at hx
        leg3_subset := fun x hx ↦ Set.subset_insert _ _
          (Asymptotic3DPartition.mem_legUnion.mpr
            (Or.inr (Or.inr (Asymptotic3DPartition.mem_legCylinder3.mp hx))))
        diff_finite := hfin }
    refine ⟨π, ?_⟩
    have hex : π.extraCells = {(i, m - i, 0)} := by
      ext x; simp only [Asymptotic3DPartition.mem_extraCells, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hnl⟩ ↦ hx.resolve_right hnl, fun h ↦ ⟨Or.inl h, h ▸ hnot⟩⟩
    ext g
    rw [Asymptotic3DPartition.extraColorFinsupp_apply_eq_card_filter, hex, Finset.filter_singleton,
      Finsupp.single_apply]
    split_ifs with h1 <;> simp_all
  have hcol_formula (i : ℕ) (hi : i ≤ m) :
      z2z2Coloring (i, m - i, 0) =
        if i % 2 = 0 then (if (m - i) % 2 = 0 then color0 else colorB)
        else (if (m - i) % 2 = 0 then colorA else colorC) := by
    rw [dtZ2Z2Coloring_eq_nsmul, zero_smul, add_zero]
    have ha_even : ∀ t : ℕ, (2 * t) • colorA = color0 := fun t ↦ by
      induction t with
      | zero => rw [mul_zero, zero_smul, color0_eq_zero]
      | succ t ih =>
          rw [mul_add, mul_one, add_smul, ih, two_smul, colorA_add_colorA, color0_add]
    have hb_even : ∀ t : ℕ, (2 * t) • colorB = color0 := fun t ↦ by
      induction t with
      | zero => rw [mul_zero, zero_smul, color0_eq_zero]
      | succ t ih =>
          rw [mul_add, mul_one, add_smul, ih, two_smul, colorB_add_colorB, color0_add]
    have ha2 : ∀ k : ℕ, k • colorA = if k % 2 = 0 then color0 else colorA := fun k ↦ by
      have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · simp only [hk, ite_true]; conv_lhs => rw [hdiv, hk, add_zero]; exact ha_even _
      · simp only [hk, one_ne_zero, ite_false]; conv_lhs => rw [hdiv, hk]
        rw [add_smul, ha_even _, one_smul, color0_add]
    have hb2 : ∀ k : ℕ, k • colorB = if k % 2 = 0 then color0 else colorB := fun k ↦ by
      have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · simp only [hk, ite_true]; conv_lhs => rw [hdiv, hk, add_zero]; exact hb_even _
      · simp only [hk, one_ne_zero, ite_false]; conv_lhs => rw [hdiv, hk]
        rw [add_smul, hb_even _, one_smul, color0_add]
    rw [ha2, hb2]
    split_ifs <;> simp only [color0_add, add_color0, colorA_add_colorB]
  have hcoeff_pos (g : Z2Z2) (i : ℕ) (hi : i ≤ m) (hg : z2z2Coloring (i, m - i, 0) = g) :
      coeff (Finsupp.single g 1) (extraPartitionSeries z2z2Coloring ⊥ ⊥ ν) ≠ 0 := by
    rw [coeff_extraPartitionSeries, Nat.cast_ne_zero]
    obtain ⟨π, hπ⟩ := hmk_one i hi
    rw [hg] at hπ
    have hfin : {π : Asymptotic3DPartition ⊥ ⊥ ν | π.extraColorFinsupp z2z2Coloring =
        Finsupp.single g 1}.Finite :=
      Asymptotic3DPartition.finite_extraColorFinsupp_eq ⊥ ⊥ ν z2z2Coloring (Finsupp.single g 1)
    have : Finite {π : Asymptotic3DPartition ⊥ ⊥ ν //
        π.extraColorFinsupp z2z2Coloring = Finsupp.single g 1} := hfin.to_subtype
    exact (Nat.card_pos_iff.mpr ⟨⟨⟨π, hπ⟩⟩, inferInstance⟩).ne'
  have hcoeff_zero (g : Z2Z2) (hno : ∀ i ≤ m, z2z2Coloring (i, m - i, 0) ≠ g) :
      coeff (Finsupp.single g 1) (extraPartitionSeries z2z2Coloring ⊥ ⊥ ν) = 0 := by
    rw [coeff_extraPartitionSeries, Nat.cast_eq_zero]
    have hempty : IsEmpty {π : Asymptotic3DPartition ⊥ ⊥ ν //
        π.extraColorFinsupp z2z2Coloring = Finsupp.single g 1} :=
      ⟨fun ⟨π, hπ⟩ ↦ by obtain ⟨i, hi, hgi⟩ := hsingle_char g π hπ; exact hno i hi hgi⟩
    exact Nat.card_of_isEmpty
  have hpar : ∀ a b : ℕ, b ≤ a → (a - b) % 2 = if a % 2 = b % 2 then 0 else 1 := by
    intro a b hab
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      simp [ha, hb] <;> omega
  rcases Nat.mod_two_eq_zero_or_one m with hm_even | hm_odd
  · -- Even m ≥ 2: i = 1 gives colorC; no i gives colorA or colorB
    have hC := hcoeff_pos colorC 1 (by omega)
      (by rw [hcol_formula 1 (by omega), hpar m 1 (by omega), hm_even]; decide)
    have hA := hcoeff_zero colorA fun i hi ↦ by
      rw [hcol_formula i hi, hpar m i hi, hm_even]
      rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2 <;> simp [hi2]
    have hB := hcoeff_zero colorB fun i hi ↦ by
      rw [hcol_formula i hi, hpar m i hi, hm_even]
      rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2 <;> simp [hi2]
    exact ⟨by rw [hA]; exact hC.symm, by rw [hB]; exact hC.symm⟩
  · -- Odd m ≥ 1: i = 1 gives colorA, i = 0 gives colorB; no i gives colorC
    have hA := hcoeff_pos colorA 1 (by omega)
      (by rw [hcol_formula 1 (by omega), hpar m 1 (by omega), hm_odd]; decide)
    have hB := hcoeff_pos colorB 0 (by omega)
      (by rw [hcol_formula 0 (by omega), hpar m 0 (by omega), hm_odd]; decide)
    have hC := hcoeff_zero colorC fun i hi ↦ by
      rw [hcol_formula i hi, hpar m i hi, hm_odd]
      rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2 <;> simp [hi2]
    exact ⟨by rw [hC]; exact hA, by rw [hC]; exact hB⟩

private lemma dtZ2Z2Vertex_staircase_ne_cycle {m : ℕ} (hm : 1 ≤ m) :
    let σ₁ := renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2)
    let σ₂ := renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm
    dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m) ≠
      σ₁ (dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m)) ∧
    dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m) ≠
      σ₂ (dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m)) := by
  intro σ₁ σ₂
  obtain ⟨hneAC, hneBC⟩ := coeff_single_extraPartitionSeries_staircase_ne hm
  let ν := YoungDiagram.staircase m
  have h1leg : dtZ2Z2Vertex ⊥ ⊥ ν =
      algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (extraPartitionSeries z2z2Coloring ⊥ ⊥ ν) := by
    rw [dtZ2Z2Vertex_def, orbifoldVertex_eq_prod]
    have hren0 : ∀ g : Z2Z2, (⊥ : Asymptotic3DPartition ⊥ ⊥ ν).renormCount z2z2Coloring g = 0 := by
      intro g
      rw [Asymptotic3DPartition.renormCount_bot_eq_sum]
      have hemp : (Asymptotic3DPartition.doubleTripleLegFinset ⊥ ⊥ ν).filter
          (fun x ↦ z2z2Coloring x = g) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx _
        rw [Asymptotic3DPartition.mem_doubleTripleLegFinset,
          Asymptotic3DPartition.mem_legUnion_and_boxWeight_ne_zero_iff] at hx
        simp only [Asymptotic3DPartition.legCylinder1_bot, Asymptotic3DPartition.legCylinder2_bot,
          Set.mem_empty_iff_false, false_and, and_false, or_self] at hx
      rw [hemp, Finset.sum_empty]
    simp only [hren0, zpow_zero, Finset.prod_const_one, one_mul]
  have hren (e : Z2Z2 ≃ Z2Z2) (g : Z2Z2) (f : MvPowerSeries Z2Z2 ℚ) :
      coeff (Finsupp.single (e g) 1) (MvPowerSeries.rename e f) = coeff (Finsupp.single g 1) f := by
    simpa [Finsupp.embDomain_single] using
      (MvPowerSeries.coeff_embDomain_rename e.toEmbedding f (Finsupp.single g 1))
  refine ⟨fun heq ↦ hneAC ?_, fun heq ↦ hneBC ?_⟩
  · have hcyc : z2z2CycleEquiv.toEquiv colorA = colorC := z2z2CycleEquiv_colorA
    have heq' : algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (extraPartitionSeries z2z2Coloring ⊥ ⊥ ν) =
        algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
          (MvPowerSeries.rename z2z2CycleEquiv.toEquiv
            (extraPartitionSeries z2z2Coloring ⊥ ⊥ ν)) := by
      rw [← h1leg, ← renameFormalSeriesFieldEquiv_algebraMap, ← h1leg]; exact heq
    have hps := MvPowerSeries.algebraMap_injective_formalSeriesField Z2Z2 heq'
    have hc := congrArg (coeff (Finsupp.single colorC 1)) hps
    have hrenA := hren z2z2CycleEquiv.toEquiv colorA (extraPartitionSeries z2z2Coloring ⊥ ⊥ ν)
    rw [hcyc] at hrenA
    exact hrenA.symm.trans hc.symm
  · have hcyc : z2z2CycleEquiv.toEquiv.symm colorB = colorC :=
      z2z2CycleEquiv_symm_colorB
    have heq' : algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (extraPartitionSeries z2z2Coloring ⊥ ⊥ ν) =
        algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
          (MvPowerSeries.rename z2z2CycleEquiv.toEquiv.symm
            (extraPartitionSeries z2z2Coloring ⊥ ⊥ ν)) := by
      rw [← h1leg, ← renameFormalSeriesFieldEquiv_algebraMap, ← h1leg]; exact heq
    have hps := MvPowerSeries.algebraMap_injective_formalSeriesField Z2Z2 heq'
    have hc := congrArg (coeff (Finsupp.single colorC 1)) hps
    have hrenB := hren z2z2CycleEquiv.toEquiv.symm colorB
      (extraPartitionSeries z2z2Coloring ⊥ ⊥ ν)
    rw [hcyc] at hrenB
    exact hrenB.symm.trans hc.symm

/-- **Disproof of the verbatim printed first-leg equations in Theorems 1.1 & 4.32** (lines 179,
188, 2746, 2755): for every $m \ge 1$ (covering both clause (i) $m \equiv 0, 3 \pmod 4$ and
clause (ii) $m \equiv 1, 2 \pmod 4$), the printed equation equating
$V_{\nu\emptyset\emptyset}^{\mathbb{Z}_2\times\mathbb{Z}_2}(q_0, q_c, q_a, q_b)$ with
$\sigma_1(\text{third-leg RHS})$ is false. -/
theorem theorem4_32_leg1_printed_counterexample {m : ℕ} (hm : 1 ≤ m) :
    let σ₁ := renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2)
    ((m % 4 = 0 ∨ m % 4 = 3) →
      σ₁ (dtZ2Z2Vertex (YoungDiagram.staircase m) ⊥ ⊥) ≠
        σ₁ (z4InZ2Z2 (YoungDiagram.staircase m)) * phiRatio qc qa qb qProd m) ∧
    ((m % 4 = 1 ∨ m % 4 = 2) →
      σ₁ (dtZ2Z2Vertex (YoungDiagram.staircase m) ⊥ ⊥) ≠
        σ₁ (renameFormalSeriesFieldEquiv swap0CEquiv (z4InZ2Z2 (YoungDiagram.staircase m))) *
          phiRatio qc qa qb qProd m) := by
  intro σ₁
  obtain ⟨-, -, hsym1, -⟩ := dtZ2Z2Vertex_cyclic_symmetry ⊥ ⊥ (YoungDiagram.staircase m)
  have hphi1 : σ₁ (phiRatio qa qb qc qProd m) = phiRatio qc qa qb qProd m := by
    simpa only [σ₁, cycle_qa, cycle_qb, cycle_qc] using
      rename_cycle_phiRatio z2z2CycleEquiv cycle_qProd m
  have hne := (dtZ2Z2Vertex_staircase_ne_cycle hm).1
  refine ⟨fun hmod heq ↦ hne ?_, fun hmod heq ↦ hne ?_⟩
  · have h3 := (theorem4_32_z2z2_z4_leg3 m).1 hmod
    rw [← hsym1, ← hphi1, ← map_mul, ← h3] at heq
    exact heq
  · have h3 := (theorem4_32_z2z2_z4_leg3 m).2 hmod
    rw [← hsym1, ← hphi1, ← map_mul, ← h3] at heq
    exact heq

/-- **Disproof of the verbatim printed second-leg equations in Theorems 1.1 & 4.32** (lines 181,
189, 2748, 2756): for every $m \ge 1$ (covering both clause (i) and clause (ii)), the printed
equation equating $V_{\emptyset\nu\emptyset}^{\mathbb{Z}_2\times\mathbb{Z}_2}(q_0, q_b, q_c, q_a)$
with $\sigma_2(\text{third-leg RHS})$ is false. -/
theorem theorem4_32_leg2_printed_counterexample {m : ℕ} (hm : 1 ≤ m) :
    let σ₂ := renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm
    ((m % 4 = 0 ∨ m % 4 = 3) →
      σ₂ (dtZ2Z2Vertex ⊥ (YoungDiagram.staircase m) ⊥) ≠
        σ₂ (z4InZ2Z2 (YoungDiagram.staircase m)) * phiRatio qb qc qa qProd m) ∧
    ((m % 4 = 1 ∨ m % 4 = 2) →
      σ₂ (dtZ2Z2Vertex ⊥ (YoungDiagram.staircase m) ⊥) ≠
        σ₂ (renameFormalSeriesFieldEquiv swap0CEquiv (z4InZ2Z2 (YoungDiagram.staircase m))) *
          phiRatio qb qc qa qProd m) := by
  intro σ₂
  obtain ⟨-, -, -, hsym2⟩ := dtZ2Z2Vertex_cyclic_symmetry ⊥ ⊥ (YoungDiagram.staircase m)
  have hphi2 : σ₂ (phiRatio qa qb qc qProd m) = phiRatio qb qc qa qProd m := by
    simpa only [σ₂, cycle_symm_qa, cycle_symm_qb, cycle_symm_qc] using
      rename_cycle_phiRatio (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm cycle_symm_qProd m
  have hne := (dtZ2Z2Vertex_staircase_ne_cycle hm).2
  refine ⟨fun hmod heq ↦ hne ?_, fun hmod heq ↦ hne ?_⟩
  · have h3 := (theorem4_32_z2z2_z4_leg3 m).1 hmod
    rw [← hsym2, ← hphi2, ← map_mul, ← h3] at heq
    exact heq
  · have h3 := (theorem4_32_z2z2_z4_leg3 m).2 hmod
    rw [← hsym2, ← hphi2, ← map_mul, ← h3] at heq
    exact heq

/-- **Disproof of the verbatim printed first-leg equation in Theorems 1.2 & 4.35** (lines 203,
2879): for every $m \ge 1$, the printed equation
$V_{\nu\emptyset\emptyset}^{\mathbb{Z}_2\times\mathbb{Z}_2}(q_0, q_c, q_a, q_b) =
V_{\emptyset\emptyset\emptyset}^{\mathbb{Z}_2\times\mathbb{Z}_2}(q_0, q_c, q_a, q_b) \cdot
\Upsilon(q_c, q_a, q_b, q; m)$ is false. -/
theorem theorem4_35_leg1_printed_counterexample {m : ℕ} (hm : 1 ≤ m) :
    let σ₁ := renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2)
    σ₁ (dtZ2Z2Vertex (YoungDiagram.staircase m) ⊥ ⊥) ≠
      σ₁ (dtZ2Z2Vertex ⊥ ⊥ ⊥) * upsilonRatio qc qa qb qProd m := by
  intro σ₁ heq
  obtain ⟨-, -, hsym1, -⟩ := dtZ2Z2Vertex_cyclic_symmetry ⊥ ⊥ (YoungDiagram.staircase m)
  have hup1 : σ₁ (upsilonRatio qa qb qc qProd m) = upsilonRatio qc qa qb qProd m := by
    simpa only [σ₁, cycle_qa, cycle_qb, cycle_qc] using
      rename_cycle_upsilonRatio z2z2CycleEquiv cycle_qProd m
  have h3 := theorem4_35_z2z2_one_leg_leg3 m
  rw [← hsym1, ← hup1, ← map_mul, ← h3] at heq
  exact (dtZ2Z2Vertex_staircase_ne_cycle hm).1 heq

/-- **Disproof of the verbatim printed second-leg equation in Theorems 1.2 & 4.35** (lines 204,
2880): for every $m \ge 1$, the printed equation
$V_{\emptyset\nu\emptyset}^{\mathbb{Z}_2\times\mathbb{Z}_2}(q_0, q_b, q_c, q_a) =
V_{\emptyset\emptyset\emptyset}^{\mathbb{Z}_2\times\mathbb{Z}_2}(q_0, q_b, q_c, q_a) \cdot
\Upsilon(q_b, q_c, q_a, q; m)$ is false. -/
theorem theorem4_35_leg2_printed_counterexample {m : ℕ} (hm : 1 ≤ m) :
    let σ₂ := renameFormalSeriesFieldEquiv (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm
    σ₂ (dtZ2Z2Vertex ⊥ (YoungDiagram.staircase m) ⊥) ≠
      σ₂ (dtZ2Z2Vertex ⊥ ⊥ ⊥) * upsilonRatio qb qc qa qProd m := by
  intro σ₂ heq
  obtain ⟨-, -, -, hsym2⟩ := dtZ2Z2Vertex_cyclic_symmetry ⊥ ⊥ (YoungDiagram.staircase m)
  have hup2 : σ₂ (upsilonRatio qa qb qc qProd m) = upsilonRatio qb qc qa qProd m := by
    simpa only [σ₂, cycle_symm_qa, cycle_symm_qb, cycle_symm_qc] using
      rename_cycle_upsilonRatio (z2z2CycleEquiv : Z2Z2 ≃ Z2Z2).symm cycle_symm_qProd m
  have h3 := theorem4_35_z2z2_one_leg_leg3 m
  rw [← hsym2, ← hup2, ← map_mul, ← h3] at heq
  exact (dtZ2Z2Vertex_staircase_ne_cycle hm).2 heq

end MainTheorems

/-! ### 4. Corollary 4.36 (`\label{GF-RPC-withleg}`, lines 2893–2911) and Non-Vacuity -/

section Corollary436

/-- **Corollary 4.36 (`\label{GF-RPC-withleg}`, lines 2893–2911)**: closed-form relation between
the staircase restricted pyramid generating functions $Z_{\mathfrak{RP}_+(\nu)} =
Z_{\mathfrak{RP}_-(\nu)}$ and the pyramid partition generating function $Z_{\mathfrak{P}}$ (and
its $q_0 \leftrightarrow q_c$ swap) for every staircase partition $\nu = (m, m - 1, \dots, 1)$
($m \in \mathbb{N}$). -/
theorem corollary4_36_rpc_withleg (m : ℕ) :
    let l : ℤ := ((m + 1) / 2 : ℕ)
    ((m % 4 = 0 ∨ m % 4 = 3) →
      rpcGenFunPlus (YoungDiagram.staircase m) = rpcGenFunMinus (YoungDiagram.staircase m) ∧
      rpcGenFunMinus (YoungDiagram.staircase m) =
        (pyramidGenFun * (macMahonTildeSub (m + 1) (-qc) qProd l)⁻¹) /
          (macMahonTildeSub m (-qa) qProd l * macMahonTildeSub m (-qb) qProd l *
            macMahonTildeSub m (-(qa * qb * qc)) qProd l)) ∧
    ((m % 4 = 1 ∨ m % 4 = 2) →
      rpcGenFunPlus (YoungDiagram.staircase m) = rpcGenFunMinus (YoungDiagram.staircase m) ∧
      rpcGenFunMinus (YoungDiagram.staircase m) =
        (renameFormalSeriesFieldEquiv swap0CEquiv pyramidGenFun *
            (macMahonTildeSub (m + 1) (-q0) qProd l)⁻¹) /
          (macMahonTildeSub m (-qa) qProd l * macMahonTildeSub m (-qb) qProd l *
            macMahonTildeSub m (-(qa * qb * q0)) qProd l)) := by
  intro l
  obtain ⟨ha, hb, hc, habc, hsa, hsb, hsc, hsabc⟩ := z2z2_nonvanishing_for_cancel m
  have hq : q0 * qa * qb * qc = qProd := by rw [qProd_def]; ring
  have hpy : pyramidGenFun = pyramidZeroLegFormula q0 qa qb qc := by
    obtain ⟨h1, h2, h3⟩ := remark4_31_pyramid_genFun; rw [h1, h2, h3]
  refine ⟨fun hm ↦ ⟨lemma4_8_rpcGenFunPlus_eq_minus_staircase m, ?_⟩,
    fun hm ↦ ⟨lemma4_8_rpcGenFunPlus_eq_minus_staircase m, ?_⟩⟩
  · have hcancel := cor436_rpc_cancel m (hq.symm ▸ ha) (hq.symm ▸ hb) (hq.symm ▸ hc)
      (hq.symm ▸ habc) (hq.symm ▸ hsa) (hq.symm ▸ hsb) (hq.symm ▸ hsc) (hq.symm ▸ hsabc)
    dsimp only at hcancel; rw [hq] at hcancel
    rw [(lemma4_30_rpcMinus_eq_z4 m).1 hm, (lemma4_34_z4_one_leg m).1 hm, hpy]; exact hcancel
  · let f := renameFormalSeriesFieldEquiv swap0CEquiv
    have hfq : f qProd = qProd := swap0C_qProd
    have hq_0c : qc * qa * qb * q0 = qProd := by rw [qProd_def]; ring
    have hts (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
        (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (idx : ℕ) (n : ℤ) :
        f (macMahonTildeSub idx x qProd n) = macMahonTildeSub idx (f x) qProd n := by
      subst hx; exact rename_z2z2_macMahonTildeSub swap0CEquiv e1 e2 e3 e4 h idx n hfq
    have hmt (e1 e2 e3 e4 : ℤ) (x) (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)
        (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) :
        f (macMahonTilde x qProd) = macMahonTilde (f x) qProd ∧
        f (macMahonTilde (-x) qProd) = macMahonTilde (-f x) qProd := by
      subst hx; exact rename_z2z2_macMahonTilde swap0CEquiv e1 e2 e3 e4 h hfq
    have hpy_swap : f pyramidGenFun = pyramidZeroLegFormula qc qa qb q0 := by
      rw [hpy]
      have hf := isMacMahonHom_renameFormalSeriesFieldEquiv swap0CEquiv
      have h1 : f (macMahon 1 qProd) = macMahon 1 qProd := by
        have hnp1 : NonPole (1 : FormalSeriesField Z2Z2) qProd := fun k hk ↦ by
          rw [one_mul, ← zpow_natCast]; exact qProd_zpow_ne_one (by omega)
        simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_one, hfq] using
          hf.map_macMahon (by simpa using isFormalQPair_z2z2_monomial 0 0 0 0) hnp1
      simp only [pyramidZeroLegFormula_def, hq, hq_0c, map_mul, map_div₀, map_pow, h1]
      rw [(hmt 1 0 1 0 (qa * qc) (by simp) (by omega)).1,
        (hmt 0 1 1 0 (qb * qc) (by simp) (by omega)).1,
        (hmt 1 0 0 0 qa (by simp) (by omega)).2,
        (hmt 0 1 0 0 qb (by simp) (by omega)).2,
        (hmt 0 0 1 0 qc (by simp) (by omega)).2,
        (hmt 1 1 1 0 (qa * qb * qc) (by simp) (by omega)).2]
      simp only [f, map_mul, swap0C_qa, swap0C_qb, swap0C_qc]
    have h0 : macMahonTilde q0 qProd ≠ 0 := by
      have := f.map_ne_zero_iff.mpr hc
      rw [(hmt 0 0 1 0 qc (by simp) (by omega)).1, swap0C_qc] at this
      exact this
    have hab0 : macMahonTilde (qa * qb * q0) qProd ≠ 0 := by
      have := f.map_ne_zero_iff.mpr habc
      rw [(hmt 1 1 1 0 (qa * qb * qc) (by simp) (by omega)).1] at this
      simpa only [f, map_mul, swap0C_qa, swap0C_qb, swap0C_qc] using this
    have hs0 : macMahonTildeSub (m + 1) q0 qProd l ≠ 0 := by
      have := f.map_ne_zero_iff.mpr hsc
      rw [hts 0 0 1 0 qc (by simp) (by omega), swap0C_qc] at this; exact this
    have hsab0 : macMahonTildeSub m (qa * qb * q0) qProd l ≠ 0 := by
      have := f.map_ne_zero_iff.mpr hsabc
      rw [hts 1 1 1 0 (qa * qb * qc) (by simp) (by omega)] at this
      simpa only [f, map_mul, swap0C_qa, swap0C_qb, swap0C_qc] using this
    have hcancel := cor436_rpc_cancel (q0 := qc) (qa := qa) (qb := qb) (qc := q0) m
      (hq_0c.symm ▸ ha) (hq_0c.symm ▸ hb) (hq_0c.symm ▸ h0) (hq_0c.symm ▸ hab0)
      (hq_0c.symm ▸ hsa) (hq_0c.symm ▸ hsb) (hq_0c.symm ▸ hs0) (hq_0c.symm ▸ hsab0)
    dsimp only at hcancel; rw [hq_0c] at hcancel
    rw [(lemma4_30_rpcMinus_eq_z4 m).2 hm, (lemma4_34_z4_one_leg m).2 hm, hpy_swap,
      z4ZeroLegFormula_swap_ab]
    exact hcancel

/-- **Standing-hypothesis non-vacuity check**: witnesses $m = 1, 2, 3, 4 \ge 1$ covering all four
residue classes modulo $4$, nonvanishing of
$V^{\mathbb{Z}_2\times\mathbb{Z}_2}_{\emptyset\emptyset\emptyset}$,
$V^{\mathbb{Z}_4}_{\emptyset\emptyset\emptyset}$, and $Z_{\mathfrak{P}}$, and simultaneous
nonvanishing of all MacMahon cancellation factors. -/
theorem oneLegVertex_nonvacuity :
    (1 ≤ (1 : ℕ) ∧ (1 : ℕ) % 4 = 1) ∧
    (1 ≤ (2 : ℕ) ∧ (2 : ℕ) % 4 = 2) ∧
    (1 ≤ (3 : ℕ) ∧ (3 : ℕ) % 4 = 3) ∧
    (1 ≤ (4 : ℕ) ∧ (4 : ℕ) % 4 = 0) ∧
    dtZ2Z2Vertex ⊥ ⊥ ⊥ ≠ 0 ∧ z4InZ2Z2 ⊥ ≠ 0 ∧ pyramidGenFun ≠ 0 := by
  have h1 : dtZ2Z2Vertex ⊥ ⊥ ⊥ ≠ 0 := by
    rw [dtZ2Z2Vertex_def, orbifoldVertex_bot]
    exact (IsLocalization.map_eq_zero_iff (nonZeroDivisors (MvPowerSeries Z2Z2 ℚ))
      (FormalSeriesField Z2Z2) _).not.mpr (by
        intro ⟨s, hs⟩
        have h0 : extraPartitionSeries z2z2Coloring ⊥ ⊥ ⊥ = 0 :=
          (mem_nonZeroDivisors_iff.mp s.2).1 _ hs
        exact extraPartitionSeries_ne_zero z2z2Coloring ⊥ ⊥ ⊥ h0)
  have h2 : z4InZ2Z2 ⊥ ≠ 0 := by
    rw [z4InZ2Z2_bot]; exact z4ZeroLegFormula_z2z2_ne_zero.1
  have h3 : pyramidGenFun ≠ 0 := by
    rw [pyramidGenFun_def]
    intro h0
    rw [← map_zero (algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2))] at h0
    have hps := MvPowerSeries.algebraMap_injective_formalSeriesField Z2Z2 h0
    have hc := congrArg (coeff 0) hps
    rw [coeff_pyramidPowerSeries, map_zero, Nat.cast_eq_zero] at hc
    have hne : Nonempty {π : PyramidPartition // rpcColorFinsupp π.bricks = 0} :=
      ⟨⟨⊥, by simp [rpcColorFinsupp_def, PyramidPartition.bricks_bot]⟩⟩
    have hfin : {π : PyramidPartition | rpcColorFinsupp π.bricks = 0}.Finite :=
      finite_pyramidPartition_colorFinsupp_eq 0
    have : Finite {π : PyramidPartition // rpcColorFinsupp π.bricks = 0} := hfin.to_subtype
    exact (Nat.card_pos_iff.mpr ⟨hne, inferInstance⟩).ne' hc
  exact ⟨⟨by omega, rfl⟩, ⟨by omega, rfl⟩, ⟨by omega, rfl⟩, ⟨by omega, rfl⟩, h1, h2, h3⟩

end Corollary436

end Papers.arxiv_2512_24196
