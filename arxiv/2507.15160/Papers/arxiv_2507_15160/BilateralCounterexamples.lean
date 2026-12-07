module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "A Resolvent Approach
   to Generalized Lambert Series and $q$-Series Identities", arXiv:2507.15160 (v2),
   https://arxiv.org/abs/2507.15160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.QCalculus.RamanujanPsi
public import PaperLib.Analysis.QCalculus.RamanujanPsi11
public import Papers.arxiv_2507_15160.BilateralKronecker
public import Papers.arxiv_2507_15160.PartialTheta

import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Section 7 Bilateral Statement Discrepancies

Explicit complex counterexamples witnessing the eight mathematically false claims in Sections
7.1–7.2 of Ronald Orozco López, *"A Resolvent Approach to Generalized Lambert Series and $q$-Series
Identities"* (`arXiv:2507.15160v2`, `main.tex:684–870`), under standard Lean axioms.

## Main declarations

* `discrepancy_bilateral_gls`, `discrepancy_lemma2`, `discrepancy_coro_RL`,
  `discrepancy_remark3_product_spec`: Section 7.1 counterexamples (Theorem 5, Lemma 2, Corollary 4,
  Remark 3).
* `discrepancy_bilateral_mehler`, `discrepancy_coro_BLM`, `discrepancy_bilateral_rogers`,
  `discrepancy_coro_BLR`: Section 7.2 counterexamples (Theorem 6, Corollary 5, Theorem 7,
  Corollary 6).

## Formalization Notes

All eight discrepancies are documented under `## Formalization Notes` in
`Papers/arxiv_2507_15160/README.md`.
-/

public section

namespace Papers.arxiv_2507_15160

/-! ### Private divergence, summation, and real `q`-Pochhammer helpers -/

private lemma hasSum_inv_single (u : ℂ) :
    HasSum (fun n : ℤ ↦ (if n = -1 then (1 : ℂ) else 0) * u ^ n) u⁻¹ := by
  simpa [zpow_neg_one] using (hasSum_single (-1 : ℤ) fun n hn ↦ by simp [hn] :
    HasSum (fun n : ℤ ↦ (if n = -1 then (1 : ℂ) else 0) * u ^ n) _)

private lemma summable_prod_mul {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ}
    (hf : Summable f) (hg : Summable g) : Summable fun p : ι × κ ↦ f p.1 * g p.2 :=
  (hf.norm.mul_of_nonneg hg.norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_norm_bounded
    fun p ↦ (norm_mul (f p.1) (g p.2)).le

private lemma not_summable_of_one_le_norm {u : ℕ → ℂ} (h : ∀ k, 1 ≤ ‖u k‖) : ¬ Summable u := by
  intro hsum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero.norm 1 one_pos
  have hlt := hN N le_rfl
  rw [Real.dist_eq, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt; linarith [h N]

private lemma negSucc_inj : Function.Injective fun m : ℕ ↦ -(m + 1 : ℤ) :=
  fun _ _ h ↦ Nat.succ.inj (Int.ofNat.inj (neg_inj.mp h))

private lemma summable_int_nat {f : ℤ → ℝ} (hf : Summable f) : Summable fun n : ℕ ↦ f n :=
  hf.comp_injective Int.ofNat_injective

private lemma summable_int_neg {f : ℤ → ℝ} (hf : Summable f) :
    Summable fun m : ℕ ↦ f (-(m + 1 : ℤ)) := hf.comp_injective negSucc_inj

private lemma summable_nn {F : ℤ → ℤ → ℝ} (hF : Summable (Function.uncurry F)) :
    Summable fun p : ℕ × ℕ ↦ F p.1 p.2 :=
  hF.comp_injective (i := fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ)))
    fun _ _ h ↦ Prod.ext (Int.natCast_inj.mp (Prod.ext_iff.mp h).1)
      (Int.natCast_inj.mp (Prod.ext_iff.mp h).2)

private lemma summable_pn {F : ℤ → ℤ → ℝ} (hF : Summable (Function.uncurry F)) :
    Summable (Function.uncurry fun n k : ℕ ↦ F n (-(k + 1 : ℤ))) :=
  hF.comp_injective (i := fun p : ℕ × ℕ ↦ ((p.1 : ℤ), -(p.2 + 1 : ℤ)))
    fun _ _ h ↦ Prod.ext (Int.natCast_inj.mp (Prod.ext_iff.mp h).1)
      (negSucc_inj (Prod.ext_iff.mp h).2)

private lemma summable_np {F : ℤ → ℤ → ℝ} (hF : Summable (Function.uncurry F)) :
    Summable (Function.uncurry fun k n : ℕ ↦ F n (-(k + 1 : ℤ))) :=
  hF.comp_injective (i := fun p : ℕ × ℕ ↦ ((p.2 : ℤ), -(p.1 + 1 : ℤ))) fun _ _ h ↦
    Prod.ext (negSucc_inj (Prod.ext_iff.mp h).2) (Int.natCast_inj.mp (Prod.ext_iff.mp h).1)

private lemma summable_mm {F : ℤ → ℤ → ℝ} (hF : Summable (Function.uncurry F)) :
    Summable fun p : ℕ × ℕ ↦ F (-(p.1 + 1 : ℤ)) (-(p.2 + 1 : ℤ)) :=
  hF.comp_injective (i := fun p : ℕ × ℕ ↦ (-(p.1 + 1 : ℤ), -(p.2 + 1 : ℤ)))
    fun _ _ h ↦ Prod.ext (negSucc_inj (Prod.ext_iff.mp h).1)
      (negSucc_inj (Prod.ext_iff.mp h).2)

private lemma tsum_double_ofReal {F : ℤ → ℤ → ℂ} {G : ℤ → ℤ → ℝ}
    (h : (fun p : ℤ × ℤ ↦ F p.1 p.2) = fun p : ℤ × ℤ ↦ ((G p.1 p.2 : ℝ) : ℂ)) :
    (∑' n : ℤ, ∑' m : ℤ, F n m) = ((∑' n : ℤ, ∑' m : ℤ, G n m : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by rw [Complex.ofReal_tsum]; exact tsum_congr fun m ↦ congrFun h (n, m)

private lemma tsum_int_split {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = (∑' n : ℕ, f n) + ∑' m : ℕ, f (-(m + 1 : ℤ)) :=
  tsum_of_nat_of_neg_add_one (summable_int_nat hf) (summable_int_neg hf)

private lemma tsum_nat_add_le_geom {g : ℕ → ℝ} {C r : ℝ} (k : ℕ) (hg : Summable g)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : ∀ n : ℕ, g (n + k) ≤ C * r ^ n) :
    ∑' n : ℕ, g n ≤ (∑ i ∈ Finset.range k, g i) + C / (1 - r) := by
  rw [← hg.sum_add_tsum_nat_add k]; gcongr
  refine (((summable_nat_add_iff k).mpr hg).tsum_le_tsum hC
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

private lemma ge_sub_geom_of_tsum_nat_neg {g : ℕ → ℝ} {C r : ℝ} (k : ℕ) (hg : Summable g)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : ∀ n : ℕ, -(C * r ^ n) ≤ g (n + k)) :
    (∑ i ∈ Finset.range k, g i) - C / (1 - r) ≤ ∑' n : ℕ, g n := by
  rw [← hg.sum_add_tsum_nat_add k, sub_eq_add_neg]; gcongr
  refine le_trans (le_of_eq ?_) (((summable_geometric_of_lt_one hr0 hr1).mul_left
    C).neg.tsum_le_tsum hC ((summable_nat_add_iff k).mpr hg))
  rw [tsum_neg, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

private lemma tsum_nat_ge_sum_range_of_nonneg {g : ℕ → ℝ} (k : ℕ) (hg : Summable g)
    (h0 : ∀ n : ℕ, 0 ≤ g n) : ∑ i ∈ Finset.range k, g i ≤ ∑' n : ℕ, g n := by
  rw [← hg.sum_add_tsum_nat_add k]; exact le_add_of_nonneg_right (tsum_nonneg fun n ↦ h0 (n + k))

private lemma tsum_nat_le_sum_range_of_nonpos {g : ℕ → ℝ} (k : ℕ) (hg : Summable g)
    (h0 : ∀ n : ℕ, g n ≤ 0) : ∑' n : ℕ, g n ≤ ∑ i ∈ Finset.range k, g i := by
  rw [← hg.sum_add_tsum_nat_add k]; exact add_le_of_nonpos_right (tsum_nonpos fun n ↦ h0 (n + k))

private lemma mul_le_one_of_nonneg_of_le_one {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy1 : y ≤ 1) : x * y ≤ 1 := by nlinarith

private lemma one_div_zpow_neg (c : ℝ) (k : ℕ) : (1 / c : ℝ) ^ (-(k : ℤ)) = c ^ k := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]

private lemma qPochhammer_real_le_one {c q : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) : TauCeti.qPochhammer c q m ≤ 1 := by
  rw [TauCeti.qPochhammer_def]
  exact Finset.prod_le_one₀ (fun k _ ↦ sub_nonneg.mpr
    (mul_le_one_of_nonneg_of_le_one hc0 hc1 (pow_le_one₀ hq0 hq1)))
    (fun k _ ↦ sub_le_self _ (mul_nonneg hc0 (pow_nonneg hq0 k)))

private lemma one_sub_sum_le_qPochhammer {u q : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    1 - (∑ k ∈ Finset.range m, u * q ^ k) ≤ TauCeti.qPochhammer u q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, TauCeti.qPochhammer_succ]
    have hsum0 : 0 ≤ ∑ k ∈ Finset.range m, u * q ^ k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg hu0 (pow_nonneg hq0 k)
    nlinarith [mul_nonneg hu0 (pow_nonneg hq0 m),
      mul_le_one_of_nonneg_of_le_one hu0 hu1 (pow_le_one₀ (n := m) hq0 hq1)]

private lemma one_sub_div_le_qPochhammer {u q : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) : 1 - u / (1 - q) ≤ TauCeti.qPochhammer u q m := by
  have hsum : ∑ k ∈ Finset.range m, u * q ^ k ≤ u / (1 - q) := by
    rw [← Finset.mul_sum, div_eq_mul_inv, ← tsum_geometric_of_lt_one hq0 hq1]
    exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hq0 hq1).sum_le_tsum
      (Finset.range m) fun k _ ↦ pow_nonneg hq0 k) hu0
  linarith [one_sub_sum_le_qPochhammer hu0 hu1 hq0 hq1.le m]

private lemma qPochhammerInf_real_bounds {c q : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    TauCeti.qPochhammer c q N * (1 - c * q ^ N / (1 - q)) ≤ TauCeti.qPochhammerInf c q ∧
      TauCeti.qPochhammerInf c q ≤ TauCeti.qPochhammer c q N := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have htend := TauCeti.tendsto_qPochhammer hqn (c * q ^ N)
  have hu0 : 0 ≤ c * q ^ N := mul_nonneg hc0 (pow_nonneg hq0 N)
  have hu1 : c * q ^ N ≤ 1 := mul_le_one_of_nonneg_of_le_one hc0 hc1.le (pow_le_one₀ hq0 hq1.le)
  have hN0 : 0 ≤ TauCeti.qPochhammer c q N := (TauCeti.qPochhammer_pos hc1 hq0 hq1.le N).le
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hqn c N]
  exact ⟨mul_le_mul_of_nonneg_left (ge_of_tendsto htend (Filter.Eventually.of_forall fun m ↦
    one_sub_div_le_qPochhammer hu0 hu1 hq0 hq1 m)) hN0, mul_le_of_le_one_right hN0
    (le_of_tendsto htend (Filter.Eventually.of_forall fun m ↦
      qPochhammer_real_le_one hu0 hu1 hq0 hq1.le m))⟩

private lemma qPochhammerInf_ofReal (c : ℝ) {q : ℝ} (hq : ‖q‖ < 1) :
    ((TauCeti.qPochhammerInf c q : ℝ) : ℂ) = TauCeti.qPochhammerInf (c : ℂ) (q : ℂ) := by
  have hqc : ‖(q : ℂ)‖ < 1 := by simpa only [Complex.norm_real] using hq
  exact tendsto_nhds_unique
    ((Complex.continuous_ofReal.continuousAt.tendsto).comp (TauCeti.tendsto_qPochhammer hq c))
    ((TauCeti.tendsto_qPochhammer hqc (c : ℂ)).congr fun m ↦
      (TauCeti.map_qPochhammer Complex.ofRealHom c q m).symm)

/-! ### Section 7.1–7.2 counterexamples for Theorems 5–7 and Lemma 2 -/

/-- Counterexample to Theorem 5 (`main.tex:684–690`) at
$a_n = \mathbf{1}_{n = -1}$, $f(u) = u^{-1}$, $x = 1$, $y = 3/4$, $z = 1$, $q = 1/2$:
the bilateral generalized Lambert series reduces to a single convergent term while the dilated
right-hand series diverges as $q^k x z \to 0$. -/
theorem discrepancy_bilateral_gls :
    (let a : ℤ → ℂ := fun n ↦ if n = -1 then 1 else 0
    let f : ℂ → ℂ := fun u ↦ u⁻¹
    let x : ℂ := 1
    let y : ℂ := 3 / 4
    let z : ℂ := 1
    let q : ℂ := 1 / 2
    (∀ u : ℂ, u ≠ 0 → HasSum (fun n : ℤ ↦ a n * u ^ n) (f u)) ∧
      q ≠ 0 ∧ ‖q‖ < 1 ∧ x ≠ y ∧ ‖y‖ < ‖x‖ ∧ (∀ k : ℕ, q ^ k * x * z ≠ 0) ∧
      Summable (fun n : ℤ ↦ a n * (x ^ (n + 1) / (x - q ^ n * y)) * z ^ n) ∧
      ¬ Summable (fun k : ℕ ↦ (y / x) ^ k * f (q ^ k * x * z))) := by
  intro a f x y z q
  refine ⟨fun u _ ↦ hasSum_inv_single u, by norm_num [q], by norm_num [q], by norm_num [x, y],
    by norm_num [x, y], fun k ↦ by simp [q, x, z],
    (hasSum_single (-1 : ℤ) (fun n hn ↦ by simp [a, hn])).summable,
    not_summable_of_one_le_norm fun k ↦ ?_⟩
  rw [show (y / x) ^ k * f (q ^ k * x * z) = ((3 / 2 : ℂ) ^ k) by
    simp only [x, y, z, q, f, div_one, mul_one]; rw [← inv_pow, ← mul_pow]; norm_num, norm_pow]
  exact one_le_pow₀ (by norm_num)

/-- Counterexample to Lemma 2 (`main.tex:697–712`) at
$n = 1$, $q = 1/4$, $x = 1/3$, $a = 4/5$, $b = 1/10$:
applying $\mathbf{M}_q$ produces prefactor $q / b = 5/2$ rather than $q x = 1/12$. -/
theorem discrepancy_lemma2 :
    (let q : ℂ := 1 / 4
    let x : ℂ := 1 / 3
    let a : ℂ := 4 / 5
    let b : ℂ := 1 / 10
    x ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ q ≠ 0 ∧ ‖q‖ < 1 ∧ max ‖x‖ ‖b / (a * x)‖ < 1 ∧
      (qDilation q)^[1]
        (fun u ↦
          TauCeti.qPochhammerInf (a * u) q * TauCeti.qPochhammerInf (q / (a * u)) q /
            (TauCeti.qPochhammerInf u q * TauCeti.qPochhammerInf (b / (a * u)) q)) x ≠
      q ^ 1 * x ^ 1 *
        (TauCeti.qPochhammer x q 1 / TauCeti.qPochhammer (q * a * x / b) q 1) *
        (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (q / (a * x)) q /
          (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (b / (a * x)) q))) := by
  intro q x a b
  have ⟨hq0, hq1, hx0, ha0⟩ : q ≠ 0 ∧ ‖q‖ < 1 ∧ x ≠ 0 ∧ a ≠ 0 := by norm_num [q, x, a]
  refine ⟨hx0, ha0, by norm_num [b], hq0, hq1, by norm_num [x, a, b], ?_⟩
  have hnz (u : ℂ) (hu : ‖u‖ < 1) := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hu
  have h_ax := hnz (a * x) (by norm_num [a, x])
  have h_qax := hnz (q / (a * x)) (by norm_num [q, a, x])
  have h_x := hnz x (by norm_num [x]); have h_bax := hnz (b / (a * x)) (by norm_num [b, a, x])
  have hs1 : TauCeti.qPochhammerInf (a * (q * x)) q =
      TauCeti.qPochhammerInf (a * x) q / (1 - a * x) := eq_div_of_mul_eq (by norm_num [a, x]) (by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq1 (a * x), mul_comm (1 - a * x),
      show a * x * q = a * (q * x) by ring])
  have hs2 : TauCeti.qPochhammerInf (q / (a * (q * x))) q =
      (1 - 1 / (a * x)) * TauCeti.qPochhammerInf (q / (a * x)) q := by
    rw [show q / (a * (q * x)) = 1 / (a * x) by field_simp [hq0, ha0, hx0],
      TauCeti.qPochhammerInf_eq_mul_shift hq1 (1 / (a * x)),
      show 1 / (a * x) * q = q / (a * x) by ring]
  have hs3 : TauCeti.qPochhammerInf (q * x) q = TauCeti.qPochhammerInf x q / (1 - x) :=
    eq_div_of_mul_eq (by norm_num [x]) (by
      rw [TauCeti.qPochhammerInf_eq_mul_shift hq1 x, mul_comm (1 - x), mul_comm x q])
  have hs4 : TauCeti.qPochhammerInf (b / (a * (q * x))) q =
      (1 - b / (a * (q * x))) * TauCeti.qPochhammerInf (b / (a * x)) q := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq1 (b / (a * (q * x))),
      show b / (a * (q * x)) * q = b / (a * x) by field_simp [hq0, ha0, hx0]]
  rw [iterate_qDilation, pow_one, hs1, hs2, hs3, hs4]; intro heq
  have hlhs_eq : (TauCeti.qPochhammerInf (a * x) q / (1 - a * x)) *
        ((1 - 1 / (a * x)) * TauCeti.qPochhammerInf (q / (a * x)) q) /
      ((TauCeti.qPochhammerInf x q / (1 - x)) *
        ((1 - b / (a * (q * x))) * TauCeti.qPochhammerInf (b / (a * x)) q)) =
      (q / b) * (TauCeti.qPochhammer x q 1 / TauCeti.qPochhammer (q * a * x / b) q 1) *
        (TauCeti.qPochhammerInf (a * x) q * TauCeti.qPochhammerInf (q / (a * x)) q /
          (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (b / (a * x)) q)) := by
    rw [TauCeti.qPochhammer_one, TauCeti.qPochhammer_one]
    field_simp [show 1 - a * x ≠ 0 by norm_num [a, x], show 1 - x ≠ 0 by norm_num [x],
      show 1 - b / (a * (q * x)) ≠ 0 by norm_num [b, a, q, x], h_ax, h_qax, h_x, h_bax,
      hq0, ha0, show b ≠ 0 by norm_num [b], hx0]; norm_num [q, x, a, b]
  have hpref := mul_right_cancel₀ (div_ne_zero (mul_ne_zero h_ax h_qax) (mul_ne_zero h_x h_bax))
    (hlhs_eq.symm.trans heq)
  have hqb := mul_right_cancel₀
    (by rw [TauCeti.qPochhammer_one, TauCeti.qPochhammer_one]; norm_num [x, q, a, b]) hpref
  norm_num [q, b, x] at hqb

/-- Counterexample to Theorem 6 (`main.tex:780–785`) at
$a_n = \mathbf{1}_{n = -1}$, $f(u) = u^{-1}$, $q = 1/2$, $x = z = t = 1$, $y = w = 3/4$:
the bilateral Lambert–Mehler series reduces to a single convergent term while even the $l = 0$
row of the dilated right-hand series diverges. -/
theorem discrepancy_bilateral_mehler :
    (let a : ℤ → ℂ := fun n ↦ if n = -1 then 1 else 0
    let f : ℂ → ℂ := fun u ↦ u⁻¹
    let q : ℂ := 1 / 2
    let x : ℂ := 1
    let z : ℂ := 1
    let y : ℂ := 3 / 4
    let w : ℂ := 3 / 4
    let t : ℂ := 1
    (∀ u : ℂ, u ≠ 0 → HasSum (fun n : ℤ ↦ a n * u ^ n) (f u)) ∧
      q ≠ 0 ∧ ‖q‖ < 1 ∧ x ≠ y ∧ z ≠ w ∧ ‖y‖ < ‖x‖ ∧ ‖w‖ < ‖z‖ ∧
      Summable (fun n : ℤ ↦
        a n * (x ^ (n + 1) / (x - q ^ n * y)) * (z ^ (n + 1) / (z - q ^ n * w)) * t ^ n) ∧
      ¬ Summable (fun k : ℕ ↦ (w / z) ^ k * (y / x) ^ 0 * f (q ^ (k + 0) * t * x * z))) := by
  intro a f q x z y w t
  refine ⟨fun u _ ↦ hasSum_inv_single u, by norm_num [q], by norm_num [q], by norm_num [x, y],
    by norm_num [z, w], by norm_num [x, y], by norm_num [z, w],
    (hasSum_single (-1 : ℤ) (fun n hn ↦ by simp [a, hn])).summable,
    not_summable_of_one_le_norm fun k ↦ ?_⟩
  rw [show (w / z) ^ k * (y / x) ^ 0 * f (q ^ (k + 0) * t * x * z) = ((3 / 2 : ℂ) ^ k) by
    simp only [w, z, y, x, q, t, f, div_one, pow_zero, mul_one, add_zero]
    rw [← inv_pow, ← mul_pow]; norm_num, norm_pow]
  exact one_le_pow₀ (by norm_num)

/-- Counterexample to Theorem 7 (`main.tex:831–836`) at
$a_n = b_n = \mathbf{1}_{n = -1}$, $f(u) = g(u) = u^{-1}$, $q = 1/2$, $x = t = s = 1$, $y = 3/4$:
the bilateral Lambert–Rogers double series converges (having only the $(-1, -1)$ term nonzero)
while the dilated right-hand series diverges with $k$-th term $3^k$. -/
theorem discrepancy_bilateral_rogers :
    (let a : ℤ → ℂ := fun n ↦ if n = -1 then 1 else 0
    let b : ℤ → ℂ := fun n ↦ if n = -1 then 1 else 0
    let f : ℂ → ℂ := fun u ↦ u⁻¹
    let g : ℂ → ℂ := fun u ↦ u⁻¹
    let q : ℂ := 1 / 2
    let x : ℂ := 1
    let y : ℂ := 3 / 4
    let t : ℂ := 1
    let s : ℂ := 1
    (∀ u : ℂ, u ≠ 0 → HasSum (fun n : ℤ ↦ a n * u ^ n) (f u)) ∧
      (∀ u : ℂ, u ≠ 0 → HasSum (fun n : ℤ ↦ b n * u ^ n) (g u)) ∧
      q ≠ 0 ∧ ‖q‖ < 1 ∧ x ≠ y ∧ ‖y‖ < ‖x‖ ∧
      (∀ k : ℕ, q ^ k * t * x ≠ 0 ∧ q ^ k * s * x ≠ 0) ∧
      Summable (Function.uncurry fun n m : ℤ ↦
        a n * b m * (x ^ (n + m + 1) / (x - q ^ (n + m) * y)) * t ^ n * s ^ m) ∧
      (∀ n : ℤ, Summable fun m : ℤ ↦
        a n * b m * (x ^ (n + m + 1) / (x - q ^ (n + m) * y)) * t ^ n * s ^ m) ∧
      Summable (fun n : ℤ ↦ ∑' m : ℤ,
        a n * b m * (x ^ (n + m + 1) / (x - q ^ (n + m) * y)) * t ^ n * s ^ m) ∧
      ¬ Summable (fun k : ℕ ↦ (y / x) ^ k * f (q ^ k * t * x) * g (q ^ k * s * x))) := by
  intro a b f g q x y t s
  refine ⟨fun u _ ↦ hasSum_inv_single u, fun u _ ↦ hasSum_inv_single u, by norm_num [q],
    by norm_num [q], by norm_num [x, y], by norm_num [x, y],
    fun k ↦ ⟨by simp [q, t, x], by simp [q, s, x]⟩,
    (hasSum_single ((-1 : ℤ), (-1 : ℤ)) fun ⟨n, m⟩ hp ↦ by
      by_cases hn : n = -1 <;> simp_all [Function.uncurry, a, b, Prod.ext_iff]).summable,
    fun n ↦ (hasSum_single (-1 : ℤ) fun m hm ↦ by simp [b, hm]).summable,
    (hasSum_single (-1 : ℤ) fun n hn ↦ by simp [a, hn]).summable,
    not_summable_of_one_le_norm fun k ↦ ?_⟩
  rw [show (y / x) ^ k * f (q ^ k * t * x) * g (q ^ k * s * x) = ((3 : ℂ) ^ k) by
    simp only [y, x, q, t, s, f, g, div_one, mul_one]; rw [← inv_pow, mul_assoc, ← mul_pow,
      ← mul_pow]; norm_num, norm_pow]
  exact one_le_pow₀ (by norm_num)

/-! ### Private real `₁ψ₁` and basic hypergeometric helpers -/

private noncomputable def psi11RealVal : ℝ :=
  TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 4) ^ 3 * TauCeti.qPochhammerInf (1 / 4 : ℝ) (1 / 4) /
    (TauCeti.qPochhammerInf (3 / 4 : ℝ) (1 / 4) * TauCeti.qPochhammerInf (1 / 3 : ℝ) (1 / 4) *
      TauCeti.qPochhammerInf (3 / 8 : ℝ) (1 / 4) * TauCeti.qPochhammerInf (2 / 3 : ℝ) (1 / 4))

private lemma psi11_three_quarters_eq_real :
    QCalculus.psi11 (2 / 3 : ℂ) (1 / 3) (1 / 4) (3 / 4) = ((psi11RealVal : ℝ) : ℂ) := by
  have hq1 : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  rw [QCalculus.psi11_ramanujan (by norm_num) hq1 (by norm_num) (by norm_num) (by norm_num)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num)),
    show (1 / 4 : ℂ) / ((2 / 3 : ℂ) * (3 / 4)) = ↑(1 / 2 : ℝ) by norm_num,
    show (1 / 3 : ℂ) / ((2 / 3 : ℂ) * (3 / 4)) = ↑(2 / 3 : ℝ) by norm_num,
    show (1 / 4 : ℂ) / (2 / 3) = ↑(3 / 8 : ℝ) by norm_num,
    show (2 / 3 : ℂ) * (3 / 4) = ↑(1 / 2 : ℝ) by norm_num,
    show (1 / 3 : ℂ) / (2 / 3) = ↑(1 / 2 : ℝ) by norm_num,
    show (1 / 4 : ℂ) = ↑(1 / 4 : ℝ) by norm_num, show (3 / 4 : ℂ) = ↑(3 / 4 : ℝ) by norm_num,
    show (1 / 3 : ℂ) = ↑(1 / 3 : ℝ) by norm_num]
  simp only [← qPochhammerInf_ofReal _ (by norm_num : ‖(1 / 4 : ℝ)‖ < 1), psi11RealVal]
  push_cast; ring

private lemma qPochhammer_four (c q : ℝ) :
    TauCeti.qPochhammer c q 4 = (1 - c) * (1 - c * q) * (1 - c * q ^ 2) * (1 - c * q ^ 3) := by
  simp only [TauCeti.qPochhammer_def, Finset.prod_range_succ, Finset.range_zero,
    Finset.prod_empty, one_mul, pow_zero, mul_one, pow_one]

private lemma psi11RealVal_bounds :
    (3079 / 1000 : ℝ) ≤ psi11RealVal ∧ psi11RealVal ≤ 3143 / 1000 := by
  let p (c : ℝ) := TauCeti.qPochhammerInf c (1 / 4)
  have bnd (c : ℝ) (h0 : 0 ≤ c) (h1 : c < 1) :=
    qPochhammerInf_real_bounds h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) 4
  have b12 := bnd (1 / 2) (by norm_num) (by norm_num)
  have b14 := bnd (1 / 4) (by norm_num) (by norm_num)
  have b34 := bnd (3 / 4) (by norm_num) (by norm_num)
  have b13 := bnd (1 / 3) (by norm_num) (by norm_num)
  have b38 := bnd (3 / 8) (by norm_num) (by norm_num)
  have b23 := bnd (2 / 3) (by norm_num) (by norm_num)
  rw [qPochhammer_four] at b12 b14 b34 b13 b38 b23; norm_num at b12 b14 b34 b13 b38 b23
  have hd0 : 0 < p (3 / 4) * p (1 / 3) * p (3 / 8) * p (2 / 3) :=
    mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  rw [show psi11RealVal = p (1 / 2) ^ 3 * p (1 / 4) / (p (3 / 4) * p (1 / 3) * p (3 / 8) *
    p (2 / 3)) from rfl, le_div_iff₀ hd0, div_le_iff₀ hd0]
  have hd_le := mul_le_mul (mul_le_mul (mul_le_mul b34.2 b13.2 (by linarith) (by norm_num)) b38.2
    (by linarith) (by norm_num)) b23.2 (by linarith) (by norm_num)
  have hd_ge := mul_le_mul (mul_le_mul (mul_le_mul b34.1 b13.1 (by norm_num) (by linarith)) b38.1
    (by norm_num) (mul_nonneg (by linarith) (by linarith))) b23.1 (by norm_num)
    (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  have hn_ge := mul_le_mul (pow_le_pow_left₀ (by norm_num) b12.1 3) b14.1 (by norm_num)
    (pow_nonneg (by linarith) 3)
  have hn_le := mul_le_mul (pow_le_pow_left₀ (by linarith) b12.2 3) b14.2 (by linarith)
    (by positivity)
  norm_num at hd_le hd_ge hn_ge hn_le; exact ⟨by linarith, by linarith⟩

private lemma psi11Ratio_ofReal (a b q : ℝ) (n : ℤ) :
    ((QCalculus.psi11Ratio a b q n : ℝ) : ℂ) =
      QCalculus.psi11Ratio (a : ℂ) (b : ℂ) (q : ℂ) n := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, QCalculus.psi11Ratio_ofNat, QCalculus.psi11Ratio_ofNat]
    simp only [TauCeti.qPochhammer_def]; push_cast; rfl
  | negSucc m => rw [QCalculus.psi11Ratio_negSucc, QCalculus.psi11Ratio_negSucc]; push_cast; rfl

private lemma psi11Ratio_negSucc_eq_pos_div (m : ℕ) :
    QCalculus.psi11Ratio (2 / 3 : ℝ) (1 / 3) (1 / 4) (Int.negSucc m) =
      (∏ j ∈ Finset.range (m + 1), (1 / 3 - (1 / 4 : ℝ) ^ (j + 1))) /
        (∏ j ∈ Finset.range (m + 1), (2 / 3 - (1 / 4 : ℝ) ^ (j + 1))) := by
  rw [QCalculus.psi11Ratio_negSucc]
  have hf (x : ℝ) : (∏ j ∈ Finset.range (m + 1), ((1 / 4 : ℝ) ^ (j + 1) - x)) =
      (-1 : ℝ) ^ (m + 1) * ∏ j ∈ Finset.range (m + 1), (x - (1 / 4 : ℝ) ^ (j + 1)) := by
    rw [show (-1 : ℝ) ^ (m + 1) = ∏ _j ∈ Finset.range (m + 1), (-1 : ℝ) by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  rw [hf (1 / 3), hf (2 / 3), mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]

private lemma psi11Ratio_pos (n : ℤ) :
    0 < QCalculus.psi11Ratio (2 / 3 : ℝ) (1 / 3) (1 / 4) n := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, QCalculus.psi11Ratio_ofNat]
    exact div_pos (TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) m)
      (TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) m)
  | negSucc m =>
    rw [psi11Ratio_negSucc_eq_pos_div]
    refine div_pos (Finset.prod_pos fun j _ ↦ ?_) (Finset.prod_pos fun j _ ↦ ?_) <;>
    · have hle : (1 / 4 : ℝ) ^ (j + 1) ≤ 1 / 4 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero j)
      linarith

private lemma qPochhammer_mono_left {c₁ c₂ : ℝ} (hc1 : 0 ≤ c₂) (hc12 : c₂ ≤ c₁) (hc2 : c₁ ≤ 1)
    (m : ℕ) : TauCeti.qPochhammer c₁ (1 / 4 : ℝ) m ≤ TauCeti.qPochhammer c₂ (1 / 4 : ℝ) m := by
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def]
  refine Finset.prod_le_prod₀ (fun k _ ↦ ?_) (fun k _ ↦ by gcongr)
  have hpow : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k]

private lemma psi11Ratio_succ_le_half (m : ℕ) :
    QCalculus.psi11Ratio (2 / 3 : ℝ) (1 / 3) (1 / 4) ((m + 1 : ℕ) : ℤ) ≤ 1 / 2 := by
  rw [QCalculus.psi11Ratio_ofNat, TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ_left]
  have hpos := TauCeti.qPochhammer_pos (a := (1 / 3 : ℝ) * (1 / 4)) (q := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) m
  have hle := qPochhammer_mono_left (c₁ := (2 / 3 : ℝ) * (1 / 4)) (c₂ := (1 / 3 : ℝ) * (1 / 4))
    (by norm_num) (by norm_num) (by norm_num) m
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private lemma psi11Ratio_add_two_le (m : ℕ) :
    QCalculus.psi11Ratio (2 / 3 : ℝ) (1 / 3) (1 / 4) ((m + 2 : ℕ) : ℤ) ≤ 5 / 11 := by
  rw [QCalculus.psi11Ratio_ofNat, TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ_left,
    TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ_left]
  have hpos := TauCeti.qPochhammer_pos (a := (1 / 3 : ℝ) * (1 / 4) * (1 / 4)) (q := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) m
  have hle := qPochhammer_mono_left (c₁ := (2 / 3 : ℝ) * (1 / 4) * (1 / 4))
    (c₂ := (1 / 3 : ℝ) * (1 / 4) * (1 / 4)) (by norm_num) (by norm_num) (by norm_num) m
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private lemma psi11Ratio_neg_add_one_le (m : ℕ) :
    QCalculus.psi11Ratio (2 / 3 : ℝ) (1 / 3) (1 / 4) (-(m + 1 : ℤ)) ≤
      (1 / 5 : ℝ) * (1 / 2) ^ m := by
  rw [show (-(m + 1 : ℤ)) = Int.negSucc m from rfl, psi11Ratio_negSucc_eq_pos_div,
    Finset.prod_range_succ', Finset.prod_range_succ']
  let A := ∏ j ∈ Finset.range m, (1 / 3 - (1 / 4 : ℝ) ^ (j + 1 + 1))
  let B := ∏ j ∈ Finset.range m, (2 / 3 - (1 / 4 : ℝ) ^ (j + 1 + 1))
  have hprod : A / B ≤ (1 / 2 : ℝ) ^ m := by
    rw [← Finset.prod_div_distrib,
      show (1 / 2 : ℝ) ^ m = ∏ _j ∈ Finset.range m, (1 / 2 : ℝ) by simp]
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_) <;>
    · have h1 : (1 / 4 : ℝ) ^ (j + 1 + 1) ≤ 1 / 4 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
      have h0 : 0 < (1 / 4 : ℝ) ^ (j + 1 + 1) := by positivity
      first | exact div_nonneg (by linarith) (by linarith) |
        exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [show A * (1 / 3 - (1 / 4 : ℝ) ^ (0 + 1)) /
    (B * (2 / 3 - (1 / 4 : ℝ) ^ (0 + 1))) = (1 / 5 : ℝ) * (A / B) by norm_num; ring]; gcongr

private lemma summable_psi11_real_term :
    Summable fun n : ℤ ↦ QCalculus.psi11Ratio (2 / 3 : ℝ) (1 / 3) (1 / 4) n * (3 / 4 : ℝ) ^ n := by
  have hc := QCalculus.summable_norm_ramanujan_psi11 (a := (2 / 3 : ℂ)) (b := 1 / 3) (q := 1 / 4)
    (z := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by norm_num) (by norm_num))
  exact (hc.congr fun n ↦ by
    rw [← Complex.norm_real]; congr 1
    rw [Complex.ofReal_mul, psi11Ratio_ofReal]; push_cast; rfl).of_norm

private lemma one_sub_quarter_zpow_eighth_cases (n : ℤ) :
    (1 - (1 / 4 : ℝ) ^ n * (1 / 8) ≠ 0) ∧ (1 / 2 : ℝ) ≤ |1 - (1 / 4 : ℝ) ^ n * (1 / 8)| ∧
      (0 ≤ n → 7 / 8 ≤ 1 - (1 / 4 : ℝ) ^ n * (1 / 8)) ∧
      (1 ≤ n → 31 / 32 ≤ 1 - (1 / 4 : ℝ) ^ n * (1 / 8)) ∧
      (n ≤ -2 → 1 - (1 / 4 : ℝ) ^ n * (1 / 8) ≤ -1) := by
  rcases Int.lt_trichotomy n (-1) with hlt | rfl | hgt
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m + 2 : ℤ) :=
      ⟨(-n - 2).toNat, by have := Int.toNat_of_nonneg (by omega : 0 ≤ -n - 2); omega⟩
    have hpow : (1 / 4 : ℝ) ^ (-(m + 2 : ℤ)) = (4 : ℝ) ^ (m + 2) := by
      rw [show (-(m + 2 : ℤ)) = -((m + 2 : ℕ) : ℤ) by omega, one_div_zpow_neg]
    have hge16 : (16 : ℝ) ≤ (4 : ℝ) ^ (m + 2) := by
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega : 2 ≤ m + 2),
        show (4 : ℝ) ^ 2 = 16 by norm_num]
    have hle : 1 - (1 / 4 : ℝ) ^ (-(m + 2 : ℤ)) * (1 / 8) ≤ -1 := by rw [hpow]; linarith
    exact ⟨by linarith, by rw [abs_of_neg (by linarith)]; linarith,
      by omega, by omega, fun _ ↦ hle⟩
  · norm_num
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, by omega⟩
    have hpow1 : (1 / 4 : ℝ) ^ (m : ℤ) ≤ 1 := by
      rw [zpow_natCast]; exact pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨by linarith, by rw [abs_of_pos (by linarith)]; linarith, fun _ ↦ by linarith,
      fun hm1 ↦ ?_, by omega⟩
    have hpow4 : (1 / 4 : ℝ) ^ (m : ℤ) ≤ 1 / 4 := by
      rw [zpow_natCast]; exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith

private lemma abs_inv_one_sub_quarter_zpow_eighth_le (n : ℤ) :
    |1 / (1 - (1 / 4 : ℝ) ^ n * (1 / 8))| ≤ 2 := by
  rw [one_div, abs_inv]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith [(one_sub_quarter_zpow_eighth_cases n).2.1])

private lemma inv_one_sub_quarter_zpow_eighth_le {n : ℤ} (hn : 0 ≤ n) :
    1 / (1 - (1 / 4 : ℝ) ^ n * (1 / 8)) ≤ 8 / 7 := by
  rw [one_div]; exact inv_le_of_inv_le₀ (by norm_num)
    (by linarith [(one_sub_quarter_zpow_eighth_cases n).2.2.1 hn])

private lemma qPochhammer_three_eighths_ge_half (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 3 / 8) (m : ℕ) :
    (1 / 2 : ℝ) ≤ TauCeti.qPochhammer c (1 / 4 : ℝ) m := by
  have h := one_sub_div_le_qPochhammer (u := c) (q := 1 / 4) hc0 (by linarith) (by norm_num)
    (by norm_num) m; norm_num at h; linarith

private lemma qPoch_div_le_two {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv38 : v ≤ 3 / 8) (m : ℕ) :
    TauCeti.qPochhammer u (1 / 4) m / TauCeti.qPochhammer v (1 / 4) m ≤ 2 :=
  (div_le_iff₀ (by linarith [qPochhammer_three_eighths_ge_half v hv0 hv38 m])).mpr
    (by linarith [qPochhammer_real_le_one (q := 1 / 4) hu0 hu1 (by norm_num) (by norm_num) m,
      qPochhammer_three_eighths_ge_half v hv0 hv38 m])

private lemma psi11Ratio_consts_ofReal (n : ℤ) :
    ((QCalculus.psi11Ratio (2 / 3 : ℝ) (1 / 3) (1 / 4) n : ℝ) : ℂ) =
      QCalculus.psi11Ratio (2 / 3 : ℂ) (1 / 3) (1 / 4) n := by
  simpa using psi11Ratio_ofReal (2 / 3) (1 / 3) (1 / 4) n

private lemma psi11Ratio_neg_one :
    QCalculus.psi11Ratio (2 / 3 : ℝ) (1 / 3) (1 / 4) (-1) = 1 / 5 := by
  rw [show (-1 : ℤ) = Int.negSucc 0 from rfl, QCalculus.psi11Ratio_negSucc]
  simp [Finset.range_one]; norm_num

private lemma psi11Ratio_neg_two :
    QCalculus.psi11Ratio (2 / 3 : ℝ) (1 / 3) (1 / 4) (-2) = 13 / 145 := by
  rw [show (-2 : ℤ) = Int.negSucc 1 from rfl, QCalculus.psi11Ratio_negSucc]
  simp [Finset.prod_range_succ]; norm_num

private noncomputable def uReal (n : ℤ) : ℝ :=
  QCalculus.psi11Ratio (2 / 3 : ℝ) (1 / 3) (1 / 4) n * (3 / 4 : ℝ) ^ n

private lemma uReal_pos (n : ℤ) : 0 < uReal n := mul_pos (psi11Ratio_pos n) (by positivity)
private lemma uReal_zero : uReal 0 = 1 := by simp [uReal]
private lemma uReal_neg_one : uReal (-1) = 4 / 15 := by
  simp only [uReal, psi11Ratio_neg_one]; norm_num
private lemma uReal_neg_two : uReal (-2) = 208 / 1305 := by
  simp only [uReal, psi11Ratio_neg_two]; norm_num

private lemma uReal_succ_le (m : ℕ) :
    uReal ((m + 1 : ℕ) : ℤ) ≤ (1 / 2 : ℝ) * (3 / 4) ^ (m + 1) := by
  dsimp only [uReal]; rw [zpow_natCast]
  exact mul_le_mul_of_nonneg_right (psi11Ratio_succ_le_half m) (by positivity)

private lemma uReal_add_two_le (m : ℕ) :
    uReal ((m + 2 : ℕ) : ℤ) ≤ (5 / 11 : ℝ) * (3 / 4) ^ (m + 2) := by
  dsimp only [uReal]; rw [zpow_natCast]
  exact mul_le_mul_of_nonneg_right (psi11Ratio_add_two_le m) (by positivity)

private lemma uReal_neg_add_two_le (j : ℕ) : uReal (-(j + 2 : ℤ)) ≤ (8 / 45 : ℝ) * (2 / 3) ^ j := by
  dsimp only [uReal]
  have hpsi := (show (-(j + 2 : ℤ)) = -((j + 1 : ℕ) + 1 : ℤ) by omega) ▸
    psi11Ratio_neg_add_one_le (j + 1)
  rw [show (3 / 4 : ℝ) ^ (-(j + 2 : ℤ)) = (4 / 3 : ℝ) ^ (j + 2) by
    rw [zpow_neg, show (j + 2 : ℤ) = ((j + 2 : ℕ) : ℤ) by omega, zpow_natCast,
      ← inv_pow, inv_div]]
  refine (mul_le_mul_of_nonneg_right hpsi (by positivity)).trans_eq ?_
  rw [pow_succ (1 / 2 : ℝ) j, pow_succ (4 / 3 : ℝ) (j + 1), pow_succ (4 / 3 : ℝ) j,
    show (2 / 3 : ℝ) ^ j = (1 / 2 : ℝ) ^ j * (4 / 3 : ℝ) ^ j by
      rw [← mul_pow]; norm_num]; ring

private lemma uReal_nat_sum_le : ∑' n : ℕ, uReal n ≤ 239 / 100 := by
  have hu_nat : Summable fun n : ℕ ↦ uReal n := summable_int_nat summable_psi11_real_term
  have hbound := tsum_nat_add_le_geom 6 hu_nat (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1) (C := (5 / 11 : ℝ) * (3 / 4) ^ 6) fun n ↦ by
    rw [show ((n + 6 : ℕ) : ℤ) = ((n + 4 + 2 : ℕ) : ℤ) by omega]
    exact (uReal_add_two_le (n + 4)).trans_eq
      (by rw [show n + 4 + 2 = 6 + n by omega, pow_add]; ring)
  have hsum6 : ∑ i ∈ Finset.range 6, uReal i ≤ 2064 / 1000 := by
    simp only [uReal, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      zpow_natCast, QCalculus.psi11Ratio_ofNat, TauCeti.qPochhammer_def,
      Finset.prod_range_succ, Finset.prod_empty]; norm_num
  linarith

private lemma summable_uReal_mul {f : ℤ → ℝ} {C : ℝ} (hf : ∀ n : ℤ, |f n| ≤ C) :
    Summable fun n : ℤ ↦ uReal n * f n := by
  refine Summable.of_norm_bounded (summable_psi11_real_term.norm.mul_left C) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hf n) (abs_nonneg _)

private lemma basicHypergeomTerm_ofReal {r s : ℕ} (a : Fin r → ℝ) (b : Fin s → ℝ)
    (q z : ℝ) (k : ℕ) : ((QCalculus.basicHypergeomTerm a b q z k : ℝ) : ℂ) =
      QCalculus.basicHypergeomTerm (fun i ↦ (a i : ℂ)) (fun j ↦ (b j : ℂ)) q z k := by
  simp only [QCalculus.basicHypergeomTerm_def, TauCeti.qPochhammer_def, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_zpow, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one]

private lemma basicHypergeomTerm_nonneg_of_eq_succ {r s : ℕ} (hrs : r = s + 1)
    {a : Fin r → ℝ} {b : Fin s → ℝ} {q z : ℝ} (ha1 : ∀ i, a i < 1)
    (hb1 : ∀ j, b j < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz0 : 0 ≤ z) (k : ℕ) :
    0 ≤ QCalculus.basicHypergeomTerm a b q z k := by
  subst hrs
  rw [QCalculus.basicHypergeomTerm_def, show (1 : ℤ) + s - ((s + 1 : ℕ) : ℤ) = 0 by omega,
    zpow_zero, mul_one]
  refine mul_nonneg (div_nonneg (Finset.prod_nonneg fun i _ ↦
      (TauCeti.qPochhammer_pos (ha1 i) hq0 hq1 k).le)
    (mul_nonneg (by rw [TauCeti.qPochhammer_def]; exact Finset.prod_nonneg fun m _ ↦
      sub_nonneg.mpr (mul_le_one_of_nonneg_of_le_one hq0 hq1 (pow_le_one₀ hq0 hq1)))
      (Finset.prod_nonneg fun j _ ↦ (TauCeti.qPochhammer_pos (hb1 j) hq0 hq1 k).le)))
    (pow_nonneg hz0 k)

private lemma tsum_prod_int_split {F : ℤ → ℤ → ℝ} (hF : Summable (Function.uncurry F)) :
    ∑' n : ℤ, ∑' m : ℤ, F n m =
      (∑' n : ℕ, ∑' m : ℕ, F n m) + (∑' n : ℕ, ∑' k : ℕ, F n (-(k + 1 : ℤ))) +
      (∑' j : ℕ, ∑' m : ℕ, F (-(j + 1 : ℤ)) m) +
      (∑' j : ℕ, ∑' k : ℕ, F (-(j + 1 : ℤ)) (-(k + 1 : ℤ))) := by
  have h1 : Summable fun p : ℤ × ℕ ↦ F p.1 p.2 :=
    hF.comp_injective (i := fun p : ℤ × ℕ ↦ (p.1, (p.2 : ℤ))) fun _ _ h ↦
      Prod.ext (Prod.ext_iff.mp h).1 (Int.natCast_inj.mp (Prod.ext_iff.mp h).2)
  have h2 : Summable fun p : ℤ × ℕ ↦ F p.1 (-(p.2 + 1 : ℤ)) :=
    hF.comp_injective (i := fun p : ℤ × ℕ ↦ (p.1, -(p.2 + 1 : ℤ))) fun _ _ h ↦
      Prod.ext (Prod.ext_iff.mp h).1 (negSucc_inj (Prod.ext_iff.mp h).2)
  have hrow1 := (h1.hasSum.prod_fiberwise fun n ↦ (h1.prod_factor n).hasSum).summable
  have hrow2 := (h2.hasSum.prod_fiberwise fun n ↦ (h2.prod_factor n).hasSum).summable
  rw [show (fun n : ℤ ↦ ∑' m : ℤ, F n m) =
      fun n : ℤ ↦ (∑' m : ℕ, F n m) + ∑' k : ℕ, F n (-(k + 1 : ℤ)) from
    funext fun n ↦ tsum_int_split (hF.prod_factor n), hrow1.tsum_add hrow2,
    tsum_int_split hrow1, tsum_int_split hrow2]; ring

/-! ### Section 7.1–7.2 counterexamples for Corollaries 4–6 and Remark 3 -/

private lemma summable_basicHypergeomTerm_of_lt_one {r s : ℕ} (hrs : r = s + 1)
    {a : Fin r → ℂ} {b : Fin s → ℂ} {q z : ℂ} (hq1 : ‖q‖ < 1) (hz1 : ‖z‖ < 1)
    (hb1 : ∀ j, ‖b j‖ < 1) : Summable (QCalculus.basicHypergeomTerm a b q z) := by
  refine QCalculus.summable_basicHypergeomTerm_of_eq_succ hrs a (b := b) hq1 hz1 fun j k h ↦ ?_
  have hnorm : ‖b j * q ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hq1.le)) (hb1 j)
  change b j * q ^ k = 1 at h; rw [h, norm_one] at hnorm; exact lt_irrefl _ hnorm

private lemma one_le_tsum_basicHypergeomTerm {r s : ℕ} (hrs : r = s + 1) {a : Fin r → ℝ}
    {b : Fin s → ℝ} {q z : ℝ} (hs : Summable (QCalculus.basicHypergeomTerm a b q z))
    (ha1 : ∀ i, a i < 1) (hb1 : ∀ j, b j < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hz0 : 0 ≤ z) :
    1 ≤ ∑' k : ℕ, QCalculus.basicHypergeomTerm a b q z k := by
  simpa [Finset.sum_range_one, QCalculus.basicHypergeomTerm_zero] using
    tsum_nat_ge_sum_range_of_nonneg 1 hs fun k ↦
      basicHypergeomTerm_nonneg_of_eq_succ hrs ha1 hb1 hq0 hq1 hz0 k

/-- Counterexample to Corollary 4 (`main.tex:717–727`) at
$q = 1/4, a = 2/3, b = 1/3, x = 1, z = 3/4, y = 1/8$:
all convergence and nonvanishing hypotheses hold, yet the bilateral series evaluates strictly below
$3.05$ while the right-hand product exceeds $3.07$. -/
theorem discrepancy_coro_RL :
    (let q : ℂ := 1 / 4
    let a : ℂ := 2 / 3
    let b : ℂ := 1 / 3
    let x : ℂ := 1
    let z : ℂ := 3 / 4
    let y : ℂ := 1 / 8
    q ≠ 0 ∧ ‖q‖ < 1 ∧ x ≠ y ∧ ‖y‖ < ‖x‖ ∧ ‖b / a‖ < ‖x * z‖ ∧ ‖x * z‖ < 1 ∧
      ‖q * y‖ < 1 ∧ TauCeti.qPochhammerInf b q ≠ 0 ∧ TauCeti.qPochhammerInf (q / a) q ≠ 0 ∧
      Summable (fun n : ℤ ↦
        QCalculus.psi11Ratio a b q n * (x ^ (n + 1) / (x - q ^ n * y)) * z ^ n) ∧
      Summable (QCalculus.basicHypergeomTerm ![x * z, q] ![q * a * z * x / b] q (q * y)) ∧
      bilateralGenLambert (QCalculus.psi11Ratio a b q) x y z q ≠
        QCalculus.psi11 a b q (z * x) *
          QCalculus.phi21 (x * z) q (q * a * z * x / b) q (q * y)) := by
  intro q a b x z y
  have hq1 : ‖q‖ < 1 := by norm_num [q]
  let gReal : ℤ → ℝ := fun n ↦ uReal n * (1 / (1 - (1 / 4 : ℝ) ^ n * (1 / 8)))
  have hgReal_sum : Summable gReal := summable_uReal_mul (C := 2) fun n ↦ by
    simpa [abs_one] using abs_inv_one_sub_quarter_zpow_eighth_le n
  have hLHS_cast : (fun n : ℤ ↦ QCalculus.psi11Ratio a b q n * (x ^ (n + 1) / (x - q ^ n * y)) *
      z ^ n) = fun n : ℤ ↦ ((gReal n : ℝ) : ℂ) := by
    ext n; dsimp only [gReal, uReal, a, b, q, x, y, z]
    rw [← psi11Ratio_consts_ofReal]; push_cast; simp only [one_zpow]; ring
  let phiTermR : ℕ → ℝ := QCalculus.basicHypergeomTerm ![3 / 4, 1 / 4] ![3 / 8] (1 / 4) (1 / 32)
  have hphiR_cast : QCalculus.basicHypergeomTerm ![x * z, q] ![q * a * z * x / b] q (q * y) =
      fun k : ℕ ↦ ((phiTermR k : ℝ) : ℂ) := by
    ext k; dsimp only [phiTermR]; rw [basicHypergeomTerm_ofReal]; congr 1
    · ext i; fin_cases i <;> norm_num [x, z, q]
    · ext j; fin_cases j; norm_num [q, a, z, x, b]
    all_goals norm_num [q, y]
  have hphi_sum : Summable
      (QCalculus.basicHypergeomTerm ![x * z, q] ![q * a * z * x / b] q (q * y)) :=
    summable_basicHypergeomTerm_of_lt_one rfl hq1 (by norm_num [q, y]) fun j ↦ by
      fin_cases j; dsimp; norm_num [q, a, z, x, b]
  have hphiR_sum : Summable phiTermR :=
    Complex.summable_ofReal.mp (by simpa only [← hphiR_cast] using hphi_sum)
  refine ⟨by norm_num [q], hq1, by norm_num [x, y], by norm_num [x, y], by norm_num [b, a, x, z],
    by norm_num [x, z], by norm_num [q, y],
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num [b] : ‖b‖ < 1),
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num [q, a] : ‖q / a‖ < 1),
    by rw [hLHS_cast]; exact Complex.ofRealCLM.summable hgReal_sum, hphi_sum, ?_⟩
  have hLHS_le : ∑' n : ℤ, gReal n ≤ 301 / 100 := by
    rw [tsum_int_split hgReal_sum]
    have hneg_tail : ∑' m : ℕ, gReal (-(m + 1 : ℤ)) ≤ 488 / 1305 := by
      rw [← (summable_int_neg hgReal_sum).sum_add_tsum_nat_add 2]
      refine (add_le_of_nonpos_right (tsum_nonpos fun m ↦ ?_)).trans_eq (by
        simp [Finset.sum_range_succ, gReal, uReal_neg_one, uReal_neg_two]; norm_num)
      have := (one_sub_quarter_zpow_eighth_cases (-(↑(m + 2) + 1 : ℤ))).2.2.2.2 (by omega)
      exact mul_nonpos_of_nonneg_of_nonpos (uReal_pos _).le
        (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
    have hnat_bound := tsum_nat_add_le_geom 6 (summable_int_nat hgReal_sum)
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
      (C := (40 / 77 : ℝ) * (3 / 4) ^ 6) fun n ↦ by
      have hu : uReal ((n + 6 : ℕ) : ℤ) ≤ (5 / 11 : ℝ) * (3 / 4) ^ 6 * (3 / 4) ^ n := by
        simpa only [show n + 4 + 2 = n + 6 by omega, show n + 6 = 6 + n by omega, pow_add,
          mul_assoc] using uReal_add_two_le (n + 4)
      have hden := inv_one_sub_quarter_zpow_eighth_le (n := ((n + 6 : ℕ) : ℤ)) (by omega)
      have h0 : 0 ≤ uReal ((n + 6 : ℕ) : ℤ) := (uReal_pos _).le; dsimp only [gReal]; nlinarith
    have hsum6 : ∑ i ∈ Finset.range 6, gReal i ≤ 223 / 100 := by
      simp only [gReal, uReal, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, zpow_natCast, QCalculus.psi11Ratio_ofNat, TauCeti.qPochhammer_def,
        Finset.prod_range_succ, Finset.prod_empty]; norm_num
    linarith
  have hRHS_ge : (3079 / 1000 : ℝ) ≤ psi11RealVal * ∑' k : ℕ, phiTermR k := by
    have h1 := one_le_tsum_basicHypergeomTerm rfl hphiR_sum (fun i ↦ by fin_cases i <;> norm_num)
      (fun j ↦ by fin_cases j; norm_num) (by norm_num) (by norm_num) (by norm_num)
    nlinarith [psi11RealVal_bounds.1]
  have hLHS_eq : bilateralGenLambert (QCalculus.psi11Ratio a b q) x y z q =
      ((∑' n : ℤ, gReal n : ℝ) : ℂ) :=
    (tsum_congr fun n ↦ congrFun hLHS_cast n).trans (Complex.ofReal_tsum gReal).symm
  rw [hLHS_eq, QCalculus.phi21_def,
    QCalculus.basicHypergeom_def, hphiR_cast, ← Complex.ofReal_tsum, show a = 2 / 3 from rfl,
    show b = 1 / 3 from rfl, show q = 1 / 4 from rfl, show z * x = 3 / 4 by norm_num [z, x],
    psi11_three_quarters_eq_real, ← Complex.ofReal_mul, ne_eq, Complex.ofReal_inj]; linarith

/-- Counterexample to Remark 3 (`main.tex:749–758`) at
$q = 1/4, a = 2/3, b = 1/3, x = 10, z = 3/40$ ($y = a / (q b) = 8$):
all convergence hypotheses hold, yet the bilateral series is strictly greater than $3$ while the
right-hand side is strictly less than $2$. -/
theorem discrepancy_remark3_product_spec :
    (let q : ℂ := 1 / 4
    let a : ℂ := 2 / 3
    let b : ℂ := 1 / 3
    let x : ℂ := 10
    let z : ℂ := 3 / 40
    let y : ℂ := a / (q * b)
    q ≠ 0 ∧ ‖q‖ < 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ b ≠ a ∧ x ≠ y ∧ ‖y‖ < ‖x‖ ∧ q * y = a / b ∧
      ‖b / a‖ < ‖x * z‖ ∧ ‖x * z‖ < 1 ∧
      TauCeti.qPochhammerInf b q ≠ 0 ∧ TauCeti.qPochhammerInf (q / a) q ≠ 0 ∧
      (∀ n : ℤ, b * x - q ^ (n - 1) * a ≠ 0) ∧
      Summable (fun n : ℤ ↦
        QCalculus.psi11Ratio a b q n * (b * x ^ (n + 1) / (b * x - q ^ (n - 1) * a)) * z ^ n) ∧
      (∑' n : ℤ,
        QCalculus.psi11Ratio a b q n * (b * x ^ (n + 1) / (b * x - q ^ (n - 1) * a)) * z ^ n) ≠
        QCalculus.psi11 a b q (x * z) * ((b - a * z * x) / (b - a))) := by
  intro q a b x z y
  have hq1 : ‖q‖ < 1 := by norm_num [q]
  have hden_pos (m : ℕ) : (2 : ℝ) ≤ 10 - (1 / 4 : ℝ) ^ (m : ℤ) * 8 := by
    rw [zpow_natCast]
    linarith [pow_le_one₀ (n := m) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]
  have hden_neg (m : ℕ) : 10 - (1 / 4 : ℝ) ^ (-(m + 1 : ℤ)) * 8 ≤ -22 ∧
      (4 : ℝ) ^ (m + 1) ≤ (1 / 4 : ℝ) ^ (-(m + 1 : ℤ)) * 8 - 10 := by
    rw [show (1 / 4 : ℝ) ^ (-(m + 1 : ℤ)) = (4 : ℝ) ^ (m + 1) by
      rw [show (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) by omega, one_div_zpow_neg]]
    have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos m)
    exact ⟨by linarith, by linarith⟩
  have hdenR_ne (n : ℤ) : 10 - (1 / 4 : ℝ) ^ n * 8 ≠ 0 := fun h ↦ by
    cases n with
    | ofNat m => rw [Int.ofNat_eq_natCast] at h; linarith [hden_pos m]
    | negSucc m => rw [Int.negSucc_eq] at h; linarith [(hden_neg m).1]
  have hden_ne : ∀ n : ℤ, b * x - q ^ (n - 1) * a ≠ 0 := fun n h ↦ hdenR_ne n (by
    apply Complex.ofReal_eq_zero.mp; push_cast
    rw [show b * x - q ^ (n - 1) * a = (1 / 3 : ℂ) * (10 - (1 / 4 : ℂ) ^ n * 8) by
      dsimp only [b, x, q, a]; rw [zpow_sub₀ (by norm_num), zpow_one]; ring] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num))
  let gReal : ℤ → ℝ := fun n ↦ uReal n * (10 / (10 - (1 / 4 : ℝ) ^ n * 8))
  have hgReal_eq (n : ℤ) : ((gReal n : ℝ) : ℂ) =
      QCalculus.psi11Ratio a b q n * (b * x ^ (n + 1) / (b * x - q ^ (n - 1) * a)) * z ^ n := by
    have hten : (10 : ℂ) ≠ 0 := by norm_num
    have hdenC : (10 : ℂ) - (1 / 4 : ℂ) ^ n * 8 ≠ 0 :=
      fun h0 ↦ hdenR_ne n (Complex.ofReal_eq_zero.mp (by push_cast; exact h0))
    dsimp only [gReal, uReal]
    rw [mul_assoc, mul_comm ((3 / 4 : ℝ) ^ n), Complex.ofReal_mul, psi11Ratio_consts_ofReal,
      mul_assoc (QCalculus.psi11Ratio _ _ _ n)]; dsimp only [a, b, q]; congr 1; push_cast
    rw [show b * x ^ (n + 1) = (1 / 3 : ℂ) * 10 * 10 ^ n by
          dsimp only [b, x]; rw [zpow_add_one₀ hten]; ring,
      show z ^ n = ((3 / 4 : ℂ) ^ n) * (10 ^ n)⁻¹ by
          dsimp only [z]; rw [show (3 / 40 : ℂ) = (3 / 4) * 10⁻¹ by norm_num, mul_zpow, inv_zpow],
      show b * x - q ^ (n - 1) * a = (1 / 3 : ℂ) * (10 - (1 / 4 : ℂ) ^ n * 8) by
          dsimp only [b, x, q, a]; rw [zpow_sub₀ (by norm_num), zpow_one]; ring]
    field_simp [hdenC, zpow_ne_zero n hten]
  have hgReal_sum : Summable gReal := summable_uReal_mul (C := 5) fun n ↦ by
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, abs_of_pos (div_pos (by norm_num) (by linarith [hden_pos m]))]
      exact (div_le_iff₀ (by linarith [hden_pos m])).mpr (by linarith [hden_pos m])
    | negSucc m =>
      rw [Int.negSucc_eq, abs_div, abs_of_pos (by norm_num),
        abs_of_neg (by linarith [(hden_neg m).1])]
      exact (div_le_iff₀ (by linarith [(hden_neg m).1])).mpr (by linarith [(hden_neg m).1])
  refine ⟨by norm_num [q], hq1, by norm_num [a], by norm_num [b], by norm_num [b, a],
    by norm_num [x, y, a, q, b], by norm_num [x, y, a, q, b], by norm_num [q, y, a, b],
    by norm_num [b, a, x, z], by norm_num [x, z],
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num [b] : ‖b‖ < 1),
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 (by norm_num [q, a] : ‖q / a‖ < 1),
    hden_ne, by
      rw [show (fun n : ℤ ↦ _) = fun n : ℤ ↦ ((gReal n : ℝ) : ℂ) from
        funext fun n ↦ (hgReal_eq n).symm]; exact Complex.ofRealCLM.summable hgReal_sum, ?_⟩
  have hLHS_ge : (3 : ℝ) ≤ ∑' n : ℤ, gReal n := by
    rw [tsum_int_split hgReal_sum]
    have hnat_ge := tsum_nat_ge_sum_range_of_nonneg 1 (summable_int_nat hgReal_sum) fun n ↦
      mul_nonneg (uReal_pos _).le (div_nonneg (by norm_num) (by linarith [hden_pos n]))
    have h0 : ∑ i ∈ Finset.range 1, gReal i = 5 := by simp [gReal, uReal_zero]; norm_num
    have hneg_ge := ge_sub_geom_of_tsum_nat_neg (g := fun m : ℕ ↦ gReal (-(m + 1 : ℤ)))
      (C := (2 / 3 : ℝ)) 0 (summable_int_neg hgReal_sum) (by norm_num : (0 : ℝ) ≤ 1 / 6)
      (by norm_num : (1 / 6 : ℝ) < 1) fun m ↦ by
      dsimp only [gReal, uReal]; have hden2 := hden_neg m
      rw [add_zero, neg_le, ← mul_neg, show (3 / 4 : ℝ) ^ (-(m + 1 : ℤ)) = (4 / 3 : ℝ) ^ (m + 1)
          by rw [zpow_neg, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega, zpow_natCast,
            ← inv_pow, inv_div],
        show -(10 / (10 - (1 / 4 : ℝ) ^ (-(m + 1 : ℤ)) * 8)) =
          10 / ((1 / 4 : ℝ) ^ (-(m + 1 : ℤ)) * 8 - 10) by rw [← div_neg, neg_sub]]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (psi11Ratio_neg_add_one_le m)
          (by positivity)) (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden2.2)
        (div_nonneg (by norm_num) (by linarith [hden2.2])) (by positivity)).trans_eq ?_
      rw [pow_succ (4 / 3 : ℝ) m, pow_succ (4 : ℝ) m, show (1 / 6 : ℝ) ^ m =
        (1 / 2 : ℝ) ^ m * (4 / 3 : ℝ) ^ m / (4 : ℝ) ^ m by rw [← mul_pow, ← div_pow]; norm_num]
      field_simp [pow_ne_zero m (by norm_num : (4 : ℝ) ≠ 0)]; ring
    simp only [Finset.range_zero, Finset.sum_empty, zero_sub] at hneg_ge; linarith
  have hRHS_le : psi11RealVal * (1 / 2) ≤ 16 / 10 := by linarith [psi11RealVal_bounds.2]
  rw [show (∑' n : ℤ, QCalculus.psi11Ratio a b q n *
      (b * x ^ (n + 1) / (b * x - q ^ (n - 1) * a)) * z ^ n) =
      ((∑' n : ℤ, gReal n : ℝ) : ℂ) from by
        rw [Complex.ofReal_tsum]; exact tsum_congr fun n ↦ (hgReal_eq n).symm,
    show a = 2 / 3 from rfl, show b = 1 / 3 from rfl, show q = 1 / 4 from rfl,
    show x * z = 3 / 4 by norm_num [x, z],
    show (b - a * z * x) / (b - a) = ((1 / 2 : ℝ) : ℂ) by norm_num [a, b, x, z],
    psi11_three_quarters_eq_real, ← Complex.ofReal_mul, ne_eq, Complex.ofReal_inj]; linarith

/-- Counterexample to Corollary 5 (`main.tex:787–799`) at
$q = 1/4, a = 2/3, b = 1/3, x = z = 1, t = 3/4, y = w = 1/8$:
all convergence hypotheses hold, yet the bilateral Lambert–Mehler sum exceeds $3.55$ while the
right-hand product is bounded above by $3.46$. -/
theorem discrepancy_coro_BLM :
    (let q : ℂ := 1 / 4
    let a : ℂ := 2 / 3
    let b : ℂ := 1 / 3
    let x : ℂ := 1
    let z : ℂ := 1
    let t : ℂ := 3 / 4
    let y : ℂ := 1 / 8
    let w : ℂ := 1 / 8
    q ≠ 0 ∧ ‖q‖ < 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ x ≠ y ∧ z ≠ w ∧ ‖y‖ < ‖x‖ ∧ ‖w‖ < ‖z‖ ∧
      ‖b / a‖ < ‖t * x * z‖ ∧ ‖t * x * z‖ < 1 ∧ ‖q * w * t * x‖ < 1 ∧ ‖q * t * y * z‖ < 1 ∧
      TauCeti.qPochhammerInf b q ≠ 0 ∧ TauCeti.qPochhammerInf (q / a) q ≠ 0 ∧
      TauCeti.qPochhammerInf (q * a * t * x * z / b) q ≠ 0 ∧
      Summable (fun n : ℤ ↦
        QCalculus.psi11Ratio a b q n * (x ^ (n + 1) / (x - q ^ n * y)) *
          (z ^ (n + 1) / (z - q ^ n * w)) * t ^ n) ∧
      (∀ k : ℕ, Summable (QCalculus.basicHypergeomTerm
        ![q ^ k * t * x * z, q] ![q ^ (k + 1) * a * t * x * z / b] q (q * t * y * z))) ∧
      Summable (fun k : ℕ ↦
        (q * w * t * x) ^ k *
          (TauCeti.qPochhammer (t * x * z) q k /
            TauCeti.qPochhammer (q * a * t * x * z / b) q k) *
          QCalculus.phi21 (q ^ k * t * x * z) q (q ^ (k + 1) * a * t * x * z / b) q
            (q * t * y * z)) ∧
      bilateralGenLambertMehler (QCalculus.psi11Ratio a b q) x y z w t q ≠
        QCalculus.psi11 a b q (t * x * z) *
          ∑' k : ℕ, (q * w * t * x) ^ k *
            (TauCeti.qPochhammer (t * x * z) q k /
              TauCeti.qPochhammer (q * a * t * x * z / b) q k) *
            QCalculus.phi21 (q ^ k * t * x * z) q (q ^ (k + 1) * a * t * x * z / b) q
              (q * t * y * z)) := by
  intro q a b x z t y w
  have hq1 : ‖q‖ < 1 := by norm_num [q]
  have hinf {u : ℂ} (hu : ‖u‖ < 1) := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hu
  let gReal : ℤ → ℝ := fun n ↦ uReal n * (1 / (1 - (1 / 4 : ℝ) ^ n * (1 / 8))) ^ 2
  have hgReal_sum : Summable gReal := summable_uReal_mul (C := 4) fun n ↦ by
    rw [abs_pow]; have := abs_inv_one_sub_quarter_zpow_eighth_le n
    nlinarith [abs_nonneg (1 / (1 - (1 / 4 : ℝ) ^ n * (1 / 8)))]
  have hLHS_cast : (fun n : ℤ ↦ QCalculus.psi11Ratio a b q n * (x ^ (n + 1) / (x - q ^ n * y)) *
      (z ^ (n + 1) / (z - q ^ n * w)) * t ^ n) = fun n : ℤ ↦ ((gReal n : ℝ) : ℂ) := by
    ext n; dsimp only [gReal, uReal, a, b, q, x, y, z, w, t]
    rw [← psi11Ratio_consts_ofReal]; push_cast; simp only [one_zpow]; ring
  let phiTermR : ℕ → ℕ → ℝ := fun k ↦ QCalculus.basicHypergeomTerm
    ![(1 / 4 : ℝ) ^ k * (3 / 4), 1 / 4] ![(1 / 4 : ℝ) ^ k * (3 / 8)] (1 / 4) (3 / 128)
  have hphiTermR_cast (k m : ℕ) : QCalculus.basicHypergeomTerm ![q ^ k * t * x * z, q]
      ![q ^ (k + 1) * a * t * x * z / b] q (q * t * y * z) m = ((phiTermR k m : ℝ) : ℂ) := by
    dsimp only [phiTermR]; rw [basicHypergeomTerm_ofReal]; congr 1
    · ext i; fin_cases i <;> [(dsimp only [q, t, x, z]; push_cast; ring); norm_num [q]]
    · ext j; fin_cases j; dsimp only [q, a, t, x, z, b]; rw [pow_succ']; push_cast; ring
    all_goals norm_num [q, t, y, z]
  have hphi_sum (k : ℕ) : Summable (QCalculus.basicHypergeomTerm ![q ^ k * t * x * z, q]
      ![q ^ (k + 1) * a * t * x * z / b] q (q * t * y * z)) :=
    summable_basicHypergeomTerm_of_lt_one rfl hq1 (by norm_num [q, t, y, z]) fun j ↦ by
      fin_cases j; dsimp
      rw [show q ^ (k + 1) * a * t * x * z / b = (1 / 4 : ℂ) ^ k * (3 / 8) by
        dsimp only [q, a, t, x, z, b]; rw [pow_succ']; ring, norm_mul, norm_pow]
      have : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); norm_num; nlinarith
  have hphiR_sum (k : ℕ) : Summable (phiTermR k) :=
    Complex.summable_ofReal.mp (by simpa only [← hphiTermR_cast k] using hphi_sum k)
  have hphiR_bound (k : ℕ) :
      0 ≤ ∑' m : ℕ, phiTermR k m ∧ ∑' m : ℕ, phiTermR k m ≤ 131 / 125 := by
    have hk1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨tsum_nonneg fun m ↦ basicHypergeomTerm_nonneg_of_eq_succ (r := 2) (s := 1) rfl
      (fun i ↦ by fin_cases i <;> dsimp <;> nlinarith)
      (fun j ↦ by fin_cases j; dsimp; nlinarith) (by norm_num) (by norm_num) (by norm_num) m, ?_⟩
    have hgeom := tsum_nat_add_le_geom 1 (hphiR_sum k) (by norm_num : (0 : ℝ) ≤ 3 / 128)
      (by norm_num : (3 / 128 : ℝ) < 1) (C := (3 / 64 : ℝ)) fun m ↦ by
      dsimp only [phiTermR]; simp only [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_two,
        Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        show (1 : ℤ) + (1 : ℕ) - (2 : ℕ) = 0 from rfl, zpow_zero, mul_one, pow_succ']
      let qm := TauCeti.qPochhammer (1 / 4 : ℝ) (1 / 4) (m + 1)
      have hqm : qm ≠ 0 := (TauCeti.qPochhammer_pos (a := (1 / 4 : ℝ)) (q := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (m + 1)).ne'
      rw [mul_comm qm, mul_div_mul_right _ _ hqm]
      have hdiv := qPoch_div_le_two (u := (1 / 4 : ℝ) ^ k * (3 / 4))
        (v := (1 / 4 : ℝ) ^ k * (3 / 8)) (by positivity) (by nlinarith)
        (by positivity) (by nlinarith) (m + 1)
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 128) m]
    simp only [Finset.sum_range_one, phiTermR, QCalculus.basicHypergeomTerm_zero] at hgeom; linarith
  let outerR : ℕ → ℝ := fun k ↦ (3 / 128 : ℝ) ^ k *
    (TauCeti.qPochhammer (3 / 4 : ℝ) (1 / 4) k / TauCeti.qPochhammer (3 / 8 : ℝ) (1 / 4) k) *
    ∑' m : ℕ, phiTermR k m
  have houter_cast (k : ℕ) : (q * w * t * x) ^ k * (TauCeti.qPochhammer (t * x * z) q k /
      TauCeti.qPochhammer (q * a * t * x * z / b) q k) * QCalculus.phi21 (q ^ k * t * x * z) q
      (q ^ (k + 1) * a * t * x * z / b) q (q * t * y * z) = ((outerR k : ℝ) : ℂ) := by
    rw [QCalculus.phi21_def, QCalculus.basicHypergeom_def,
      show (∑' m : ℕ, _) = ((∑' m : ℕ, phiTermR k m : ℝ) : ℂ) from by
        rw [Complex.ofReal_tsum]; exact tsum_congr (hphiTermR_cast k)]
    dsimp only [outerR]; rw [show q * w * t * x = ↑(3 / 128 : ℝ) by norm_num [q, w, t, x],
      show t * x * z = ↑(3 / 4 : ℝ) by norm_num [t, x, z],
      show q * a * t * x * z / b = ↑(3 / 8 : ℝ) by norm_num [q, a, t, x, z, b],
      show q = ↑(1 / 4 : ℝ) by norm_num [q]]
    simp only [TauCeti.qPochhammer_def]; push_cast; rfl
  have houterR_bound (k : ℕ) : 0 ≤ outerR k ∧ outerR k ≤ (262 / 125 : ℝ) * (3 / 128 : ℝ) ^ k := by
    have hnum0 := (TauCeti.qPochhammer_pos (a := (3 / 4 : ℝ)) (q := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) k).le
    have hden := qPochhammer_three_eighths_ge_half (3 / 8) (by norm_num) (by norm_num) k
    have hdiv := qPoch_div_le_two (u := 3 / 4) (v := 3 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) k
    have hp := hphiR_bound k
    refine ⟨mul_nonneg (mul_nonneg (by positivity) (div_nonneg hnum0 (by linarith))) hp.1, ?_⟩
    have hle : outerR k ≤ (3 / 128 : ℝ) ^ k * 2 * (131 / 125) := by
      dsimp only [outerR]; gcongr; exacts [hp.1, hp.2]
    linarith
  have houterR_sum : Summable outerR := Summable.of_nonneg_of_le (fun k ↦ (houterR_bound k).1)
    (fun k ↦ (houterR_bound k).2)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  refine ⟨by norm_num [q], hq1, by norm_num [a], by norm_num [b], by norm_num [x, y],
    by norm_num [z, w], by norm_num [x, y], by norm_num [z, w], by norm_num [b, a, t, x, z],
    by norm_num [t, x, z], by norm_num [q, w, t, x], by norm_num [q, t, y, z],
    hinf (by norm_num [b]), hinf (by norm_num [q, a]), hinf (by norm_num [q, a, t, x, z, b]),
    by rw [hLHS_cast]; exact Complex.ofRealCLM.summable hgReal_sum, hphi_sum,
    by rw [show (fun k : ℕ ↦ _) = fun k ↦ ((outerR k : ℝ) : ℂ) from funext houter_cast]
       exact Complex.ofRealCLM.summable houterR_sum, ?_⟩
  have hLHS_ge : (350 / 100 : ℝ) ≤ ∑' n : ℤ, gReal n := by
    rw [tsum_int_split hgReal_sum]
    have hnat_ge := tsum_nat_ge_sum_range_of_nonneg 6 (summable_int_nat hgReal_sum)
      fun n ↦ mul_nonneg (uReal_pos (n : ℤ)).le (sq_nonneg _)
    have hneg_ge := tsum_nat_ge_sum_range_of_nonneg 2 (summable_int_neg hgReal_sum)
      fun m ↦ mul_nonneg (uReal_pos (-(m + 1 : ℤ))).le (sq_nonneg _)
    have hnat_val : (228 / 100 : ℝ) ≤ ∑ i ∈ Finset.range 6, gReal i := by
      simp only [gReal, uReal, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, zpow_natCast, QCalculus.psi11Ratio_ofNat, TauCeti.qPochhammer_def,
        Finset.prod_range_succ, Finset.prod_empty]; norm_num
    have hneg_val : (122 / 100 : ℝ) ≤ ∑ j ∈ Finset.range 2, gReal (-(j + 1 : ℤ)) := by
      simp [Finset.sum_range_succ, gReal, uReal_neg_one, uReal_neg_two]; norm_num
    linarith
  have hRHS_le : psi11RealVal * ∑' k : ℕ, outerR k ≤ 346 / 100 := by
    have hbound := tsum_nat_add_le_geom 1 houterR_sum (by norm_num : (0 : ℝ) ≤ 3 / 128)
      (by norm_num : (3 / 128 : ℝ) < 1) (C := (393 / 8000 : ℝ)) fun m ↦ by
      have hm := (houterR_bound (m + 1)).2; rw [pow_succ'] at hm; linarith
    have h0 : ∑ i ∈ Finset.range 1, outerR i ≤ 131 / 125 := by
      simpa [Finset.sum_range_one, outerR] using (hphiR_bound 0).2
    have houter_nn : 0 ≤ ∑' k : ℕ, outerR k := tsum_nonneg fun k ↦ (houterR_bound k).1
    nlinarith [psi11RealVal_bounds.2]
  have hLHS_eq : bilateralGenLambertMehler (QCalculus.psi11Ratio a b q) x y z w t q =
      ((∑' n : ℤ, gReal n : ℝ) : ℂ) :=
    (tsum_congr fun n ↦ congrFun hLHS_cast n).trans (Complex.ofReal_tsum gReal).symm
  rw [hLHS_eq,
    show (∑' k : ℕ, (q * w * t * x) ^ k * (TauCeti.qPochhammer (t * x * z) q k /
        TauCeti.qPochhammer (q * a * t * x * z / b) q k) * QCalculus.phi21 (q ^ k * t * x * z) q
        (q ^ (k + 1) * a * t * x * z / b) q (q * t * y * z)) = ((∑' k : ℕ, outerR k : ℝ) : ℂ) from
      by rw [Complex.ofReal_tsum]; exact tsum_congr houter_cast,
    show a = 2 / 3 from rfl, show b = 1 / 3 from rfl, show q = 1 / 4 from rfl,
    show t * x * z = 3 / 4 by norm_num [t, x, z], psi11_three_quarters_eq_real,
    ← Complex.ofReal_mul, ne_eq, Complex.ofReal_inj]; linarith

private noncomputable def blrReal (n m : ℤ) : ℝ :=
  uReal n * uReal m * (1 / (1 - (1 / 4 : ℝ) ^ (n + m) * (1 / 8)))

private lemma summable_blrReal : Summable (Function.uncurry blrReal) := by
  refine ((summable_prod_mul summable_psi11_real_term summable_psi11_real_term).norm.mul_left
    2).of_norm_bounded fun ⟨n, m⟩ ↦ ?_
  rw [Function.uncurry_apply_pair]; dsimp only [blrReal]
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (abs_inv_one_sub_quarter_zpow_eighth_le (n + m)) (abs_nonneg _)

private lemma uReal_nat_sum : Summable fun n : ℕ ↦ uReal n :=
  summable_int_nat summable_psi11_real_term

private lemma blrReal_Qpp_le : ∑' n : ℕ, ∑' m : ℕ, blrReal n m ≤ 601 / 100 := by
  have hf_nat := summable_nn summable_blrReal
  let d0 : ℕ × ℕ → ℝ := fun p ↦ if p = (0, 0) then 24 / 217 else 0
  have hd0 : Summable d0 :=
    (hasSum_single (0, 0) fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp).summable
  have hup := uReal_nat_sum.mul_of_nonneg uReal_nat_sum
    (fun _ ↦ (uReal_pos _).le) (fun _ ↦ (uReal_pos _).le)
  have hts := hf_nat.tsum_le_tsum (fun ⟨n, m⟩ ↦ by
    by_cases h0 : (n, m) = (0, 0)
    · rw [h0]; simp [blrReal, d0, uReal_zero]; norm_num
    · have hden := (one_sub_quarter_zpow_eighth_cases ((n : ℤ) + (m : ℤ))).2.2.2.1
        (by simp [Prod.ext_iff] at h0; omega)
      have hinv : 1 / (1 - (1 / 4 : ℝ) ^ ((n : ℤ) + (m : ℤ)) * (1 / 8)) ≤ 32 / 31 := by
        rw [one_div]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      dsimp only [blrReal, d0]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, add_zero]
      nlinarith [mul_nonneg (uReal_pos (n : ℤ)).le (uReal_pos (m : ℤ)).le])
    ((hup.mul_left (32 / 31 : ℝ)).add hd0)
  rw [(hup.mul_left (32 / 31 : ℝ)).tsum_add hd0, tsum_mul_left,
    ← uReal_nat_sum.tsum_mul_tsum uReal_nat_sum hup,
    tsum_eq_single (0, 0) (fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp),
    hf_nat.tsum_prod] at hts
  have hnn : 0 ≤ ∑' n : ℕ, uReal n := tsum_nonneg fun _ ↦ (uReal_pos _).le
  dsimp only [d0] at hts; norm_num at hts; nlinarith [uReal_nat_sum_le]

private lemma blrReal_row_neg_one_le (hs0 : Summable fun n : ℕ ↦ blrReal n (-1)) :
    ∑' n : ℕ, blrReal n (-1) ≤ 96 / 100 := by
  rw [← hs0.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have hts := ((summable_nat_add_iff 1).mpr hs0).tsum_le_tsum (fun r ↦ by
    have hinv := inv_one_sub_quarter_zpow_eighth_le (n := (r + 1 : ℕ) + (-1 : ℤ)) (by omega)
    have hnn : 0 ≤ uReal ((r + 1 : ℕ) : ℤ) * (4 / 15) := mul_nonneg (uReal_pos _).le (by norm_num)
    dsimp only [blrReal]; rw [uReal_neg_one]; nlinarith)
    (((summable_nat_add_iff 1).mpr uReal_nat_sum).mul_left ((8 / 7 : ℝ) * (4 / 15)))
  have hs := uReal_nat_sum.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, Int.natCast_zero, uReal_zero] at hs; rw [tsum_mul_left] at hts
  have htail := hts.trans (mul_le_mul_of_nonneg_left
    (by linarith [uReal_nat_sum_le] : ∑' r : ℕ, uReal ((r + 1 : ℕ) : ℤ) ≤ 139 / 100) (by norm_num))
  rw [show blrReal ((0 : ℕ) : ℤ) (-1) = 8 / 15 by
    simp [blrReal, uReal_zero, uReal_neg_one]; norm_num]; linarith

private lemma blrReal_row_neg_succ_le (j : ℕ)
    (hsj : Summable fun n : ℕ ↦ blrReal n (-(j + 2 : ℤ))) :
    ∑' n : ℕ, blrReal n (-(j + 2 : ℤ)) ≤ (394 / 1155 : ℝ) * (1 / 2) ^ j := by
  have hpowj : (1 / 2 : ℝ) ^ j = (3 / 4 : ℝ) ^ j * (2 / 3 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  rw [← hsj.sum_add_tsum_nat_add (j + 1)]
  have hhead : ∑ i ∈ Finset.range (j + 1), blrReal i (-(j + 2 : ℤ)) ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ by
      have := (one_sub_quarter_zpow_eighth_cases ((i : ℤ) + -(j + 2 : ℤ))).2.2.2.2
        (by have := Finset.mem_range.mp hi; omega)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (uReal_pos _).le (uReal_pos _).le)
        (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
  have htail_j := (summable_nat_add_iff (j + 1)).mpr hsj
  have hgeom := tsum_nat_add_le_geom 1 htail_j (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1) (C := (4 / 77 : ℝ) * (1 / 2) ^ j) fun s ↦ by
    dsimp only [blrReal]
    rw [show ((s + 1 + (j + 1) : ℕ) : ℤ) + -(j + 2 : ℤ) = (s : ℤ) by omega]
    have hden := (one_sub_quarter_zpow_eighth_cases s).2.2.1 (Int.natCast_nonneg s)
    have hinv := inv_one_sub_quarter_zpow_eighth_le (n := (s : ℤ)) (Int.natCast_nonneg s)
    have hu1 : uReal ((s + 1 + (j + 1) : ℕ) : ℤ) ≤ (5 / 11 : ℝ) * (3 / 4) ^ (s + j + 2) := by
      simpa only [show s + j + 2 = s + 1 + (j + 1) by omega] using uReal_add_two_le (s + j)
    have hle := mul_le_mul (mul_le_mul hu1 (uReal_neg_add_two_le j) (uReal_pos _).le
      (by positivity)) hinv (div_nonneg zero_le_one (by linarith)) (by positivity)
    exact hle.trans_eq (by rw [show s + j + 2 = s + (j + 2) by omega, pow_add,
      pow_succ (3 / 4 : ℝ) (j + 1), pow_succ (3 / 4 : ℝ) j, hpowj]; ring)
  have hr0 : blrReal ((0 + (j + 1) : ℕ) : ℤ) (-(j + 2 : ℤ)) ≤ (2 / 15 : ℝ) * (1 / 2) ^ j := by
    dsimp only [blrReal]; rw [zero_add, show ((j + 1 : ℕ) : ℤ) + -(j + 2 : ℤ) = -1 by omega,
      show (1 : ℝ) / (1 - (1 / 4 : ℝ) ^ (-1 : ℤ) * (1 / 8)) = 2 by norm_num]
    have hle : uReal ((j + 1 : ℕ) : ℤ) * uReal (-(j + 2 : ℤ)) * 2 ≤
        ((1 / 2 : ℝ) * (3 / 4) ^ (j + 1)) * ((8 / 45 : ℝ) * (2 / 3) ^ j) * 2 := by
      gcongr; exacts [(uReal_pos _).le, uReal_succ_le j, uReal_neg_add_two_le j]
    exact hle.trans_eq (by rw [pow_succ (3 / 4 : ℝ) j, hpowj]; ring)
  rw [Finset.sum_range_one, show (4 / 77 : ℝ) * (1 / 2) ^ j / (1 - 3 / 4) =
    (16 / 77 : ℝ) * (1 / 2) ^ j by ring] at hgeom; linarith

private lemma blrReal_Qpn_le : ∑' n : ℕ, ∑' k : ℕ, blrReal n (-(k + 1 : ℤ)) ≤ 165 / 100 := by
  have hf_np := summable_np summable_blrReal
  have hcol : Summable fun k : ℕ ↦ ∑' n : ℕ, blrReal n (-(k + 1 : ℤ)) :=
    (hf_np.hasSum.prod_fiberwise fun k ↦ (hf_np.prod_factor k).hasSum).summable
  rw [← (summable_pn summable_blrReal).tsum_comm]
  have hgeom := tsum_nat_add_le_geom 1 hcol (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (C := (394 / 1155 : ℝ)) fun j ↦ by
    rw [show -(((j + 1 : ℕ) : ℤ) + 1) = -(j + 2 : ℤ) by omega]
    exact blrReal_row_neg_succ_le j
      ((hf_np.prod_factor (j + 1)).congr fun _ ↦ by dsimp only [Function.uncurry]; congr 1)
  have hrow0 : ∑' n : ℕ, blrReal n (-(((0 : ℕ) : ℤ) + 1)) ≤ 96 / 100 := by
    rw [Int.natCast_zero, zero_add]
    exact blrReal_row_neg_one_le ((hf_np.prod_factor 0).congr fun _ ↦ by
      dsimp only [Function.uncurry]; rw [Int.natCast_zero, zero_add])
  rw [Finset.sum_range_one] at hgeom; linarith

private lemma blrReal_tsum_le : ∑' n : ℤ, ∑' m : ℤ, blrReal n m ≤ 931 / 100 := by
  rw [tsum_prod_int_split summable_blrReal]
  have hQmm : ∑' j : ℕ, ∑' k : ℕ, blrReal (-(j + 1 : ℤ)) (-(k + 1 : ℤ)) ≤ 0 :=
    tsum_nonpos fun j ↦ tsum_nonpos fun k ↦ by
      have := (one_sub_quarter_zpow_eighth_cases (-(j + 1 : ℤ) + -(k + 1 : ℤ))).2.2.2.2 (by omega)
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (uReal_pos _).le (uReal_pos _).le)
        (div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith))
  have hQnp : ∑' j : ℕ, ∑' m : ℕ, blrReal (-(j + 1 : ℤ)) m ≤ 165 / 100 := by
    rw [show (∑' j : ℕ, ∑' m : ℕ, blrReal (-(j + 1 : ℤ)) m) =
        ∑' j : ℕ, ∑' m : ℕ, blrReal m (-(j + 1 : ℤ)) from
      tsum_congr fun j ↦ tsum_congr fun m ↦ by
        dsimp only [blrReal]; rw [add_comm (-(j + 1 : ℤ)) (m : ℤ), mul_comm (uReal _)],
      ← (summable_np summable_blrReal).tsum_comm]
    exact blrReal_Qpn_le
  linarith [blrReal_Qpp_le, blrReal_Qpn_le]

/-- Counterexample to Corollary 6 (`main.tex:838–850`) at
$q = 1/4, a = c = 2/3, b = d = 1/3, x = 1, t = s = 3/4, y = 1/8$:
all convergence hypotheses hold, yet the bilateral Lambert–Rogers double series is bounded above
by $9.31$ while the right-hand product exceeds $9.48$. -/
theorem discrepancy_coro_BLR :
    (let q : ℂ := 1 / 4
    let a : ℂ := 2 / 3
    let b : ℂ := 1 / 3
    let c : ℂ := 2 / 3
    let d : ℂ := 1 / 3
    let x : ℂ := 1
    let t : ℂ := 3 / 4
    let s : ℂ := 3 / 4
    let y : ℂ := 1 / 8
    q ≠ 0 ∧ ‖q‖ < 1 ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ x ≠ y ∧ ‖y‖ < ‖x‖ ∧
      ‖b / a‖ < ‖t * x‖ ∧ ‖t * x‖ < 1 ∧ ‖d / c‖ < ‖s * x‖ ∧ ‖s * x‖ < 1 ∧
      ‖q ^ 2 * t * s * x * y‖ < 1 ∧
      TauCeti.qPochhammerInf b q ≠ 0 ∧ TauCeti.qPochhammerInf (q / a) q ≠ 0 ∧
      TauCeti.qPochhammerInf d q ≠ 0 ∧ TauCeti.qPochhammerInf (q / c) q ≠ 0 ∧
      TauCeti.qPochhammerInf (q * a * t * x / b) q ≠ 0 ∧
      TauCeti.qPochhammerInf (q * c * s * x / d) q ≠ 0 ∧
      Summable (Function.uncurry fun n m : ℤ ↦
        QCalculus.psi11Ratio a b q n * QCalculus.psi11Ratio c d q m *
          (x ^ (n + m + 1) / (x - q ^ (n + m) * y)) * t ^ n * s ^ m) ∧
      (∀ n : ℤ, Summable fun m : ℤ ↦
        QCalculus.psi11Ratio a b q n * QCalculus.psi11Ratio c d q m *
          (x ^ (n + m + 1) / (x - q ^ (n + m) * y)) * t ^ n * s ^ m) ∧
      Summable (fun n : ℤ ↦ ∑' m : ℤ,
        QCalculus.psi11Ratio a b q n * QCalculus.psi11Ratio c d q m *
          (x ^ (n + m + 1) / (x - q ^ (n + m) * y)) * t ^ n * s ^ m) ∧
      Summable (QCalculus.basicHypergeomTerm
        ![t * x, s * x, q] ![q * a * t * x / b, q * c * s * x / d] q (q ^ 2 * t * s * x * y)) ∧
      bilateralGenLambertRogers (QCalculus.psi11Ratio a b q) (QCalculus.psi11Ratio c d q)
          x y t s q ≠
        QCalculus.psi11 a b q (t * x) * QCalculus.psi11 c d q (s * x) *
          QCalculus.phi32 (t * x) (s * x) q (q * a * t * x / b) (q * c * s * x / d) q
            (q ^ 2 * t * s * x * y)) := by
  intro q a b c d x t s y
  have hq1 : ‖q‖ < 1 := by norm_num [q]
  have hinf {u : ℂ} (hu : ‖u‖ < 1) := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hu
  have hLHS_cast : (fun p : ℤ × ℤ ↦ QCalculus.psi11Ratio a b q p.1 *
      QCalculus.psi11Ratio c d q p.2 * (x ^ (p.1 + p.2 + 1) / (x - q ^ (p.1 + p.2) * y)) *
      t ^ p.1 * s ^ p.2) = fun p : ℤ × ℤ ↦ ((blrReal p.1 p.2 : ℝ) : ℂ) := by
    ext ⟨n, m⟩; dsimp only [blrReal, uReal, a, b, c, d, q, x, y, t, s]
    rw [← psi11Ratio_consts_ofReal, ← psi11Ratio_consts_ofReal]; push_cast
    simp only [one_zpow]; ring
  have hprod_sum : Summable (Function.uncurry fun n m : ℤ ↦ QCalculus.psi11Ratio a b q n *
      QCalculus.psi11Ratio c d q m * (x ^ (n + m + 1) / (x - q ^ (n + m) * y)) *
      t ^ n * s ^ m) := by
    rw [show (Function.uncurry _) = _ from hLHS_cast]
    exact Complex.ofRealCLM.summable summable_blrReal
  let phiTermR : ℕ → ℝ :=
    QCalculus.basicHypergeomTerm ![3 / 4, 3 / 4, 1 / 4] ![3 / 8, 3 / 8] (1 / 4) (9 / 2048)
  have hphiR_cast : QCalculus.basicHypergeomTerm ![t * x, s * x, q]
      ![q * a * t * x / b, q * c * s * x / d] q (q ^ 2 * t * s * x * y) =
      fun k : ℕ ↦ ((phiTermR k : ℝ) : ℂ) := by
    ext k; dsimp only [phiTermR]; rw [basicHypergeomTerm_ofReal]; congr 1
    · ext i; fin_cases i <;> norm_num [t, s, x, q]
    · ext j; fin_cases j <;> norm_num [q, a, c, t, s, x, b, d]
    all_goals norm_num [q, t, s, x, y]
  have hphi_sum : Summable (QCalculus.basicHypergeomTerm ![t * x, s * x, q]
      ![q * a * t * x / b, q * c * s * x / d] q (q ^ 2 * t * s * x * y)) :=
    summable_basicHypergeomTerm_of_lt_one rfl hq1 (by norm_num [q, t, s, x, y])
      fun j ↦ by fin_cases j <;> (dsimp; norm_num [q, a, c, t, s, x, b, d])
  have hphiR_sum : Summable phiTermR :=
    Complex.summable_ofReal.mp (by simpa only [← hphiR_cast] using hphi_sum)
  refine ⟨by norm_num [q], hq1, by norm_num [a], by norm_num [b], by norm_num [c], by norm_num [d],
    by norm_num [x, y], by norm_num [x, y], by norm_num [b, a, t, x], by norm_num [t, x],
    by norm_num [d, c, s, x], by norm_num [s, x], by norm_num [q, t, s, x, y],
    hinf (by norm_num [b]), hinf (by norm_num [q, a]), hinf (by norm_num [d]),
    hinf (by norm_num [q, c]), hinf (by norm_num [q, a, t, x, b]),
    hinf (by norm_num [q, c, s, x, d]), hprod_sum, fun n ↦ hprod_sum.prod_factor n,
    (hprod_sum.hasSum.prod_fiberwise fun n ↦ (hprod_sum.prod_factor n).hasSum).summable,
    hphi_sum, ?_⟩
  have hge1 := one_le_tsum_basicHypergeomTerm rfl hphiR_sum
    (fun i ↦ by fin_cases i <;> norm_num) (fun j ↦ by fin_cases j <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hRHS_ge : (948 / 100 : ℝ) ≤ psi11RealVal * psi11RealVal * ∑' k : ℕ, phiTermR k := by
    have hsq : (948 / 100 : ℝ) ≤ psi11RealVal * psi11RealVal := by nlinarith [psi11RealVal_bounds.1]
    nlinarith
  have hLHS_eq :
      bilateralGenLambertRogers (QCalculus.psi11Ratio a b q) (QCalculus.psi11Ratio c d q)
          x y t s q =
        ((∑' n : ℤ, ∑' m : ℤ, blrReal n m : ℝ) : ℂ) :=
    tsum_double_ofReal hLHS_cast
  rw [hLHS_eq, QCalculus.phi32_def,
    QCalculus.basicHypergeom_def, hphiR_cast, ← Complex.ofReal_tsum,
    show c = a from rfl, show d = b from rfl, show s * x = t * x by norm_num [t, s, x],
    show QCalculus.psi11 a b q (t * x) = ((psi11RealVal : ℝ) : ℂ) from by
      rw [show a = 2 / 3 from rfl, show b = 1 / 3 from rfl, show q = 1 / 4 from rfl,
        show t * x = 3 / 4 by norm_num [t, x], psi11_three_quarters_eq_real],
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ne_eq, Complex.ofReal_inj]
  linarith [blrReal_tsum_le]


end Papers.arxiv_2507_15160

end
