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

/-!
# Bryan–Cadman–Young $\mathbb{Z}_n$-Vertex Formula (`arXiv:2512.24196v2`, Section 2.3)

Completion of the zero-leg and one-leg specializations of Section 2.3 (Theorem 2.21, lines
539–568) of Yijie Lin, *"On the 1-leg Donaldson-Thomas
$\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), proved under standard Lean
axioms (the general $(\lambda, \mu, \nu)$ formula and line-560 counterexample live in
`OrbifoldZnGeneralVertex.lean`):

- **Zero-leg $\mathbb{Z}_n$-vertex formula** (`dtZnVertex_bot_bot_bot`):
  $V_{\emptyset\emptyset\emptyset}^{\mathbb{Z}_n} = \mathbf{M}(1, \tilde{q})^n \prod_{0 < a \le b <
  n} \widetilde{\mathbf{M}}(\tilde{q}_a \cdots \tilde{q}_b, \tilde{q})$.
- **One-leg orbifold $\mathbb{Z}_n$-vertex formula** (`dtZnVertex_bot_bot` and the $n = 4$
  specialization `dtZnVertex_four_bot_bot`):
  $V_{\emptyset\emptyset\nu}^{\mathbb{Z}_n} = V_{\emptyset\emptyset\emptyset}^{\mathbb{Z}_n} \cdot
  O_\nu \cdot H_\nu$.

## Formalization Notes

None in the zero-leg and one-leg specializations (see `OrbifoldZnGeneralVertex.lean` for Theorem
2.21 line 560).
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

/-! ### 1. Power-series truncation and zero-leg $\mathbb{Z}_n$-vertex (`dtZnVertex_bot_bot_bot`) -/

section ZeroLegZnVertex

private abbrev PS (n : ℕ) := MvPowerSeries (ZMod n) ℚ

theorem inv_algebraMap_ps {σ : Type*} {u : MvPowerSeries σ ℚ} (hu : constantCoeff u ≠ 0) :
    (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) u)⁻¹ =
      algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) u⁻¹ := by
  have h := congrArg (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ))
    (MvPowerSeries.mul_inv_cancel u hu)
  rw [map_mul, map_one] at h; exact inv_eq_of_mul_eq_one_right h

theorem coeff_mul_eq_of_le {σ : Type*} {f₁ f₂ g₁ g₂ : MvPowerSeries σ ℚ} {K : ℕ}
    (hf : ∀ e : σ →₀ ℕ, e.degree ≤ K → coeff e f₁ = coeff e f₂)
    (hg : ∀ e : σ →₀ ℕ, e.degree ≤ K → coeff e g₁ = coeff e g₂)
    {d : σ →₀ ℕ} (hd : d.degree ≤ K) : coeff d (f₁ * g₁) = coeff d (f₂ * g₂) := by
  classical
  rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at hdeg
  rw [hf p.1 (by omega), hg p.2 (by omega)]

theorem coeff_pow_eq_of_le {σ : Type*} {f₁ f₂ : MvPowerSeries σ ℚ} {K : ℕ}
    (hf : ∀ e : σ →₀ ℕ, e.degree ≤ K → coeff e f₁ = coeff e f₂) :
    ∀ (m : ℕ) {d : σ →₀ ℕ}, d.degree ≤ K → coeff d (f₁ ^ m) = coeff d (f₂ ^ m)
  | 0, _, _ => by simp
  | m + 1, _, hd => coeff_mul_eq_of_le (fun _ he ↦ coeff_pow_eq_of_le hf m he) hf hd

theorem coeff_finset_prod_eq_of_le {σ ι : Type*} (s : Finset ι)
    {f₁ f₂ : ι → MvPowerSeries σ ℚ} {K : ℕ}
    (hf : ∀ i ∈ s, ∀ e : σ →₀ ℕ, e.degree ≤ K → coeff e (f₁ i) = coeff e (f₂ i))
    {d : σ →₀ ℕ} (hd : d.degree ≤ K) : coeff d (∏ i ∈ s, f₁ i) = coeff d (∏ i ∈ s, f₂ i) := by
  classical induction s using Finset.induction generalizing d with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeff_mul_eq_of_le (hf a (Finset.mem_insert_self a s))
      (fun _ he ↦ ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) he) hd

theorem coeff_inv_eq_of_le {σ : Type*} {u v : MvPowerSeries σ ℚ}
    (hu : constantCoeff u ≠ 0) (hv : constantCoeff v ≠ 0) {K : ℕ}
    (huv : ∀ e : σ →₀ ℕ, e.degree ≤ K → coeff e u = coeff e v)
    {d : σ →₀ ℕ} (hd : d.degree ≤ K) : coeff d u⁻¹ = coeff d v⁻¹ := by
  classical
  have hdiff : u⁻¹ - v⁻¹ = u⁻¹ * (v - u) * v⁻¹ := by
    calc u⁻¹ - v⁻¹ = u⁻¹ * (v * v⁻¹) - (u⁻¹ * u) * v⁻¹ := by
          rw [MvPowerSeries.mul_inv_cancel v hv, MvPowerSeries.inv_mul_cancel u hu, mul_one,
            one_mul]
      _ = u⁻¹ * (v - u) * v⁻¹ := by ring
  suffices h0 : coeff d (u⁻¹ - v⁻¹) = 0 by rwa [map_sub, sub_eq_zero] at h0
  rw [hdiff, coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at hdeg
  rw [coeff_mul, Finset.sum_eq_zero (fun q hq ↦ ?_), zero_mul]
  have hdegq := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hq); rw [map_add] at hdegq
  rw [map_sub, huv q.2 (by omega), sub_self, mul_zero]

private lemma coeff_mul_prod_one_sub_eq {σ ι : Type*} (f : MvPowerSeries σ ℚ) (s : Finset ι)
    (g : ι → MvPowerSeries σ ℚ) {K : ℕ}
    (hg : ∀ i ∈ s, ∀ e : σ →₀ ℕ, e.degree ≤ K → coeff e (g i) = 0)
    {d : σ →₀ ℕ} (hd : d.degree ≤ K) : coeff d (f * ∏ i ∈ s, (1 - g i)) = coeff d f := by
  classical induction s using Finset.induction generalizing f with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc, ih (f * (1 - g a))
      (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), mul_sub, mul_one, map_sub]
    suffices hz : coeff d (f * g a) = 0 by rw [hz, sub_zero]
    rw [coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at hdeg
    rw [hg a (Finset.mem_insert_self a s) p.2 (by omega), mul_zero]

private lemma prod_X_eq_monomial_sum {σ ι : Type*} (s : Finset ι) (f : ι → σ) :
    (∏ i ∈ s, (MvPowerSeries.X (f i) : MvPowerSeries σ ℚ)) =
      monomial (∑ i ∈ s, Finsupp.single (f i) 1) (1 : ℚ) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_def, monomial_mul_monomial, one_mul]

theorem coeff_znWindowProd_eq_zero_of_lt (n : ℕ) {a b : ℤ} {e : ZMod n →₀ ℕ}
    (hab : a ≤ b) (hdeg : (e.degree : ℤ) < b - a + 1) : coeff e (znWindowProd n a b) = 0 := by
  classical rw [znWindowProd_def, prod_X_eq_monomial_sum, coeff_monomial, ite_eq_right_iff]
  intro heq; have hc := congrArg Finsupp.degree heq; rw [map_sum] at hc
  simp only [Finsupp.degree_single, Finset.sum_const, smul_eq_mul, mul_one, Int.card_Icc] at hc
  omega

private noncomputable def znTotalPS (n : ℕ) [NeZero n] : PS n := ∏ c : ZMod n, MvPowerSeries.X c
private lemma constantCoeff_znTotalPS (n : ℕ) [NeZero n] : constantCoeff (znTotalPS n) = 0 :=
  (map_prod _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ (0 : ZMod n)) (constantCoeff_X _))
private lemma algebraMap_znTotalPS (n : ℕ) [NeZero n] :
    algebraMap (PS n) (FormalSeriesField (ZMod n)) (znTotalPS n) = znTotalQ n := by
  rw [znTotalPS, znTotalQ_def, map_prod]
  exact Finset.prod_congr rfl fun c _ ↦ by rw [znQ_def, qVar_def]

private lemma prod_Ico_add_mul_nat_X (n : ℕ) [NeZero n] (a : ℤ) :
    ∀ m : ℕ, (∏ u ∈ Finset.Ico a (a + (n : ℤ) * (m : ℤ)), (MvPowerSeries.X (u : ZMod n) : PS n)) =
      znTotalPS n ^ m
  | 0 => by simp
  | m + 1 => by
    have hsplit : Finset.Ico a (a + (n : ℤ) * ((m + 1 : ℕ) : ℤ)) =
        Finset.Ico a (a + (n : ℤ) * (m : ℤ)) ∪
          Finset.Ico (a + (n : ℤ) * (m : ℤ)) (a + (n : ℤ) * (m : ℤ) + (n : ℤ)) := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_union]
      have : 0 ≤ (n : ℤ) * (m : ℤ) := mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m)
      push_cast; rw [mul_add, mul_one]; omega
    have h1 : (∏ u ∈ Finset.Ico (a + (n : ℤ) * (m : ℤ)) (a + (n : ℤ) * (m : ℤ) + (n : ℤ)),
        (MvPowerSeries.X (u : ZMod n) : PS n)) = znTotalPS n := by
      set b := a + (n : ℤ) * (m : ℤ)
      refine Finset.prod_bij (fun u _ ↦ (u : ZMod n)) (fun _ _ ↦ Finset.mem_univ _)
        (fun u₁ hu₁ u₂ hu₂ h ↦ ?_) (fun c _ ↦ ⟨b + ((c - (b : ZMod n)).val : ℤ), by
          have := ZMod.val_lt (c - (b : ZMod n)); rw [Finset.mem_Ico]; omega,
          by push_cast; rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩) (fun _ _ ↦ rfl)
      rw [Finset.mem_Ico] at hu₁ hu₂
      have hc (u : ℤ) (hu : b ≤ u) : ((u - b).toNat : ZMod n) = (u : ZMod n) - (b : ZMod n) := by
        have hz := congrArg (Int.cast (R := ZMod n)) (Int.toNat_of_nonneg (sub_nonneg.mpr hu))
        rwa [Int.cast_natCast, Int.cast_sub] at hz
      have hv := congrArg ZMod.val
        ((hc u₁ hu₁.1).trans ((congrArg (· - (b : ZMod n)) h).trans (hc u₂ hu₂.1).symm))
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      rw [Finset.mem_Ico] at h1 h2; omega), prod_Ico_add_mul_nat_X n a m, h1, pow_succ]

theorem znWindowProd_eq_prod_Icc_neg (n : ℕ) (a b : ℤ) :
    znWindowProd n a b = ∏ v ∈ Finset.Icc (-b) (-a), MvPowerSeries.X (v : ZMod n) := by
  rw [znWindowProd_def]; exact Finset.prod_bij (fun u _ ↦ -u)
    (fun u hu ↦ by rw [Finset.mem_Icc] at hu ⊢; omega) (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun v hv ↦ ⟨-v, by rw [Finset.mem_Icc] at hv ⊢; omega, neg_neg v⟩) (fun _ _ ↦ rfl)

private noncomputable def znBlockPS (n a b : ℕ) : PS n :=
  ∏ c ∈ Finset.Icc a b, MvPowerSeries.X (c : ZMod n)
private noncomputable def znCompBlockPS (n a b : ℕ) : PS n :=
  ∏ c ∈ Finset.range n \ Finset.Icc a b, MvPowerSeries.X (c : ZMod n)

private lemma znBlockPS_mul_znCompBlockPS (n : ℕ) [NeZero n] {a b : ℕ} (hb : b < n) :
    znBlockPS n a b * znCompBlockPS n a b = znTotalPS n := by
  have hsub : Finset.Icc a b ⊆ Finset.range n := fun _ hc ↦
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hc).2 hb)
  rw [znBlockPS, znCompBlockPS, ← Finset.prod_union disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset hsub, znTotalPS]
  refine Finset.prod_bij (fun c _ ↦ (c : ZMod n)) (fun _ _ ↦ Finset.mem_univ _)
    (fun c₁ hc₁ c₂ hc₂ h ↦ ?_)
    (fun x _ ↦ ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩)
    (fun _ _ ↦ rfl)
  rw [Finset.mem_range] at hc₁ hc₂; have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hc₁, ZMod.val_natCast_of_lt hc₂] at hv

private noncomputable def znZeroLegDen (n : ℕ) [NeZero n] : PS n :=
  macMahonTail 1 (znTotalPS n) 0 ^ n * ∏ a ∈ Finset.Ico 1 n, ∏ b ∈ Finset.Ico a n,
    (macMahonTail (znBlockPS n a b) (znTotalPS n) 0 *
      ((1 - znCompBlockPS n a b) * macMahonTail (znCompBlockPS n a b) (znTotalPS n) 1))

private lemma constantCoeff_znCompBlockPS (n : ℕ) [NeZero n] {a b : ℕ} (ha : 1 ≤ a) :
    constantCoeff (znCompBlockPS n a b) = 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n); rw [znCompBlockPS, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr
    ⟨Finset.mem_range.mpr hn, fun h ↦ by have := (Finset.mem_Icc.mp h).1; omega⟩)
    (constantCoeff_X _)

private lemma constantCoeff_znZeroLegDen (n : ℕ) [NeZero n] :
    constantCoeff (znZeroLegDen n) = 1 := by
  have hq0 := constantCoeff_znTotalPS n
  rw [znZeroLegDen, map_mul, map_pow, constantCoeff_macMahonTail 1 _ hq0 0, one_pow, one_mul,
    map_prod]
  refine Finset.prod_eq_one fun a ha ↦ ?_; rw [map_prod]; refine Finset.prod_eq_one fun b _ ↦ ?_
  rw [map_mul, map_mul, map_sub, map_one, constantCoeff_znCompBlockPS n (Finset.mem_Ico.mp ha).1,
    sub_zero, one_mul, constantCoeff_macMahonTail _ _ hq0 0, constantCoeff_macMahonTail _ _ hq0 1,
    one_mul]

private lemma algebraMap_znZeroLegDen_inv (n : ℕ) [NeZero n] :
    algebraMap (PS n) (FormalSeriesField (ZMod n)) (znZeroLegDen n)⁻¹ = znZeroLegFormula n := by
  have hq0 := constantCoeff_znTotalPS n; have hq := algebraMap_znTotalPS n
  have hno_pole : ∀ (w : PS n), constantCoeff w = 0 → ∀ k : ℕ,
      algebraMap (PS n) (FormalSeriesField (ZMod n)) w * znTotalQ n ^ k ≠ 1 := fun w hw k heq ↦ by
    have hps : w * znTotalPS n ^ k = 1 := algebraMap_injective_formalSeriesField (ZMod n) <| by
      rw [map_mul, map_pow, hq, heq, map_one]
    have hc := congrArg constantCoeff hps; rw [map_mul, hw, zero_mul, map_one] at hc
    exact zero_ne_one hc
  have hm1 : macMahon 1 (znTotalQ n) =
      (algebraMap (PS n) (FormalSeriesField (ZMod n)) (macMahonTail 1 (znTotalPS n) 0))⁻¹ := by
    rw [macMahon_eq_of_witness hq0 hq 0 (w₀ := 1) (by simp) (fun k hk heq ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [one_mul, pow_succ'] at heq
      exact hno_pole _ hq0 m (by rw [hq]; exact heq))]; simp
  rw [← inv_algebraMap_ps (by rw [constantCoeff_znZeroLegDen]; exact one_ne_zero),
    znZeroLegDen, znZeroLegFormula_def, hm1, map_mul, map_pow, mul_inv_rev, mul_comm, inv_pow]
  congr 1; rw [map_prod, ← Finset.prod_inv_distrib]; refine Finset.prod_congr rfl fun a ha ↦ ?_
  rw [map_prod, ← Finset.prod_inv_distrib]; refine Finset.prod_congr rfl fun b hb ↦ ?_
  have ha1 := (Finset.mem_Ico.mp ha).1; have hab := (Finset.mem_Ico.mp hb).1
  have hbn := (Finset.mem_Ico.mp hb).2
  set x : FormalSeriesField (ZMod n) := ∏ c ∈ Finset.Icc a b, znQ n (c : ZMod n)
  have hx : algebraMap (PS n) (FormalSeriesField (ZMod n)) (znBlockPS n a b) = x := by
    rw [znBlockPS, map_prod]; exact Finset.prod_congr rfl fun c _ ↦ by rw [znQ_def, qVar_def]
  have hblk0 : constantCoeff (znBlockPS n a b) = 0 := by
    rw [znBlockPS, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩) (constantCoeff_X _)
  have hxcomp : algebraMap (PS n) (FormalSeriesField (ZMod n)) (znCompBlockPS n a b) =
      x⁻¹ * znTotalQ n := by
    have hmul := congrArg (algebraMap (PS n) (FormalSeriesField (ZMod n)))
      (znBlockPS_mul_znCompBlockPS n (a := a) hbn)
    rw [map_mul, hx, hq] at hmul
    rw [eq_inv_mul_iff_mul_eq₀ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ znQ_ne_zero n _), hmul]
  have hm_pos : macMahon x (znTotalQ n) = (algebraMap (PS n) (FormalSeriesField (ZMod n))
      (macMahonTail (znBlockPS n a b) (znTotalPS n) 0))⁻¹ := by
    rw [macMahon_eq_of_witness hq0 hq 0 (by simpa using hx) (fun k _ ↦ by
      rw [← hx]; exact hno_pole _ hblk0 k)]; simp
  have hm_neg : macMahon x⁻¹ (znTotalQ n) = (algebraMap (PS n) (FormalSeriesField (ZMod n))
      ((1 - znCompBlockPS n a b) * macMahonTail (znCompBlockPS n a b) (znTotalPS n) 1))⁻¹ := by
    rw [macMahon_eq_of_witness hq0 hq 1 (by simpa using hxcomp) (fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [pow_succ', ← mul_assoc, ← hxcomp]
      exact hno_pole _ (constantCoeff_znCompBlockPS n ha1) m)]
    simp only [Finset.Icc_self, Finset.prod_singleton, pow_one]
    rw [← hxcomp, map_mul, mul_inv_rev, mul_comm, map_sub, map_one]
  rw [macMahonTilde_def, hm_pos, hm_neg, map_mul, mul_inv_rev, mul_comm]

private lemma znWindowProd_bot_eval (n : ℕ) [NeZero n] {q t i : ℕ}
    (ht : t < n) (hi : i < n * q + (t + 1)) :
    znWindowProd n (-(i : ℤ)) ((n * q + t - i : ℕ) : ℤ) =
      if t = n - 1 then znTotalPS n ^ (q + 1)
      else if i % n ≤ t then znCompBlockPS n (i % n + 1) (n + i % n - (t + 1)) * znTotalPS n ^ q
      else znBlockPS n (i % n - t) (i % n) * znTotalPS n ^ q := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n); set j := n * q + t - i
  have hij : (i : ℤ) + (j : ℤ) = (n : ℤ) * (q : ℤ) + (t : ℤ) := by
    exact_mod_cast Nat.add_sub_of_le (by omega)
  have hnq : 0 ≤ (n : ℤ) * (q : ℤ) := mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg q)
  rw [znWindowProd_eq_prod_Icc_neg n (-(i : ℤ)) (j : ℤ), neg_neg]
  by_cases hlast : t = n - 1
  · rw [ite_eq_left hlast, show Finset.Icc (-(j : ℤ)) (i : ℤ) =
        Finset.Ico (-(j : ℤ)) (-(j : ℤ) + (n : ℤ) * ((q + 1 : ℕ) : ℤ)) by
        ext v; simp only [Finset.mem_Icc, Finset.mem_Ico]; push_cast
        rw [mul_add, mul_one]; have ht_eq : (t : ℤ) = (n : ℤ) - 1 := by omega
        omega, prod_Ico_add_mul_nat_X]
  · rw [ite_eq_right hlast]; set rem := t + 1; set r := i % n
    have hr_lt : r < n := Nat.mod_lt i hn; have hi_div : n * (i / n) + r = i := Nat.div_add_mod i n
    have hsplit : Finset.Icc (-(j : ℤ)) (i : ℤ) =
        Finset.Ico (-(j : ℤ)) (-(j : ℤ) + (n : ℤ) * (q : ℤ)) ∪
          Finset.Icc ((i : ℤ) + 1 - (rem : ℤ)) (i : ℤ) := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        rw [Finset.mem_Ico] at h1; rw [Finset.mem_Icc] at h2; omega),
      prod_Ico_add_mul_nat_X, mul_comm (znTotalPS n ^ q)]
    have hshift_mod : (∏ v ∈ Finset.Icc ((i : ℤ) + 1 - (rem : ℤ)) (i : ℤ),
          (MvPowerSeries.X (v : ZMod n) : PS n)) =
        ∏ u ∈ Finset.Icc ((r : ℤ) + 1 - (rem : ℤ)) (r : ℤ), MvPowerSeries.X (u : ZMod n) := by
      set k : ℤ := ((i / n : ℕ) : ℤ)
      have hik : (n : ℤ) * k + (r : ℤ) = (i : ℤ) := by dsimp only [k]; exact_mod_cast hi_div
      refine Finset.prod_bij (fun v _ ↦ v - (n : ℤ) * k)
        (fun v hv ↦ by rw [Finset.mem_Icc] at hv ⊢; omega) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
        (fun u hu ↦ ⟨u + (n : ℤ) * k, by rw [Finset.mem_Icc] at hu ⊢; omega,
          add_sub_cancel_right _ _⟩) (fun v _ ↦ by congr 1; push_cast; simp)
    have hnat_Icc (a b : ℕ) : (∏ u ∈ Finset.Icc (a : ℤ) (b : ℤ),
          (MvPowerSeries.X (u : ZMod n) : PS n)) =
        ∏ c ∈ Finset.Icc a b, MvPowerSeries.X (c : ZMod n) :=
      Finset.prod_bij (fun u _ ↦ u.toNat) (fun u hu ↦ by rw [Finset.mem_Icc] at hu ⊢; omega)
        (fun u₁ hu₁ u₂ hu₂ h ↦ by rw [Finset.mem_Icc] at hu₁ hu₂; omega)
        (fun (c : ℕ) hc ↦ ⟨(c : ℤ), by rw [Finset.mem_Icc] at hc ⊢; omega, Int.toNat_natCast c⟩)
        (fun u hu ↦ by rw [Finset.mem_Icc] at hu; congr 1; rw [← Int.cast_natCast,
          Int.toNat_of_nonneg (by omega)])
    rw [hshift_mod]; by_cases hrt : r ≤ t
    · rw [ite_eq_left hrt, znCompBlockPS]
      have hunion : Finset.Icc ((r : ℤ) + 1 - (rem : ℤ)) (r : ℤ) =
          Finset.Icc ((r : ℤ) + 1 - (rem : ℤ)) (-1) ∪ Finset.Icc (0 : ℤ) (r : ℤ) := by
        ext u; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hp1 : (∏ u ∈ Finset.Icc ((r : ℤ) + 1 - (rem : ℤ)) (-1),
            (MvPowerSeries.X (u : ZMod n) : PS n)) =
          ∏ c ∈ Finset.Icc (n + r - rem + 1) (n - 1), MvPowerSeries.X (c : ZMod n) := by
        rw [← hnat_Icc]; refine Finset.prod_bij (fun u _ ↦ u + (n : ℤ))
          (fun u hu ↦ by rw [Finset.mem_Icc] at hu ⊢; omega) (fun _ _ _ _ h ↦ add_right_cancel h)
          (fun v hv ↦ ⟨v - (n : ℤ), by rw [Finset.mem_Icc] at hv ⊢; omega, sub_add_cancel _ _⟩)
          (fun u _ ↦ by congr 1; push_cast; simp)
      have hsdiff : Finset.range n \ Finset.Icc (r + 1) (n + r - rem) =
          Finset.Icc (n + r - rem + 1) (n - 1) ∪ Finset.Icc 0 r := by
        ext c
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc, Finset.mem_union]
        omega
      rw [hunion, Finset.prod_union (Finset.disjoint_left.mpr fun u h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1 h2; omega), hp1, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
        hnat_Icc 0 r, hsdiff, Finset.prod_union (Finset.disjoint_left.mpr fun c h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1 h2; omega)]
    · rw [ite_eq_right hrt, znBlockPS,
        show (r : ℤ) + 1 - (rem : ℤ) = ((r - t : ℕ) : ℤ) by omega, hnat_Icc]

private lemma prod_triangle_bot_eq (n : ℕ) [NeZero n] (M : ℕ) :
    (∏ L ∈ Finset.range (n * (M + 1)), ∏ i ∈ Finset.range (L + 1),
        (1 - znWindowProd n (-(i : ℤ)) ((L - i : ℕ) : ℤ))) =
      (∏ q ∈ Finset.range (M + 1), (1 - znTotalPS n ^ (q + 1)) ^ (q + 1)) ^ n *
        ∏ a ∈ Finset.Ico 1 n, ∏ b ∈ Finset.Ico a n,
          ((∏ m ∈ Finset.range M, (1 - znBlockPS n a b * znTotalPS n ^ (m + 1)) ^ (m + 1)) *
            ((1 - znCompBlockPS n a b) * ∏ m ∈ Finset.range M,
              (1 - znCompBlockPS n a b * znTotalPS n ^ (m + 1)) ^ (1 + m + 1))) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hrow (q : ℕ) {t : ℕ} (ht : t < n) :
      (∏ i ∈ Finset.range (n * q + (t + 1)),
          (1 - znWindowProd n (-(i : ℤ)) ((n * q + t - i : ℕ) : ℤ))) =
        if t = n - 1 then ((1 - znTotalPS n ^ (q + 1)) ^ (q + 1)) ^ n
        else (∏ r ∈ Finset.range (t + 1),
            (1 - znCompBlockPS n (r + 1) (n + r - (t + 1)) * znTotalPS n ^ q) ^ (q + 1)) *
          (∏ r ∈ Finset.Ico (t + 1) n, (1 - znBlockPS n (r - t) r * znTotalPS n ^ q) ^ q) := by
    rw [Finset.prod_congr rfl fun i hi ↦ by
      rw [znWindowProd_bot_eval n ht (Finset.mem_range.mp hi)]]
    by_cases hlast : t = n - 1
    · simp only [hlast, ↓reduceIte, Finset.prod_const, Finset.card_range, ← pow_mul]
      congr 1; rw [Nat.sub_add_cancel hn]; ring
    · simp only [hlast, ↓reduceIte]
      rw [← Finset.prod_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt i hn))]
      have hsplit : Finset.range n = Finset.range (t + 1) ∪ Finset.Ico (t + 1) n := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hfib (r m : ℕ) (hr : r < n) (h1 : n * m + r ≥ n * q + (t + 1))
          (h2 : n * q + (t + 1) + n > n * m + r) :
          ((Finset.range (n * q + (t + 1))).filter fun i ↦ i % n = r).card = m := by
        have hfeq : ((Finset.range (n * q + (t + 1))).filter fun i ↦ i % n = r) =
            (Finset.range m).image fun s ↦ n * s + r := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          refine ⟨fun ⟨hi, hmod⟩ ↦ ⟨i / n, by have := Nat.div_add_mod i n; nlinarith,
            by rw [← hmod, Nat.div_add_mod]⟩,
            fun ⟨s, hs, h⟩ ↦ h ▸ ⟨by nlinarith, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩⟩
        rw [hfeq, Finset.card_image_of_injOn (fun s₁ _ s₂ _ h ↦ by nlinarith), Finset.card_range]
      rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)]; congr 1
      · refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hrt : r ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [Finset.prod_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, ite_eq_left hrt]),
          Finset.prod_const, hfib r (q + 1) (by omega) (by nlinarith) (by nlinarith)]
      · refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hr1 := (Finset.mem_Ico.mp hr).1; have hr2 := (Finset.mem_Ico.mp hr).2
        have hrt : ¬ r ≤ t := by omega
        rw [Finset.prod_congr rfl (fun i hi ↦ by
            rw [(Finset.mem_filter.mp hi).2, ite_eq_right hrt]),
          Finset.prod_const, hfib r q hr2 (by omega) (by omega)]
  have hbij_L : (∏ L ∈ Finset.range (n * (M + 1)), ∏ i ∈ Finset.range (L + 1),
        (1 - znWindowProd n (-(i : ℤ)) ((L - i : ℕ) : ℤ))) =
      ∏ q ∈ Finset.range (M + 1), ∏ t ∈ Finset.range n,
        ∏ i ∈ Finset.range (n * q + (t + 1)),
          (1 - znWindowProd n (-(i : ℤ)) ((n * q + t - i : ℕ) : ℤ)) := by
    rw [← Finset.prod_product']; symm; refine Finset.prod_bij (fun (p : ℕ × ℕ) _ ↦ n * p.1 + p.2)
      (fun p hp ↦ by
        obtain ⟨hq, ht⟩ := Finset.mem_product.mp hp
        rw [Finset.mem_range] at hq ht ⊢; nlinarith)
      (fun ⟨q₁, t₁⟩ hp₁ ⟨q₂, t₂⟩ hp₂ h ↦ by
        obtain ⟨_, ht₁⟩ := Finset.mem_product.mp hp₁; obtain ⟨_, ht₂⟩ := Finset.mem_product.mp hp₂
        rw [Finset.mem_range] at ht₁ ht₂; dsimp only at h; have hm := congrArg (· % n) h
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] at hm
        ext <;> [nlinarith; exact hm])
      (fun L hL ↦ ⟨(L / n, L % n), Finset.mem_product.mpr ⟨Finset.mem_range.mpr <| by
        rw [Finset.mem_range] at hL; exact Nat.div_lt_of_lt_mul (mul_comm n (M + 1) ▸ hL),
        Finset.mem_range.mpr (Nat.mod_lt L hn)⟩, Nat.div_add_mod L n⟩) (fun _ _ ↦ rfl)
  rw [hbij_L, Finset.prod_comm, show Finset.range n = insert (n - 1) (Finset.range (n - 1)) by
      ext t; simp only [Finset.mem_range, Finset.mem_insert]; omega, Finset.prod_insert (by simp)]
  congr 1
  · rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun q _ ↦ by
      rw [hrow q (by omega : n - 1 < n), ite_eq_left rfl]
  · have hrow_off : (∏ t ∈ Finset.range (n - 1), ∏ q ∈ Finset.range (M + 1),
          ∏ i ∈ Finset.range (n * q + (t + 1)),
            (1 - znWindowProd n (-(i : ℤ)) ((n * q + t - i : ℕ) : ℤ))) =
        (∏ t ∈ Finset.range (n - 1), ∏ q ∈ Finset.range (M + 1), ∏ r ∈ Finset.range (t + 1),
            (1 - znCompBlockPS n (r + 1) (n + r - (t + 1)) * znTotalPS n ^ q) ^ (q + 1)) *
        (∏ t ∈ Finset.range (n - 1), ∏ q ∈ Finset.range (M + 1), ∏ r ∈ Finset.Ico (t + 1) n,
            (1 - znBlockPS n (r - t) r * znTotalPS n ^ q) ^ q) := by
      rw [Finset.prod_congr rfl fun t ht ↦ Finset.prod_congr rfl fun q _ ↦ by
        rw [hrow q (by rw [Finset.mem_range] at ht; omega),
          ite_eq_right (by rw [Finset.mem_range] at ht; omega)]]; simp_rw [Finset.prod_mul_distrib]
    have hcomp_bij : (∏ t ∈ Finset.range (n - 1), ∏ q ∈ Finset.range (M + 1),
          ∏ r ∈ Finset.range (t + 1),
            (1 - znCompBlockPS n (r + 1) (n + r - (t + 1)) * znTotalPS n ^ q) ^ (q + 1)) =
        ∏ a ∈ Finset.Ico 1 n, ∏ b ∈ Finset.Ico a n,
          ((1 - znCompBlockPS n a b) * ∏ m ∈ Finset.range M,
            (1 - znCompBlockPS n a b * znTotalPS n ^ (m + 1)) ^ (1 + m + 1)) := by
      rw [Finset.prod_congr rfl (fun _ _ ↦ Finset.prod_comm), Finset.prod_sigma',
        Finset.prod_sigma' _ _ (fun a b ↦ (1 - znCompBlockPS n a b) * ∏ m ∈ Finset.range M,
          (1 - znCompBlockPS n a b * znTotalPS n ^ (m + 1)) ^ (1 + m + 1))]
      refine Finset.prod_bij (fun p _ ↦ ⟨p.2 + 1, n + p.2 - (p.1 + 1)⟩)
        (fun ⟨t, r⟩ hp ↦ by
          obtain ⟨ht, hr⟩ := Finset.mem_sigma.mp hp; dsimp only at ht hr ⊢
          rw [Finset.mem_range] at ht hr
          rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Ico]; dsimp only
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
        (fun ⟨t₁, r₁⟩ hp₁ ⟨t₂, r₂⟩ hp₂ h ↦ by
          obtain ⟨ht₁, hr₁⟩ := Finset.mem_sigma.mp hp₁; obtain ⟨ht₂, hr₂⟩ := Finset.mem_sigma.mp hp₂
          dsimp only at ht₁ hr₁ ht₂ hr₂ h; rw [Finset.mem_range] at ht₁ hr₁ ht₂ hr₂
          have h1 := congrArg Sigma.fst h; have h2 := congrArg Sigma.snd h
          dsimp only at h1 h2; congr 1 <;> omega)
        (fun ⟨a, b⟩ hab ↦ by
          obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hab; rw [Finset.mem_Ico] at ha hb
          dsimp only at ha hb; refine ⟨⟨n + a - 2 - b, a - 1⟩, ?_,
            Sigma.ext (by dsimp only; omega) (heq_of_eq (by dsimp only; omega))⟩
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only
          exact ⟨by omega, by omega⟩)
        (fun ⟨t, r⟩ _ ↦ by
          dsimp only; rw [Finset.prod_range_succ', pow_zero, mul_one, zero_add, pow_one, mul_comm]
          congr 1; exact Finset.prod_congr rfl fun m _ ↦
            by rw [show m + 1 + 1 = 1 + m + 1 by omega])
    have hblk_bij : (∏ t ∈ Finset.range (n - 1), ∏ q ∈ Finset.range (M + 1),
          ∏ r ∈ Finset.Ico (t + 1) n, (1 - znBlockPS n (r - t) r * znTotalPS n ^ q) ^ q) =
        ∏ a ∈ Finset.Ico 1 n, ∏ b ∈ Finset.Ico a n,
          ∏ m ∈ Finset.range M, (1 - znBlockPS n a b * znTotalPS n ^ (m + 1)) ^ (m + 1) := by
      rw [Finset.prod_congr rfl (fun _ _ ↦ Finset.prod_comm), Finset.prod_sigma',
        Finset.prod_sigma' _ _ (fun a b ↦ ∏ m ∈ Finset.range M,
          (1 - znBlockPS n a b * znTotalPS n ^ (m + 1)) ^ (m + 1))]
      refine Finset.prod_bij (fun p _ ↦ ⟨p.2 - p.1, p.2⟩)
        (fun ⟨t, r⟩ hp ↦ by
          obtain ⟨ht, hr⟩ := Finset.mem_sigma.mp hp; dsimp only at ht hr ⊢
          rw [Finset.mem_range] at ht; rw [Finset.mem_Ico] at hr
          rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_Ico]; dsimp only
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
        (fun ⟨t₁, r₁⟩ hp₁ ⟨t₂, r₂⟩ hp₂ h ↦ by
          obtain ⟨ht₁, hr₁⟩ := Finset.mem_sigma.mp hp₁; obtain ⟨ht₂, hr₂⟩ := Finset.mem_sigma.mp hp₂
          dsimp only at ht₁ hr₁ ht₂ hr₂ h; rw [Finset.mem_range] at ht₁ ht₂
          rw [Finset.mem_Ico] at hr₁ hr₂; have h1 := congrArg Sigma.fst h
          have h2 := congrArg Sigma.snd h; dsimp only at h1 h2; congr 1; omega)
        (fun ⟨a, b⟩ hab ↦ by
          obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hab; rw [Finset.mem_Ico] at ha hb
          dsimp only at ha hb; refine ⟨⟨b - a, b⟩, ?_, Sigma.ext (by dsimp only; omega)
            (HEq.refl _)⟩
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]; dsimp only
          exact ⟨by omega, by omega, by omega⟩)
        (fun ⟨t, r⟩ _ ↦ by dsimp only; rw [Finset.prod_range_succ', pow_zero, mul_one])
    rw [hrow_off, hcomp_bij, hblk_bij, mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ (Finset.prod_mul_distrib).symm

private lemma ket_normal_form_bot_bot (n : ℕ) {τ : ℤ → ℤ} {B : ℕ} (hB : τ B ≠ 1) :
    znStepChain n τ B ⊥ (2 * B + 1) (⊥ : YoungDiagram).transpose =
      (znCommDen n τ (-(B : ℤ) - 1) B)⁻¹ := by
  have htop : (B : ℤ) - ((2 * B + 1 : ℕ) : ℤ) = -(B : ℤ) - 1 := by push_cast; ring
  have htop1 : -(B : ℤ) - 1 + 1 = -(B : ℤ) := by ring
  have hbot_tr : (⊥ : YoungDiagram).transpose = ⊥ := by ext; simp
  rw [znStepChain_eq_normal_form n hB ⊥ (2 * B + 1), htop, htop1, hbot_tr]
  have hket : gammaPlusListProd (znPlusArgs n τ B (2 * B + 1)) (partKet (PS n) ⊥) =
      partKet (PS n) ⊥ := by
    ext ξ; rw [gammaPlusListProd_partKet_apply]
    by_cases hξ : ξ = ⊥
    · subst hξ; rw [TauCeti.skewSchurPoly_self, map_one]
      exact (congrArg (coeff _) (by simpa using partInner_partKet (R := PS n) ⊥ ⊥)).symm
    · rw [TauCeti.skewSchurPoly_eq_zero_of_not_le (by simpa [le_bot_iff] using hξ), map_zero]
      have h0 := partInner_partKet (R := PS n) ξ ⊥
      rw [partInner_partKet_left, ite_eq_right hξ] at h0; exact (congrArg (coeff _) h0).symm
  have hw : compWeightOp (znWindowProd n (-(B : ℤ)) B) (toCompPartFock (PS n) (partKet (PS n) ⊥)) =
      compKet (PS n) ⊥ := by
    funext ξ; rw [compWeightOp_apply]
    change znWindowProd n (-(B : ℤ)) B ^ ξ.card * compKet (PS n) ⊥ ξ = compKet (PS n) ⊥ ξ
    rw [compKet_apply]; by_cases hξ : ξ = ⊥
    · subst hξ; have hc0 : (⊥ : YoungDiagram).card = 0 := rfl; rw [hc0, pow_zero, one_mul]
    · simp [hξ]
  rw [hket, hw]
  change (znCommDen n τ (-(B : ℤ) - 1) B)⁻¹ *
      applyGammaMinusList (znMinusArgs n τ B (2 * B + 1)) (compKet (PS n) ⊥) ⊥ = _
  rw [applyGammaMinusList_compKet_apply, TauCeti.skewSchurPoly_self, map_one, mul_one]

theorem coeff_extraPartitionSeries_bot_bot_eq_inv_znCommDen (n : ℕ) (ν : YoungDiagram)
    {d : ZMod n →₀ ℕ} {B : ℕ} (hB : znLegBound ⊥ ⊥ ν + d.degree < B) :
    coeff d (extraPartitionSeries (znColoring n) ⊥ ⊥ ν) =
      coeff d ((znCommDen n ν.transpose.edgeSeq (-(B : ℤ) - 1) B)⁻¹) := by
  have hB_neg : ν.transpose.edgeSeq B = -1 := YoungDiagram.edgeSeq_eq_neg_one_of_ge <| by
    rw [YoungDiagram.rowLen_transpose, znLegBound_def] at *
    have := le_max_left (max ((⊥ : YoungDiagram).rowLen 0) (ν.colLen 0))
      (max ((⊥ : YoungDiagram).colLen 0) (ν.rowLen 0))
    have := le_max_right ((⊥ : YoungDiagram).rowLen 0) (ν.colLen 0); omega
  rw [coeff_extraPartitionSeries_eq_znStepChain n ⊥ ⊥ ν hB, znBaseDeg_bot_bot, add_zero,
    ket_normal_form_bot_bot n (by rw [hB_neg]; decide)]

/-- **Zero-leg $\mathbb{Z}_n$-vertex formula** (Theorem 2.21 at $\lambda = \mu = \nu = \emptyset$,
line 564): $V_{\emptyset\emptyset\emptyset}^{\mathbb{Z}_n} = \mathbf{M}(1, \tilde{q})^n
\prod_{0 < a \le b < n} \widetilde{\mathbf{M}}(\tilde{q}_a \cdots \tilde{q}_b, \tilde{q})$. -/
theorem dtZnVertex_bot_bot_bot (n : ℕ) [NeZero n] :
    dtZnVertex n ⊥ ⊥ ⊥ = znZeroLegFormula n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [dtZnVertex_def, orbifoldVertex_bot, ← algebraMap_znZeroLegDen_inv n]; congr 1; ext d
  let K := d.degree; let M := K + 1; let B := n * (M + 1)
  have hbot_tr : (⊥ : YoungDiagram).transpose = ⊥ := by ext; simp
  have hB_gt : znLegBound ⊥ ⊥ ⊥ + K < B := by
    rw [znLegBound_def]; simp only [YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot, max_self,
      zero_add]; dsimp only [B, M]; nlinarith
  rw [coeff_extraPartitionSeries_bot_bot_eq_inv_znCommDen n ⊥ hB_gt]
  refine coeff_inv_eq_of_le (by rw [constantCoeff_znCommDen]; exact one_ne_zero)
    (by rw [constantCoeff_znZeroLegDen]; exact one_ne_zero) (fun e he ↦ ?_) le_rfl
  let S_all := (Finset.Icc (-(B : ℤ) - 1) B ×ˢ Finset.Icc (-(B : ℤ) - 1) B).filter
    fun p ↦ p.1 < p.2 ∧ (⊥ : YoungDiagram).edgeSeq p.1 = 1 ∧ (⊥ : YoungDiagram).edgeSeq p.2 ≠ 1
  let S_low := S_all.filter fun p ↦ p.2 - p.1 ≤ (B : ℤ)
  let S_high := S_all.filter fun p ↦ ¬ p.2 - p.1 ≤ (B : ℤ)
  have hsplit_S : znCommDen n (⊥ : YoungDiagram).edgeSeq (-(B : ℤ) - 1) B =
      (∏ p ∈ S_low, (1 - znWindowProd n (p.1 + 1) p.2)) *
        (∏ p ∈ S_high, (1 - znWindowProd n (p.1 + 1) p.2)) := by
    rw [znCommDen_def, ← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
      Finset.filter_union_filter_not_eq]
  have hsign : ∀ p ∈ S_all, p.1 < 0 ∧ 0 ≤ p.2 := fun p hp ↦ by
    obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hp; rw [YoungDiagram.edgeSeq_bot] at h1 h2
    refine ⟨?_, ?_⟩
    · by_cases hp1 : p.1 < 0; · exact hp1
      · rw [ite_eq_right hp1] at h1; omega
    · by_cases hp2 : p.2 < 0
      · rw [ite_eq_left hp2] at h2; exact absurd rfl h2
      · omega
  have hlow_eq : (∏ p ∈ S_low, (1 - znWindowProd n (p.1 + 1) p.2)) =
      ∏ L ∈ Finset.range B, ∏ i ∈ Finset.range (L + 1),
        (1 - znWindowProd n (-(i : ℤ)) ((L - i : ℕ) : ℤ)) := by
    symm; rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun q _ ↦ (-(q.2 : ℤ) - 1, ((q.1 - q.2 : ℕ) : ℤ)))
      (fun ⟨L, i⟩ hq ↦ by
        obtain ⟨hL, hi⟩ := Finset.mem_sigma.mp hq; dsimp only at hL hi ⊢
        rw [Finset.mem_range] at hL hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, by omega, ?_, ?_⟩, by omega⟩
        · rw [YoungDiagram.edgeSeq_bot, ite_eq_left (by omega)]
        · rw [YoungDiagram.edgeSeq_bot, ite_eq_right (by omega)]; decide)
      (fun ⟨L₁, i₁⟩ hq₁ ⟨L₂, i₂⟩ hq₂ h ↦ by
        obtain ⟨hL₁, hi₁⟩ := Finset.mem_sigma.mp hq₁; obtain ⟨hL₂, hi₂⟩ := Finset.mem_sigma.mp hq₂
        dsimp only at hL₁ hi₁ hL₂ hi₂ h; rw [Finset.mem_range] at hL₁ hi₁ hL₂ hi₂
        have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
        dsimp only at h1 h2; congr 1 <;> omega)
      (fun ⟨a, b⟩ hp ↦ by
        obtain ⟨hp_all, hle⟩ := Finset.mem_filter.mp hp
        obtain ⟨ha0, hb0⟩ := hsign ⟨a, b⟩ hp_all; have hlt := (Finset.mem_filter.mp hp_all).2.1
        obtain ⟨haB, hbB⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp_all).1
        rw [Finset.mem_Icc] at haB hbB; dsimp only at haB hbB hle hlt ⊢
        refine ⟨⟨(b - a - 1).toNat, (-a - 1).toNat⟩, ?_,
          Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; exact ⟨by omega,
          by omega⟩)
      (fun ⟨L, i⟩ hq ↦ by
        obtain ⟨_, hi⟩ := Finset.mem_sigma.mp hq; dsimp only at hi ⊢; rw [Finset.mem_range] at hi
        rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring])
  have hrem : coeff e (znCommDen n (⊥ : YoungDiagram).edgeSeq (-(B : ℤ) - 1) B) =
      coeff e (∏ p ∈ S_low, (1 - znWindowProd n (p.1 + 1) p.2)) := by
    rw [hsplit_S]; refine coeff_mul_prod_one_sub_eq _ S_high _ (fun p hp f hf ↦ ?_) he
    obtain ⟨hp_all, hgt⟩ := Finset.mem_filter.mp hp; have hlt := (Finset.mem_filter.mp hp_all).2.1
    exact coeff_znWindowProd_eq_zero_of_lt n (by omega) (by dsimp only [B, M] at hgt; nlinarith)
  have hpow_l (f : ZMod n →₀ ℕ) (hf : f.degree ≤ K) :
      coeff f (∏ q ∈ Finset.range (M + 1), (1 - znTotalPS n ^ (q + 1)) ^ (q + 1)) =
        coeff f (macMahonTail 1 (znTotalPS n) 0) := by
    simpa only [one_mul, zero_add] using (coeff_macMahonTail_eq_prod (w₀ := 1)
      (constantCoeff_znTotalPS n) 0 (Nat.lt_succ_of_le (hf.trans (Nat.le_succ K)))).symm
  have hblk_l (a b : ℕ) (f : ZMod n →₀ ℕ) (hf : f.degree ≤ K) :
      coeff f (∏ m ∈ Finset.range M, (1 - znBlockPS n a b * znTotalPS n ^ (m + 1)) ^ (m + 1)) =
        coeff f (macMahonTail (znBlockPS n a b) (znTotalPS n) 0) := by
    simpa only [zero_add] using (coeff_macMahonTail_eq_prod (w₀ := znBlockPS n a b)
      (constantCoeff_znTotalPS n) 0 (Nat.lt_succ_of_le hf)).symm
  have hcmp_l (a b : ℕ) (f : ZMod n →₀ ℕ) (hf : f.degree ≤ K) :
      coeff f (∏ m ∈ Finset.range M,
          (1 - znCompBlockPS n a b * znTotalPS n ^ (m + 1)) ^ (1 + m + 1)) =
        coeff f (macMahonTail (znCompBlockPS n a b) (znTotalPS n) 1) :=
    (coeff_macMahonTail_eq_prod (w₀ := znCompBlockPS n a b)
      (constantCoeff_znTotalPS n) 1 (Nat.lt_succ_of_le hf)).symm
  rw [hbot_tr] at *; rw [hrem, hlow_eq, prod_triangle_bot_eq n M, znZeroLegDen]
  refine coeff_mul_eq_of_le (fun _ hf ↦ coeff_pow_eq_of_le hpow_l n hf)
    (fun _ hf ↦ coeff_finset_prod_eq_of_le _ (fun a _ _ hg ↦
      coeff_finset_prod_eq_of_le _ (fun b _ _ hu ↦ coeff_mul_eq_of_le (hblk_l a b)
        (fun _ hv ↦ coeff_mul_eq_of_le (fun _ _ ↦ rfl) (hcmp_l a b) hv) hu) hg) hf) he

end ZeroLegZnVertex

/-! ### 2. One-leg orbifold $\mathbb{Z}_n$-vertex (`dtZnVertex_bot_bot` & `n = 4`) -/

section OneLegZnVertex

private def stepSeq (m s : ℤ) : ℤ := if s < m then 1 else -1
private lemma stepSeq_zero : stepSeq 0 = (⊥ : YoungDiagram).edgeSeq :=
  funext fun s ↦ by rw [stepSeq, YoungDiagram.edgeSeq_bot]
private lemma stepSeq_eq_one_iff {m s : ℤ} : stepSeq m s = 1 ↔ s < m := by
  rw [stepSeq]; split_ifs with h <;> simp [h]
private lemma stepSeq_ne_one_iff {m s : ℤ} : stepSeq m s ≠ 1 ↔ m ≤ s := by
  rw [Ne, stepSeq_eq_one_iff, not_lt]

private lemma rename_znWindowProd (n : ℕ) (m a b : ℤ) :
    rename (Equiv.addLeft (-(m : ZMod n))) (znWindowProd n a b) =
      znWindowProd n (a + m) (b + m) := by
  rw [znWindowProd_def, znWindowProd_def, map_prod]
  refine Finset.prod_bij (fun u _ ↦ u + m)
    (fun u hu ↦ by rw [Finset.mem_Icc] at hu ⊢; omega) (fun _ _ _ _ h ↦ add_right_cancel h)
    (fun v hv ↦ ⟨v - m, by rw [Finset.mem_Icc] at hv ⊢; omega, sub_add_cancel v m⟩)
    (fun u _ ↦ by
      rw [rename_X]; change MvPowerSeries.X (-(m : ZMod n) + ((-u : ℤ) : ZMod n)) = _
      congr 1; push_cast; ring)

private lemma rename_znCommDen_stepSeq_zero (n : ℕ) (m a b : ℤ) :
    rename (Equiv.addLeft (-(m : ZMod n))) (znCommDen n (stepSeq 0) a b) =
      znCommDen n (stepSeq m) (a + m) (b + m) := by
  rw [znCommDen_def, znCommDen_def, map_prod]
  refine Finset.prod_bij (fun p _ ↦ (p.1 + m, p.2 + m))
    (fun p hp ↦ by
      obtain ⟨hprod, hlt, h1, h2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod; rw [Finset.mem_Icc] at hp1 hp2
      rw [stepSeq_eq_one_iff] at h1; rw [stepSeq_ne_one_iff] at h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        by omega, stepSeq_eq_one_iff.mpr (by omega), stepSeq_ne_one_iff.mpr (by omega)⟩)
    (fun _ _ _ _ h ↦ by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      dsimp only at h1 h2; ext <;> omega)
    (fun q hq ↦ by
      obtain ⟨hprod, hlt, h1, h2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hprod; rw [Finset.mem_Icc] at hq1 hq2
      rw [stepSeq_eq_one_iff] at h1; rw [stepSeq_ne_one_iff] at h2
      exact ⟨(q.1 - m, q.2 - m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
        by omega, stepSeq_eq_one_iff.mpr (by omega), stepSeq_ne_one_iff.mpr (by omega)⟩,
        by ext <;> dsimp only <;> omega⟩)
    (fun p _ ↦ by
      rw [map_sub, map_one, rename_znWindowProd, show p.1 + 1 + m = p.1 + m + 1 by ring])

private lemma coeff_shift_extraPartitionSeries_bot (n : ℕ) (m : ℤ)
    {d : ZMod n →₀ ℕ} {B : ℕ} (hB : d.degree + m.natAbs < B) :
    coeff d (rename (Equiv.addLeft (-(m : ZMod n))) (extraPartitionSeries (znColoring n) ⊥ ⊥ ⊥)) =
      coeff d ((znCommDen n (stepSeq m) (-(B : ℤ) - 1) B)⁻¹) := by
  classical
  let ev := Equiv.addLeft (-(m : ZMod n)); let K := d.degree; let B₀ := K + 1
  have hbot_tr : (⊥ : YoungDiagram).transpose = ⊥ := by ext; simp
  have hdeg_symm : ∀ u : ZMod n →₀ ℕ, (Finsupp.embDomain ev.toEmbedding u).degree = u.degree :=
    fun u ↦ by
      rw [Finsupp.degree_apply, Finsupp.degree_apply, Finsupp.embDomain_eq_mapDomain,
        Finsupp.mapDomain_support_of_injective ev.toEmbedding.injective,
        Finset.sum_image (fun _ _ _ _ h ↦ ev.toEmbedding.injective h)]
      exact Finset.sum_congr rfl fun c _ ↦
        Finsupp.mapDomain_apply_of_injective ev.toEmbedding.injective u c
  have hc0 : constantCoeff (znCommDen n (stepSeq 0) (-(B₀ : ℤ) - 1) B₀) ≠ 0 := by
    rw [constantCoeff_znCommDen]; exact one_ne_zero
  have hcm : constantCoeff (znCommDen n (stepSeq m) (-(B₀ : ℤ) - 1 + m) ((B₀ : ℤ) + m)) ≠ 0 := by
    rw [constantCoeff_znCommDen]; exact one_ne_zero
  have hren_inv : rename ev ((znCommDen n (stepSeq 0) (-(B₀ : ℤ) - 1) B₀)⁻¹) =
      (znCommDen n (stepSeq m) (-(B₀ : ℤ) - 1 + m) ((B₀ : ℤ) + m))⁻¹ :=
    (MvPowerSeries.eq_inv_iff_mul_eq_one hcm).mpr <| by
      rw [← rename_znCommDen_stepSeq_zero, ← map_mul, MvPowerSeries.inv_mul_cancel _ hc0, map_one]
  have hstep1 : coeff d (rename ev (extraPartitionSeries (znColoring n) ⊥ ⊥ ⊥)) =
      coeff d ((znCommDen n (stepSeq m) (-(B₀ : ℤ) - 1 + m) ((B₀ : ℤ) + m))⁻¹) := by
    rw [← hren_inv]
    obtain ⟨d₀, rfl⟩ : ∃ d₀, Finsupp.embDomain ev.toEmbedding d₀ = d :=
      ⟨d.comapDomain ev ev.injective.injOn, by
        ext c; obtain ⟨g, rfl⟩ := ev.surjective c
        simp [Finsupp.embDomain_apply, Finsupp.comapDomain_apply]⟩
    rw [show rename ev (extraPartitionSeries (znColoring n) ⊥ ⊥ ⊥) =
        rename ev.toEmbedding (extraPartitionSeries (znColoring n) ⊥ ⊥ ⊥) from rfl,
      show rename ev ((znCommDen n (stepSeq 0) (-(B₀ : ℤ) - 1) B₀)⁻¹) =
        rename ev.toEmbedding ((znCommDen n (stepSeq 0) (-(B₀ : ℤ) - 1) B₀)⁻¹) from rfl,
      coeff_embDomain_rename, coeff_embDomain_rename, stepSeq_zero]
    have hd₀ : d₀.degree ≤ K := by rw [← hdeg_symm d₀]
    have hB₀ : znLegBound ⊥ ⊥ ⊥ + d₀.degree < B₀ := by
      rw [znLegBound_def]; simp; dsimp only [B₀]; omega
    simpa only [hbot_tr] using coeff_extraPartitionSeries_bot_bot_eq_inv_znCommDen n ⊥ hB₀
  rw [hstep1]
  refine coeff_inv_eq_of_le hcm (by rw [constantCoeff_znCommDen]; exact one_ne_zero)
    (fun f hf ↦ ?_) le_rfl
  let S_big := (Finset.Icc (-(B : ℤ) - 1) B ×ˢ Finset.Icc (-(B : ℤ) - 1) B).filter
    fun p ↦ p.1 < p.2 ∧ stepSeq m p.1 = 1 ∧ stepSeq m p.2 ≠ 1
  let S_small := (Finset.Icc (-(B₀ : ℤ) - 1 + m) ((B₀ : ℤ) + m) ×ˢ
    Finset.Icc (-(B₀ : ℤ) - 1 + m) ((B₀ : ℤ) + m)).filter
      fun p ↦ p.1 < p.2 ∧ stepSeq m p.1 = 1 ∧ stepSeq m p.2 ≠ 1
  have hsub : S_small ⊆ S_big := fun p hp ↦ by
    obtain ⟨hprod, hcond⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod; rw [Finset.mem_Icc] at hp1 hp2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by dsimp only [B₀] at hp1; omega, by dsimp only [B₀] at hp1; omega⟩,
       Finset.mem_Icc.mpr ⟨by dsimp only [B₀] at hp2; omega, by dsimp only [B₀] at hp2; omega⟩⟩,
      hcond⟩
  rw [znCommDen_def, znCommDen_def, show (Finset.Icc (-(B₀ : ℤ) - 1 + m) _ ×ˢ _).filter _ = S_small
    from rfl, show (Finset.Icc (-(B : ℤ) - 1) B ×ˢ _).filter _ = S_big from rfl,
    ← Finset.union_sdiff_of_subset hsub, Finset.prod_union disjoint_sdiff_self_right]
  symm; refine coeff_mul_prod_one_sub_eq _ (S_big \ S_small) _ (fun p hp g hg ↦ ?_) hf
  obtain ⟨hp_big, hp_not⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨_, hlt, h1, h2⟩ := Finset.mem_filter.mp hp_big
  rw [stepSeq_eq_one_iff] at h1; rw [stepSeq_ne_one_iff] at h2
  have hout : p.1 < -(B₀ : ℤ) - 1 + m ∨ (B₀ : ℤ) + m < p.2 := by
    by_contra hboth; push Not at hboth
    exact hp_not (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hboth.1, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, hboth.2⟩⟩,
      hlt, stepSeq_eq_one_iff.mpr h1, stepSeq_ne_one_iff.mpr h2⟩)
  exact coeff_znWindowProd_eq_zero_of_lt n (e := g) (by omega)
    (by dsimp only [B₀] at hout; omega)

private noncomputable def znHookDenPS (n : ℕ) (η : YoungDiagram) : PS n :=
  ∏ inv ∈ η.edgeHookInversions, (1 - znWindowProd n (inv.1 + 1) inv.2)
private lemma constantCoeff_znHookDenPS (n : ℕ) (η : YoungDiagram) :
    constantCoeff (znHookDenPS n η) = 1 := by
  rw [znHookDenPS, map_prod]; refine Finset.prod_eq_one fun inv hinv ↦ ?_
  have hlt := (YoungDiagram.mem_edgeHookInversions.mp hinv).1
  rw [map_sub, map_one, constantCoeff_znWindowProd_of_le n (by omega), sub_zero]
private lemma algebraMap_znHookDenPS_inv (n : ℕ) [NeZero n] (ν : YoungDiagram) :
    (algebraMap (PS n) (FormalSeriesField (ZMod n)) (znHookDenPS n ν.transpose))⁻¹ =
      znFactorH n ν := by
  rw [znHookDenPS, znFactorH_eq_prod_edgeHookInversions, map_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun inv hinv ↦ congrArg Inv.inv ?_
  have hlt := (YoungDiagram.mem_edgeHookInversions.mp hinv).1
  rw [map_sub, map_one, znBoldQ_div_znBoldQ_of_le n (by omega),
    show -inv.2 - 1 + 1 = -inv.2 by ring, znWindowProd_eq_prod_Icc_neg, map_prod,
    show -(inv.1 + 1) = -inv.1 - 1 by ring]
  congr 1; exact Finset.prod_congr rfl fun v _ ↦ by rw [znQ_def, qVar_def]

private lemma prod_four_subsets_eq {M α : Type*} [CommMonoid M] [DecidableEq α] (P : Finset α)
    (f : α → M) (S₁ S₂ S₃ S₄ T₁ T₂ T₃ T₄ : Finset α)
    (hS₁ : S₁ ⊆ P) (hS₂ : S₂ ⊆ P) (hS₃ : S₃ ⊆ P) (hS₄ : S₄ ⊆ P)
    (hT₁ : T₁ ⊆ P) (hT₂ : T₂ ⊆ P) (hT₃ : T₃ ⊆ P) (hT₄ : T₄ ⊆ P)
    (hmult : ∀ p ∈ P,
      (if p ∈ S₁ then 1 else 0) + (if p ∈ S₂ then 1 else 0) +
        (if p ∈ S₃ then 1 else 0) + (if p ∈ S₄ then 1 else 0) =
      (if p ∈ T₁ then 1 else 0) + (if p ∈ T₂ then 1 else 0) +
        (if p ∈ T₃ then 1 else 0) + (if p ∈ T₄ then 1 else 0)) :
    (∏ p ∈ S₁, f p) * (∏ p ∈ S₂, f p) * (∏ p ∈ S₃, f p) * (∏ p ∈ S₄, f p) =
      (∏ p ∈ T₁, f p) * (∏ p ∈ T₂, f p) * (∏ p ∈ T₃, f p) * (∏ p ∈ T₄, f p) := by
  have hind (S : Finset α) (hS : S ⊆ P) :
      ∏ p ∈ S, f p = ∏ p ∈ P, f p ^ (if p ∈ S then 1 else 0) := by
    rw [← Finset.prod_subset hS (fun p _ hp ↦ by simp [hp])]
    exact Finset.prod_congr rfl fun p hp ↦ by simp [hp]
  rw [hind S₁ hS₁, hind S₂ hS₂, hind S₃ hS₃, hind S₄ hS₄,
    hind T₁ hT₁, hind T₂ hT₂, hind T₃ hT₃, hind T₄ hT₄]
  simp only [← Finset.prod_mul_distrib, ← pow_add]
  exact Finset.prod_congr rfl fun p hp ↦ congrArg (f p ^ ·) (hmult p hp)

private lemma znCommDen_swap_identity (n : ℕ) {η₀ η : YoungDiagram} {t₀ : ℤ}
    (ht₀_0 : η₀.edgeSeq t₀ = 1) (ht₀1_0 : η₀.edgeSeq (t₀ + 1) = -1)
    (ht₀_1 : η.edgeSeq t₀ = -1) (ht₀1_1 : η.edgeSeq (t₀ + 1) = 1)
    (heq : ∀ s : ℤ, s ≠ t₀ → s ≠ t₀ + 1 → η.edgeSeq s = η₀.edgeSeq s)
    {B : ℕ} (hB_η : max (η.colLen 0) (η.rowLen 0) ≤ B)
    (hB_η₀ : max (η₀.colLen 0) (η₀.rowLen 0) ≤ B) :
    znCommDen n η₀.edgeSeq (-(B : ℤ) - 1) B * znCommDen n (stepSeq t₀) (-(B : ℤ) - 1) B *
        znCommDen n (stepSeq (t₀ + 2)) (-(B : ℤ) - 1) B * znHookDenPS n η =
      znCommDen n η.edgeSeq (-(B : ℤ) - 1) B * znCommDen n (stepSeq (t₀ + 1)) (-(B : ℤ) - 1) B *
        znCommDen n (stepSeq (t₀ + 1)) (-(B : ℤ) - 1) B * znHookDenPS n η₀ := by
  let P := (Finset.Icc (-(B : ℤ) - 1) B ×ˢ Finset.Icc (-(B : ℤ) - 1) B).filter fun p ↦ p.1 < p.2
  have hsub_comm (τ : ℤ → ℤ) :
      ((Finset.Icc (-(B : ℤ) - 1) B ×ˢ Finset.Icc (-(B : ℤ) - 1) B).filter
        fun p ↦ p.1 < p.2 ∧ τ p.1 = 1 ∧ τ p.2 ≠ 1) ⊆ P :=
    fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  have hsub_hook (ξ : YoungDiagram) (hξ : max (ξ.colLen 0) (ξ.rowLen 0) ≤ B) :
      ξ.edgeHookInversions ⊆ P := fun p hp ↦ by
    rw [YoungDiagram.edgeHookInversions_def] at hp
    obtain ⟨hprod, hlt, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod; rw [Finset.mem_Ico] at hp1 hp2
    have := le_max_left (ξ.colLen 0) (ξ.rowLen 0); have := le_max_right (ξ.colLen 0) (ξ.rowLen 0)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, hlt⟩
  rw [znCommDen_def, znCommDen_def, znCommDen_def, znHookDenPS,
    znCommDen_def, znCommDen_def, znHookDenPS]
  refine prod_four_subsets_eq P (fun p ↦ 1 - znWindowProd n (p.1 + 1) p.2) _ _ _ _ _ _ _ _
    (hsub_comm _) (hsub_comm _) (hsub_comm _) (hsub_hook η hB_η)
    (hsub_comm _) (hsub_comm _) (hsub_comm _) (hsub_hook η₀ hB_η₀) fun ⟨a, b⟩ hp ↦ ?_
  obtain ⟨hmemI, hab⟩ := Finset.mem_filter.mp hp
  simp only [Finset.mem_filter, hmemI, hab, true_and, YoungDiagram.mem_edgeHookInversions,
    stepSeq_eq_one_iff, stepSeq_ne_one_iff]
  have ha_pair := η₀.edgeSeq_mem_pair a; have hb_pair := η₀.edgeSeq_mem_pair b
  by_cases ha : a = t₀ ∨ a = t₀ + 1 <;> by_cases hb : b = t₀ ∨ b = t₀ + 1
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl (ne_of_lt hab)
    · simp [ht₀_0, ht₀1_0, ht₀_1, ht₀1_1]
    · exfalso; omega
    · exact absurd rfl (ne_of_lt hab)
  · have hbe := heq b (fun h ↦ hb (Or.inl h)) (fun h ↦ hb (Or.inr h))
    have hb0 : t₀ ≤ b := by rcases ha with rfl | rfl <;> omega
    have hb1 : t₀ + 1 ≤ b := by rcases ha with rfl | rfl <;> omega
    have hb2 : t₀ + 2 ≤ b := by rcases ha with rfl | rfl <;> omega
    rcases ha with rfl | rfl <;> rcases hb_pair with h1 | h1 <;>
      simp [ht₀_0, ht₀1_0, ht₀_1, ht₀1_1, hbe, h1, hb0, hb1, hb2]
  · have hae := heq a (fun h ↦ ha (Or.inl h)) (fun h ↦ ha (Or.inr h))
    have ha0 : a < t₀ := by rcases hb with rfl | rfl <;> omega
    have ha1 : a < t₀ + 1 := by rcases hb with rfl | rfl <;> omega
    have ha2 : a < t₀ + 2 := by rcases hb with rfl | rfl <;> omega
    rcases hb with rfl | rfl <;> rcases ha_pair with h1 | h1 <;>
      simp [ht₀_0, ht₀1_0, ht₀_1, ht₀1_1, hae, h1, ha0, ha1, ha2]
  · have hae := heq a (fun h ↦ ha (Or.inl h)) (fun h ↦ ha (Or.inr h))
    have hbe := heq b (fun h ↦ hb (Or.inl h)) (fun h ↦ hb (Or.inr h))
    rw [hae, hbe]
    have ha1 : a < t₀ ↔ a < t₀ + 1 := by omega
    have ha2 : a < t₀ + 2 ↔ a < t₀ + 1 := by omega
    have hb1 : t₀ ≤ b ↔ t₀ + 1 ≤ b := by omega
    have hb2 : t₀ + 2 ≤ b ↔ t₀ + 1 ≤ b := by omega
    simp only [ha1, ha2, hb1, hb2]

private lemma exists_removable_cell_of_ne_bot {η : YoungDiagram} (hη : η ≠ ⊥) :
    ∃ (η₀ : YoungDiagram) (r₀ c₀ : ℕ),
      (r₀, c₀) ∈ η ∧ (r₀, c₀) ∉ η₀ ∧ η.cells = insert (r₀, c₀) η₀.cells ∧
      η₀.card + 1 = η.card ∧
      (let t₀ : ℤ := (c₀ : ℤ) - (r₀ : ℤ) - 1
       η₀.edgeSeq t₀ = 1 ∧ η₀.edgeSeq (t₀ + 1) = -1 ∧
       η.edgeSeq t₀ = -1 ∧ η.edgeSeq (t₀ + 1) = 1 ∧
       ∀ s : ℤ, s ≠ t₀ → s ≠ t₀ + 1 → η.edgeSeq s = η₀.edgeSeq s) := by
  have h00 : (0, 0) ∈ η := by
    by_contra hnot; apply hη; ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.cells_bot, Finset.notMem_empty, iff_false]
    exact fun hij ↦ hnot (η.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij)
  have hcol0 : 0 < η.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp h00
  set r₀ := η.colLen 0 - 1
  have hrow_r₀ : 0 < η.rowLen r₀ :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  have hrow_gt : ∀ r : ℕ, r₀ < r → η.rowLen r = 0 := fun r hr ↦ by
    by_contra hne; have := YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)); omega
  set c₀ := η.rowLen r₀ - 1
  have hc₀_mem : (r₀, c₀) ∈ η := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  let η₀ : YoungDiagram :=
    { cells := η.cells.erase (r₀, c₀)
      isLowerSet := by
        rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ ⟨hi, hj⟩ h₂; dsimp only at hi hj
        rw [Finset.mem_coe, Finset.mem_erase, YoungDiagram.mem_cells] at h₂ ⊢
        refine ⟨?_, η.up_left_mem hi hj h₂.2⟩; rintro ⟨rfl, rfl⟩
        by_cases hgt : r₀ < i₂
        · have := YoungDiagram.mem_iff_lt_rowLen.mp h₂.2; rw [hrow_gt i₂ hgt] at this; omega
        · have hi_eq : i₂ = r₀ := by omega
          subst hi_eq; have := YoungDiagram.mem_iff_lt_rowLen.mp h₂.2
          exact h₂.1 (Prod.ext rfl (by omega)) }
  have hnot_mem : (r₀, c₀) ∉ η₀ := by rw [← YoungDiagram.mem_cells]; exact Finset.notMem_erase _ _
  have hcells : η.cells = insert (r₀, c₀) η₀.cells :=
    (Finset.insert_erase ((YoungDiagram.mem_cells _).mpr hc₀_mem)).symm
  have hcard : η₀.card + 1 = η.card := by
    change η₀.cells.card + 1 = η.cells.card
    rw [hcells, Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
  have hrow_η₀ : ∀ r : ℕ, η₀.rowLen r = if r = r₀ then c₀ else η.rowLen r := fun r ↦ by
    have hiff : ∀ c, (r, c) ∈ η₀ ↔ (r, c) ∈ η ∧ (r, c) ≠ (r₀, c₀) := fun c ↦ by
      rw [← YoungDiagram.mem_cells, ← YoungDiagram.mem_cells]
      exact ⟨fun h ↦ ⟨Finset.mem_of_mem_erase h, (Finset.mem_erase.mp h).1⟩,
        fun ⟨h1, h2⟩ ↦ Finset.mem_erase.mpr ⟨h2, h1⟩⟩
    by_cases hr : r = r₀
    · subst hr; rw [ite_eq_left rfl]
      refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)
      · obtain ⟨hm1, hne⟩ := (hiff _).mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
        have := YoungDiagram.mem_iff_lt_rowLen.mp hm1; exact hne (Prod.ext rfl (by omega))
      · exact lt_irrefl _ <| YoungDiagram.mem_iff_lt_rowLen.mp <| (hiff _).mpr
          ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by omega),
            fun h ↦ by have := congrArg Prod.snd h; dsimp at this; omega⟩
    · rw [ite_eq_right hr]; exact le_antisymm
        (not_lt.mp fun hlt ↦ lt_irrefl _ <| YoungDiagram.mem_iff_lt_rowLen.mp <|
          ((hiff _).mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)).1)
        (not_lt.mp fun hlt ↦ lt_irrefl _ <| YoungDiagram.mem_iff_lt_rowLen.mp <|
          (hiff _).mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hlt, fun h ↦ hr (congrArg Prod.fst h)⟩)
  refine ⟨η₀, r₀, c₀, hc₀_mem, hnot_mem, hcells, hcard, ?_⟩
  set t₀ : ℤ := (c₀ : ℤ) - (r₀ : ℤ) - 1
  have hbead_r : ∀ r : ℕ, r ≠ r₀ →
      ((η.rowLen r : ℤ) - (r : ℤ) - 1 ≠ t₀ ∧ (η.rowLen r : ℤ) - (r : ℤ) - 1 ≠ t₀ + 1) :=
    fun r hr ↦ by
      by_cases hlt : r < r₀
      · have := η.rowLen_anti r r₀ hlt.le; exact ⟨by omega, by omega⟩
      · rw [hrow_gt r (by omega)]; exact ⟨by omega, by omega⟩
  refine ⟨YoungDiagram.edgeSeq_eq_one_iff.mpr (YoungDiagram.mem_mayaBeadSet_iff.mpr
      ⟨r₀, by rw [hrow_η₀, ite_eq_left rfl]⟩),
    YoungDiagram.edgeSeq_eq_neg_one_iff.mpr (fun hm ↦ by
      obtain ⟨r, hr⟩ := YoungDiagram.mem_mayaBeadSet_iff.mp hm; by_cases heq : r = r₀
      · subst heq; rw [hrow_η₀, ite_eq_left rfl] at hr; omega
      · rw [hrow_η₀, ite_eq_right heq] at hr; exact (hbead_r r heq).2 hr),
    YoungDiagram.edgeSeq_eq_neg_one_iff.mpr (fun hm ↦ by
      obtain ⟨r, hr⟩ := YoungDiagram.mem_mayaBeadSet_iff.mp hm; by_cases heq : r = r₀
      · subst heq; omega
      · exact (hbead_r r heq).1 hr),
    YoungDiagram.edgeSeq_eq_one_iff.mpr (YoungDiagram.mem_mayaBeadSet_iff.mpr ⟨r₀, by omega⟩),
    fun s hs0 hs1 ↦ ?_⟩
  rw [YoungDiagram.edgeSeq_def, YoungDiagram.edgeSeq_def]
  have hiff : s ∈ η.mayaBeadSet ↔ s ∈ η₀.mayaBeadSet := by
    simp only [YoungDiagram.mem_mayaBeadSet_iff]
    refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨r, ?_⟩⟩
    · have hne : r ≠ r₀ := fun heq ↦ hs1 (by subst heq; omega)
      rwa [hrow_η₀, ite_eq_right hne]
    · have hne : r ≠ r₀ := fun heq ↦
        hs0 (by subst heq; rw [hrow_η₀, ite_eq_left rfl] at hr; exact hr.symm)
      rwa [hrow_η₀, ite_eq_right hne] at hr
  simp only [hiff]

private lemma znFactorO_eq_prod_color_base (n : ℕ) [NeZero n] (ν : YoungDiagram) :
    znFactorO n ν = ∏ k : ZMod n,
      ((znShiftEquiv n k (znZeroLegFormula n)) ^ (-2 : ℤ) *
        znShiftEquiv n (k - 1) (znZeroLegFormula n) *
        znShiftEquiv n (k + 1) (znZeroLegFormula n)) ^ (znDiagColorCount n ν k : ℤ) := by
  have hv_ne : ∀ k : ZMod n, znShiftEquiv n k (znZeroLegFormula n) ≠ 0 := fun k ↦ by
    rw [← dtZnVertex_bot_bot_bot n]
    exact (znShiftEquiv n k).map_ne_zero_iff.mpr (dtZnVertex_ne_zero n ⊥ ⊥ ⊥)
  rw [znFactorO_def]; simp_rw [zpow_add₀ (hv_ne _)]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hp1 : (∏ k : ZMod n,
        (znShiftEquiv n k (znZeroLegFormula n)) ^ (znDiagColorCount n ν (k + 1) : ℤ)) =
      ∏ k : ZMod n,
        (znShiftEquiv n (k - 1) (znZeroLegFormula n)) ^ (znDiagColorCount n ν k : ℤ) :=
    (Equiv.prod_comp (Equiv.subRight (1 : ZMod n)) _).symm.trans <|
      Finset.prod_congr rfl fun k _ ↦ by simp
  have hp2 : (∏ k : ZMod n,
        (znShiftEquiv n k (znZeroLegFormula n)) ^ (znDiagColorCount n ν (k - 1) : ℤ)) =
      ∏ k : ZMod n,
        (znShiftEquiv n (k + 1) (znZeroLegFormula n)) ^ (znDiagColorCount n ν k : ℤ) :=
    (Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) _).symm.trans <|
      Finset.prod_congr rfl fun k _ ↦ by simp
  rw [hp1, hp2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by
    rw [mul_zpow, mul_zpow, ← zpow_mul, neg_mul, two_mul, neg_add_rev]

private lemma dtZnVertex_bot_bot_eq_algebraMap (n : ℕ) [NeZero n] (ν : YoungDiagram) :
    dtZnVertex n ⊥ ⊥ ν =
      algebraMap (PS n) (FormalSeriesField (ZMod n))
        (extraPartitionSeries (znColoring n) ⊥ ⊥ ν) := by
  have hdbl : Asymptotic3DPartition.doubleTripleLegFinset ⊥ ⊥ ν = ∅ := by
    ext x; rw [Asymptotic3DPartition.mem_doubleTripleLegFinset,
      Asymptotic3DPartition.mem_legUnion_and_boxWeight_ne_zero_iff]; simp
  rw [dtZnVertex_def, orbifoldVertex_eq_prod]
  suffices h1 : (∏ g : ZMod n,
        (algebraMap (PS n) (FormalSeriesField (ZMod n)) (MvPowerSeries.X g)) ^
          ((⊥ : Asymptotic3DPartition ⊥ ⊥ ν).renormCount (znColoring n) g)) = 1 by
    rw [h1, one_mul]
  exact Finset.prod_eq_one fun g _ ↦ by
    rw [Asymptotic3DPartition.renormCount_bot_eq_sum, hdbl, Finset.filter_empty, Finset.sum_empty,
      zpow_zero]

private lemma mul_cancel_three_inv {R : Type*} [CommRing R] (a b c d e f a' b' c' d' e' f' : R)
    (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) (hd : IsUnit d) (he : IsUnit e) (hf : IsUnit f)
    (ha' : a * a' = 1) (hb' : b * b' = 1) (hc' : c * c' = 1)
    (hd' : d * d' = 1) (he' : e * e' = 1) (hf' : f * f' = 1)
    {x y : R} (hxy : d * e * f * x = a * b * c * y) :
    a' * b' * c' * x = d' * e' * f' * y := by
  refine (((((ha.mul hb).mul hc).mul hd).mul he).mul hf).mul_left_cancel ?_
  have hL : (a * b * c * d * e * f) * (a' * b' * c' * x) = d * e * f * x := by
    calc (a * b * c * d * e * f) * (a' * b' * c' * x) =
          d * e * f * (a * a') * (b * b') * (c * c') * x := by ring
      _ = d * e * f * x := by rw [ha', hb', hc', mul_one, mul_one, mul_one]
  have hR : (a * b * c * d * e * f) * (d' * e' * f' * y) = a * b * c * y := by
    calc (a * b * c * d * e * f) * (d' * e' * f' * y) =
          a * b * c * (d * d') * (e * e') * (f * f') * y := by ring
      _ = a * b * c * y := by rw [hd', he', hf', mul_one, mul_one, mul_one]
  rw [hL, hR, hxy]

/-- **One-leg orbifold $\mathbb{Z}_n$-vertex formula** (Theorem 2.21 at $\lambda = \mu = \emptyset$,
lines 560–567): $V_{\emptyset\emptyset\nu}^{\mathbb{Z}_n} =
V_{\emptyset\emptyset\emptyset}^{\mathbb{Z}_n} \cdot O_\nu \cdot H_\nu$. -/
theorem dtZnVertex_bot_bot (n : ℕ) [NeZero n] (ν : YoungDiagram) :
    dtZnVertex n ⊥ ⊥ ν = znZeroLegFormula n * znFactorO n ν * znFactorH n ν := by
  suffices hcard : ∀ (m : ℕ) (ν : YoungDiagram), ν.card = m →
      dtZnVertex n ⊥ ⊥ ν = znZeroLegFormula n * znFactorO n ν * znFactorH n ν from
    hcard ν.card ν rfl
  intro m; induction m with
  | zero =>
    intro ν h0; have hbot : ν = ⊥ := by
      ext c; simp only [YoungDiagram.mem_cells, YoungDiagram.cells_bot, Finset.notMem_empty,
        iff_false]
      intro hc; have := Finset.card_pos.mpr ⟨c, (YoungDiagram.mem_cells c).mpr hc⟩
      change ν.cells.card = 0 at h0; omega
    subst hbot; rw [dtZnVertex_bot_bot_bot, znFactorO_bot, znFactorH_bot, mul_one, mul_one]
  | succ m ih =>
    intro ν hν_card; set η := ν.transpose
    have hη_ne : η ≠ ⊥ := fun hbot ↦ by
      have h0 : ν.card = 0 := by
        rw [← YoungDiagram.card_transpose, show ν.transpose = η from rfl, hbot]; simp
      omega
    obtain ⟨η₀, r₀, c₀, _, _, hcells, hcard₀, ht₀_0, ht₀1_0, ht₀_1, ht₀1_1, heq⟩ :=
      exists_removable_cell_of_ne_bot hη_ne
    set ν₀ := η₀.transpose; have hη₀_tr : ν₀.transpose = η₀ := YoungDiagram.transpose_transpose η₀
    have hν₀_card : ν₀.card = m := by
      have : η.card = m + 1 := by rw [YoungDiagram.card_transpose, hν_card]
      rw [YoungDiagram.card_transpose]; omega
    set t₀ : ℤ := (c₀ : ℤ) - (r₀ : ℤ) - 1
    let P₀ (s : ℤ) : PS n :=
      rename (Equiv.addLeft (-(s : ZMod n))) (extraPartitionSeries (znColoring n) ⊥ ⊥ ⊥)
    have hps_id : extraPartitionSeries (znColoring n) ⊥ ⊥ ν * P₀ (t₀ + 1) * P₀ (t₀ + 1) *
          znHookDenPS n η =
        extraPartitionSeries (znColoring n) ⊥ ⊥ ν₀ * P₀ t₀ * P₀ (t₀ + 2) * znHookDenPS n η₀ := by
      ext d; let K := d.degree
      let B := K + (t₀.natAbs + 4) + max (znLegBound ⊥ ⊥ ν) (znLegBound ⊥ ⊥ ν₀) +
        max (max (η.colLen 0) (η.rowLen 0)) (max (η₀.colLen 0) (η₀.rowLen 0))
      have hB_ν : ∀ e : ZMod n →₀ ℕ, e.degree ≤ K →
          coeff e (extraPartitionSeries (znColoring n) ⊥ ⊥ ν) =
            coeff e ((znCommDen n η.edgeSeq (-(B : ℤ) - 1) B)⁻¹) :=
        fun e he ↦ coeff_extraPartitionSeries_bot_bot_eq_inv_znCommDen n ν
          (by have := le_max_left (znLegBound ⊥ ⊥ ν) (znLegBound ⊥ ⊥ ν₀); dsimp only [B]; omega)
      have hB_ν₀ : ∀ e : ZMod n →₀ ℕ, e.degree ≤ K →
          coeff e (extraPartitionSeries (znColoring n) ⊥ ⊥ ν₀) =
            coeff e ((znCommDen n η₀.edgeSeq (-(B : ℤ) - 1) B)⁻¹) := fun e he ↦ by
        have := le_max_right (znLegBound ⊥ ⊥ ν) (znLegBound ⊥ ⊥ ν₀)
        simpa only [hη₀_tr] using coeff_extraPartitionSeries_bot_bot_eq_inv_znCommDen n ν₀
          (by dsimp only [B]; omega)
      have hB_P : ∀ s : ℤ, s.natAbs ≤ t₀.natAbs + 2 → ∀ e : ZMod n →₀ ℕ, e.degree ≤ K →
          coeff e (P₀ s) = coeff e ((znCommDen n (stepSeq s) (-(B : ℤ) - 1) B)⁻¹) :=
        fun s hs e he ↦ coeff_shift_extraPartitionSeries_bot n s (by dsimp only [B]; omega)
      have hlhs : coeff d (extraPartitionSeries (znColoring n) ⊥ ⊥ ν * P₀ (t₀ + 1) *
            P₀ (t₀ + 1) * znHookDenPS n η) =
          coeff d ((znCommDen n η.edgeSeq (-(B : ℤ) - 1) B)⁻¹ *
            (znCommDen n (stepSeq (t₀ + 1)) (-(B : ℤ) - 1) B)⁻¹ *
            (znCommDen n (stepSeq (t₀ + 1)) (-(B : ℤ) - 1) B)⁻¹ * znHookDenPS n η) :=
        coeff_mul_eq_of_le (fun e he ↦ coeff_mul_eq_of_le (fun f hf ↦
          coeff_mul_eq_of_le hB_ν (hB_P (t₀ + 1) (by omega)) hf)
          (hB_P (t₀ + 1) (by omega)) he) (fun _ _ ↦ rfl) le_rfl
      have hrhs : coeff d (extraPartitionSeries (znColoring n) ⊥ ⊥ ν₀ * P₀ t₀ *
            P₀ (t₀ + 2) * znHookDenPS n η₀) =
          coeff d ((znCommDen n η₀.edgeSeq (-(B : ℤ) - 1) B)⁻¹ *
            (znCommDen n (stepSeq t₀) (-(B : ℤ) - 1) B)⁻¹ *
            (znCommDen n (stepSeq (t₀ + 2)) (-(B : ℤ) - 1) B)⁻¹ * znHookDenPS n η₀) :=
        coeff_mul_eq_of_le (fun e he ↦ coeff_mul_eq_of_le (fun f hf ↦
          coeff_mul_eq_of_le hB_ν₀ (hB_P t₀ (by omega)) hf)
          (hB_P (t₀ + 2) (by omega)) he) (fun _ _ ↦ rfl) le_rfl
      rw [hlhs, hrhs]; congr 1
      have hu (τ : ℤ → ℤ) : znCommDen n τ (-(B : ℤ) - 1) B *
          (znCommDen n τ (-(B : ℤ) - 1) B)⁻¹ = 1 :=
        MvPowerSeries.mul_inv_cancel _ (by rw [constantCoeff_znCommDen]; exact one_ne_zero)
      exact mul_cancel_three_inv _ _ _ _ _ _ _ _ _ _ _ _
        (isUnit_znCommDen _ _ _ _) (isUnit_znCommDen _ _ _ _) (isUnit_znCommDen _ _ _ _)
        (isUnit_znCommDen _ _ _ _) (isUnit_znCommDen _ _ _ _) (isUnit_znCommDen _ _ _ _)
        (hu _) (hu _) (hu _) (hu _) (hu _) (hu _)
        (znCommDen_swap_identity n ht₀_0 ht₀1_0 ht₀_1 ht₀1_1 heq (B := B)
          (le_trans (le_max_left _ _) (Nat.le_add_left _ _))
          (le_trans (le_max_right _ _) (Nat.le_add_left _ _)))
    have hmap_P₀ : ∀ s : ℤ, algebraMap (PS n) (FormalSeriesField (ZMod n)) (P₀ s) =
        znShiftEquiv n (-(s : ZMod n)) (znZeroLegFormula n) := fun s ↦ by
      rw [znShiftEquiv_def, ← dtZnVertex_bot_bot_bot n, dtZnVertex_def, orbifoldVertex_bot,
        renameFormalSeriesFieldEquiv_algebraMap]
    set k₀ : ZMod n := (r₀ : ZMod n) - (c₀ : ZMod n)
    have hk1 : -((t₀ + 1 : ℤ) : ZMod n) = k₀ := by dsimp only [t₀, k₀]; push_cast; ring
    have hk0 : -(t₀ : ZMod n) = k₀ + 1 := by dsimp only [t₀, k₀]; push_cast; ring
    have hk2 : -((t₀ + 2 : ℤ) : ZMod n) = k₀ - 1 := by dsimp only [t₀, k₀]; push_cast; ring
    have hcnt : ∀ k : ZMod n, znDiagColorCount n ν k =
        znDiagColorCount n ν₀ k + if k = k₀ then 1 else 0 := fun k ↦ by
      rw [znDiagColorCount_def, znDiagColorCount_def, YoungDiagram.bcyCells_def,
        YoungDiagram.bcyCells_def, hη₀_tr, show ν.transpose = η from rfl, hcells,
        Finset.filter_insert]
      have hnot : (r₀, c₀) ∉ η₀.cells := by rwa [YoungDiagram.mem_cells]
      have hnot_f : (r₀, c₀) ∉ η₀.cells.filter (fun p ↦ (p.1 : ZMod n) - (p.2 : ZMod n) = k) :=
        fun hm ↦ hnot (Finset.mem_of_mem_filter _ hm)
      by_cases hk : k = k₀
      · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, Finset.card_insert_of_notMem hnot_f]
      · rw [ite_eq_right (Ne.symm hk), ite_eq_right hk, add_zero]
    have hv_ne : ∀ r : ZMod n, znShiftEquiv n r (znZeroLegFormula n) ≠ 0 := fun r ↦ by
      rw [← dtZnVertex_bot_bot_bot n]
      exact (znShiftEquiv n r).map_ne_zero_iff.mpr (dtZnVertex_ne_zero n ⊥ ⊥ ⊥)
    have hO_step : znFactorO n ν = znFactorO n ν₀ *
        ((znShiftEquiv n k₀ (znZeroLegFormula n)) ^ (-2 : ℤ) *
          znShiftEquiv n (k₀ - 1) (znZeroLegFormula n) *
          znShiftEquiv n (k₀ + 1) (znZeroLegFormula n)) := by
      rw [znFactorO_eq_prod_color_base n ν, znFactorO_eq_prod_color_base n ν₀]
      have hne_base : ∀ k : ZMod n,
          (znShiftEquiv n k (znZeroLegFormula n)) ^ (-2 : ℤ) *
            znShiftEquiv n (k - 1) (znZeroLegFormula n) *
            znShiftEquiv n (k + 1) (znZeroLegFormula n) ≠ 0 := fun k ↦
        mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (hv_ne k)) (hv_ne (k - 1))) (hv_ne (k + 1))
      simp_rw [hcnt, Nat.cast_add, zpow_add₀ (hne_base _)]; rw [Finset.prod_mul_distrib]; congr 1
      rw [Finset.prod_eq_single k₀ (fun k _ hk ↦ by simp [hk])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
    have hfield := congrArg (algebraMap (PS n) (FormalSeriesField (ZMod n))) hps_id
    simp only [map_mul, ← dtZnVertex_bot_bot_eq_algebraMap, hmap_P₀, hk1, hk0, hk2] at hfield
    have hh_ne (ξ : YoungDiagram) :
        algebraMap (PS n) (FormalSeriesField (ZMod n)) (znHookDenPS n ξ) ≠ 0 := by
      rw [Ne, IsFractionRing.to_map_eq_zero_iff]; intro h0
      have hc := congrArg constantCoeff h0; rw [constantCoeff_znHookDenPS, map_zero] at hc
      exact one_ne_zero hc
    have hH : znFactorH n ν =
        (algebraMap (PS n) (FormalSeriesField (ZMod n)) (znHookDenPS n η))⁻¹ :=
      (algebraMap_znHookDenPS_inv n ν).symm
    have hH₀ : znFactorH n ν₀ =
        (algebraMap (PS n) (FormalSeriesField (ZMod n)) (znHookDenPS n η₀))⁻¹ := by
      rw [← algebraMap_znHookDenPS_inv n ν₀, hη₀_tr]
    have := hh_ne η; have := hh_ne η₀; have := hv_ne k₀
    rw [ih ν₀ hν₀_card, hH₀] at hfield; rw [hO_step, hH, zpow_neg, zpow_two]
    field_simp at hfield ⊢; linear_combination hfield

/-- **$n = 4$ one-leg orbifold vertex specialization**:
$V_{\emptyset\emptyset\nu}^{\mathbb{Z}_4} = V_{\emptyset\emptyset\emptyset}^{\mathbb{Z}_4} \cdot
O_\nu \cdot H_\nu$ in terms of `z4ZeroLegFormula`. -/
theorem dtZnVertex_four_bot_bot (ν : YoungDiagram) :
    dtZnVertex 4 ⊥ ⊥ ν =
      z4ZeroLegFormula (znQ 4 0) (znQ 4 1) (znQ 4 2) (znQ 4 3) * znFactorO 4 ν * znFactorH 4 ν := by
  rw [dtZnVertex_bot_bot 4 ν, znZeroLegFormula_four_eq_z4ZeroLegFormula]

end OneLegZnVertex

end Papers.arxiv_2512_24196
