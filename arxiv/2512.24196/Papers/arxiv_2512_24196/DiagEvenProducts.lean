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

/-!
# Even-Square Scalar Infinite Products and MacMahon Bridges (`arXiv:2512.24196v2`, Section 4.3)

Foundational scalar power-series infrastructure for Section 4.3 of Yijie Lin, *"On the 1-leg
Donaldson-Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), proved under
standard Lean axioms:

1. **Total color product and Klein-four permutation helpers**: `qProdPS`, `perm_pairwise_ne`,
   `prod_perm_z2z2`, `X_perm_mul_eq_qProdPS`, `qVar_perm_mul_eq_qProd`.
2. **Even-square $q$-Pochhammer and MacMahon series**: `evenQPochPS`, `doubleEvenQPochPS`,
   `evenMacMahonAux2PS`, degreewise coefficient stabilization, and exact `algebraMap` bridges to
   `qPochhammerInf`, `macMahonAux0`, `macMahonHatAux1`, and `macMahonHatAux2` in
   `FormalSeriesField`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

/-! ### 1. Total color product and Klein-four permutation helpers -/

section ColorProduct

/-- Total power-series color product $q = q_0 q_a q_b q_c \in \mathbb{Q}[[q_0, q_a, q_b, q_c]]$. -/
@[expose] noncomputable def qProdPS : MvPowerSeries Z2Z2 ℚ :=
  MvPowerSeries.X color0 * MvPowerSeries.X colorA *
    MvPowerSeries.X colorB * MvPowerSeries.X colorC

theorem qProdPS_def :
    qProdPS = MvPowerSeries.X color0 * MvPowerSeries.X colorA *
      MvPowerSeries.X colorB * MvPowerSeries.X colorC := rfl

/-- Constant coefficient of `qProdPS` vanishes. -/
theorem constantCoeff_qProdPS : constantCoeff qProdPS = 0 := by
  simp [qProdPS]

/-- Image of `qProdPS` in `FormalSeriesField Z2Z2` is `qProd`. -/
theorem algebraMap_qProdPS :
    algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) qProdPS = qProd := by
  simp only [qProdPS, map_mul, ← qVar_def, qProd_def, q0_def, qa_def, qb_def, qc_def]; ring

/-- `qProdPS` is nonzero in `MvPowerSeries Z2Z2 ℚ`. -/
theorem qProdPS_ne_zero : qProdPS ≠ 0 := by
  intro h
  have := congrArg (algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)) h
  rw [algebraMap_qProdPS, map_zero] at this
  exact qProd_ne_zero this

/-- Any four elements covering `Finset.univ : Finset Z2Z2` are pairwise distinct. -/
theorem perm_pairwise_ne {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) :
    z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₁ ≠ z₄ ∧ z₂ ≠ z₃ ∧ z₂ ≠ z₄ ∧ z₃ ≠ z₄ := by
  have hcard : ({z₁, z₂, z₃, z₄} : Finset Z2Z2).card = 4 := by rw [hperm]; decide
  have hle : ∀ {a b c d : Z2Z2}, a = b → ({a, b, c, d} : Finset Z2Z2).card ≤ 3 := by
    intro a b c d hab; subst hab
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  refine ⟨fun h ↦ by have := hle (c := z₃) (d := z₄) h; omega,
    fun h ↦ by
      have hc : ({z₁, z₃, z₂, z₄} : Finset Z2Z2) = {z₁, z₂, z₃, z₄} := by
        ext x; simp [or_left_comm]
      have := hle (c := z₂) (d := z₄) h; rw [hc] at this; omega,
    fun h ↦ by
      have hc : ({z₁, z₄, z₂, z₃} : Finset Z2Z2) = {z₁, z₂, z₃, z₄} := by
        ext x; simp; tauto
      have := hle (c := z₂) (d := z₃) h; rw [hc] at this; omega,
    fun h ↦ by
      have hc : ({z₂, z₃, z₁, z₄} : Finset Z2Z2) = {z₁, z₂, z₃, z₄} := by
        ext x; simp; tauto
      have := hle (c := z₁) (d := z₄) h; rw [hc] at this; omega,
    fun h ↦ by
      have hc : ({z₂, z₄, z₁, z₃} : Finset Z2Z2) = {z₁, z₂, z₃, z₄} := by
        ext x; simp; tauto
      have := hle (c := z₁) (d := z₃) h; rw [hc] at this; omega,
    fun h ↦ by
      have hc : ({z₃, z₄, z₁, z₂} : Finset Z2Z2) = {z₁, z₂, z₃, z₄} := by
        ext x; simp; tauto
      have := hle (c := z₁) (d := z₂) h; rw [hc] at this; omega⟩

/-- Product of `f` over any permutation `{z₁, z₂, z₃, z₄} = Finset.univ` equals the canonical
product over `color0, colorA, colorB, colorC`. -/
theorem prod_perm_z2z2 {M : Type*} [CommMonoid M] (f : Z2Z2 → M)
    {z₁ z₂ z₃ z₄ : Z2Z2} (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) :
    f z₁ * f z₂ * f z₃ * f z₄ = f color0 * f colorA * f colorB * f colorC := by
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := perm_pairwise_ne hperm
  have h1 : ∏ g : Z2Z2, f g = f z₁ * f z₂ * f z₃ * f z₄ := by
    rw [← hperm, Finset.prod_insert (by simp [h12, h13, h14]),
      Finset.prod_insert (by simp [h23, h24]), Finset.prod_insert (by simp [h34]),
      Finset.prod_singleton]; ac_rfl
  rw [← h1, prod_univ_z2z2]

/-- Product of the four indeterminate power series `X z₁ * X z₂ * X z₃ * X z₄` equals `qProdPS`. -/
theorem X_perm_mul_eq_qProdPS {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) :
    (MvPowerSeries.X z₁ : MvPowerSeries Z2Z2 ℚ) * MvPowerSeries.X z₂ *
      MvPowerSeries.X z₃ * MvPowerSeries.X z₄ = qProdPS :=
  prod_perm_z2z2 (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ) hperm

/-- Product of the four `FormalSeriesField` indeterminates equals `qProd`. -/
theorem qVar_perm_mul_eq_qProd {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) :
    qVar z₁ * qVar z₂ * qVar z₃ * qVar z₄ = qProd := by
  rw [prod_perm_z2z2 qVar hperm, qProd_def, q0_def, qa_def, qb_def, qc_def]; ring

end ColorProduct

/-! ### 2. Even-square scalar infinite products and `FormalSeriesField` MacMahon bridges -/

section EvenScalarProducts

variable {σ : Type*}

/-- Even-square $q$-Pochhammer product
$\prod_{i \ge 0} (1 - (a q_0^i)^2) = (a; q_0)_\infty (-a; q_0)_\infty$ in `MvPowerSeries σ ℚ`. -/
noncomputable def evenQPochPS (a q₀ : MvPowerSeries σ ℚ) : MvPowerSeries σ ℚ :=
  ((1 - a) * qPochhammerTail a q₀) * ((1 + a) * qPochhammerTail (-a) q₀)

theorem evenQPochPS_def (a q₀ : MvPowerSeries σ ℚ) :
    evenQPochPS a q₀ = ((1 - a) * qPochhammerTail a q₀) * ((1 + a) * qPochhammerTail (-a) q₀) := by
  rfl

/-- Double even-square MacMahon denominator product
$\prod_{i, j \ge 0} (1 - (a q_0^{i + j})^2)$ in `MvPowerSeries σ ℚ`. -/
noncomputable def doubleEvenQPochPS (a q₀ : MvPowerSeries σ ℚ) : MvPowerSeries σ ℚ :=
  ((1 - a) * macMahonTail a q₀ 1) * ((1 + a) * macMahonTail (-a) q₀ 1)

theorem doubleEvenQPochPS_def (a q₀ : MvPowerSeries σ ℚ) :
    doubleEvenQPochPS a q₀ =
      ((1 - a) * macMahonTail a q₀ 1) * ((1 + a) * macMahonTail (-a) q₀ 1) := by rfl

/-- Finite triangular inverse product corresponding to $\widehat{\mathbf{M}}_2(a, q_0; l)$. -/
noncomputable def evenMacMahonAux2PS (a q₀ : MvPowerSeries σ ℚ) (l : ℕ) : MvPowerSeries σ ℚ :=
  ∏ k ∈ Finset.range l, ∏ j ∈ Finset.range (k + 1), (1 - (a * q₀ ^ j) ^ 2)⁻¹

theorem evenMacMahonAux2PS_def (a q₀ : MvPowerSeries σ ℚ) (l : ℕ) :
    evenMacMahonAux2PS a q₀ l =
      ∏ k ∈ Finset.range l, ∏ j ∈ Finset.range (k + 1), (1 - (a * q₀ ^ j) ^ 2)⁻¹ := by rfl

@[simp] theorem evenMacMahonAux2PS_zero (a q₀ : MvPowerSeries σ ℚ) :
    evenMacMahonAux2PS a q₀ 0 = 1 := by
  rw [evenMacMahonAux2PS_def, Finset.prod_range_zero]

theorem evenMacMahonAux2PS_succ (a q₀ : MvPowerSeries σ ℚ) (l : ℕ) :
    evenMacMahonAux2PS a q₀ (l + 1) =
      evenMacMahonAux2PS a q₀ l * ∏ j ∈ Finset.range (l + 1), (1 - (a * q₀ ^ j) ^ 2)⁻¹ := by
  rw [evenMacMahonAux2PS_def, Finset.prod_range_succ, ← evenMacMahonAux2PS_def]

theorem evenMacMahonAux2PS_sub_one_mul_prod (a q₀ : MvPowerSeries σ ℚ) (l : ℕ) :
    evenMacMahonAux2PS a q₀ (l - 1) * ∏ j ∈ Finset.range l, (1 - (a * q₀ ^ j) ^ 2)⁻¹ =
      evenMacMahonAux2PS a q₀ l := by
  cases l with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel, evenMacMahonAux2PS_succ]

theorem constantCoeff_evenQPochPS {a q₀ : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hq₀ : constantCoeff q₀ = 0) :
    constantCoeff (evenQPochPS a q₀) = 1 := by
  simp [evenQPochPS, ha, constantCoeff_qPochhammerTail _ _ hq₀]

theorem constantCoeff_doubleEvenQPochPS {a q₀ : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hq₀ : constantCoeff q₀ = 0) :
    constantCoeff (doubleEvenQPochPS a q₀) = 1 := by
  simp [doubleEvenQPochPS, ha, constantCoeff_macMahonTail _ _ hq₀]

theorem constantCoeff_evenMacMahonAux2PS {a q₀ : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (l : ℕ) :
    constantCoeff (evenMacMahonAux2PS a q₀ l) = 1 := by
  rw [evenMacMahonAux2PS, map_prod]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rw [map_prod]; refine Finset.prod_eq_one fun j _ ↦ ?_
  have hc : constantCoeff (1 - (a * q₀ ^ j) ^ 2) = 1 := by simp [ha]
  have hmul := congrArg constantCoeff
    (MvPowerSeries.inv_mul_cancel _ (by rw [hc]; exact one_ne_zero))
  rw [map_mul, hc, mul_one, map_one] at hmul; exact hmul

theorem constantCoeff_inv_of_eq_one {u : MvPowerSeries σ ℚ} (hu : constantCoeff u = 1) :
    constantCoeff u⁻¹ = 1 := by
  have h := congrArg constantCoeff (MvPowerSeries.inv_mul_cancel u (by rw [hu]; exact one_ne_zero))
  rwa [map_mul, hu, mul_one, map_one] at h

theorem algebraMap_inv_of_constantCoeff_eq_one {u : MvPowerSeries σ ℚ} (hu : constantCoeff u = 1) :
    algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) u⁻¹ =
      (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, MvPowerSeries.inv_mul_cancel u (by rw [hu]; exact one_ne_zero), map_one]

/-- Degree-vanishing of a product of two power series vanishing below degrees `a` and `b`. -/
theorem coeff_mul_eq_zero_lt {f g : MvPowerSeries σ ℚ} {d : σ →₀ ℕ} {a b : ℕ}
    (hab : d.degree < a + b) (hf : ∀ r : σ →₀ ℕ, r.degree < a → coeff r f = 0)
    (hg : ∀ r : σ →₀ ℕ, r.degree < b → coeff r g = 0) : coeff d (f * g) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
  by_cases h : p.1.degree < a <;> [rw [hf p.1 h, zero_mul]; rw [hg p.2 (by omega), mul_zero]]

/-- Degree-vanishing of powers of a power series with vanishing constant coefficient. -/
theorem coeff_pow_eq_zero_lt {x : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0) :
    ∀ {n : ℕ} {d : σ →₀ ℕ}, d.degree < n → coeff d (x ^ n) = 0
  | 0, _, hd => by omega
  | n + 1, _, hd => by
    rw [pow_succ']
    exact coeff_mul_eq_zero_lt (a := 1) (b := n) (by omega)
      (fun r hr ↦ by rw [(Finsupp.degree_eq_zero_iff r).mp (by omega),
        MvPowerSeries.coeff_zero_eq_constantCoeff, hx]) fun _ ↦ coeff_pow_eq_zero_lt hx

/-- Left multiplication preserves degree-`< N` coefficient agreement. -/
theorem coeff_mul_eq_of_eq_below {w f g : MvPowerSeries σ ℚ} {N : ℕ} {d : σ →₀ ℕ}
    (hfg : ∀ r : σ →₀ ℕ, r.degree < N → coeff r f = coeff r g) (hd : d.degree < N) :
    coeff d (w * f) = coeff d (w * g) := by
  classical
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
  rw [hfg p.2 (by omega)]

/-- Inversion preserves degree-`< N` coefficient agreement on series with constant term `1`. -/
theorem coeff_inv_eq_of_eq_below {f g : MvPowerSeries σ ℚ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) {N : ℕ}
    (hfg : ∀ r : σ →₀ ℕ, r.degree < N → coeff r f = coeff r g) :
    ∀ d : σ →₀ ℕ, d.degree < N → coeff d f⁻¹ = coeff d g⁻¹ := by
  have hmul : ∀ d : σ →₀ ℕ, d.degree < N → coeff d (f⁻¹ * (g - f)) = 0 := fun d hd ↦ by
    classical
    rw [MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
    rw [map_sub, hfg p.2 (by omega), sub_self, mul_zero]
  have h1 : f⁻¹ - g⁻¹ = (f⁻¹ * (g - f)) * g⁻¹ := by
    have hf' := MvPowerSeries.inv_mul_cancel f (by rw [hf]; exact one_ne_zero)
    have hg' := MvPowerSeries.mul_inv_cancel g (by rw [hg]; exact one_ne_zero)
    calc f⁻¹ - g⁻¹ = f⁻¹ * (g * g⁻¹) - (f⁻¹ * f) * g⁻¹ := by rw [hf', hg', mul_one, one_mul]
      _ = (f⁻¹ * (g - f)) * g⁻¹ := by ring
  intro d hd
  have hsub : coeff d (f⁻¹ - g⁻¹) = 0 := by
    rw [h1]; exact coeff_mul_eq_zero_lt (a := N) (b := 0) (by omega) hmul (fun _ h ↦ by omega)
  rw [map_sub, sub_eq_zero] at hsub; exact hsub

/-- Coefficient stabilization of `evenQPochPS`: at degree `< N`, `evenQPochPS a q₀` agrees with
$\prod_{i = 0}^{N - 1} (1 - (a q_0^i)^2)$. -/
theorem coeff_evenQPochPS_eq_prod {a q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0)
    {d : σ →₀ ℕ} {N : ℕ} (hN : d.degree < N) :
    coeff d (evenQPochPS a q₀) =
      coeff d (∏ i ∈ Finset.range N, (1 - (a * q₀ ^ i) ^ 2)) := by
  have hdrop (b : MvPowerSeries σ ℚ) (r : σ →₀ ℕ) (hr : r.degree < N) :
      coeff r (1 - b * q₀ ^ N) = coeff r 1 := by
    rw [map_sub, coeff_mul_eq_zero_lt (a := 0) (b := N) (by omega)
      (fun _ h ↦ by omega) (fun _ ↦ coeff_pow_eq_zero_lt hq₀), sub_zero]
  have hfac (b : MvPowerSeries σ ℚ) (r : σ →₀ ℕ) (hr : r.degree < N) :
      coeff r ((1 - b) * qPochhammerTail b q₀) =
        coeff r (∏ i ∈ Finset.range N, (1 - b * q₀ ^ i)) := by
    have h1 := coeff_mul_eq_of_eq_below (w := 1 - b) (N := N)
      (fun s hs ↦ coeff_qPochhammerTail_eq_prod (w₀ := b) hq₀ (M := N) hs) hr
    have hprod : (1 - b) * (∏ m ∈ Finset.range N, (1 - b * q₀ ^ (m + 1))) =
        (∏ i ∈ Finset.range N, (1 - b * q₀ ^ i)) * (1 - b * q₀ ^ N) := by
      rw [← Finset.prod_range_succ, Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
    rw [h1, hprod, coeff_mul_eq_of_eq_below (hfg := hdrop b) hr, mul_one]
  have hmul : coeff d (evenQPochPS a q₀) =
      coeff d ((∏ i ∈ Finset.range N, (1 - a * q₀ ^ i)) *
        (∏ i ∈ Finset.range N, (1 - (-a) * q₀ ^ i))) := by
    classical
    rw [evenQPochPS, show 1 + a = 1 - -a by ring, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
    rw [hfac a p.1 (by omega), hfac (-a) p.2 (by omega)]
  rw [hmul, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; ring

/-- Coefficient stabilization of `(evenQPochPS a q₀)⁻¹` at degree `< N`. -/
theorem coeff_evenQPochPS_inv_eq_prod {a q₀ : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hq₀ : constantCoeff q₀ = 0) {d : σ →₀ ℕ} {N : ℕ}
    (hN : d.degree < N) :
    coeff d (evenQPochPS a q₀)⁻¹ =
      coeff d (∏ i ∈ Finset.range N, (1 - (a * q₀ ^ i) ^ 2)⁻¹) := by
  have hcc : ∀ i, constantCoeff (1 - (a * q₀ ^ i) ^ 2) = 1 := fun i ↦ by simp [ha]
  have hprod_inv : (∏ i ∈ Finset.range N, (1 - (a * q₀ ^ i) ^ 2))⁻¹ =
      ∏ i ∈ Finset.range N, (1 - (a * q₀ ^ i) ^ 2)⁻¹ := by
    symm; rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by
      rw [map_prod, Finset.prod_eq_one fun i _ ↦ hcc i]; exact one_ne_zero),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦
      MvPowerSeries.inv_mul_cancel _ (by rw [hcc i]; exact one_ne_zero)
  rw [← hprod_inv]
  refine coeff_inv_eq_of_eq_below (constantCoeff_evenQPochPS ha hq₀)
    (by rw [map_prod]; exact Finset.prod_eq_one fun i _ ↦ hcc i)
    (fun r hr ↦ coeff_evenQPochPS_eq_prod hq₀ hr) d hN

/-- One-step shift recurrence
`doubleEvenQPochPS a q₀ = evenQPochPS a q₀ * doubleEvenQPochPS (a * q₀) q₀`. -/
theorem doubleEvenQPochPS_eq_mul_shift (a q₀ : MvPowerSeries σ ℚ) (hq₀ : constantCoeff q₀ = 0) :
    doubleEvenQPochPS a q₀ = evenQPochPS a q₀ * doubleEvenQPochPS (a * q₀) q₀ := by
  have h1 (b : MvPowerSeries σ ℚ) :
      (1 - b) * macMahonTail b q₀ 1 =
        ((1 - b) * qPochhammerTail b q₀) * ((1 - b * q₀) * macMahonTail (b * q₀) q₀ 1) := by
    rw [macMahonTail_eq_one_sub_pow_mul b q₀ hq₀ 1, macMahonTail_succ (b * q₀) q₀ hq₀ 1,
      qPochhammerTail_eq_one_sub_mul b q₀ hq₀]; ring
  rw [doubleEvenQPochPS, show 1 + a = 1 - -a by ring, h1 a, h1 (-a), evenQPochPS,
    doubleEvenQPochPS, neg_mul]; ring

/-- Multi-step shift factorization of `doubleEvenQPochPS`. -/
theorem doubleEvenQPochPS_eq_prod_mul_shift (a q₀ : MvPowerSeries σ ℚ)
    (hq₀ : constantCoeff q₀ = 0) (N : ℕ) :
    doubleEvenQPochPS a q₀ =
      (∏ j ∈ Finset.range N, evenQPochPS (a * q₀ ^ j) q₀) *
        doubleEvenQPochPS (a * q₀ ^ N) q₀ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.prod_range_succ, mul_assoc]; congr 1
    rw [doubleEvenQPochPS_eq_mul_shift (a * q₀ ^ N) q₀ hq₀, mul_assoc a (q₀ ^ N) q₀, ← pow_succ]

/-- Degree-`< N` triviality of `doubleEvenQPochPS (a * q₀ ^ N) q₀`. -/
theorem coeff_doubleEvenQPochPS_shift_eq_one {a q₀ : MvPowerSeries σ ℚ}
    (hq₀ : constantCoeff q₀ = 0) {d : σ →₀ ℕ} {N : ℕ} (hN : d.degree < N) :
    coeff d (doubleEvenQPochPS (a * q₀ ^ N) q₀) = coeff d 1 := by
  have hfac (b : MvPowerSeries σ ℚ) (r : σ →₀ ℕ) (hr : r.degree < N) :
      coeff r ((1 - b * q₀ ^ N) * macMahonTail (b * q₀ ^ N) q₀ 1) = coeff r 1 := by
    have htail : ∀ s : σ →₀ ℕ, s.degree < N →
        coeff s (macMahonTail (b * q₀ ^ N) q₀ 1) = coeff s 1 := by
      intro s hs
      rw [coeff_macMahonTail_eq_prod hq₀ 1 (M := N) hs]
      have hprod : ∀ m : ℕ, ∀ t : σ →₀ ℕ, t.degree < N →
          coeff t (∏ k ∈ Finset.range m, (1 - b * q₀ ^ N * q₀ ^ (k + 1)) ^ (1 + k + 1)) =
            coeff t 1 := fun m ↦ by
        induction m with
        | zero => intro t _; simp
        | succ m ihm =>
          intro t ht; rw [Finset.prod_range_succ]
          have hpow : ∀ e : ℕ, ∀ u : σ →₀ ℕ, u.degree < N →
              coeff u ((1 - b * q₀ ^ N * q₀ ^ (m + 1)) ^ e) = coeff u 1 := fun e ↦ by
            induction e with
            | zero => intro u _; simp
            | succ e ihe =>
              intro u hu; rw [pow_succ, mul_sub, mul_one, map_sub]
              have hz : coeff u ((1 - b * q₀ ^ N * q₀ ^ (m + 1)) ^ e *
                  (b * q₀ ^ N * q₀ ^ (m + 1))) = 0 := by
                rw [show (1 - b * q₀ ^ N * q₀ ^ (m + 1)) ^ e * (b * q₀ ^ N * q₀ ^ (m + 1)) =
                  ((1 - b * q₀ ^ N * q₀ ^ (m + 1)) ^ e * b * q₀ ^ (m + 1)) * q₀ ^ N by ring]
                exact coeff_mul_eq_zero_lt (a := 0) (b := N) (by omega)
                  (fun _ h ↦ by omega) (fun _ ↦ coeff_pow_eq_zero_lt hq₀)
              rw [hz, sub_zero]; exact ihe u hu
          rw [coeff_mul_eq_of_eq_below (hfg := fun u hu ↦ hpow _ u hu) ht, mul_one]
          exact ihm t ht
      exact hprod N s hs
    rw [coeff_mul_eq_of_eq_below htail hr, mul_one, map_sub]
    have hz : coeff r (b * q₀ ^ N) = 0 :=
      coeff_mul_eq_zero_lt (a := 0) (b := N) (by omega) (fun _ h ↦ by omega)
        (fun _ ↦ coeff_pow_eq_zero_lt hq₀)
    rw [hz, sub_zero]
  rw [doubleEvenQPochPS, show -(a * q₀ ^ N) = (-a) * q₀ ^ N by ring,
    show 1 + a * q₀ ^ N = 1 - (-a) * q₀ ^ N by ring]
  rw [coeff_mul_eq_of_eq_below (hfg := fun s hs ↦ hfac (-a) s hs) hN, mul_one]
  exact hfac a d hN

/-- Coefficient stabilization of `doubleEvenQPochPS a q₀` at degree `< N`. -/
theorem coeff_doubleEvenQPochPS_eq_prod {a q₀ : MvPowerSeries σ ℚ}
    (hq₀ : constantCoeff q₀ = 0) {d : σ →₀ ℕ} {N : ℕ} (hN : d.degree < N) :
    coeff d (doubleEvenQPochPS a q₀) =
      coeff d (∏ j ∈ Finset.range N, evenQPochPS (a * q₀ ^ j) q₀) := by
  rw [doubleEvenQPochPS_eq_prod_mul_shift a q₀ hq₀ N]
  rw [coeff_mul_eq_of_eq_below (hfg := fun r hr ↦ coeff_doubleEvenQPochPS_shift_eq_one hq₀ hr) hN,
    mul_one]

/-- Coefficient stabilization of `(doubleEvenQPochPS a q₀)⁻¹` at degree `< N`. -/
theorem coeff_doubleEvenQPochPS_inv_eq_prod {a q₀ : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hq₀ : constantCoeff q₀ = 0) {d : σ →₀ ℕ} {N : ℕ}
    (hN : d.degree < N) :
    coeff d (doubleEvenQPochPS a q₀)⁻¹ =
      coeff d (∏ j ∈ Finset.range N, (evenQPochPS (a * q₀ ^ j) q₀)⁻¹) := by
  have hcc : ∀ j, constantCoeff (evenQPochPS (a * q₀ ^ j) q₀) = 1 :=
    fun j ↦ constantCoeff_evenQPochPS (by simp [ha]) hq₀
  have hprod_inv : (∏ j ∈ Finset.range N, evenQPochPS (a * q₀ ^ j) q₀)⁻¹ =
      ∏ j ∈ Finset.range N, (evenQPochPS (a * q₀ ^ j) q₀)⁻¹ := by
    symm; rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by
      rw [map_prod, Finset.prod_eq_one fun j _ ↦ hcc j]; exact one_ne_zero),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦
      MvPowerSeries.inv_mul_cancel _ (by rw [hcc j]; exact one_ne_zero)
  rw [← hprod_inv]
  refine coeff_inv_eq_of_eq_below (constantCoeff_doubleEvenQPochPS ha hq₀)
    (by rw [map_prod]; exact Finset.prod_eq_one fun j _ ↦ hcc j)
    (fun r hr ↦ coeff_doubleEvenQPochPS_eq_prod hq₀ hr) d hN

private lemma algebraMap_zero_const_ne_one {a q₀ : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (n : ℕ) :
    algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) a *
      (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) ^ n ≠ 1 := by
  intro h
  rw [← map_pow, ← map_mul, ← map_one (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ))] at h
  have hc := congrArg constantCoeff (algebraMap_injective_formalSeriesField σ h)
  rw [map_mul, ha, zero_mul, map_one] at hc; exact zero_ne_one hc

/-- Bridge from `evenQPochPS a q₀` to `qPochhammerInf` in `FormalSeriesField σ`. -/
theorem algebraMap_evenQPochPS {a q₀ : MvPowerSeries σ ℚ} (hq₀ : constantCoeff q₀ = 0) :
    let ι := algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
    ι (evenQPochPS a q₀) = qPochhammerInf (ι a) (ι q₀) * qPochhammerInf (-(ι a)) (ι q₀) := by
  intro ι
  have h1 := qPochhammerInf_eq_of_witness (a := ι a) (q := ι q₀) hq₀ rfl 0 (w₀ := a)
    (by simp [ι])
  have h2 := qPochhammerInf_eq_of_witness (a := -(ι a)) (q := ι q₀) hq₀ rfl 0 (w₀ := -a)
    (by simp [ι])
  simp only [zero_add, Finset.prod_range_one, pow_zero, mul_one, sub_neg_eq_add] at h1 h2
  rw [evenQPochPS, map_mul, map_mul, map_mul, map_sub, map_add, map_one, h1, h2]

/-- Bridge from `(doubleEvenQPochPS a q₀)⁻¹` to `macMahonAux0 (a * q₀⁻¹) q₀`. -/
theorem algebraMap_doubleEvenQPochPS_inv {a q₀ : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hq₀ : constantCoeff q₀ = 0) (hq₀_ne : q₀ ≠ 0) :
    let ι := algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
    ι (doubleEvenQPochPS a q₀)⁻¹ = macMahonAux0 (ι a * (ι q₀)⁻¹) (ι q₀) := by
  intro ι
  have hqF_ne : ι q₀ ≠ 0 := by rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
  have hne (b : MvPowerSeries σ ℚ) (hb : constantCoeff b = 0) :
      ∀ k : ℕ, 1 ≤ k → (ι b * (ι q₀)⁻¹) * (ι q₀) ^ k ≠ 1 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ', ← mul_assoc (ι b * (ι q₀)⁻¹), mul_assoc (ι b), inv_mul_cancel₀ hqF_ne, mul_one]
    exact algebraMap_zero_const_ne_one hb m
  have h1 := macMahon_eq_of_witness (x := ι a * (ι q₀)⁻¹) (q := ι q₀) hq₀ rfl 1 (w₀ := a)
    (by rw [pow_one, mul_assoc, inv_mul_cancel₀ hqF_ne, mul_one]) (hne a ha)
  have h2 := macMahon_eq_of_witness (x := -(ι a * (ι q₀)⁻¹)) (q := ι q₀) hq₀ rfl 1 (w₀ := -a)
    (by rw [map_neg, pow_one, neg_mul, mul_assoc, inv_mul_cancel₀ hqF_ne, mul_one])
    (by simpa [neg_mul] using hne (-a) (by simp [ha]))
  simp only [Finset.Icc_self, Finset.prod_singleton, pow_one, mul_assoc, inv_mul_cancel₀ hqF_ne,
    mul_one, neg_mul, sub_neg_eq_add] at h1 h2
  have hunit := algebraMap_inv_of_constantCoeff_eq_one (constantCoeff_doubleEvenQPochPS ha hq₀)
  rw [hunit, doubleEvenQPochPS, map_mul, map_mul, map_mul, map_sub, map_add, map_one,
    macMahonAux0_def, h1, h2]; simp only [mul_inv_rev]; ring

/-- Bridge from `doubleEvenQPochPS a q₀` to `(macMahonAux0 (a * q₀⁻¹) q₀)⁻¹`. -/
theorem algebraMap_doubleEvenQPochPS {a q₀ : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hq₀ : constantCoeff q₀ = 0) (hq₀_ne : q₀ ≠ 0) :
    let ι := algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
    ι (doubleEvenQPochPS a q₀) = (macMahonAux0 (ι a * (ι q₀)⁻¹) (ι q₀))⁻¹ := by
  intro ι
  have h := algebraMap_doubleEvenQPochPS_inv ha hq₀ hq₀_ne
  dsimp only at h
  rw [algebraMap_inv_of_constantCoeff_eq_one (constantCoeff_doubleEvenQPochPS ha hq₀)] at h
  rw [← h, inv_inv]

/-- Bridge from `(doubleEvenQPochPS a q₀)⁻¹ * doubleEvenQPochPS b q₀` to `macMahonHatAux1`. -/
theorem algebraMap_doubleEvenQPochPS_ratio {a b q₀ : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) (hq₀ : constantCoeff q₀ = 0)
    (hq₀_ne : q₀ ≠ 0) (y : FormalSeriesField σ)
    (hby : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) b =
      algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) a * y) :
    let ι := algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
    ι ((doubleEvenQPochPS a q₀)⁻¹ * doubleEvenQPochPS b q₀) =
      macMahonHatAux1 (ι a * (ι q₀)⁻¹) y (ι q₀) := by
  intro ι
  rw [map_mul, algebraMap_doubleEvenQPochPS_inv ha hq₀ hq₀_ne,
    algebraMap_doubleEvenQPochPS hb hq₀ hq₀_ne, hby,
    show ι a * y * (ι q₀)⁻¹ = (ι a * (ι q₀)⁻¹) * y by ring,
    macMahonHatAux1_def, macMahonAux1_def, macMahonAux1_def,
    macMahonAux0_def, macMahonAux0_def, neg_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- Bridge from `(evenQPochPS a q₀)⁻¹` product to `macMahonHatAux1 (a * q₀⁻¹) (q₀^l) q₀`. -/
theorem algebraMap_evenQPochPS_inv_prod {a q₀ : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hq₀ : constantCoeff q₀ = 0) (hq₀_ne : q₀ ≠ 0) (l : ℕ) :
    let ι := algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
    ι (∏ j ∈ Finset.range l, (evenQPochPS (a * q₀ ^ j) q₀)⁻¹) =
      macMahonHatAux1 (ι a * (ι q₀)⁻¹) ((ι q₀) ^ l) (ι q₀) := by
  intro ι
  have hshift := doubleEvenQPochPS_eq_prod_mul_shift a q₀ hq₀ l
  have hdouble_ne : ι (doubleEvenQPochPS (a * q₀ ^ l) q₀) ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    intro h0; have hc := congrArg constantCoeff h0
    rw [constantCoeff_doubleEvenQPochPS (by simp [ha]) hq₀, map_zero] at hc; exact one_ne_zero hc
  have hinv_prod : ι (∏ j ∈ Finset.range l, (evenQPochPS (a * q₀ ^ j) q₀)⁻¹) =
      (ι (∏ j ∈ Finset.range l, evenQPochPS (a * q₀ ^ j) q₀))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; rw [← map_mul, ← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_one fun j _ ↦ MvPowerSeries.inv_mul_cancel _
      (by rw [constantCoeff_evenQPochPS (by simp [ha]) hq₀]; exact one_ne_zero), map_one]
  have hdiv : ι (∏ j ∈ Finset.range l, (evenQPochPS (a * q₀ ^ j) q₀)⁻¹) =
      ι (doubleEvenQPochPS a q₀)⁻¹ / ι (doubleEvenQPochPS (a * q₀ ^ l) q₀)⁻¹ := by
    have h1 := algebraMap_inv_of_constantCoeff_eq_one (constantCoeff_doubleEvenQPochPS ha hq₀)
    have h2 := algebraMap_inv_of_constantCoeff_eq_one
      (constantCoeff_doubleEvenQPochPS (a := a * q₀ ^ l) (by simp [ha]) hq₀)
    rw [hinv_prod, h1, h2, hshift, map_mul, div_inv_eq_mul, mul_inv_rev]
    calc (ι (∏ j ∈ Finset.range l, evenQPochPS (a * q₀ ^ j) q₀))⁻¹
        = (ι (∏ j ∈ Finset.range l, evenQPochPS (a * q₀ ^ j) q₀))⁻¹ *
            ((ι (doubleEvenQPochPS (a * q₀ ^ l) q₀))⁻¹ *
              ι (doubleEvenQPochPS (a * q₀ ^ l) q₀)) := by
          rw [inv_mul_cancel₀ hdouble_ne, mul_one]
      _ = _ := by ring
  rw [hdiv, algebraMap_doubleEvenQPochPS_inv ha hq₀ hq₀_ne,
    algebraMap_doubleEvenQPochPS_inv (by simp [ha]) hq₀ hq₀_ne, map_mul, map_pow,
    show ι a * ι q₀ ^ l * (ι q₀)⁻¹ = (ι a * (ι q₀)⁻¹) * ι q₀ ^ l by ring,
    macMahonHatAux1_def, macMahonAux1_def, macMahonAux1_def, macMahonAux0_def,
    macMahonAux0_def, neg_mul]; ring

/-- Bridge from positive product `∏_{j=0}^{l-1} evenQPochPS (a * q₀^j) q₀` to
`(macMahonHatAux1 (a * q₀⁻¹) (q₀^l) q₀)⁻¹`. -/
theorem algebraMap_evenQPochPS_prod {a q₀ : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hq₀ : constantCoeff q₀ = 0) (hq₀_ne : q₀ ≠ 0) (l : ℕ) :
    let ι := algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
    ι (∏ j ∈ Finset.range l, evenQPochPS (a * q₀ ^ j) q₀) =
      (macMahonHatAux1 (ι a * (ι q₀)⁻¹) ((ι q₀) ^ l) (ι q₀))⁻¹ := by
  intro ι; rw [← algebraMap_evenQPochPS_inv_prod ha hq₀ hq₀_ne l]
  apply eq_inv_of_mul_eq_one_right; rw [← map_mul, ← Finset.prod_mul_distrib]
  rw [Finset.prod_eq_one fun j _ ↦ MvPowerSeries.inv_mul_cancel _
    (by rw [constantCoeff_evenQPochPS (by simp [ha]) hq₀]; exact one_ne_zero), map_one]

/-- Bridge from `evenMacMahonAux2PS a q₀ l` to `macMahonHatAux2 a q₀ l`. -/
theorem algebraMap_evenMacMahonAux2PS {a q₀ : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hq₀ : constantCoeff q₀ = 0) (hq₀_ne : q₀ ≠ 0) (l : ℕ) :
    let ι := algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
    ι (evenMacMahonAux2PS a q₀ l) = macMahonHatAux2 (ι a) (ι q₀) (l : ℤ) := by
  intro ι
  have hqF_ne : ι q₀ ≠ 0 := by rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
  have hpair : IsFormalQPair (ι a) (ι q₀) := isFormalQPair_algebraMap a hq₀
  have hne : ∀ n : ℕ, ι a * (ι q₀) ^ n ≠ 1 := algebraMap_zero_const_ne_one ha
  have hne_neg : ∀ n : ℕ, -(ι a) * (ι q₀) ^ n ≠ 1 := fun n ↦ by
    simpa [map_neg] using algebraMap_zero_const_ne_one (a := -a) (q₀ := q₀) (by simp [ha]) n
  induction l with
  | zero =>
    rw [evenMacMahonAux2PS_zero, map_one, Int.ofNat_zero, macMahonHatAux2_def,
      macMahonAux2_zero (macMahon_ne_zero hpair (fun k _ ↦ hne k)),
      macMahonAux2_zero (macMahon_ne_zero (isFormalQPair_neg hpair) (fun k _ ↦ hne_neg k)),
      mul_one]
  | succ l ih =>
    rw [evenMacMahonAux2PS_succ, map_mul, ih]
    have hstep (b : MvPowerSeries σ ℚ) (hb : constantCoeff b = 0) :
        macMahonAux2 (ι b) (ι q₀) ((l + 1 : ℕ) : ℤ) =
          macMahonAux2 (ι b) (ι q₀) (l : ℤ) *
            ∏ j ∈ Finset.range (l + 1), (1 - ι b * (ι q₀) ^ j)⁻¹ := by
      have hpb : IsFormalQPair (ι b) (ι q₀) := isFormalQPair_algebraMap b hq₀
      have hnb := algebraMap_zero_const_ne_one (q₀ := q₀) hb
      have hm_shift := macMahon_mul_qPochhammerInf_shift
        (x := ι b * (ι q₀) ^ l) (q := ι q₀) (by simpa using isFormalQPair_mul_zpow hpb l) hqF_ne
        fun k _ ↦ by rw [mul_assoc, ← pow_add]; exact hnb (l + k)
      rw [mul_assoc, ← pow_succ] at hm_shift
      have hqp_shift := qPochhammerInf_eq_prod_mul_shift hpb (l + 1)
      have hqp_l1_ne : qPochhammerInf (ι b * (ι q₀) ^ (l + 1)) (ι q₀) ≠ 0 :=
        qPochhammerInf_ne_zero
          (by simpa only [zpow_natCast] using isFormalQPair_mul_zpow hpb ((l + 1 : ℕ) : ℤ))
          fun k ↦ by rw [mul_assoc, ← pow_add]; exact hnb (l + 1 + k)
      have hdiv : qPochhammerInf (ι b * (ι q₀) ^ (l + 1)) (ι q₀) / qPochhammerInf (ι b) (ι q₀) =
          ∏ j ∈ Finset.range (l + 1), (1 - ι b * (ι q₀) ^ j)⁻¹ := by
        rw [hqp_shift, mul_comm (∏ j ∈ Finset.range (l + 1), _),
          div_mul_eq_div_div, div_self hqp_l1_ne, one_div, Finset.prod_inv_distrib]
      rw [macMahonAux2_def, macMahonAux2_def, zpow_natCast, zpow_natCast, zpow_natCast,
        zpow_natCast, hm_shift, pow_succ]
      calc macMahon (ι b * ι q₀ ^ l) (ι q₀) * qPochhammerInf (ι b * ι q₀ ^ (l + 1)) (ι q₀) /
            (macMahon (ι b) (ι q₀) * (qPochhammerInf (ι b) (ι q₀) ^ l *
              qPochhammerInf (ι b) (ι q₀)))
          = (macMahon (ι b * ι q₀ ^ l) (ι q₀) /
              (macMahon (ι b) (ι q₀) * qPochhammerInf (ι b) (ι q₀) ^ l)) *
            (qPochhammerInf (ι b * ι q₀ ^ (l + 1)) (ι q₀) / qPochhammerInf (ι b) (ι q₀)) := by
            simp only [div_eq_mul_inv, mul_inv_rev]; ring
        _ = _ := by rw [hdiv]
    have hstep_pos := hstep a ha
    have hstep_neg := hstep (-a) (by simp [ha]); rw [map_neg] at hstep_neg
    conv_rhs => rw [macMahonHatAux2_def, hstep_pos, hstep_neg]
    rw [show macMahonAux2 (ι a) (ι q₀) (l : ℤ) * (∏ j ∈ Finset.range (l + 1),
          (1 - ι a * ι q₀ ^ j)⁻¹) * (macMahonAux2 (-ι a) (ι q₀) (l : ℤ) *
          ∏ j ∈ Finset.range (l + 1), (1 - -ι a * ι q₀ ^ j)⁻¹) =
        macMahonHatAux2 (ι a) (ι q₀) (l : ℤ) * ((∏ j ∈ Finset.range (l + 1),
          (1 - ι a * ι q₀ ^ j)⁻¹) * ∏ j ∈ Finset.range (l + 1), (1 - -ι a * ι q₀ ^ j)⁻¹) by
      rw [macMahonHatAux2_def]; ring]
    congr 1; rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hunit := algebraMap_inv_of_constantCoeff_eq_one
      (u := 1 - (a * q₀ ^ j) ^ 2) (by simp [ha])
    rw [hunit, map_sub, map_one, map_pow, map_mul, map_pow, ← mul_inv]
    congr 1; ring

/-- Shifted-by-one bridge from `evenMacMahonAux2PS a q₀ (l - 1)` to
`macMahonHatAux2 a q₀ (l - 1)` valid for ALL `l : ℕ` (including `l = 0`). -/
theorem algebraMap_evenMacMahonAux2PS_sub_one {a q₀ : MvPowerSeries σ ℚ}
    (ha : constantCoeff a = 0) (hq₀ : constantCoeff q₀ = 0) (hq₀_ne : q₀ ≠ 0) (l : ℕ) :
    let ι := algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
    ι (evenMacMahonAux2PS a q₀ (l - 1)) = macMahonHatAux2 (ι a) (ι q₀) ((l : ℤ) - 1) := by
  intro ι
  cases l with
  | zero =>
    have hqF_ne : ι q₀ ≠ 0 := by rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
    have hpair : IsFormalQPair (ι a) (ι q₀) := isFormalQPair_algebraMap a hq₀
    simp only [Nat.zero_sub, Int.ofNat_zero, zero_sub, evenMacMahonAux2PS_zero,
      map_one, macMahonHatAux2_def]
    rw [macMahonAux2_neg_one hpair hqF_ne (algebraMap_zero_const_ne_one ha),
      macMahonAux2_neg_one (isFormalQPair_neg hpair) hqF_ne (fun n ↦ by
        simpa [map_neg] using algebraMap_zero_const_ne_one (a := -a) (q₀ := q₀) (by simp [ha]) n),
      mul_one]
  | succ n =>
    rw [Nat.add_sub_cancel, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega]
    exact algebraMap_evenMacMahonAux2PS ha hq₀ hq₀_ne n

end EvenScalarProducts

end Papers.arxiv_2512_24196
