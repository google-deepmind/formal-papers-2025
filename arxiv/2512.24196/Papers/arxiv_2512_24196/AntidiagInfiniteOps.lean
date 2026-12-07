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
# Half-Variable Ambient Ring, MacMahon Bridges, and Infinite $E_\pm$ Products

Infrastructure for Section 4.2 (lines 2302–2499) of Yijie Lin, *"On the 1-leg Donaldson-Thomas
$\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), proved under standard Lean
axioms:

1. **Half-variable formal power series & MacMahon bridges**: `HalfIdx`, `PSHalf`, `FSHalf`,
   `sHalf`, `qHalf`, `sqrtQProd`, `qProdHalf`, `qPoch0`, `macMahonDenom0`, `aux2FinProd`, and exact
   `algebraMap` bridges to `qPochhammerInf`, `macMahon`, `macMahonAux1`, and `macMahonAux2`.
2. **Degreewise-stabilized infinite $E_\pm$ products**: `opEPlusTailPartial`, `infOpEPlus`,
   `opEMinusTailPartial`, `infOpEMinus`, unfolding, splitting, commutativity, and vacuum laws.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

/-! ### 1. Half-variable ambient ring and power-series MacMahon bridges -/

section HalfRingAndBridges

/-- Index type `Z2Z2 ⊕ Fin 2` for square-root color indeterminates `s_g = √q_g`. -/
abbrev HalfIdx : Type := Z2Z2 ⊕ Fin 2
/-- Power-series ring `ℚ⟦s_0, s_a, s_b, s_c, …⟧` admitting square roots of `Z2Z2` variables. -/
abbrev PSHalf : Type := MvPowerSeries HalfIdx ℚ
/-- Fraction field of `PSHalf`, target of `doubleExpFieldHom Z2Z2`. -/
abbrev FSHalf : Type := FormalSeriesField HalfIdx

/-- Square-root color variable $s_g = \sqrt{q_g}$ in `PSHalf`. -/
noncomputable def sHalf (g : Z2Z2) : PSHalf := MvPowerSeries.X (Sum.inl g)
theorem sHalf_def (g : Z2Z2) : sHalf g = MvPowerSeries.X (Sum.inl g) := by rfl
/-- Color variable $q_g = s_g^2$ in `PSHalf`, image of `X g` under `doubleExpRingHom Z2Z2`. -/
noncomputable def qHalf (g : Z2Z2) : PSHalf := doubleExpRingHom Z2Z2 (MvPowerSeries.X g)
theorem qHalf_def (g : Z2Z2) : qHalf g = doubleExpRingHom Z2Z2 (MvPowerSeries.X g) := by rfl
/-- Square root $\sqrt{q} = s_0 s_a s_b s_c$ of the total color product in `PSHalf`. -/
noncomputable def sqrtQProd : PSHalf :=
  sHalf color0 * sHalf colorA * sHalf colorB * sHalf colorC
theorem sqrtQProd_def :
    sqrtQProd = sHalf color0 * sHalf colorA * sHalf colorB * sHalf colorC := by rfl
/-- Total color product $q = q_0 q_a q_b q_c$ in `PSHalf`. -/
noncomputable def qProdHalf : PSHalf :=
  qHalf color0 * qHalf colorA * qHalf colorB * qHalf colorC
theorem qProdHalf_def :
    qProdHalf = qHalf color0 * qHalf colorA * qHalf colorB * qHalf colorC := by rfl

/-- Square-root color variable $s_g$ in `FSHalf`. -/
noncomputable def sF (g : Z2Z2) : FSHalf := algebraMap PSHalf FSHalf (sHalf g)
theorem sF_def (g : Z2Z2) : sF g = algebraMap PSHalf FSHalf (sHalf g) := by rfl
/-- Color variable $q_g$ in `FSHalf`. -/
noncomputable def qF (g : Z2Z2) : FSHalf := algebraMap PSHalf FSHalf (qHalf g)
theorem qF_def (g : Z2Z2) : qF g = algebraMap PSHalf FSHalf (qHalf g) := by rfl
/-- Total square root $\sqrt{q}$ in `FSHalf`. -/
noncomputable def sqrtQF : FSHalf := algebraMap PSHalf FSHalf sqrtQProd
theorem sqrtQF_def : sqrtQF = algebraMap PSHalf FSHalf sqrtQProd := by rfl
/-- Total color product $q$ in `FSHalf`. -/
noncomputable def qProdF : FSHalf := algebraMap PSHalf FSHalf qProdHalf
theorem qProdF_def : qProdF = algebraMap PSHalf FSHalf qProdHalf := by rfl

theorem qHalf_eq_sHalf_sq (g : Z2Z2) : qHalf g = sHalf g ^ 2 := by
  simp [qHalf_def, sHalf_def]
@[simp] theorem constantCoeff_sHalf (g : Z2Z2) : constantCoeff (sHalf g) = 0 :=
  MvPowerSeries.constantCoeff_X (Sum.inl g)
@[simp] theorem constantCoeff_qHalf (g : Z2Z2) : constantCoeff (qHalf g) = 0 := by
  rw [qHalf_eq_sHalf_sq, map_pow, constantCoeff_sHalf, zero_pow (by decide)]
@[simp] theorem constantCoeff_sqrtQProd : constantCoeff sqrtQProd = 0 := by
  simp [sqrtQProd_def]
@[simp] theorem constantCoeff_qProdHalf : constantCoeff qProdHalf = 0 := by
  simp [qProdHalf_def]
theorem sqrtQProd_sq : sqrtQProd ^ 2 = qProdHalf := by
  simp only [sqrtQProd_def, qProdHalf_def, qHalf_eq_sHalf_sq]; ring
theorem qF_eq_doubleExp (g : Z2Z2) : qF g = doubleExpFieldHom Z2Z2 (qVar g) := by
  rw [qF_def, qHalf_def, qVar_def, doubleExpFieldHom_algebraMap]
theorem qF_eq_sF_sq (g : Z2Z2) : qF g = sF g ^ 2 := by
  rw [qF_def, sF_def, ← map_pow, qHalf_eq_sHalf_sq]
theorem qProdF_eq_doubleExp : qProdF = doubleExpFieldHom Z2Z2 qProd := by
  rw [qProdF_def, qProdHalf_def, qProd_def, q0_def, qa_def, qb_def, qc_def, map_mul, map_mul,
    map_mul, map_mul, map_mul, map_mul]
  change qF color0 * qF colorA * qF colorB * qF colorC = _
  simp only [qF_eq_doubleExp]; ring
theorem sqrtQF_sq : sqrtQF ^ 2 = qProdF := by
  rw [sqrtQF_def, qProdF_def, ← map_pow, sqrtQProd_sq]
theorem qF_ne_zero (g : Z2Z2) : qF g ≠ 0 := by
  rw [qF_eq_doubleExp]; exact map_ne_zero_of_mem_nonZeroDivisors _
    (doubleExpFieldHom_injective Z2Z2) (mem_nonZeroDivisors_of_ne_zero (qVar_ne_zero g))
theorem qProdF_ne_zero : qProdF ≠ 0 := by
  rw [qProdF_eq_doubleExp]; exact map_ne_zero_of_mem_nonZeroDivisors _
    (doubleExpFieldHom_injective Z2Z2) (mem_nonZeroDivisors_of_ne_zero qProd_ne_zero)

theorem perm_prod_eq_z2z2 {M : Type*} [CommMonoid M] {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (f : Z2Z2 → M) :
    f z₁ * f z₂ * f z₃ * f z₄ = f color0 * f colorA * f colorB * f colorC := by
  have hcard : ({z₁, z₂, z₃, z₄} : Finset Z2Z2).card = 4 := by rw [hperm]; decide
  have hc234 : ({z₂, z₃, z₄} : Finset Z2Z2).card ≤ 3 := by
    have := Finset.card_insert_le z₂ {z₃, z₄}; have := Finset.card_insert_le z₃ {z₄}
    simp only [Finset.card_singleton] at *; omega
  have hc34 : ({z₃, z₄} : Finset Z2Z2).card ≤ 2 := by
    have := Finset.card_insert_le z₃ {z₄}; simp only [Finset.card_singleton] at *; omega
  have h1 : z₁ ∉ ({z₂, z₃, z₄} : Finset Z2Z2) := fun hm ↦ by
    rw [Finset.insert_eq_of_mem hm] at hcard; omega
  have h2 : z₂ ∉ ({z₃, z₄} : Finset Z2Z2) := fun hm ↦ by
    rw [Finset.card_insert_of_notMem h1, Finset.insert_eq_of_mem hm] at hcard; omega
  have h3 : z₃ ∉ ({z₄} : Finset Z2Z2) := fun hm ↦ by
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.insert_eq_of_mem hm] at hcard; simp at hcard
  have hprod : (∏ g : Z2Z2, f g) = f z₁ * f z₂ * f z₃ * f z₄ := by
    rw [← hperm, Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
      Finset.prod_singleton]; ac_rfl
  rw [← hprod, prod_univ_z2z2]

theorem sHalf_perm_prod {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) :
    sHalf z₁ * sHalf z₂ * sHalf z₃ * sHalf z₄ = sqrtQProd := perm_prod_eq_z2z2 hperm sHalf
theorem qHalf_perm_prod {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) :
    qHalf z₁ * qHalf z₂ * qHalf z₃ * qHalf z₄ = qProdHalf := perm_prod_eq_z2z2 hperm qHalf
theorem qF_perm_prod {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) :
    qF z₁ * qF z₂ * qF z₃ * qF z₄ = qProdF := by
  rw [perm_prod_eq_z2z2 hperm qF, qProdF_def, qProdHalf_def, map_mul, map_mul, map_mul]; rfl
theorem qF_pair_eq_qProdF_mul_inv {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) :
    qF z₁ * qF z₂ = qProdF * (qF z₃ * qF z₄)⁻¹ := by
  rw [← qF_perm_prod hperm, mul_assoc (qF z₁ * qF z₂),
    mul_inv_cancel_right₀ (mul_ne_zero (qF_ne_zero z₃) (qF_ne_zero z₄))]

theorem coeff_mul_eq_zero_of_lt' {σ : Type*} {f g : MvPowerSeries σ ℚ} {d : σ →₀ ℕ}
    {a b : ℕ} (hab : d.degree < a + b)
    (hf : ∀ r : σ →₀ ℕ, r.degree < a → coeff r f = 0)
    (hg : ∀ r : σ →₀ ℕ, r.degree < b → coeff r g = 0) : coeff d (f * g) = 0 := by
  classical
  rw [MvPowerSeries.coeff_mul]
  exact Finset.sum_eq_zero fun p hp ↦ by
    have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
    by_cases h : p.1.degree < a <;> [rw [hf p.1 h, zero_mul]; rw [hg p.2 (by omega), mul_zero]]

private lemma coeff_pow_eq_zero_of_lt' {σ : Type*} {x : MvPowerSeries σ ℚ}
    (hx : constantCoeff x = 0) : ∀ {n : ℕ} {d : σ →₀ ℕ}, d.degree < n → coeff d (x ^ n) = 0
  | 0, _, hd => by omega
  | n + 1, _, hd => by
    rw [pow_succ']
    exact coeff_mul_eq_zero_of_lt' (a := 1) (b := n) (by omega)
      (fun r hr ↦ by rw [(Finsupp.degree_eq_zero_iff r).mp (by omega),
        MvPowerSeries.coeff_zero_eq_constantCoeff, hx]) fun _ ↦ coeff_pow_eq_zero_of_lt' hx

theorem coeff_mul_eq_of_eq_below' {σ : Type*} {w f g : MvPowerSeries σ ℚ} {N a : ℕ}
    {d : σ →₀ ℕ} (hw : ∀ r : σ →₀ ℕ, r.degree < a → coeff r w = 0)
    (hfg : ∀ r : σ →₀ ℕ, r.degree < N → coeff r f = coeff r g)
    (hd : d.degree < N + a) : coeff d (w * f) = coeff d (w * g) := by
  classical
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this
  by_cases ha : p.1.degree < a <;> [rw [hw p.1 ha, zero_mul, zero_mul]; rw [hfg p.2 (by omega)]]

private lemma coeff_inv_eq_of_eq_below {σ : Type*} {u v : MvPowerSeries σ ℚ} {N : ℕ}
    (hu : constantCoeff u ≠ 0) (hv : constantCoeff v ≠ 0)
    (huv : ∀ r : σ →₀ ℕ, r.degree < N → coeff r u = coeff r v) :
    ∀ r : σ →₀ ℕ, r.degree < N → coeff r u⁻¹ = coeff r v⁻¹ := fun r hr ↦ by
  have hdiff : u⁻¹ - v⁻¹ = u⁻¹ * ((v - u) * v⁻¹) := by
    rw [sub_mul, mul_sub, MvPowerSeries.mul_inv_cancel _ hv, mul_one,
      ← mul_assoc, MvPowerSeries.inv_mul_cancel _ hu, one_mul]
  have h0 : coeff r (u⁻¹ - v⁻¹) = 0 := by
    rw [hdiff]
    refine coeff_mul_eq_zero_of_lt' (a := 0) (b := N) (by omega) (fun _ h ↦ by omega) fun s hs ↦
      coeff_mul_eq_zero_of_lt' (a := N) (b := 0) (by omega)
        (fun t ht ↦ by rw [map_sub, huv t ht, sub_self]) (fun _ h ↦ by omega)
  rwa [map_sub, sub_eq_zero] at h0

theorem algebraMap_inv_of_unit {σ : Type*} {u : MvPowerSeries σ ℚ}
    (hu : constantCoeff u ≠ 0) :
    algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) u⁻¹ =
      (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, MvPowerSeries.inv_mul_cancel _ hu, map_one]

private lemma prod_inv_eq_inv_prod {σ : Type*} {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries σ ℚ) (hf : ∀ i ∈ s, constantCoeff (f i) ≠ 0) :
    (∏ i ∈ s, (f i)⁻¹) = (∏ i ∈ s, f i)⁻¹ := by
  classical
  have hprod : constantCoeff (∏ i ∈ s, f i) ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr hf
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one hprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i hi ↦ MvPowerSeries.inv_mul_cancel _ (hf i hi)

/-- Degreewise-stabilized $q$-Pochhammer power series $\prod_{m \ge 0} (1 - w q_0^m)$ in
`MvPowerSeries σ ℚ`, starting at $m = 0$. -/
noncomputable def qPoch0 {σ : Type*} (w q₀ : MvPowerSeries σ ℚ) : MvPowerSeries σ ℚ :=
  (1 - w) * qPochhammerTail w q₀
theorem qPoch0_def {σ : Type*} (w q₀ : MvPowerSeries σ ℚ) :
    qPoch0 w q₀ = (1 - w) * qPochhammerTail w q₀ := by rfl
@[simp] theorem constantCoeff_qPoch0 {σ : Type*} {w q₀ : MvPowerSeries σ ℚ}
    (hw : constantCoeff w = 0) (hq₀ : constantCoeff q₀ = 0) :
    constantCoeff (qPoch0 w q₀) = 1 := by
  simp [qPoch0_def, hw, constantCoeff_qPochhammerTail w q₀ hq₀]
theorem coeff_qPoch0_eq_prod {σ : Type*} {w q₀ : MvPowerSeries σ ℚ}
    (hq₀ : constantCoeff q₀ = 0) {d : σ →₀ ℕ} {M : ℕ} (hM : d.degree + 1 < M) :
    coeff d (qPoch0 w q₀) = coeff d (∏ m ∈ Finset.range M, (1 - w * q₀ ^ m)) := by
  obtain ⟨K, rfl⟩ : ∃ K : ℕ, M = K + 1 := ⟨M - 1, by omega⟩
  rw [Finset.prod_range_succ', pow_zero, mul_one, mul_comm _ (1 - w), qPoch0_def]
  exact coeff_mul_eq_of_eq_below' (N := K) (a := 0) (fun _ h ↦ by omega)
    (fun r hr ↦ coeff_qPochhammerTail_eq_prod hq₀ (M := K) hr) (by omega)
theorem coeff_qPoch0_inv_eq_prod {σ : Type*} {w q₀ : MvPowerSeries σ ℚ}
    (hw : constantCoeff w = 0) (hq₀ : constantCoeff q₀ = 0) {d : σ →₀ ℕ} {M : ℕ}
    (hM : d.degree + 1 < M) :
    coeff d (qPoch0 w q₀)⁻¹ = coeff d (∏ m ∈ Finset.range M, (1 - w * q₀ ^ m)⁻¹) := by
  have hcc : ∀ m ∈ Finset.range M, constantCoeff (1 - w * q₀ ^ m) ≠ 0 := fun m _ ↦ by simp [hw]
  rw [prod_inv_eq_inv_prod _ _ hcc]
  exact coeff_inv_eq_of_eq_below (N := M - 1) (by simp [constantCoeff_qPoch0 hw hq₀])
    (by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr hcc)
    (fun r hr ↦ coeff_qPoch0_eq_prod hq₀ (by omega)) d (by omega)
/-- `algebraMap` sends `qPoch0 w q₀` to `qPochhammerInf (algebraMap w) (algebraMap q₀)`. -/
theorem algebraMap_qPoch0 {σ : Type*} (w : MvPowerSeries σ ℚ) {q₀ : MvPowerSeries σ ℚ}
    (hq₀ : constantCoeff q₀ = 0) :
    algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (qPoch0 w q₀) =
      qPochhammerInf (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w)
        (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) := by
  rw [qPochhammerInf_eq_of_witness hq₀ rfl 0 (w₀ := w) (by simp), qPoch0_def]; simp

/-- Degreewise-stabilized MacMahon denominator $\prod_{m \ge 0} (1 - w q_0^m)^{m + 1}$ in
`MvPowerSeries σ ℚ`. -/
noncomputable def macMahonDenom0 {σ : Type*} (w q₀ : MvPowerSeries σ ℚ) : MvPowerSeries σ ℚ :=
  (1 - w) * macMahonTail w q₀ 1
theorem macMahonDenom0_def {σ : Type*} (w q₀ : MvPowerSeries σ ℚ) :
    macMahonDenom0 w q₀ = (1 - w) * macMahonTail w q₀ 1 := by rfl
@[simp] theorem constantCoeff_macMahonDenom0 {σ : Type*} {w q₀ : MvPowerSeries σ ℚ}
    (hw : constantCoeff w = 0) (hq₀ : constantCoeff q₀ = 0) :
    constantCoeff (macMahonDenom0 w q₀) = 1 := by
  simp [macMahonDenom0_def, hw, constantCoeff_macMahonTail w q₀ hq₀ 1]
theorem macMahonDenom0_unfold {σ : Type*} (w : MvPowerSeries σ ℚ) {q₀ : MvPowerSeries σ ℚ}
    (hq₀ : constantCoeff q₀ = 0) :
    macMahonDenom0 w q₀ = qPoch0 w q₀ * macMahonDenom0 (w * q₀) q₀ := by
  rw [macMahonDenom0_def, macMahonTail_succ w q₀ hq₀ 0,
    macMahonTail_eq_one_sub_pow_mul w q₀ hq₀ 0, pow_one, qPoch0_def, macMahonDenom0_def]; ring
theorem coeff_macMahonDenom0_eq_prod {σ : Type*} {w q₀ : MvPowerSeries σ ℚ}
    (hq₀ : constantCoeff q₀ = 0) {d : σ →₀ ℕ} {M : ℕ} (hM : d.degree < M) :
    coeff d (macMahonDenom0 w q₀) = coeff d (∏ i ∈ Finset.range M, qPoch0 (w * q₀ ^ i) q₀) := by
  have hfac (n : ℕ) : macMahonDenom0 w q₀ =
      (∏ i ∈ Finset.range n, qPoch0 (w * q₀ ^ i) q₀) * macMahonDenom0 (w * q₀ ^ n) q₀ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Finset.prod_range_succ, mul_assoc, macMahonDenom0_unfold _ hq₀, mul_assoc w,
        ← pow_succ]
  have hmul1 {f g : MvPowerSeries σ ℚ} (hf : ∀ r : σ →₀ ℕ, r.degree < M → coeff r f = coeff r 1)
      (hg : ∀ r : σ →₀ ℕ, r.degree < M → coeff r g = coeff r 1) :
      ∀ r : σ →₀ ℕ, r.degree < M → coeff r (f * g) = coeff r 1 := fun r hr ↦ by
    have := coeff_mul_eq_of_eq_below' (N := M) (a := 0) (w := f) (fun _ h ↦ by omega) hg (by omega)
    rw [this, mul_one]; exact hf r hr
  have hsub1 (k : ℕ) : ∀ r : σ →₀ ℕ, r.degree < M →
      coeff r (1 - w * q₀ ^ (M + k)) = coeff r 1 := fun r hr ↦ by
    rw [map_sub, coeff_mul_eq_zero_of_lt' (a := 0) (b := M + k) (by omega) (fun _ h ↦ by omega)
      (fun _ ↦ coeff_pow_eq_zero_of_lt' hq₀), sub_zero]
  have hpow1 (k e : ℕ) : ∀ r : σ →₀ ℕ, r.degree < M →
      coeff r ((1 - w * q₀ ^ (M + k)) ^ e) = coeff r 1 := by
    induction e with
    | zero => intro _ _; simp
    | succ e ihe => intro r hr; rw [pow_succ]; exact hmul1 ihe (hsub1 k) r hr
  have htail : ∀ r : σ →₀ ℕ, r.degree < M →
      coeff r (macMahonDenom0 (w * q₀ ^ M) q₀) = coeff r (1 : MvPowerSeries σ ℚ) := by
    have h2 : ∀ s : σ →₀ ℕ, s.degree < M →
        coeff s (macMahonTail (w * q₀ ^ M) q₀ 1) = coeff s 1 := fun s hs ↦ by
      rw [coeff_macMahonTail_eq_prod hq₀ 1 (M := M) (by omega)]
      have hprod (m : ℕ) : ∀ t : σ →₀ ℕ, t.degree < M →
          coeff t (∏ j ∈ Finset.range m, (1 - (w * q₀ ^ M) * q₀ ^ (j + 1)) ^ (1 + j + 1)) =
            coeff t 1 := by
        induction m with
        | zero => intro _ _; simp
        | succ m ihm =>
          intro t ht; rw [Finset.prod_range_succ]
          exact hmul1 ihm
            (by simpa only [mul_assoc, ← pow_add] using hpow1 (m + 1) (1 + m + 1)) t ht
      exact hprod M s hs
    exact fun r hr ↦ by rw [macMahonDenom0_def]; exact hmul1 (by simpa using hsub1 0) h2 r hr
  rw [hfac M]
  have := coeff_mul_eq_of_eq_below' (N := M) (a := 0)
    (w := ∏ i ∈ Finset.range M, qPoch0 (w * q₀ ^ i) q₀) (fun _ h ↦ by omega) htail (by omega)
  rwa [mul_one] at this
theorem coeff_macMahonDenom0_inv_eq_prod {σ : Type*} {w q₀ : MvPowerSeries σ ℚ}
    (hw : constantCoeff w = 0) (hq₀ : constantCoeff q₀ = 0) {d : σ →₀ ℕ} {M : ℕ}
    (hM : d.degree < M) :
    coeff d (macMahonDenom0 w q₀)⁻¹ =
      coeff d (∏ i ∈ Finset.range M, (qPoch0 (w * q₀ ^ i) q₀)⁻¹) := by
  have hcc : ∀ i ∈ Finset.range M, constantCoeff (qPoch0 (w * q₀ ^ i) q₀) ≠ 0 := fun i _ ↦ by
    rw [constantCoeff_qPoch0 (by simp [hw]) hq₀]; exact one_ne_zero
  rw [prod_inv_eq_inv_prod _ _ hcc]
  exact coeff_inv_eq_of_eq_below (by simp [constantCoeff_macMahonDenom0 hw hq₀])
    (by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr hcc)
    (fun r hr ↦ coeff_macMahonDenom0_eq_prod hq₀ (by omega)) d hM

private lemma nonPole_of_mul_eq_algebraMap {σ : Type*} {a : FormalSeriesField σ}
    {w q₀ : MvPowerSeries σ ℚ} (hw0 : constantCoeff w = 0)
    (hw : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w =
      a * algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) :
    NonPole a (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) := by
  intro k hk heq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ', ← mul_assoc, ← hw, ← map_pow, ← map_mul,
    ← map_one (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ))] at heq
  have hcc := congrArg constantCoeff (algebraMap_injective_formalSeriesField σ heq)
  simp [hw0] at hcc

/-- `algebraMap` sends `(macMahonDenom0 w q₀)⁻¹` to `macMahon a q` whenever `a * q = algebraMap w`
and `constantCoeff w = 0`. -/
theorem algebraMap_macMahonDenom0_inv {σ : Type*} {a : FormalSeriesField σ}
    {w q₀ : MvPowerSeries σ ℚ} (hw0 : constantCoeff w = 0) (hq₀ : constantCoeff q₀ = 0)
    (hw : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w =
      a * algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) :
    algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (macMahonDenom0 w q₀)⁻¹ =
      macMahon a (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) := by
  rw [macMahon_eq_of_witness hq₀ rfl 1 (by simpa using hw)
      (nonPole_of_mul_eq_algebraMap hw0 hw),
    algebraMap_inv_of_unit (by simp [constantCoeff_macMahonDenom0 hw0 hq₀]),
    macMahonDenom0_def, map_mul, mul_inv_rev, mul_comm, Finset.Icc_self, Finset.prod_singleton,
    pow_one, pow_one, ← hw, map_sub, map_one]

/-- `algebraMap` bridge from a finite `qPoch0⁻¹` product to `macMahonAux1`. -/
theorem algebraMap_prod_qPoch0_inv_eq_macMahonAux1 {σ : Type*} {a : FormalSeriesField σ}
    {w q₀ : MvPowerSeries σ ℚ} (hw0 : constantCoeff w = 0) (hq₀ : constantCoeff q₀ = 0)
    (hq_ne : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀ ≠ 0)
    (hw : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w =
      a * algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) (M : ℕ) :
    let q := algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀
    algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
        (∏ j ∈ Finset.range M, (qPoch0 (w * q₀ ^ j) q₀)⁻¹) =
      macMahonAux1 a (q ^ M) q := by
  intro q
  have hpair : IsFormalQPair a q := ⟨q₀, hq₀, rfl, 1, w, by simpa using hw⟩
  have hnp := nonPole_of_mul_eq_algebraMap hw0 hw
  have hshift := macMahon_shift_nat hpair hq_ne M hnp
  rw [macMahonAux1_def, ← inv_div, hshift, map_prod]
  have hIcc : (∏ k ∈ Finset.Icc 1 M, qPochhammerInf (a * q ^ k) q) =
      ∏ j ∈ Finset.range M, qPochhammerInf (a * q ^ (j + 1)) q := by
    rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Order.succ_eq_add_one,
      show M + 1 - 1 = M by omega]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [add_comm]
  rw [hIcc, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [algebraMap_inv_of_unit (by rw [constantCoeff_qPoch0 (by simp [hw0]) hq₀]; exact one_ne_zero),
    algebraMap_qPoch0 _ hq₀, map_mul, map_pow, hw, mul_assoc, ← pow_succ']

/-- `algebraMap` bridge from a finite `qPoch0` product to `(macMahonAux1)⁻¹`. -/
theorem algebraMap_prod_qPoch0_eq_macMahonAux1_inv {σ : Type*} {a : FormalSeriesField σ}
    {w q₀ : MvPowerSeries σ ℚ} (hw0 : constantCoeff w = 0) (hq₀ : constantCoeff q₀ = 0)
    (hq_ne : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀ ≠ 0)
    (hw : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w =
      a * algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) (M : ℕ) :
    let q := algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀
    algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
        (∏ j ∈ Finset.range M, qPoch0 (w * q₀ ^ j) q₀) =
      (macMahonAux1 a (q ^ M) q)⁻¹ := by
  intro q
  have h := algebraMap_prod_qPoch0_inv_eq_macMahonAux1 hw0 hq₀ hq_ne hw M
  dsimp only at h
  rw [← h, map_prod, map_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [algebraMap_inv_of_unit (by rw [constantCoeff_qPoch0 (by simp [hw0]) hq₀]; exact one_ne_zero),
    inv_inv]

/-- `algebraMap` bridge from a `macMahonDenom0` ratio to `macMahonAux1`. -/
theorem algebraMap_macMahonDenom0_ratio_eq_macMahonAux1 {σ : Type*} {a : FormalSeriesField σ}
    {w y₀ q₀ : MvPowerSeries σ ℚ} (hw0 : constantCoeff w = 0) (hq₀ : constantCoeff q₀ = 0)
    (hw : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w =
      a * algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀) :
    let q := algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀
    let y := algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) y₀
    algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
        ((macMahonDenom0 w q₀)⁻¹ * macMahonDenom0 (w * y₀) q₀) =
      macMahonAux1 a y q := by
  intro q y
  have hwy0 : constantCoeff (w * y₀) = 0 := by simp [hw0]
  have hwy : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (w * y₀) = (a * y) * q := by
    rw [map_mul, hw]; ring
  have h2 := algebraMap_macMahonDenom0_inv hwy0 hq₀ hwy
  have hu2 : constantCoeff (macMahonDenom0 (w * y₀) q₀) ≠ 0 := by
    rw [constantCoeff_macMahonDenom0 hwy0 hq₀]; exact one_ne_zero
  rw [algebraMap_inv_of_unit hu2] at h2
  rw [map_mul, algebraMap_macMahonDenom0_inv hw0 hq₀ hw, macMahonAux1_def, div_eq_mul_inv, ← h2,
    inv_inv]

/-- Finite triangular product appearing in Lemmas 4.18(2) and 4.20. -/
noncomputable def aux2FinProd {σ : Type*} (w q₀ : MvPowerSeries σ ℚ) (N : ℕ) :
    MvPowerSeries σ ℚ :=
  ∏ k ∈ Finset.range N, ∏ i ∈ Finset.range (k + 1), (1 - w * q₀ ^ i)⁻¹
theorem aux2FinProd_def {σ : Type*} (w q₀ : MvPowerSeries σ ℚ) (N : ℕ) :
    aux2FinProd w q₀ N =
      ∏ k ∈ Finset.range N, ∏ i ∈ Finset.range (k + 1), (1 - w * q₀ ^ i)⁻¹ := by rfl

theorem aux2FinProd_zero {σ : Type*} (w q₀ : MvPowerSeries σ ℚ) :
    aux2FinProd w q₀ 0 = 1 := by simp [aux2FinProd_def]

theorem aux2FinProd_succ {σ : Type*} (w q₀ : MvPowerSeries σ ℚ) (N : ℕ) :
    aux2FinProd w q₀ (N + 1) =
      aux2FinProd w q₀ N * ∏ i ∈ Finset.range (N + 1), (1 - w * q₀ ^ i)⁻¹ :=
  Finset.prod_range_succ _ N

/-- `algebraMap` sends `aux2FinProd w q₀ N` to `macMahonAux2 (algebraMap w) (algebraMap q₀) N`. -/
theorem algebraMap_aux2FinProd {σ : Type*} {w q₀ : MvPowerSeries σ ℚ}
    (hw0 : constantCoeff w = 0) (hq₀ : constantCoeff q₀ = 0)
    (hq_ne : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀ ≠ 0) (N : ℕ) :
    let wF := algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) w
    let q := algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) q₀
    algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ) (aux2FinProd w q₀ N) =
      macMahonAux2 wF q N := by
  intro wF q
  have hpair : IsFormalQPair wF q := isFormalQPair_algebraMap w hq₀
  have hne : ∀ k : ℕ, wF * q ^ k ≠ 1 := fun k heq ↦ by
    rw [← map_pow, ← map_mul,
      ← map_one (algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ))] at heq
    have hcc := congrArg constantCoeff (algebraMap_injective_formalSeriesField σ heq)
    simp [hw0] at hcc
  have hqp_ne : qPochhammerInf wF q ≠ 0 := qPochhammerInf_ne_zero hpair hne
  have hm_ne : macMahon wF q ≠ 0 := macMahon_ne_zero hpair fun k _ ↦ hne k
  induction N with
  | zero =>
    rw [aux2FinProd_zero, map_one, macMahonAux2_def, Nat.cast_zero, zpow_zero, zpow_zero,
      mul_one, mul_one, div_self hm_ne]
  | succ N ih =>
    rw [aux2FinProd_succ, map_mul, ih, macMahonAux2_def, macMahonAux2_def]
    have hstep : macMahon (wF * q ^ ((N + 1 : ℕ) : ℤ)) q =
        macMahon (wF * q ^ (N : ℤ)) q * qPochhammerInf (wF * q ^ (N + 1)) q := by
      have h := macMahon_mul_qPochhammerInf_shift (isFormalQPair_mul_zpow hpair N) hq_ne
        fun k _ ↦ by rw [zpow_natCast, mul_assoc, ← pow_add]; exact hne (N + k)
      simpa only [zpow_natCast, mul_assoc, ← pow_succ] using h
    have hpoch := qPochhammerInf_eq_prod_mul_shift hpair (N + 1)
    have hprod_eq : algebraMap (MvPowerSeries σ ℚ) (FormalSeriesField σ)
        (∏ i ∈ Finset.range (N + 1), (1 - w * q₀ ^ i)⁻¹) =
        (∏ i ∈ Finset.range (N + 1), (1 - wF * q ^ i))⁻¹ := by
      rw [map_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [algebraMap_inv_of_unit (by simp [hw0]), map_sub, map_one, map_mul, map_pow]
    have hfin_ne : (∏ i ∈ Finset.range (N + 1), (1 - wF * q ^ i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hne i).symm
    have hqp_shift_eq : qPochhammerInf (wF * q ^ (N + 1)) q =
        qPochhammerInf wF q * (∏ i ∈ Finset.range (N + 1), (1 - wF * q ^ i))⁻¹ := by
      rw [hpoch, mul_comm (∏ k ∈ Finset.range (N + 1), (1 - wF * q ^ k)),
        mul_inv_cancel_right₀ hfin_ne]
    rw [hstep, hqp_shift_eq, hprod_eq, Nat.cast_add, Nat.cast_one, zpow_add₀ hqp_ne, zpow_one]
    field_simp [hm_ne, hqp_ne, hfin_ne]

end HalfRingAndBridges

/-! ### 2. Polymorphic degreewise-stabilized `infOpEPlus` and `infOpEMinus` -/

section InfOpE

variable {σ : Type*}

private lemma partKet_eq {R : Type*} [Semiring R] (lam : YoungDiagram) :
    partKet R lam = Finsupp.single lam 1 := rfl

private lemma compVacuum_eq (R : Type*) [Semiring R] :
    compVacuum R = compKet R ⊥ := rfl

theorem opEPlus_le {R : Type*} [CommRing R] [Algebra ℚ R] (x : R)
    (lam μ : YoungDiagram) (h : opEPlus x (partKet R lam) μ ≠ 0) : μ ≤ lam := by
  classical
  rw [opEPlus_eq_gammaPlus_neg_mul_gammaPlus, mul_apply_eq_comp] at h
  have hsupp : gammaPlus x (partKet R lam) =
      ∑ η ∈ (gammaPlus x (partKet R lam)).support,
        gammaPlus x (partKet R lam) η • partKet R η := by
    ext ξ; simp [partKet_eq, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]
  rw [hsupp, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨η, hη, hηne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, Finsupp.smul_apply] at hηne
  have hle1 : μ ≤ η := by
    have hne := right_ne_zero_of_mul hηne
    rw [gammaPlus_partKet_apply] at hne; split_ifs at hne with hi; exacts [hi.le, absurd rfl hne]
  have hle2 : η ≤ lam := by
    have hne := Finsupp.mem_support_iff.mp hη
    rw [gammaPlus_partKet_apply] at hne; split_ifs at hne with hi; exacts [hi.le, absurd rfl hne]
  exact hle1.trans hle2

theorem gammaPlus_le' {R : Type*} [CommRing R] (x : R) (lam μ : YoungDiagram)
    (h : gammaPlus x (partKet R lam) μ ≠ 0) : μ ≤ lam := by
  rw [gammaPlus_partKet_apply] at h; split_ifs at h with hi; exacts [hi.le, absurd rfl h]

theorem gammaPrimePlus_le' {R : Type*} [CommRing R] (x : R) (lam μ : YoungDiagram)
    (h : gammaPrimePlus x (partKet R lam) μ ≠ 0) : μ ≤ lam := by
  rw [gammaPrimePlus_partKet_apply] at h; split_ifs at h with hv; exacts [hv.le, absurd rfl h]

/-- `evalLoweringFn (opEPlus x)` preserves `IsWeightGradedKet` for every `x` (including `x = 1`). -/
theorem isWeightGradedKet_evalLoweringFn_opEPlus (x : MvPowerSeries σ ℚ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (evalLoweringFn (opEPlus x) Ψ) :=
  isWeightGradedKet_evalLoweringFn (opEPlus_le x) hΨ

/-- Any lower-triangular `evalLoweringFn L` preserves `KetEqBelow N`. -/
theorem ketEqBelow_evalLoweringFn (L : PartEnd (MvPowerSeries σ ℚ)) {N : ℕ}
    {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)} (hEq : KetEqBelow N Ψ Φ) :
    KetEqBelow N (evalLoweringFn L Ψ) (evalLoweringFn L Φ) := fun μ d hd ↦ by
  change (∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
      coeff d (L (partKet _ lam) μ * Ψ lam)) =
    ∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree), coeff d (L (partKet _ lam) μ * Φ lam)
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  exact coeff_mul_eq_of_eq_below' (a := 0) (fun _ h ↦ by omega)
    (fun r hr ↦ hEq lam r hr) (by omega)

private lemma ketEqBelow_self_evalLoweringFn_gammaPlus {z : MvPowerSeries σ ℚ} {a : ℕ}
    (hz : ∀ d : σ →₀ ℕ, d.degree < a → coeff d z = 0)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    KetEqBelow a Ψ (evalLoweringFn (gammaPlus z) Ψ) := fun μ d hd ↦ by
  change coeff d (Ψ μ) = ∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
    coeff d (gammaPlus z (partKet _ lam) μ * Ψ lam)
  rw [Finset.sum_eq_single μ]
  · rw [gammaPlus_partKet_apply, ite_eq_left_iff.mpr fun h ↦ absurd
      (YoungDiagram.interlacedBy_iff.mpr fun i ↦
        ⟨μ.rowLen_anti i (i + 1) (Nat.le_succ i), le_rfl⟩) h,
      Nat.sub_self, pow_zero, one_mul]
  · intro lam _ hne; rw [gammaPlus_partKet_apply]
    split_ifs with hi
    · have hlt : μ.card < lam.card := by
        have hsub : μ.cells ⊂ lam.cells :=
          (YoungDiagram.cells_subset_iff.mpr hi.le).ssubset_of_ne fun h ↦
            hne (YoungDiagram.ext h).symm
        exact Finset.card_lt_card hsub
      obtain ⟨k, hk⟩ : ∃ k : ℕ, lam.card - μ.card = k + 1 := ⟨lam.card - μ.card - 1, by omega⟩
      rw [hk, pow_succ', mul_assoc]
      exact coeff_mul_eq_zero_of_lt' (a := a) (b := 0) (by omega) hz (fun _ h ↦ by omega)
    · rw [zero_mul, map_zero]
  · intro hn; exact absurd (mem_youngDiagramsLeCard.mpr (by omega)) hn

/-- Degreewise proximity of `evalLoweringFn (opEPlus y) Ψ` to `Ψ` when `y` vanishes below `a`. -/
theorem ketEqBelow_self_evalLoweringFn_opEPlus {y : MvPowerSeries σ ℚ} {a : ℕ}
    (hy : ∀ d : σ →₀ ℕ, d.degree < a → coeff d y = 0)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    KetEqBelow a Ψ (evalLoweringFn (opEPlus y) Ψ) := by
  rw [opEPlus_eq_gammaPlus_neg_mul_gammaPlus,
    evalLoweringFn_mul (gammaPlus_le' (-y)) (gammaPlus_le' y) (Or.inr hΨ)]
  intro μ d hd
  have h1 := ketEqBelow_self_evalLoweringFn_gammaPlus hy Ψ μ d hd
  have h2 := ketEqBelow_self_evalLoweringFn_gammaPlus
    (fun r hr ↦ by rw [map_neg, hy r hr, neg_zero]) (evalLoweringFn (gammaPlus y) Ψ) μ d hd
  exact h1.trans h2

/-- `opEMinus y` preserves `KetEqBelow N` for every `y`. -/
theorem ketEqBelow_opEMinus (y : MvPowerSeries σ ℚ) {N : ℕ}
    {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)} (hEq : KetEqBelow N Ψ Φ) :
    KetEqBelow N (opEMinus y Ψ) (opEMinus y Φ) := by
  have hgm (z : MvPowerSeries σ ℚ) {A B : CompPartFock (MvPowerSeries σ ℚ)}
      (hAB : KetEqBelow N A B) : KetEqBelow N (gammaMinus z A) (gammaMinus z B) := fun μ d hd ↦ by
    rw [gammaMinus_apply, gammaMinus_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    exact coeff_mul_eq_of_eq_below' (a := 0) (fun _ h ↦ by omega) (fun r hr ↦ hAB lam r hr)
      (by omega)
  rw [opEMinus_eq_gammaMinus_neg_mul_gammaMinus, mul_apply_eq_comp, mul_apply_eq_comp]
  exact hgm (-y) (hgm y hEq)

/-- Degreewise proximity of `opEMinus y Ψ` to `Ψ` when `y` vanishes below degree `a`. -/
theorem ketEqBelow_self_opEMinus {y : MvPowerSeries σ ℚ} {a : ℕ}
    (hy : ∀ d : σ →₀ ℕ, d.degree < a → coeff d y = 0)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    KetEqBelow a Ψ (opEMinus y Ψ) := by
  have hgm {z : MvPowerSeries σ ℚ} (hz : ∀ d : σ →₀ ℕ, d.degree < a → coeff d z = 0)
      (Φ : CompPartFock (MvPowerSeries σ ℚ)) : KetEqBelow a Φ (gammaMinus z Φ) := fun μ d hd ↦ by
    rw [gammaMinus_apply, map_sum, Finset.sum_eq_single μ]
    · rw [Nat.sub_self, pow_zero, one_mul]
    · intro lam hlam hne
      have hi := (Finset.mem_filter.mp hlam).2
      have hlt : lam.card < μ.card :=
        Finset.card_lt_card ((YoungDiagram.cells_subset_iff.mpr hi.le).ssubset_of_ne fun h ↦
          hne (YoungDiagram.ext h))
      obtain ⟨k, hk⟩ : ∃ k : ℕ, μ.card - lam.card = k + 1 := ⟨μ.card - lam.card - 1, by omega⟩
      rw [hk, pow_succ', mul_assoc]
      exact coeff_mul_eq_zero_of_lt' (a := a) (b := 0) (by omega) hz (fun _ h ↦ by omega)
    · intro hn
      exact absurd (Finset.mem_filter.mpr ⟨YoungDiagram.mem_subdiagrams.mpr le_rfl,
        YoungDiagram.interlacedBy_iff.mpr fun i ↦
          ⟨μ.rowLen_anti i (i + 1) (Nat.le_succ i), le_rfl⟩⟩) hn
  rw [opEMinus_eq_gammaMinus_neg_mul_gammaMinus, mul_apply_eq_comp]
  intro μ d hd
  exact (hgm hy Ψ μ d hd).trans
    (hgm (fun r hr ↦ by rw [map_neg, hy r hr, neg_zero]) (gammaMinus y Ψ) μ d hd)

/-- Finite partial product $E_+(x) E_+(x r) \cdots E_+(x r^{N-1}) \Psi$. -/
noncomputable def opEPlusTailPartial (x r : MvPowerSeries σ ℚ) :
    ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)
  | 0, Ψ => Ψ
  | N + 1, Ψ => evalLoweringFn (opEPlus x) (opEPlusTailPartial (x * r) r N Ψ)
theorem opEPlusTailPartial_def (x r : MvPowerSeries σ ℚ) (n : ℕ)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    opEPlusTailPartial x r n Ψ = match n with
      | 0 => Ψ
      | N + 1 => evalLoweringFn (opEPlus x) (opEPlusTailPartial (x * r) r N Ψ) := by
  cases n <;> rfl
theorem opEPlusTailPartial_zero (x r : MvPowerSeries σ ℚ) (Ψ) :
    opEPlusTailPartial x r 0 Ψ = Ψ := by rfl
theorem opEPlusTailPartial_succ (x r : MvPowerSeries σ ℚ) (N : ℕ) (Ψ) :
    opEPlusTailPartial x r (N + 1) Ψ =
      evalLoweringFn (opEPlus x) (opEPlusTailPartial (x * r) r N Ψ) := by rfl
theorem isWeightGradedKet_opEPlusTailPartial (x r : MvPowerSeries σ ℚ) (N : ℕ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (opEPlusTailPartial x r N Ψ) := by
  induction N generalizing x with
  | zero => exact hΨ
  | succ N ih => exact isWeightGradedKet_evalLoweringFn_opEPlus x (ih (x * r))
theorem ketEqBelow_opEPlusTailPartial (x r : MvPowerSeries σ ℚ) (N M : ℕ)
    {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)} (hEq : KetEqBelow M Ψ Φ) :
    KetEqBelow M (opEPlusTailPartial x r N Ψ) (opEPlusTailPartial x r N Φ) := by
  induction N generalizing x with
  | zero => exact hEq
  | succ N ih => exact ketEqBelow_evalLoweringFn _ (ih (x * r))
theorem opEPlusTailPartial_smul (x r c : MvPowerSeries σ ℚ) (N : ℕ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    opEPlusTailPartial x r N (c • Ψ) = c • opEPlusTailPartial x r N Ψ := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    rw [opEPlusTailPartial_succ, opEPlusTailPartial_succ, ih (x * r),
      evalLoweringFn_smul (Or.inr (isWeightGradedKet_opEPlusTailPartial (x * r) r N hΨ))]
theorem opEPlusTailPartial_comm_opEPlus (x r y : MvPowerSeries σ ℚ) (N : ℕ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    opEPlusTailPartial x r N (evalLoweringFn (opEPlus y) Ψ) =
      evalLoweringFn (opEPlus y) (opEPlusTailPartial x r N Ψ) := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    rw [opEPlusTailPartial_succ, opEPlusTailPartial_succ, ih (x * r)]
    have hwg := isWeightGradedKet_opEPlusTailPartial (x * r) r N hΨ
    rw [← evalLoweringFn_mul (opEPlus_le x) (opEPlus_le y) (Or.inr hwg),
      (lemma2_6_same_sign_commute x y).2.2.2.2.1.eq,
      evalLoweringFn_mul (opEPlus_le y) (opEPlus_le x) (Or.inr hwg)]
theorem opEPlusTailPartial_succ_right (x r : MvPowerSeries σ ℚ) (N : ℕ) (Ψ) :
    opEPlusTailPartial x r (N + 1) Ψ =
      opEPlusTailPartial x r N (evalLoweringFn (opEPlus (x * r ^ N)) Ψ) := by
  induction N generalizing x with
  | zero => simp [opEPlusTailPartial_succ, opEPlusTailPartial_zero]
  | succ N ih =>
    rw [opEPlusTailPartial_succ, ih (x * r), opEPlusTailPartial_succ, mul_assoc, ← pow_succ']
theorem opEPlusTailPartial_compVacuum (x r : MvPowerSeries σ ℚ) (N : ℕ) :
    opEPlusTailPartial x r N (compVacuum (MvPowerSeries σ ℚ)) =
      compVacuum (MvPowerSeries σ ℚ) := by
  have hvac (y : MvPowerSeries σ ℚ) :
      evalLoweringFn (opEPlus y) (compVacuum (MvPowerSeries σ ℚ)) =
        compVacuum (MvPowerSeries σ ℚ) := by
    funext μ; ext d
    change (∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
      coeff d (opEPlus y (partKet _ lam) μ * compVacuum _ lam)) = coeff d (compVacuum _ μ)
    rw [Finset.sum_eq_single ⊥]
    · have h0 : opEPlus y (partKet (MvPowerSeries σ ℚ) ⊥) μ = compVacuum _ μ := by
        change opEPlus y (partVacuum _) μ = partVacuum _ μ; rw [opEPlus_vacuum]
      rw [h0, compVacuum_eq, compKet_apply]; simp
    · intro lam _ hne
      rw [compVacuum_eq, compKet_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        mul_zero, map_zero]
    · intro hn; exact absurd (mem_youngDiagramsLeCard.mpr (by simp [YoungDiagram.card])) hn
  induction N generalizing x with
  | zero => rfl
  | succ N ih => rw [opEPlusTailPartial_succ, ih (x * r), hvac x]
private lemma opEPlusTailPartial_eq_below_of_le {x r : MvPowerSeries σ ℚ}
    (hr : constantCoeff r = 0) {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ)
    {N M : ℕ} (hNM : N ≤ M) :
    KetEqBelow N (opEPlusTailPartial x r N Ψ) (opEPlusTailPartial x r M Ψ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM; clear hNM
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro μ d hd
    have hstep : KetEqBelow (N + k) (opEPlusTailPartial x r (N + k) Ψ)
        (opEPlusTailPartial x r (N + k + 1) Ψ) := by
      rw [opEPlusTailPartial_succ_right x r (N + k) Ψ]
      exact ketEqBelow_opEPlusTailPartial x r (N + k) (N + k) <|
        ketEqBelow_self_evalLoweringFn_opEPlus (fun s hs ↦ coeff_mul_eq_zero_of_lt' (a := 0)
          (b := N + k) (by omega) (fun _ h ↦ by omega) (fun _ ↦ coeff_pow_eq_zero_of_lt' hr)) hΨ
    exact (ih μ d hd).trans (hstep μ d (by omega))
/-- Degreewise-stabilized infinite lowering product $\prod_{i=0}^\infty E_+(x r^i) \Psi$. -/
noncomputable def infOpEPlus (x r : MvPowerSeries σ ℚ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    CompPartFock (MvPowerSeries σ ℚ) :=
  fun μ d ↦ coeff d (opEPlusTailPartial x r (d.degree + 1) Ψ μ)
theorem infOpEPlus_def (x r : MvPowerSeries σ ℚ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    infOpEPlus x r Ψ = fun μ d ↦ coeff d (opEPlusTailPartial x r (d.degree + 1) Ψ μ) := by rfl
theorem coeff_infOpEPlus_eq_of_lt {x r : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) (μ : YoungDiagram)
    (d : σ →₀ ℕ) {N : ℕ} (hN : d.degree < N) :
    coeff d (infOpEPlus x r Ψ μ) = coeff d (opEPlusTailPartial x r N Ψ μ) :=
  opEPlusTailPartial_eq_below_of_le hr hΨ (by omega) μ d (Nat.lt_succ_self d.degree)
theorem isWeightGradedKet_infOpEPlus {x r : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (infOpEPlus x r Ψ) := fun μ d hd ↦ by
  rw [coeff_infOpEPlus_eq_of_lt hr hΨ μ d (Nat.lt_succ_self d.degree)]
  exact isWeightGradedKet_opEPlusTailPartial x r _ hΨ μ d hd
theorem infOpEPlus_unfold {x r : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    infOpEPlus x r Ψ = evalLoweringFn (opEPlus x) (infOpEPlus (x * r) r Ψ) := by
  funext μ; ext d
  rw [coeff_infOpEPlus_eq_of_lt hr hΨ μ d (N := d.degree + 2) (by omega), opEPlusTailPartial_succ]
  exact ketEqBelow_evalLoweringFn (opEPlus x) (N := d.degree + 1)
    (fun ξ s hs ↦ (coeff_infOpEPlus_eq_of_lt hr hΨ ξ s hs).symm) μ d (Nat.lt_succ_self d.degree)
theorem infOpEPlus_split {x r : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) (M : ℕ) :
    infOpEPlus x r Ψ = opEPlusTailPartial x r M (infOpEPlus (x * r ^ M) r Ψ) := by
  induction M generalizing x with
  | zero => simp [opEPlusTailPartial_zero]
  | succ M ih =>
    rw [infOpEPlus_unfold hr hΨ, ih (x := x * r), opEPlusTailPartial_succ, mul_assoc, ← pow_succ']
theorem infOpEPlus_comm_opEPlus {x r y : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    infOpEPlus x r (evalLoweringFn (opEPlus y) Ψ) =
      evalLoweringFn (opEPlus y) (infOpEPlus x r Ψ) := by
  funext μ; ext d
  rw [coeff_infOpEPlus_eq_of_lt hr (isWeightGradedKet_evalLoweringFn_opEPlus y hΨ) μ d
      (Nat.lt_succ_self d.degree), opEPlusTailPartial_comm_opEPlus x r y _ hΨ]
  exact ketEqBelow_evalLoweringFn (opEPlus y) (N := d.degree + 1)
    (fun ξ s hs ↦ (coeff_infOpEPlus_eq_of_lt hr hΨ ξ s hs).symm) μ d (Nat.lt_succ_self d.degree)
theorem infOpEPlus_smul {x r c : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    infOpEPlus x r (c • Ψ) = c • infOpEPlus x r Ψ := by
  have hwg : IsWeightGradedKet (c • Ψ) := fun μ d hd ↦
    coeff_mul_eq_zero_of_lt' (a := 0) (b := μ.card) (by omega) (fun _ h ↦ by omega) (hΨ μ)
  funext μ; ext d
  rw [coeff_infOpEPlus_eq_of_lt hr hwg μ d (Nat.lt_succ_self d.degree),
    opEPlusTailPartial_smul x r c _ hΨ]
  exact coeff_mul_eq_of_eq_below' (N := d.degree + 1) (a := 0) (fun _ h ↦ by omega)
    (fun s hs ↦ (coeff_infOpEPlus_eq_of_lt hr hΨ μ s hs).symm) (by omega)
theorem infOpEPlus_compVacuum {x r : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0) :
    infOpEPlus x r (compVacuum (MvPowerSeries σ ℚ)) = compVacuum (MvPowerSeries σ ℚ) := by
  funext μ; ext d
  rw [coeff_infOpEPlus_eq_of_lt hr isWeightGradedKet_compVacuum μ d (Nat.lt_succ_self d.degree),
    opEPlusTailPartial_compVacuum]
theorem ketEqBelow_infOpEPlus {x r : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0) {N : ℕ}
    {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) (hΦ : IsWeightGradedKet Φ)
    (hEq : KetEqBelow N Ψ Φ) : KetEqBelow N (infOpEPlus x r Ψ) (infOpEPlus x r Φ) := fun μ d hd ↦ by
  rw [coeff_infOpEPlus_eq_of_lt hr hΨ μ d (Nat.lt_succ_self d.degree),
    coeff_infOpEPlus_eq_of_lt hr hΦ μ d (Nat.lt_succ_self d.degree)]
  exact ketEqBelow_opEPlusTailPartial x r _ N hEq μ d hd

/-- Finite partial product $E_-(x) E_-(x r) \cdots E_-(x r^{N-1}) \Psi$. -/
noncomputable def opEMinusTailPartial (x r : MvPowerSeries σ ℚ) :
    ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)
  | 0, Ψ => Ψ
  | N + 1, Ψ => opEMinus x (opEMinusTailPartial (x * r) r N Ψ)
theorem opEMinusTailPartial_def (x r : MvPowerSeries σ ℚ) (n : ℕ)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    opEMinusTailPartial x r n Ψ = match n with
      | 0 => Ψ
      | N + 1 => opEMinus x (opEMinusTailPartial (x * r) r N Ψ) := by
  cases n <;> rfl
theorem opEMinusTailPartial_zero (x r : MvPowerSeries σ ℚ) (Ψ) :
    opEMinusTailPartial x r 0 Ψ = Ψ := by rfl
theorem opEMinusTailPartial_succ (x r : MvPowerSeries σ ℚ) (N : ℕ) (Ψ) :
    opEMinusTailPartial x r (N + 1) Ψ = opEMinus x (opEMinusTailPartial (x * r) r N Ψ) := by rfl
theorem isWeightGradedKet_opEMinusTailPartial {x : MvPowerSeries σ ℚ} (r : MvPowerSeries σ ℚ)
    (hx : constantCoeff x = 0) (N : ℕ) {Ψ : CompPartFock (MvPowerSeries σ ℚ)}
    (hΨ : IsWeightGradedKet Ψ) : IsWeightGradedKet (opEMinusTailPartial x r N Ψ) := by
  induction N generalizing x with
  | zero => exact hΨ
  | succ N ih => exact (isWeightGradedKet_raising_ops hx (ih (by simp [hx]))).2.2
theorem ketEqBelow_opEMinusTailPartial (x r : MvPowerSeries σ ℚ) (N M : ℕ)
    {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)} (hEq : KetEqBelow M Ψ Φ) :
    KetEqBelow M (opEMinusTailPartial x r N Ψ) (opEMinusTailPartial x r N Φ) := by
  induction N generalizing x with
  | zero => exact hEq
  | succ N ih => exact ketEqBelow_opEMinus x (ih (x * r))
theorem opEMinusTailPartial_smul (x r c : MvPowerSeries σ ℚ) (N : ℕ) (Ψ) :
    opEMinusTailPartial x r N (c • Ψ) = c • opEMinusTailPartial x r N Ψ := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih => rw [opEMinusTailPartial_succ, opEMinusTailPartial_succ, ih (x * r), map_smul]
theorem opEMinusTailPartial_comm_opEMinus (x r y : MvPowerSeries σ ℚ) (N : ℕ) (Ψ) :
    opEMinusTailPartial x r N (opEMinus y Ψ) = opEMinus y (opEMinusTailPartial x r N Ψ) := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    rw [opEMinusTailPartial_succ, opEMinusTailPartial_succ, ih (x * r), ← mul_apply_eq_comp,
      (lemma2_6_same_sign_commute x y).2.2.2.2.2.1.eq, mul_apply_eq_comp]
theorem opEMinusTailPartial_succ_right (x r : MvPowerSeries σ ℚ) (N : ℕ) (Ψ) :
    opEMinusTailPartial x r (N + 1) Ψ = opEMinusTailPartial x r N (opEMinus (x * r ^ N) Ψ) := by
  induction N generalizing x with
  | zero => simp [opEMinusTailPartial_succ, opEMinusTailPartial_zero]
  | succ N ih =>
    rw [opEMinusTailPartial_succ, ih (x * r), opEMinusTailPartial_succ, mul_assoc, ← pow_succ']
theorem opEMinusTailPartial_bot (x r : MvPowerSeries σ ℚ) (N : ℕ) (Ψ) :
    opEMinusTailPartial x r N Ψ ⊥ = Ψ ⊥ := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih => rw [opEMinusTailPartial_succ, vacuum_opEMinus, ih (x * r)]
private lemma opEMinusTailPartial_eq_below_of_le {x r : MvPowerSeries σ ℚ}
    (hr : constantCoeff r = 0) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) {N M : ℕ} (hNM : N ≤ M) :
    KetEqBelow N (opEMinusTailPartial x r N Ψ) (opEMinusTailPartial x r M Ψ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM; clear hNM
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro μ d hd
    have hstep : KetEqBelow (N + k) (opEMinusTailPartial x r (N + k) Ψ)
        (opEMinusTailPartial x r (N + k + 1) Ψ) := by
      rw [opEMinusTailPartial_succ_right x r (N + k) Ψ]
      exact ketEqBelow_opEMinusTailPartial x r (N + k) (N + k) <|
        ketEqBelow_self_opEMinus (fun s hs ↦ coeff_mul_eq_zero_of_lt' (a := 0) (b := N + k)
          (by omega) (fun _ h ↦ by omega) (fun _ ↦ coeff_pow_eq_zero_of_lt' hr)) Ψ
    exact (ih μ d hd).trans (hstep μ d (by omega))
/-- Degreewise-stabilized infinite raising product $\prod_{i=0}^\infty E_-(x r^i) \Psi$. -/
noncomputable def infOpEMinus (x r : MvPowerSeries σ ℚ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    CompPartFock (MvPowerSeries σ ℚ) :=
  fun μ d ↦ coeff d (opEMinusTailPartial x r (d.degree + 1) Ψ μ)
theorem infOpEMinus_def (x r : MvPowerSeries σ ℚ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    infOpEMinus x r Ψ = fun μ d ↦ coeff d (opEMinusTailPartial x r (d.degree + 1) Ψ μ) := by rfl
theorem coeff_infOpEMinus_eq_of_lt {x r : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) (μ : YoungDiagram) (d : σ →₀ ℕ) {N : ℕ}
    (hN : d.degree < N) :
    coeff d (infOpEMinus x r Ψ μ) = coeff d (opEMinusTailPartial x r N Ψ μ) :=
  opEMinusTailPartial_eq_below_of_le hr Ψ (by omega) μ d (Nat.lt_succ_self d.degree)
theorem isWeightGradedKet_infOpEMinus {x r : MvPowerSeries σ ℚ} (hx : constantCoeff x = 0)
    (hr : constantCoeff r = 0) {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (infOpEMinus x r Ψ) := fun μ d hd ↦ by
  rw [coeff_infOpEMinus_eq_of_lt hr Ψ μ d (Nat.lt_succ_self d.degree)]
  exact isWeightGradedKet_opEMinusTailPartial r hx _ hΨ μ d hd
theorem infOpEMinus_unfold {x r : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    infOpEMinus x r Ψ = opEMinus x (infOpEMinus (x * r) r Ψ) := by
  funext μ; ext d
  rw [coeff_infOpEMinus_eq_of_lt hr Ψ μ d (N := d.degree + 2) (by omega), opEMinusTailPartial_succ]
  exact ketEqBelow_opEMinus x (N := d.degree + 1)
    (fun ξ s hs ↦ (coeff_infOpEMinus_eq_of_lt hr Ψ ξ s hs).symm) μ d (Nat.lt_succ_self d.degree)
theorem infOpEMinus_split {x r : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) (M : ℕ) :
    infOpEMinus x r Ψ = opEMinusTailPartial x r M (infOpEMinus (x * r ^ M) r Ψ) := by
  induction M generalizing x with
  | zero => simp [opEMinusTailPartial_zero]
  | succ M ih =>
    rw [infOpEMinus_unfold hr Ψ, ih (x := x * r), opEMinusTailPartial_succ, mul_assoc, ← pow_succ']
theorem infOpEMinus_comm_opEMinus {x r y : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    infOpEMinus x r (opEMinus y Ψ) = opEMinus y (infOpEMinus x r Ψ) := by
  funext μ; ext d
  rw [coeff_infOpEMinus_eq_of_lt hr (opEMinus y Ψ) μ d (Nat.lt_succ_self d.degree),
    opEMinusTailPartial_comm_opEMinus x r y _ Ψ]
  exact ketEqBelow_opEMinus y (N := d.degree + 1)
    (fun ξ s hs ↦ (coeff_infOpEMinus_eq_of_lt hr Ψ ξ s hs).symm) μ d (Nat.lt_succ_self d.degree)
theorem infOpEMinus_smul {x r c : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    infOpEMinus x r (c • Ψ) = c • infOpEMinus x r Ψ := by
  funext μ; ext d
  rw [coeff_infOpEMinus_eq_of_lt hr (c • Ψ) μ d (Nat.lt_succ_self d.degree),
    opEMinusTailPartial_smul]
  exact coeff_mul_eq_of_eq_below' (N := d.degree + 1) (a := 0) (fun _ h ↦ by omega)
    (fun s hs ↦ (coeff_infOpEMinus_eq_of_lt hr Ψ μ s hs).symm) (by omega)
theorem infOpEMinus_bot {x r : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : infOpEMinus x r Ψ ⊥ = Ψ ⊥ := by
  ext d
  rw [coeff_infOpEMinus_eq_of_lt hr Ψ ⊥ d (Nat.lt_succ_self d.degree), opEMinusTailPartial_bot]
theorem ketEqBelow_infOpEMinus {x r : MvPowerSeries σ ℚ} (hr : constantCoeff r = 0) {N : ℕ}
    {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)} (hEq : KetEqBelow N Ψ Φ) :
    KetEqBelow N (infOpEMinus x r Ψ) (infOpEMinus x r Φ) := fun μ d hd ↦ by
  rw [coeff_infOpEMinus_eq_of_lt hr Ψ μ d (Nat.lt_succ_self d.degree),
    coeff_infOpEMinus_eq_of_lt hr Φ μ d (Nat.lt_succ_self d.degree)]
  exact ketEqBelow_opEMinusTailPartial x r _ N hEq μ d hd

end InfOpE

end Papers.arxiv_2512_24196
