module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalal Daw, Marko Nedeljkov, Sanja Ružičić,
   "Maximal dissipation and shallow water flow -- the dam-break problem", arXiv:2502.08329,
   https://arxiv.org/abs/2502.08329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08329.WeakDamSolutions

/-!
# Ordered Shallow-Water Wave Chains and Canonical Collapse

Formalization of ordered finite sequences of shallow-water elementary waves (constant states,
Lax $1$- and $2$-shocks, $1$- and $2$-rarefaction fans, and $1$-rarefaction-to-vacuum sectors)
together with their characteristic-speed ordering collapse theorems:

* Monotonicity of shallow-water Hugoniot shock curves and rarefaction curves:
  `oneShockVelocity_strictAnti`, `twoShockVelocity_strictMono`,
  `oneRarefactionVelocity_strictAnti`, `twoRarefactionVelocity_strictMono`.
* Concrete wave-segment representation `WaveSeg`, chain validity `ChainValid`, and literal shock
  energy production `segEnergyProd`.
* Collapse of any ordered wave chain to a canonical `1`-wave + `2`-wave decomposition
  (`chainValid_collapse_canon`), yielding zero shock dissipation on closed loops (`A = B`),
  unique single-$S_1$ reduction across a $1$-shock (`chainValid_collapse_oneShock`),
  left-pattern reduction (`chainValid_collapse_left`), and right-vacuum reduction
  (`chainValid_collapse_right_vac`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open PDE.ShallowWater

/-! ### 1. Monotonicity and Lax characteristic comparisons for elementary waves -/

section WaveMonotonicity

private lemma swEigenvalues_lt_of_pos {g : ℝ} {V : Fin 2 → ℝ} (hg : 0 < g) (hh : 0 < V 0) :
    swEigenvalues g V 0 < swEigenvalues g V 1 := by
  rw [swEigenvalues_zero, swEigenvalues_one, waveSpeed_def]
  have hsq : 0 < Real.sqrt (g * V 0) := Real.sqrt_pos.mpr (mul_pos hg hh)
  linarith

lemma oneShockVelocity_strictAnti {g hₗ uₗ h₁ h₂ : ℝ} (hg : 0 < g)
    (hhₗ : 0 < hₗ) (hh₁ : hₗ < h₁) (hh₁₂ : h₁ < h₂) :
    oneShockVelocity g hₗ uₗ h₂ < oneShockVelocity g hₗ uₗ h₁ := by
  have hh₂ : 0 < h₂ := by linarith
  have hh₁p : 0 < h₁ := by linarith
  rw [oneShockVelocity_def, oneShockVelocity_def]
  have hf : g / 2 * (1 / h₁ + 1 / hₗ) * (h₁ - hₗ) ^ 2 <
      g / 2 * (1 / h₂ + 1 / hₗ) * (h₂ - hₗ) ^ 2 := by
    have hdiff : (1 / h₂ + 1 / hₗ) * (h₂ - hₗ) ^ 2 - (1 / h₁ + 1 / hₗ) * (h₁ - hₗ) ^ 2 =
        ((h₂ - h₁) * (h₁ * h₂ - hₗ ^ 2)) / (h₁ * h₂) +
        ((h₂ - hₗ) ^ 2 - (h₁ - hₗ) ^ 2) / hₗ := by
      field_simp [hhₗ.ne', hh₁p.ne', hh₂.ne']; ring
    have ht1 : 0 < (h₂ - h₁) * (h₁ * h₂ - hₗ ^ 2) := by
      have h12 : hₗ ^ 2 < h₁ * h₂ := by nlinarith
      exact mul_pos (sub_pos.mpr hh₁₂) (sub_pos.mpr h12)
    have ht2 : 0 < (h₂ - hₗ) ^ 2 - (h₁ - hₗ) ^ 2 := by
      nlinarith [sub_pos.mpr hh₁, sub_pos.mpr hh₁₂]
    have hpos_diff : 0 < (1 / h₂ + 1 / hₗ) * (h₂ - hₗ) ^ 2 -
        (1 / h₁ + 1 / hₗ) * (h₁ - hₗ) ^ 2 := by
      rw [hdiff]
      exact add_pos (div_pos ht1 (mul_pos hh₁p hh₂)) (div_pos ht2 hhₗ)
    nlinarith [hg]
  have hsq1 : Real.sqrt (g / 2 * (1 / h₁ + 1 / hₗ)) * (h₁ - hₗ) =
      Real.sqrt (g / 2 * (1 / h₁ + 1 / hₗ) * (h₁ - hₗ) ^ 2) := by
    calc Real.sqrt (g / 2 * (1 / h₁ + 1 / hₗ)) * (h₁ - hₗ)
        = Real.sqrt (g / 2 * (1 / h₁ + 1 / hₗ)) * Real.sqrt ((h₁ - hₗ) ^ 2) := by
          rw [Real.sqrt_sq (sub_pos.mpr hh₁).le]
      _ = Real.sqrt (g / 2 * (1 / h₁ + 1 / hₗ) * (h₁ - hₗ) ^ 2) :=
          (Real.sqrt_mul (by positivity) _).symm
  have hsq2 : Real.sqrt (g / 2 * (1 / h₂ + 1 / hₗ)) * (h₂ - hₗ) =
      Real.sqrt (g / 2 * (1 / h₂ + 1 / hₗ) * (h₂ - hₗ) ^ 2) := by
    calc Real.sqrt (g / 2 * (1 / h₂ + 1 / hₗ)) * (h₂ - hₗ)
        = Real.sqrt (g / 2 * (1 / h₂ + 1 / hₗ)) * Real.sqrt ((h₂ - hₗ) ^ 2) := by
          rw [Real.sqrt_sq (by linarith : 0 ≤ h₂ - hₗ)]
      _ = Real.sqrt (g / 2 * (1 / h₂ + 1 / hₗ) * (h₂ - hₗ) ^ 2) :=
          (Real.sqrt_mul (by positivity) _).symm
  have hlt : Real.sqrt (g / 2 * (1 / h₁ + 1 / hₗ) * (h₁ - hₗ) ^ 2) <
      Real.sqrt (g / 2 * (1 / h₂ + 1 / hₗ) * (h₂ - hₗ) ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) hf
  linarith

private lemma twoShockVelocity_strictMono {g hₗ uₗ h₁ h₂ : ℝ} (hg : 0 < g)
    (hh₁ : 0 < h₁) (hh₁₂ : h₁ < h₂) (hh₂ₗ : h₂ < hₗ) :
    twoShockVelocity g hₗ uₗ h₁ < twoShockVelocity g hₗ uₗ h₂ := by
  have hh₂ : 0 < h₂ := hh₁.trans hh₁₂
  have hhₗ : 0 < hₗ := hh₂.trans hh₂ₗ
  rw [twoShockVelocity_def, twoShockVelocity_def]
  have hK : Real.sqrt (g / 2 * (1 / h₂ + 1 / hₗ)) <
      Real.sqrt (g / 2 * (1 / h₁ + 1 / hₗ)) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    have hinv : 1 / h₂ < 1 / h₁ := one_div_lt_one_div_of_lt hh₁ hh₁₂
    exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have hdiff : hₗ - h₂ < hₗ - h₁ := by linarith
  have hmul : Real.sqrt (g / 2 * (1 / h₂ + 1 / hₗ)) * (hₗ - h₂) <
      Real.sqrt (g / 2 * (1 / h₁ + 1 / hₗ)) * (hₗ - h₁) :=
    mul_lt_mul'' hK hdiff (Real.sqrt_nonneg _) (sub_pos.mpr hh₂ₗ).le
  linarith

private lemma oneRarefactionVelocity_strictAnti {g hₗ uₗ h₁ h₂ : ℝ} (hg : 0 < g)
    (hh₁ : 0 ≤ h₁) (hh₁₂ : h₁ < h₂) :
    oneRarefactionVelocity g hₗ uₗ h₂ < oneRarefactionVelocity g hₗ uₗ h₁ := by
  rw [oneRarefactionVelocity_def, oneRarefactionVelocity_def]
  have hsq : Real.sqrt (g * h₁) < Real.sqrt (g * h₂) :=
    Real.sqrt_lt_sqrt (mul_nonneg hg.le hh₁) (mul_lt_mul_of_pos_left hh₁₂ hg)
  linarith

private lemma twoRarefactionVelocity_strictMono {g hₗ uₗ h₁ h₂ : ℝ} (hg : 0 < g)
    (hh₁ : 0 ≤ h₁) (hh₁₂ : h₁ < h₂) :
    twoRarefactionVelocity g hₗ uₗ h₁ < twoRarefactionVelocity g hₗ uₗ h₂ := by
  rw [twoRarefactionVelocity_def, twoRarefactionVelocity_def]
  have hsq : Real.sqrt (g * h₁) < Real.sqrt (g * h₂) :=
    Real.sqrt_lt_sqrt (mul_nonneg hg.le hh₁) (mul_lt_mul_of_pos_left hh₁₂ hg)
  linarith

private lemma isOneRarefaction_trans {g : ℝ} {A M B : Fin 2 → ℝ}
    (h1 : IsOneRarefaction g A M) (h2 : IsOneRarefaction g M B) :
    IsOneRarefaction g A B := by
  rcases h1 with ⟨hhM, hhMA, huM⟩
  rcases h2 with ⟨hhB, hhBM, huB⟩
  rw [oneRarefactionVelocity_def] at huM huB
  refine ⟨hhB, hhBM.trans hhMA, ?_⟩
  rw [oneRarefactionVelocity_def]
  linarith

private lemma isTwoRarefaction_trans {g : ℝ} {A M B : Fin 2 → ℝ}
    (h1 : IsTwoRarefaction g A M) (h2 : IsTwoRarefaction g M B) :
    IsTwoRarefaction g A B := by
  rcases h1 with ⟨hhA, hhAM, huM⟩
  rcases h2 with ⟨hhM, hhMB, huB⟩
  rw [twoRarefactionVelocity_def] at huM huB
  refine ⟨hhA, hhAM.trans hhMB, ?_⟩
  rw [twoRarefactionVelocity_def]
  linarith

private lemma isOneRarefaction_vac_merge {g : ℝ} {A M : Fin 2 → ℝ} (hg : 0 < g)
    (hR1 : IsOneRarefaction g A M) (_hVac : IsPosOneRarefactionVacuum g M)
    (hlo : 0 ≤ swEigenvalues g A 0) :
    IsPosOneRarefactionVacuum g A := by
  have hhA : 0 < A 0 := hR1.1.trans hR1.2.1
  have hlam : 0 ≤ A 1 - Real.sqrt (g * A 0) := by
    simpa [swEigenvalues_zero, waveSpeed_def] using hlo
  have hsq : 0 < Real.sqrt (g * A 0) := Real.sqrt_pos.mpr (mul_pos hg hhA)
  exact ⟨hhA, by linarith, hlo⟩

lemma twoWave_impossible_from_oneShock {g : ℝ} {A M B : Fin 2 → ℝ} (hg : 0 < g)
    (hS1 : IsOneShock g A M) (hB : IsOneShock g A B) :
    ¬ IsTwoShock g M B ∧ ¬ IsTwoRarefaction g M B := by
  rcases hS1 with ⟨hhA, hhAM, huM⟩
  rcases hB with ⟨_, hhAB, huB⟩
  constructor
  · rintro ⟨hhB, hhBM, huB2⟩
    have hhM : 0 < M 0 := hhA.trans hhAM
    have hlt : oneShockVelocity g (A 0) (A 1) (M 0) <
        oneShockVelocity g (A 0) (A 1) (B 0) :=
      oneShockVelocity_strictAnti hg hhA hhAB hhBM
    have hu_lt : M 1 < B 1 := by linarith
    have hu_gt : B 1 < M 1 := by
      rw [twoShockVelocity_def] at huB2
      have hK : 0 < Real.sqrt (g / 2 * (1 / B 0 + 1 / M 0)) := by positivity
      have hpos : 0 < M 0 - B 0 := sub_pos.mpr hhBM
      nlinarith
    linarith
  · rintro ⟨hhM, hhMB, huB2⟩
    have hlt : oneShockVelocity g (A 0) (A 1) (B 0) <
        oneShockVelocity g (A 0) (A 1) (M 0) :=
      oneShockVelocity_strictAnti hg hhA hhAM hhMB
    have hu_lt : B 1 < M 1 := by linarith
    have hu_gt : M 1 < B 1 := by
      rw [twoRarefactionVelocity_def] at huB2
      have hsq : Real.sqrt (g * M 0) < Real.sqrt (g * B 0) :=
        Real.sqrt_lt_sqrt (mul_nonneg hg.le hhM.le) (mul_lt_mul_of_pos_left hhMB hg)
      linarith
    linarith

lemma twoRaref_impossible_from_oneRaref_to_oneShock {g : ℝ} {A M B : Fin 2 → ℝ}
    (hg : 0 < g) (hR1 : IsOneRarefaction g A M) (hR2 : IsTwoRarefaction g M B) :
    ¬ IsOneShock g A B := by
  rintro ⟨hhA, hhAB, huB⟩
  rcases hR1 with ⟨hhM, hhMA, huM⟩
  rcases hR2 with ⟨_, hhMB, huB2⟩
  have hhB : 0 < B 0 := hhA.trans hhAB
  rw [oneRarefactionVelocity_def] at huM
  rw [twoRarefactionVelocity_def] at huB2
  have hw_M : M 1 - 2 * Real.sqrt (g * M 0) =
      A 1 + 2 * Real.sqrt (g * A 0) - 4 * Real.sqrt (g * M 0) := by linarith
  have hw_B : B 1 - 2 * Real.sqrt (g * B 0) = M 1 - 2 * Real.sqrt (g * M 0) := by linarith
  have hsqMA : Real.sqrt (g * M 0) < Real.sqrt (g * A 0) :=
    Real.sqrt_lt_sqrt (mul_nonneg hg.le hhM.le) (mul_lt_mul_of_pos_left hhMA hg)
  have hsqAB : Real.sqrt (g * A 0) < Real.sqrt (g * B 0) :=
    Real.sqrt_lt_sqrt (mul_nonneg hg.le hhA.le) (mul_lt_mul_of_pos_left hhAB hg)
  have hK : 0 < Real.sqrt (g / 2 * (1 / B 0 + 1 / A 0)) := by positivity
  have huB_lt : B 1 < A 1 := by
    rw [oneShockVelocity_def] at huB
    have : 0 < B 0 - A 0 := sub_pos.mpr hhAB
    nlinarith
  linarith

end WaveMonotonicity

/-! ### 2. Concrete wave segments, ordered chains, and canonical collapse -/

section WaveChains

/-- Kind of an elementary wave segment in a piecewise-smooth dam-break partition. -/
inductive WaveKind
  | const
  | shock (dc : ℝ)
  | raref1
  | raref2
  | raref1Vac
  deriving DecidableEq

/-- An elementary wave segment connecting `A` (left limit) to `B` (right limit) over characteristic
speed bounds `[lo, hi]`. -/
structure WaveSeg where
  /-- Elementary wave classification (`const`, `shock`, `raref1`, `raref2`, `raref1Vac`). -/
  kind : WaveKind
  /-- Left limiting state `(h, u)`. -/
  A : Fin 2 → ℝ
  /-- Right limiting state `(h, u)`. -/
  B : Fin 2 → ℝ
  /-- Lower characteristic / shock speed bound. -/
  lo : ℝ
  /-- Upper characteristic / shock speed bound. -/
  hi : ℝ

/-- Validity of a `WaveSeg` with gravitational constant `g`:
- `const`: `A = B ∧ lo ≤ hi`;
- `shock dc`: `IsLaxShock g dc A B ∧ lo = dc ∧ hi = dc`;
- `raref1`: `IsOneRarefaction g A B ∧ lo = swEigenvalues g A 0 ∧ hi = swEigenvalues g B 0`;
- `raref2`: `IsTwoRarefaction g A B ∧ lo = swEigenvalues g A 1 ∧ hi = swEigenvalues g B 1`;
- `raref1Vac`: `IsPosOneRarefactionVacuum g A ∧ B = ![0, 0] ∧ lo = swEigenvalues g A 0 ∧
  hi = A 1 + 2 * Real.sqrt (g * A 0)`. -/
@[expose] def WaveSeg.Valid (g : ℝ) (s : WaveSeg) : Prop :=
  match s.kind with
  | .const => s.A = s.B ∧ s.lo ≤ s.hi
  | .shock dc => IsLaxShock g dc s.A s.B ∧ s.lo = dc ∧ s.hi = dc
  | .raref1 => IsOneRarefaction g s.A s.B ∧
      s.lo = swEigenvalues g s.A 0 ∧ s.hi = swEigenvalues g s.B 0
  | .raref2 => IsTwoRarefaction g s.A s.B ∧
      s.lo = swEigenvalues g s.A 1 ∧ s.hi = swEigenvalues g s.B 1
  | .raref1Vac => IsPosOneRarefactionVacuum g s.A ∧ s.B = ![0, 0] ∧
      s.lo = swEigenvalues g s.A 0 ∧ s.hi = s.A 1 + 2 * Real.sqrt (g * s.A 0)

/-- Literal energy production `-dc * (η(B) - η(A)) + (Q_lit(B) - Q_lit(A))` of a wave segment
(nonzero only on Lax shocks). -/
@[expose] def segEnergyProd (g b : ℝ) (s : WaveSeg) : ℝ :=
  match s.kind with
  | .shock dc => -dc * (swEnergy g b s.B - swEnergy g b s.A) +
      (swLitEnergyFlux g b s.B - swLitEnergyFlux g b s.A)
  | _ => 0

theorem waveSeg_valid_const {g : ℝ} {s : WaveSeg} (hk : s.kind = .const) :
    s.Valid g ↔ s.A = s.B ∧ s.lo ≤ s.hi := by simp [WaveSeg.Valid, hk]

theorem waveSeg_valid_shock {g dc : ℝ} {s : WaveSeg} (hk : s.kind = .shock dc) :
    s.Valid g ↔ IsLaxShock g dc s.A s.B ∧ s.lo = dc ∧ s.hi = dc := by simp [WaveSeg.Valid, hk]

theorem waveSeg_valid_raref1 {g : ℝ} {s : WaveSeg} (hk : s.kind = .raref1) :
    s.Valid g ↔ IsOneRarefaction g s.A s.B ∧
      s.lo = swEigenvalues g s.A 0 ∧ s.hi = swEigenvalues g s.B 0 := by simp [WaveSeg.Valid, hk]

theorem waveSeg_valid_raref2 {g : ℝ} {s : WaveSeg} (hk : s.kind = .raref2) :
    s.Valid g ↔ IsTwoRarefaction g s.A s.B ∧
      s.lo = swEigenvalues g s.A 1 ∧ s.hi = swEigenvalues g s.B 1 := by simp [WaveSeg.Valid, hk]

theorem waveSeg_valid_raref1Vac {g : ℝ} {s : WaveSeg} (hk : s.kind = .raref1Vac) :
    s.Valid g ↔ IsPosOneRarefactionVacuum g s.A ∧ s.B = ![0, 0] ∧
      s.lo = swEigenvalues g s.A 0 ∧ s.hi = s.A 1 + 2 * Real.sqrt (g * s.A 0) := by
  simp [WaveSeg.Valid, hk]

@[simp] theorem segEnergyProd_const (g b : ℝ) {s : WaveSeg} (hk : s.kind = .const) :
    segEnergyProd g b s = 0 := by simp [segEnergyProd, hk]

@[simp] theorem segEnergyProd_raref1 (g b : ℝ) {s : WaveSeg} (hk : s.kind = .raref1) :
    segEnergyProd g b s = 0 := by simp [segEnergyProd, hk]

@[simp] theorem segEnergyProd_raref2 (g b : ℝ) {s : WaveSeg} (hk : s.kind = .raref2) :
    segEnergyProd g b s = 0 := by simp [segEnergyProd, hk]

@[simp] theorem segEnergyProd_raref1Vac (g b : ℝ) {s : WaveSeg} (hk : s.kind = .raref1Vac) :
    segEnergyProd g b s = 0 := by simp [segEnergyProd, hk]

theorem segEnergyProd_shock (g b dc : ℝ) {s : WaveSeg} (hk : s.kind = .shock dc) :
    segEnergyProd g b s = -dc * (swEnergy g b s.B - swEnergy g b s.A) +
      (swLitEnergyFlux g b s.B - swLitEnergyFlux g b s.A) := by simp [segEnergyProd, hk]

theorem segEnergyProd_of_ne_shock (g b : ℝ) {s : WaveSeg} (h : ∀ dc, s.kind ≠ .shock dc) :
    segEnergyProd g b s = 0 := by
  cases hk : s.kind with
  | shock dc => exact absurd hk (h dc)
  | _ => simp [segEnergyProd, hk]

theorem segEnergyProd_nonpos {g b : ℝ} (hg : 0 < g) {s : WaveSeg} (hs : s.Valid g) :
    segEnergyProd g b s ≤ 0 := by
  cases hk : s.kind with
  | const => simp [segEnergyProd, hk]
  | shock dc =>
    simp only [segEnergyProd, hk]
    simp only [WaveSeg.Valid, hk] at hs
    exact (isLaxShock_energyProd_neg hg hs.1).le
  | raref1 => simp [segEnergyProd, hk]
  | raref2 => simp [segEnergyProd, hk]
  | raref1Vac => simp [segEnergyProd, hk]

/-- Ordered chain validity for a `List WaveSeg`: consecutive segments share intermediate states
(`s_i.B = s_{i+1}.A`), satisfy `WaveSeg.Valid g`, and have non-decreasing speed intervals
`lo ≤ s_0.lo ≤ s_0.hi ≤ s_1.lo ≤ ... ≤ hi`. -/
@[expose] def ChainValid (g : ℝ) : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ → List WaveSeg → Prop
  | A, B, lo, hi, [] => A = B ∧ lo ≤ hi
  | A, B, lo, hi, s :: rest =>
      s.Valid g ∧ s.A = A ∧ lo ≤ s.lo ∧ ChainValid g s.B B s.hi hi rest

theorem chainValid_append {g : ℝ} {A M B : Fin 2 → ℝ} {lo mid hi : ℝ}
    {c₁ c₂ : List WaveSeg}
    (h₁ : ChainValid g A M lo mid c₁) (h₂ : ChainValid g M B mid hi c₂) :
    ChainValid g A B lo hi (c₁ ++ c₂) := by
  induction c₁ generalizing A lo with
  | nil =>
    rcases h₁ with ⟨rfl, hlm⟩
    rcases c₂ with _ | ⟨s, rest⟩
    · rcases h₂ with ⟨rfl, hmh⟩
      exact ⟨rfl, hlm.trans hmh⟩
    · rcases h₂ with ⟨hs, hA, hlo, hrest⟩
      exact ⟨hs, hA, hlm.trans hlo, hrest⟩
  | cons s rest ih =>
    rcases h₁ with ⟨hs, hA, hlo, hrest⟩
    exact ⟨hs, hA, hlo, ih hrest⟩

theorem chainShockProd_append (g b : ℝ) (c₁ c₂ : List WaveSeg) :
    ((c₁ ++ c₂).map (segEnergyProd g b)).sum =
      (c₁.map (segEnergyProd g b)).sum + (c₂.map (segEnergyProd g b)).sum := by
  simp [List.map_append, List.sum_append]

private theorem waveSeg_lo_le_hi {g : ℝ} (hg : 0 < g) {s : WaveSeg} (hs : s.Valid g) :
    s.lo ≤ s.hi := by
  cases hk : s.kind <;> simp only [WaveSeg.Valid, hk] at hs
  · exact hs.2
  · rw [hs.2.1, hs.2.2]
  · rcases hs with ⟨⟨hhB, hhBA, huB⟩, hlo, hhi⟩
    rw [hlo, hhi, swEigenvalues_zero, swEigenvalues_zero, waveSpeed_def, waveSpeed_def]
    rw [oneRarefactionVelocity_def] at huB
    rw [huB]
    have hsq : Real.sqrt (g * s.B 0) < Real.sqrt (g * s.A 0) :=
      Real.sqrt_lt_sqrt (mul_nonneg hg.le hhB.le) (mul_lt_mul_of_pos_left hhBA hg)
    linarith
  · rcases hs with ⟨⟨hhA, hhAB, huB⟩, hlo, hhi⟩
    rw [hlo, hhi, swEigenvalues_one, swEigenvalues_one, waveSpeed_def, waveSpeed_def]
    rw [twoRarefactionVelocity_def] at huB
    rw [huB]
    have hsq : Real.sqrt (g * s.A 0) < Real.sqrt (g * s.B 0) :=
      Real.sqrt_lt_sqrt (mul_nonneg hg.le hhA.le) (mul_lt_mul_of_pos_left hhAB hg)
    linarith
  · rcases hs with ⟨⟨hhA, _, _⟩, _, hlo, hhi⟩
    rw [hlo, hhi, swEigenvalues_zero, waveSpeed_def]
    have hsq : 0 < Real.sqrt (g * s.A 0) := Real.sqrt_pos.mpr (mul_pos hg hhA)
    linarith

theorem chainValid_lo_le_hi {g : ℝ} (hg : 0 < g) {A B : Fin 2 → ℝ} {lo hi : ℝ}
    {c : List WaveSeg} (hc : ChainValid g A B lo hi c) : lo ≤ hi := by
  induction c generalizing A lo with
  | nil => exact hc.2
  | cons s rest ih =>
    rcases hc with ⟨hs, _, hlo, hrest⟩
    exact hlo.trans ((waveSeg_lo_le_hi hg hs).trans (ih hrest))

private lemma twoShock_lax_ineq {g : ℝ} (hg : 0 < g) {A B : Fin 2 → ℝ} (hS2 : IsTwoShock g A B) :
    swEigenvalues g B 1 < twoShockSpeed g (A 0) (A 1) (B 0) ∧
      twoShockSpeed g (A 0) (A 1) (B 0) < swEigenvalues g A 1 := by
  have hLax := isTwoShock_isLaxShock hg hS2
  have hS2_spd : A 1 < twoShockSpeed g (A 0) (A 1) (B 0) := by
    rw [twoShockSpeed_def]
    have hhB : 0 < B 0 := hS2.1
    have hhA : 0 < A 0 := hhB.trans hS2.2.1
    exact lt_add_of_pos_right _ (Real.sqrt_pos.mpr (by positivity))
  refine hLax.2.2.2.resolve_left fun ⟨_, hlt⟩ ↦ ?_
  rw [swEigenvalues_zero, waveSpeed_def] at hlt
  have hsq : 0 ≤ Real.sqrt (g * A 0) := Real.sqrt_nonneg _
  linarith

/-- Canonical `1`-wave factor on the left of a `2`-wave factor:
- `none`: constant `A = M` (`lo ≤ σ ≤ hi`);
- `shock1`: single $1$-shock `IsOneShock g A M` at speed `σ ∈ [lo, hi]`;
- `raref1`: single $1$-rarefaction `IsOneRarefaction g A M` with `lo ≤ λ₁(A)` and `σ = λ₁(M) ≤ hi`;
- `vac1`: vacuum-terminating $1$-rarefaction from `0 < A 0` to `M = ![0, 0]`, `lo ≤ λ₁(A)`,
  `σ = A 1 + 2√(g A 0) ≤ hi`. -/
@[expose] def CanonOneWave (g : ℝ) (A M : Fin 2 → ℝ) (lo σ hi : ℝ) : Prop :=
  (A = M ∧ lo ≤ σ ∧ σ ≤ hi) ∨
  (IsOneShock g A M ∧ σ = oneShockSpeed g (A 0) (A 1) (M 0) ∧ lo ≤ σ ∧ σ ≤ hi) ∨
  (IsOneRarefaction g A M ∧ lo ≤ swEigenvalues g A 0 ∧ σ = swEigenvalues g M 0 ∧ σ ≤ hi) ∨
  (0 < A 0 ∧ M = ![0, 0] ∧ lo ≤ swEigenvalues g A 0 ∧
    σ = A 1 + 2 * Real.sqrt (g * A 0) ∧ σ ≤ hi)

/-- Canonical `2`-wave factor on the right of a `1`-wave factor:
- `none`: constant `M = B` (`σ ≤ hi`);
- `shock2`: single $2$-shock `IsTwoShock g M B` at speed `c₂ ∈ [σ, hi]`;
- `raref2`: single $2$-rarefaction `IsTwoRarefaction g M B` with `σ ≤ λ₂(M)` and `λ₂(B) ≤ hi`. -/
@[expose] def CanonTwoWave (g : ℝ) (M B : Fin 2 → ℝ) (σ hi : ℝ) : Prop :=
  (M = B ∧ σ ≤ hi) ∨
  (IsTwoShock g M B ∧ σ ≤ twoShockSpeed g (M 0) (M 1) (B 0) ∧
    twoShockSpeed g (M 0) (M 1) (B 0) ≤ hi) ∨
  (IsTwoRarefaction g M B ∧ σ ≤ swEigenvalues g M 1 ∧ swEigenvalues g B 1 ≤ hi)

/-- Canonical `1`-wave + `2`-wave normal form with shock-production accounting. -/
@[expose] def TwoWaveCanon (g : ℝ) (A B : Fin 2 → ℝ) (lo hi : ℝ) (c : List WaveSeg) : Prop :=
  ∃ M : Fin 2 → ℝ, ∃ σ : ℝ,
    CanonOneWave g A M lo σ hi ∧ CanonTwoWave g M B σ hi ∧
    (∀ b : ℝ, ∃ d₁ d₂ : ℝ,
      ((IsOneShock g A M →
          d₁ = -oneShockSpeed g (A 0) (A 1) (M 0) * (swEnergy g b M - swEnergy g b A) +
            (swLitEnergyFlux g b M - swLitEnergyFlux g b A)) ∧
        (¬ IsOneShock g A M → d₁ = 0)) ∧
      ((IsTwoShock g M B →
          d₂ = -twoShockSpeed g (M 0) (M 1) (B 0) * (swEnergy g b B - swEnergy g b M) +
            (swLitEnergyFlux g b B - swLitEnergyFlux g b M)) ∧
        (¬ IsTwoShock g M B → d₂ = 0)) ∧
      (c.map (segEnergyProd g b)).sum = d₁ + d₂)

private lemma twoWaveCanon_shift_lo {g : ℝ} {A B : Fin 2 → ℝ} {lo' lo hi : ℝ}
    {c : List WaveSeg} (hle : lo' ≤ lo) (hcan : TwoWaveCanon g A B lo hi c) :
    TwoWaveCanon g A B lo' hi c := by
  rcases hcan with ⟨M, σ, h1, h2, hsum⟩
  refine ⟨M, σ, ?_, h2, hsum⟩
  rcases h1 with ⟨rfl, hls, hsh⟩ | ⟨hS, rfl, hls, hsh⟩ | ⟨hR, hla, hsm, hsh⟩ |
      ⟨hhA, rfl, hla, hsm, hsh⟩
  · exact Or.inl ⟨rfl, hle.trans hls, hsh⟩
  · exact Or.inr (Or.inl ⟨hS, rfl, hle.trans hls, hsh⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hR, hle.trans hla, hsm, hsh⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hhA, rfl, hle.trans hla, hsm, hsh⟩))

private lemma canonTwoWave_shift_lo {g : ℝ} {M B : Fin 2 → ℝ} {σ' σ hi : ℝ}
    (hle : σ' ≤ σ) (h2 : CanonTwoWave g M B σ hi) :
    CanonTwoWave g M B σ' hi := by
  rcases h2 with ⟨rfl, hsh⟩ | ⟨hS, hsc, hch⟩ | ⟨hR, hsm, hbh⟩
  · exact Or.inl ⟨rfl, hle.trans hsh⟩
  · exact Or.inr (Or.inl ⟨hS, hle.trans hsc, hch⟩)
  · exact Or.inr (Or.inr ⟨hR, hle.trans hsm, hbh⟩)

private lemma canonTwoWave_vac_eq {g : ℝ} {M B : Fin 2 → ℝ} {σ hi : ℝ}
    (h2 : CanonTwoWave g M B σ hi) (hM0 : M = ![0, 0]) :
    M = B ∧ σ ≤ hi := by
  rcases h2 with ⟨rfl, hsh⟩ | ⟨hS, _⟩ | ⟨hR, _⟩
  · exact ⟨rfl, hsh⟩
  · exfalso; rw [hM0] at hS; have := hS.1.trans hS.2.1; simp at this
  · exfalso; rw [hM0] at hR; have := hR.1; simp at this

private lemma twoWaveCanon_cons {g : ℝ} (hg : 0 < g) {A M B : Fin 2 → ℝ} {lo hi : ℝ}
    {s : WaveSeg} {rest : List WaveSeg}
    (hs : s.Valid g) (hsA : s.A = A) (hsM : s.B = M) (hlo : lo ≤ s.lo)
    (hcan : TwoWaveCanon g M B s.hi hi rest) :
    TwoWaveCanon g A B lo hi (s :: rest) := by
  classical
  subst hsA hsM
  rcases hcan with ⟨N, σ, h1, h2, hsum⟩
  cases hk : s.kind with
  | const =>
    simp only [WaveSeg.Valid, hk] at hs
    rcases hs with ⟨hAB, hsh⟩
    have hshift := twoWaveCanon_shift_lo (hlo.trans hsh) ⟨N, σ, h1, h2, hsum⟩
    rcases hshift with ⟨N', σ', h1', h2', hsum'⟩
    refine ⟨N', σ', ?_, h2', fun b ↦ ?_⟩
    · rwa [hAB]
    · simp only [List.map_cons, List.sum_cons, segEnergyProd, hk, zero_add]
      rw [hAB]
      exact hsum' b
  | shock dc =>
    simp only [WaveSeg.Valid, hk] at hs
    rcases hs with ⟨hLax, hs_lo, hs_hi⟩
    rw [hs_lo] at hlo
    rw [hs_hi] at h1
    rcases (isLaxShock_iff_oneOrTwoShock hg).mp hLax with ⟨hS1, hdc⟩ | ⟨hS2, hdc⟩
    · have hdc_gt : swEigenvalues g s.B 0 < dc := by
        rw [hdc]; exact (isOneShock_rankineHugoniot hg hS1).2.1
      rcases h1 with ⟨rfl, hls, hsh⟩ | ⟨hS1', rfl, hls, hsh⟩ | ⟨hR1', hla, hsm, hsh⟩ |
          ⟨hhB, rfl, hla, hsm, hsh⟩
      · refine ⟨s.B, dc, Or.inr (Or.inl ⟨hS1, hdc, hlo, hls.trans hsh⟩),
            canonTwoWave_shift_lo hls h2, fun b ↦ ?_⟩
        rcases hsum b with ⟨d₁, d₂, ⟨_, hd1_n⟩, hd2, hsum_eq⟩
        have hnot1 : ¬ IsOneShock g s.B s.B := fun h ↦ h.2.1.false
        have hd1_0 : d₁ = 0 := hd1_n hnot1
        refine ⟨-dc * (swEnergy g b s.B - swEnergy g b s.A) +
            (swLitEnergyFlux g b s.B - swLitEnergyFlux g b s.A), d₂,
          ⟨fun _ ↦ by rw [hdc], fun h ↦ absurd hS1 h⟩, hd2, ?_⟩
        simp only [List.map_cons, List.sum_cons, segEnergyProd, hk]
        linarith
      · exfalso; have hlt := (isOneShock_rankineHugoniot hg hS1').2.2; linarith
      · exfalso; linarith
      · exfalso; linarith
    · have hdc_gt : swEigenvalues g s.B 1 < dc := by
        rw [hdc]; exact (twoShock_lax_ineq hg hS2).1
      rcases h1 with ⟨rfl, hls, hsh⟩ | ⟨hS1', rfl, hls, hsh⟩ | ⟨hR1', hla, hsm, hsh⟩ |
          ⟨hhB, rfl, hla, hsm, hsh⟩
      · rcases h2 with ⟨rfl, hsh2⟩ | ⟨hS2', hsc2, hch2⟩ | ⟨hR2', hsm2, hbh2⟩
        · refine ⟨s.A, dc, Or.inl ⟨rfl, hlo, hls.trans hsh⟩,
              Or.inr (Or.inl ⟨hS2, hdc.le, hdc.symm.le.trans (hls.trans hsh)⟩), fun b ↦ ?_⟩
          rcases hsum b with ⟨d₁, d₂, ⟨_, hd1_n⟩, ⟨_, hd2_n⟩, hsum_eq⟩
          have hnot1 : ¬ IsOneShock g s.A s.A := fun h ↦ h.2.1.false
          have hnot1' : ¬ IsOneShock g s.B s.B := fun h ↦ h.2.1.false
          have hnot2 : ¬ IsTwoShock g s.B s.B := fun h ↦ h.2.1.false
          refine ⟨0, -dc * (swEnergy g b s.B - swEnergy g b s.A) +
              (swLitEnergyFlux g b s.B - swLitEnergyFlux g b s.A),
            ⟨fun h ↦ absurd h hnot1, fun _ ↦ rfl⟩,
            ⟨fun _ ↦ by rw [hdc], fun h ↦ absurd hS2 h⟩, ?_⟩
          simp only [List.map_cons, List.sum_cons, segEnergyProd, hk]
          linarith [hd1_n hnot1', hd2_n hnot2]
        · exfalso; have hgt := (twoShock_lax_ineq hg hS2').2; linarith
        · exfalso; linarith
      · exfalso
        have hlt := (isOneShock_rankineHugoniot hg hS1').2.2
        have hlt2 := swEigenvalues_lt_of_pos hg hLax.2.2.1
        linarith
      · exfalso; have hlt2 := swEigenvalues_lt_of_pos hg hLax.2.2.1; linarith
      · exfalso; have hlt2 := swEigenvalues_lt_of_pos hg hLax.2.2.1; linarith
  | raref1 =>
    simp only [WaveSeg.Valid, hk] at hs
    rcases hs with ⟨hR1, hs_lo, hs_hi⟩
    rw [hs_lo] at hlo
    rw [hs_hi] at h1
    have hhA : 0 < s.A 0 := hR1.1.trans hR1.2.1
    rcases h1 with ⟨rfl, hls, hsh⟩ | ⟨hS1', rfl, hls, hsh⟩ | ⟨hR1', hla, hsm, hsh⟩ |
        ⟨hhB, rfl, hla, hsm, hsh⟩
    · refine ⟨s.B, swEigenvalues g s.B 0,
          Or.inr (Or.inr (Or.inl ⟨hR1, hlo, rfl, hls.trans hsh⟩)),
          canonTwoWave_shift_lo hls h2, fun b ↦ ?_⟩
      rcases hsum b with ⟨d₁, d₂, ⟨_, hd1_n⟩, hd2, hsum_eq⟩
      have hnot1 : ¬ IsOneShock g s.A s.B := fun h ↦ absurd h.2.1 (not_lt_of_gt hR1.2.1)
      have hnot1' : ¬ IsOneShock g s.B s.B := fun h ↦ h.2.1.false
      refine ⟨0, d₂, ⟨fun h ↦ absurd h hnot1, fun _ ↦ rfl⟩, hd2, ?_⟩
      simp only [List.map_cons, List.sum_cons, segEnergyProd, hk, zero_add]
      linarith [hd1_n hnot1']
    · exfalso; have hlt := (isOneShock_rankineHugoniot hg hS1').2.2; linarith
    · refine ⟨N, σ,
          Or.inr (Or.inr (Or.inl ⟨isOneRarefaction_trans hR1 hR1', hlo, hsm, hsh⟩)),
          h2, fun b ↦ ?_⟩
      rcases hsum b with ⟨d₁, d₂, ⟨_, hd1_n⟩, hd2, hsum_eq⟩
      have hnot1 : ¬ IsOneShock g s.A N :=
        fun h ↦ absurd h.2.1 (not_lt_of_gt (hR1'.2.1.trans hR1.2.1))
      have hnot1' : ¬ IsOneShock g s.B N := fun h ↦ absurd h.2.1 (not_lt_of_gt hR1'.2.1)
      refine ⟨0, d₂, ⟨fun h ↦ absurd h hnot1, fun _ ↦ rfl⟩, hd2, ?_⟩
      simp only [List.map_cons, List.sum_cons, segEnergyProd, hk, zero_add]
      linarith [hd1_n hnot1']
    · rcases canonTwoWave_vac_eq h2 rfl with ⟨hNB, hsh⟩
      have hnot2 : ¬ IsTwoShock g ![0, 0] B := fun h ↦ by have := h.1.trans h.2.1; simp at this
      have hvac_A : s.A 1 + 2 * Real.sqrt (g * s.A 0) = s.B 1 + 2 * Real.sqrt (g * s.B 0) := by
        have huB := hR1.2.2
        rw [oneRarefactionVelocity_def] at huB
        linarith
      refine ⟨![0, 0], σ,
          Or.inr (Or.inr (Or.inr ⟨hhA, rfl, hlo, by rw [hvac_A, ← hsm], hsh⟩)),
          Or.inl ⟨hNB, hsh⟩, fun b ↦ ?_⟩
      rcases hsum b with ⟨d₁, d₂, ⟨_, hd1_n⟩, ⟨_, hd2_n⟩, hsum_eq⟩
      have hnot1 : ¬ IsOneShock g s.A ![0, 0] := fun h ↦ by have := h.1.trans h.2.1; simp at this
      have hnot1' : ¬ IsOneShock g s.B ![0, 0] := fun h ↦ by have := h.1.trans h.2.1; simp at this
      refine ⟨0, 0, ⟨fun h ↦ absurd h hnot1, fun _ ↦ rfl⟩,
        ⟨fun h ↦ absurd h hnot2, fun _ ↦ rfl⟩, ?_⟩
      simp only [List.map_cons, List.sum_cons, segEnergyProd, hk, zero_add]
      linarith [hd1_n hnot1', hd2_n hnot2]
  | raref2 =>
    simp only [WaveSeg.Valid, hk] at hs
    rcases hs with ⟨hR2, hs_lo, hs_hi⟩
    rw [hs_lo] at hlo
    rw [hs_hi] at h1
    have hhA : 0 < s.A 0 := hR2.1
    have hhB : 0 < s.B 0 := hhA.trans hR2.2.1
    have hA1_lt_B1 : swEigenvalues g s.A 1 < swEigenvalues g s.B 1 := by
      rw [swEigenvalues_one, swEigenvalues_one, waveSpeed_def, waveSpeed_def,
        hR2.2.2, twoRarefactionVelocity_def]
      have hsq : Real.sqrt (g * s.A 0) < Real.sqrt (g * s.B 0) :=
        Real.sqrt_lt_sqrt (mul_nonneg hg.le hhA.le) (mul_lt_mul_of_pos_left hR2.2.1 hg)
      linarith
    rcases h1 with ⟨rfl, hls, hsh⟩ | ⟨hS1', rfl, hls, hsh⟩ | ⟨hR1', hla, hsm, hsh⟩ |
        ⟨hhB', rfl, hla, hsm, hsh⟩
    · rcases h2 with ⟨rfl, hsh2⟩ | ⟨hS2', hsc2, hch2⟩ | ⟨hR2', hsm2, hbh2⟩
      · refine ⟨s.A, swEigenvalues g s.A 1,
            Or.inl ⟨rfl, hlo, hA1_lt_B1.le.trans (hls.trans hsh)⟩,
            Or.inr (Or.inr ⟨hR2, le_rfl, hls.trans hsh2⟩), fun b ↦ ?_⟩
        rcases hsum b with ⟨d₁, d₂, ⟨_, hd1_n⟩, ⟨_, hd2_n⟩, hsum_eq⟩
        have hnot1 : ¬ IsOneShock g s.A s.A := fun h ↦ h.2.1.false
        have hnot1' : ¬ IsOneShock g s.B s.B := fun h ↦ h.2.1.false
        have hnot2 : ¬ IsTwoShock g s.A s.B := fun h ↦ absurd h.2.1 (not_lt_of_gt hR2.2.1)
        have hnot2' : ¬ IsTwoShock g s.B s.B := fun h ↦ h.2.1.false
        refine ⟨0, 0, ⟨fun h ↦ absurd h hnot1, fun _ ↦ rfl⟩,
          ⟨fun h ↦ absurd h hnot2, fun _ ↦ rfl⟩, ?_⟩
        simp only [List.map_cons, List.sum_cons, segEnergyProd, hk, zero_add]
        linarith [hd1_n hnot1', hd2_n hnot2']
      · exfalso; have hgt := (twoShock_lax_ineq hg hS2').2; linarith
      · refine ⟨s.A, swEigenvalues g s.A 1,
            Or.inl ⟨rfl, hlo, hA1_lt_B1.le.trans (hls.trans hsh)⟩,
            Or.inr (Or.inr ⟨isTwoRarefaction_trans hR2 hR2', le_rfl, hbh2⟩), fun b ↦ ?_⟩
        rcases hsum b with ⟨d₁, d₂, ⟨_, hd1_n⟩, ⟨_, hd2_n⟩, hsum_eq⟩
        have hnot1 : ¬ IsOneShock g s.A s.A := fun h ↦ h.2.1.false
        have hnot1' : ¬ IsOneShock g s.B s.B := fun h ↦ h.2.1.false
        have hnot2 : ¬ IsTwoShock g s.A B :=
          fun h ↦ absurd h.2.1 (not_lt_of_gt (hR2.2.1.trans hR2'.2.1))
        have hnot2' : ¬ IsTwoShock g s.B B := fun h ↦ absurd h.2.1 (not_lt_of_gt hR2'.2.1)
        refine ⟨0, 0, ⟨fun h ↦ absurd h hnot1, fun _ ↦ rfl⟩,
          ⟨fun h ↦ absurd h hnot2, fun _ ↦ rfl⟩, ?_⟩
        simp only [List.map_cons, List.sum_cons, segEnergyProd, hk, zero_add]
        linarith [hd1_n hnot1', hd2_n hnot2']
    · exfalso
      have hlt := (isOneShock_rankineHugoniot hg hS1').2.2
      have hlt2 := swEigenvalues_lt_of_pos hg hhB
      linarith
    · exfalso; have hlt2 := swEigenvalues_lt_of_pos hg hhB; linarith
    · exfalso; have hlt2 := swEigenvalues_lt_of_pos hg hhB; linarith
  | raref1Vac =>
    simp only [WaveSeg.Valid, hk] at hs
    rcases hs with ⟨hVac, hsB, hs_lo, hs_hi⟩
    rw [hs_lo] at hlo
    rw [hs_hi] at h1
    rw [hsB] at h1 hsum
    have hnot1 : ¬ IsOneShock g s.A ![0, 0] := fun h ↦ by have := h.1.trans h.2.1; simp at this
    rcases h1 with ⟨rfl, hls, hsh⟩ | ⟨hS1', _⟩ | ⟨hR1', _⟩ | ⟨h0, _⟩
    · rcases canonTwoWave_vac_eq h2 rfl with ⟨rfl, hsh2⟩
      have hnot2 : ¬ IsTwoShock g ![0, 0] ![0, 0] := fun h ↦ h.2.1.false
      refine ⟨![0, 0], s.A 1 + 2 * Real.sqrt (g * s.A 0),
          Or.inr (Or.inr (Or.inr ⟨hVac.1, rfl, hlo, rfl, hls.trans hsh2⟩)),
          Or.inl ⟨rfl, hls.trans hsh2⟩, fun b ↦ ?_⟩
      rcases hsum b with ⟨d₁, d₂, ⟨_, hd1_n⟩, ⟨_, hd2_n⟩, hsum_eq⟩
      have hnot1' : ¬ IsOneShock g ![0, 0] ![0, 0] := fun h ↦ h.2.1.false
      refine ⟨0, 0, ⟨fun h ↦ absurd h hnot1, fun _ ↦ rfl⟩,
        ⟨fun h ↦ absurd h hnot2, fun _ ↦ rfl⟩, ?_⟩
      simp only [List.map_cons, List.sum_cons, segEnergyProd, hk, zero_add]
      linarith [hd1_n hnot1', hd2_n hnot2]
    · exfalso; have := hS1'.1; simp at this
    · exfalso; have := hR1'.1.trans hR1'.2.1; simp at this
    · exfalso; simp at h0

/-- Every valid ordered wave chain collapses to canonical `1`-wave + `2`-wave form with exact
shock-production accounting. -/
theorem chainValid_collapse_canon {g : ℝ} (hg : 0 < g) {A B : Fin 2 → ℝ} {lo hi : ℝ}
    {c : List WaveSeg} (hc : ChainValid g A B lo hi c) :
    TwoWaveCanon g A B lo hi c := by
  classical
  induction c generalizing A lo with
  | nil =>
    rcases hc with ⟨rfl, hle⟩
    refine ⟨A, lo, Or.inl ⟨rfl, le_rfl, hle⟩, Or.inl ⟨rfl, hle⟩, fun b ↦ ?_⟩
    have hnot1 : ¬ IsOneShock g A A := fun h ↦ h.2.1.false
    have hnot2 : ¬ IsTwoShock g A A := fun h ↦ h.2.1.false
    exact ⟨0, 0, ⟨fun h ↦ absurd h hnot1, fun _ ↦ rfl⟩,
      ⟨fun h ↦ absurd h hnot2, fun _ ↦ rfl⟩, by simp⟩
  | cons s rest ih =>
    rcases hc with ⟨hs, hA, hlo, hrest⟩
    exact twoWaveCanon_cons hg hs hA rfl hlo (ih hrest)

/-- Any closed ordered wave chain (`A = B`) has zero total shock energy production. -/
theorem chainValid_collapse_same {g b : ℝ} (hg : 0 < g) {A : Fin 2 → ℝ} {lo hi : ℝ}
    {c : List WaveSeg} (hc : ChainValid g A A lo hi c) :
    (c.map (segEnergyProd g b)).sum = 0 := by
  classical
  rcases chainValid_collapse_canon hg hc with ⟨M, σ, h1, h2, hsum⟩
  rcases hsum b with ⟨d₁, d₂, ⟨_, hd1_n⟩, ⟨_, hd2_n⟩, hsum_eq⟩
  rcases h1 with ⟨hAM, _⟩ | ⟨hS1, _⟩ | ⟨hR1, _⟩ | ⟨hhA, hM0, _⟩
  · rw [← hAM] at hd1_n hd2_n
    have hnot1 : ¬ IsOneShock g A A := fun h ↦ h.2.1.false
    have hnot2 : ¬ IsTwoShock g A A := fun h ↦ h.2.1.false
    linarith [hd1_n hnot1, hd2_n hnot2]
  · exfalso
    rcases h2 with ⟨rfl, _⟩ | ⟨hS2, _⟩ | ⟨hR2, _⟩
    · exact hS1.2.1.false
    · have hhA : 0 < A 0 := hS1.1
      have hhM : 0 < M 0 := hhA.trans hS1.2.1
      have hu1 : M 1 < A 1 := by
        rw [hS1.2.2, oneShockVelocity_def]
        have hK : 0 < Real.sqrt (g / 2 * (1 / M 0 + 1 / A 0)) := by positivity
        nlinarith [sub_pos.mpr hS1.2.1]
      have hu2 : A 1 < M 1 := by
        rw [hS2.2.2, twoShockVelocity_def]
        have hK : 0 < Real.sqrt (g / 2 * (1 / A 0 + 1 / M 0)) := by positivity
        nlinarith [sub_pos.mpr hS2.2.1]
      linarith
    · exact absurd (hS1.2.1.trans hR2.2.1) (lt_irrefl _)
  · exfalso
    rcases h2 with ⟨rfl, _⟩ | ⟨hS2, _⟩ | ⟨hR2, _⟩
    · exact hR1.2.1.false
    · exact absurd (hS2.2.1.trans hR1.2.1) (lt_irrefl _)
    · have hu_R1 : M 1 - 2 * Real.sqrt (g * M 0) =
          A 1 + 2 * Real.sqrt (g * A 0) - 4 * Real.sqrt (g * M 0) := by
        have := hR1.2.2; rw [oneRarefactionVelocity_def] at this; linarith
      have hu_R2 : A 1 - 2 * Real.sqrt (g * A 0) = M 1 - 2 * Real.sqrt (g * M 0) := by
        have := hR2.2.2; rw [twoRarefactionVelocity_def] at this; linarith
      have hsq : Real.sqrt (g * M 0) < Real.sqrt (g * A 0) :=
        Real.sqrt_lt_sqrt (mul_nonneg hg.le hR1.1.le) (mul_lt_mul_of_pos_left hR1.2.1 hg)
      linarith
  · exfalso
    rcases canonTwoWave_vac_eq h2 hM0 with ⟨hMA, _⟩
    rw [hM0] at hMA
    rw [← hMA] at hhA
    simp at hhA

/-- Any ordered wave chain connecting a $1$-shock pair `IsOneShock g A B` collapses to that
single $1$-shock's dissipation. -/
theorem chainValid_collapse_oneShock {g b : ℝ} (hg : 0 < g) {A B : Fin 2 → ℝ} {lo hi : ℝ}
    {c : List WaveSeg} (hAB : IsOneShock g A B) (hc : ChainValid g A B lo hi c) :
    (c.map (segEnergyProd g b)).sum =
      -oneShockSpeed g (A 0) (A 1) (B 0) * (swEnergy g b B - swEnergy g b A) +
        (swLitEnergyFlux g b B - swLitEnergyFlux g b A) := by
  classical
  rcases chainValid_collapse_canon hg hc with ⟨M, σ, h1, h2, hsum⟩
  rcases hsum b with ⟨d₁, d₂, ⟨hd1_y, _⟩, ⟨_, hd2_n⟩, hsum_eq⟩
  rcases h1 with ⟨hAM, _⟩ | ⟨hS1, _⟩ | ⟨hR1, _⟩ | ⟨_, hM0, _⟩
  · exfalso
    rw [← hAM] at h2
    rcases h2 with ⟨rfl, _⟩ | ⟨hS2, _⟩ | ⟨hR2, _⟩
    · exact hAB.2.1.false
    · exact absurd (hS2.2.1.trans hAB.2.1) (lt_irrefl _)
    · have hhA : 0 < A 0 := hAB.1
      have hhB : 0 < B 0 := hhA.trans hAB.2.1
      have hu1 : B 1 < A 1 := by
        rw [hAB.2.2, oneShockVelocity_def]
        have hK : 0 < Real.sqrt (g / 2 * (1 / B 0 + 1 / A 0)) := by positivity
        nlinarith [sub_pos.mpr hAB.2.1]
      have hu2 : A 1 < B 1 := by
        rw [hR2.2.2, twoRarefactionVelocity_def]
        have hsq : Real.sqrt (g * A 0) < Real.sqrt (g * B 0) :=
          Real.sqrt_lt_sqrt (mul_nonneg hg.le hAB.1.le) (mul_lt_mul_of_pos_left hAB.2.1 hg)
        linarith
      linarith
  · rcases h2 with ⟨rfl, _⟩ | ⟨hS2, _⟩ | ⟨hR2, _⟩
    · have hnot2 : ¬ IsTwoShock g M M := fun h ↦ h.2.1.false
      linarith [hd1_y hS1, hd2_n hnot2]
    · exfalso; exact (twoWave_impossible_from_oneShock hg hS1 hAB).1 hS2
    · exfalso; exact (twoWave_impossible_from_oneShock hg hS1 hAB).2 hR2
  · exfalso
    rcases h2 with ⟨rfl, _⟩ | ⟨hS2, _⟩ | ⟨hR2, _⟩
    · exact absurd (hAB.2.1.trans hR1.2.1) (lt_irrefl _)
    · exact absurd (hAB.2.1.trans (hS2.2.1.trans hR1.2.1)) (lt_irrefl _)
    · exact twoRaref_impossible_from_oneRaref_to_oneShock hg hR1 hR2 hAB
  · exfalso
    rcases canonTwoWave_vac_eq h2 hM0 with ⟨hMB, _⟩
    have hhB : 0 < B 0 := hAB.1.trans hAB.2.1
    rw [hM0] at hMB
    rw [← hMB] at hhB
    simp at hhB

/-- Any non-positive-speed ordered wave chain ending at `B` with `0 ≤ B 1` reduces to
`B = A`, single $S_1$, or single $R_1$ (hence `IsLeftWavePattern g A B`) with explicit energy
production. -/
theorem chainValid_collapse_left {g b : ℝ} (hg : 0 < g) {A B : Fin 2 → ℝ} {lo : ℝ}
    {c : List WaveSeg} (hB1 : 0 ≤ B 1) (hB0 : 0 < B 0) (hc : ChainValid g A B lo 0 c) :
    IsLeftWavePattern g A B ∧
      ((B = A ∧ (c.map (segEnergyProd g b)).sum = 0) ∨
       (IsOneShock g A B ∧ oneShockSpeed g (A 0) (A 1) (B 0) ≤ 0 ∧
         (c.map (segEnergyProd g b)).sum =
           -oneShockSpeed g (A 0) (A 1) (B 0) * (swEnergy g b B - swEnergy g b A) +
             (swLitEnergyFlux g b B - swLitEnergyFlux g b A)) ∨
       (IsOneRarefaction g A B ∧ swEigenvalues g B 0 ≤ 0 ∧
         (c.map (segEnergyProd g b)).sum = 0)) := by
  classical
  rcases chainValid_collapse_canon hg hc with ⟨M, σ, h1, h2, hsum⟩
  have h2_eq : M = B := by
    rcases h2 with ⟨rfl, _⟩ | ⟨hS2, hsc2, hch2⟩ | ⟨hR2, hsm2, hbh2⟩
    · rfl
    · exfalso
      have huM : B 1 < M 1 := by
        rw [hS2.2.2, twoShockVelocity_def]
        have hhM : 0 < M 0 := hB0.trans hS2.2.1
        have hK : 0 < Real.sqrt (g / 2 * (1 / B 0 + 1 / M 0)) := by positivity
        nlinarith [sub_pos.mpr hS2.2.1]
      have hspd : M 1 < twoShockSpeed g (M 0) (M 1) (B 0) := by
        rw [twoShockSpeed_def]
        have hhM : 0 < M 0 := hB0.trans hS2.2.1
        exact lt_add_of_pos_right _ (Real.sqrt_pos.mpr (by positivity))
      linarith
    · exfalso
      rw [swEigenvalues_one, waveSpeed_def] at hbh2
      have hsq : 0 < Real.sqrt (g * B 0) := Real.sqrt_pos.mpr (mul_pos hg hB0)
      linarith
  subst h2_eq
  rcases hsum b with ⟨d₁, d₂, ⟨hd1_y, hd1_n⟩, ⟨_, hd2_n⟩, hsum_eq⟩
  have hnot2 : ¬ IsTwoShock g M M := fun h ↦ h.2.1.false
  have hd2_0 : d₂ = 0 := hd2_n hnot2
  rcases h1 with ⟨hAM, _, _⟩ | ⟨hS1, rfl, _, hsh⟩ | ⟨hR1, _, rfl, hsh⟩ | ⟨_, hM0, _⟩
  · rw [← hAM] at hd1_n
    have hnot1 : ¬ IsOneShock g A A := fun h ↦ h.2.1.false
    refine ⟨Or.inl hAM.symm, Or.inl ⟨hAM.symm, by linarith [hd1_n hnot1]⟩⟩
  · refine ⟨Or.inr (Or.inl ⟨hS1, hsh⟩), Or.inr (Or.inl ⟨hS1, hsh, ?_⟩)⟩
    linarith [hd1_y hS1]
  · have hnot1 : ¬ IsOneShock g A M := fun h ↦ absurd h.2.1 (not_lt_of_gt hR1.2.1)
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨hR1, hsh⟩))), Or.inr (Or.inr ⟨hR1, hsh, ?_⟩)⟩
    linarith [hd1_n hnot1]
  · exfalso; rw [hM0] at hB0; simp at hB0

/-- Any non-negative-speed ordered wave chain terminating at vacuum `![0, 0]` reduces to
`IsRightVacuumConnection g A` with zero shock energy production. -/
theorem chainValid_collapse_right_vac {g b : ℝ} (hg : 0 < g) {A : Fin 2 → ℝ} {hi : ℝ}
    {c : List WaveSeg} (hc : ChainValid g A ![0, 0] 0 hi c) :
    IsRightVacuumConnection g A ∧ (c.map (segEnergyProd g b)).sum = 0 := by
  classical
  rcases chainValid_collapse_canon hg hc with ⟨M, σ, h1, h2, hsum⟩
  have hM0 : M = ![0, 0] := by
    rcases h2 with ⟨rfl, _⟩ | ⟨hS2, _⟩ | ⟨hR2, _⟩
    · rfl
    · exfalso; have := hS2.1; simp at this
    · exfalso; have := hR2.1.trans hR2.2.1; simp at this
  subst hM0
  rcases hsum b with ⟨d₁, d₂, ⟨_, hd1_n⟩, ⟨_, hd2_n⟩, hsum_eq⟩
  have hnot1 : ¬ IsOneShock g A ![0, 0] := fun h ↦ by have := h.1.trans h.2.1; simp at this
  have hnot2 : ¬ IsTwoShock g ![0, 0] ![0, 0] := fun h ↦ h.2.1.false
  have hzero : (c.map (segEnergyProd g b)).sum = 0 := by linarith [hd1_n hnot1, hd2_n hnot2]
  rcases h1 with ⟨rfl, _, _⟩ | ⟨hS1, _⟩ | ⟨hR1, _⟩ | ⟨hhA, _, hla, _, _⟩
  · exact ⟨Or.inl rfl, hzero⟩
  · exfalso; have := hS1.1.trans hS1.2.1; simp at this
  · exfalso; have := hR1.1; simp at this
  · have hlam : 0 ≤ A 1 - Real.sqrt (g * A 0) := by
      simpa [swEigenvalues_zero, waveSpeed_def] using hla
    have hsq : 0 < Real.sqrt (g * A 0) := Real.sqrt_pos.mpr (mul_pos hg hhA)
    exact ⟨Or.inr ⟨hhA, by linarith, hla⟩, hzero⟩

end WaveChains

end Papers.arxiv_2502_08329

