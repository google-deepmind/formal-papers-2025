module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Sonoda, Kazumi Kasaura, Yuma Mizuno,
   Kei Tsukamoto, Naoto Onda, "Lean Formalization of Generalization Error Bound by Rademacher
   Complexity and Dudley's Entropy Integral", arXiv:2503.19605 (v5),
   https://arxiv.org/abs/2503.19605. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19605.EmpiricalNorm
import Mathlib.Topology.MetricSpace.Cover

/-!
# Dudley's Entropy Integral Bound via Empirical Covering Numbers and Chaining

Defines the open-ball covering number `coveringNumber` via `Nat.find` on totally bounded sets,
and proves Dudley's metric entropy integral bound `dudley_entropy_integral_bound` via dyadic
multiscale chaining on `EmpiricalFunctionSpace F S`, Massart's finite-class lemma, and
monotonicity-based Riemann-sum comparison, along with the two-sided corollary
`dudley_entropy_integral_bound_abs`.

## Main declarations

- `Papers.«arxiv-2503.19605».coveringNumber`: open-ball covering number of a totally bounded
  set via `Nat.find`.
- `Papers.«arxiv-2503.19605».dudley_entropy_integral_bound`: Dudley's entropy integral bound on
  `empiricalRademacherComplexityWithoutAbs n F S` over $\varepsilon \dots (c / 2)$.
- `Papers.«arxiv-2503.19605».dudley_entropy_integral_bound_abs`: two-sided Dudley entropy
  integral bound on `empiricalRademacherComplexity n F S` when the class contains `0`.

## Source correspondence

Corresponds to `main-itp2026camera.tex` (Section 6, "Dudley Entropy Integral Bound",
and Section 7, "Design Choices").
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2503_19605

universe u v

/-! ### 1. Covering Numbers and Dyadic Chaining Helpers -/

private lemma exists_finite_open_cover {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : TotallyBounded A) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ T : Finset X, T.card = k ∧ (T : Set X) ⊆ A ∧
      A ⊆ ⋃ t ∈ T, Metric.ball t ε := by
  let r : ℝ≥0 := Real.toNNReal (ε / 2)
  have hr_pos : 0 < r := Real.toNNReal_pos.mpr (half_pos hε)
  obtain ⟨N, hNA, hNfin, hNcov⟩ := Metric.exists_finite_isCover_of_totallyBounded hr_pos.ne' hA
  refine ⟨hNfin.toFinset.card, hNfin.toFinset, rfl, ?_, ?_⟩
  · simpa using hNA
  · intro x hx
    obtain ⟨y, hyN, hxy⟩ := hNcov hx
    refine Set.mem_iUnion₂.mpr ⟨y, hNfin.mem_toFinset.mpr hyN, ?_⟩
    rw [Metric.mem_ball, dist_comm]
    have hle : dist y x ≤ (r : ℝ) := by
      have h1 : edist y x ≤ (r : ℝ≥0∞) := by
        rw [edist_comm]
        exact hxy
      rwa [edist_nndist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nndist] at h1
    have hrlt : (r : ℝ) < ε := by
      rw [Real.coe_toNNReal _ (half_pos hε).le]
      linarith
    exact hle.trans_lt hrlt

/-- Open-ball covering number $N(\varepsilon)$ of a totally bounded set `A` at radius `ε`, defined
via `Nat.find` as the minimum cardinality of a finite subset `T ⊆ A` whose `ε`-open balls cover
`A` (returning `0` when `ε ≤ 0`). -/
def coveringNumber {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : TotallyBounded A) (ε : ℝ) : ℕ := by
  classical
  exact if hε : 0 < ε then Nat.find (exists_finite_open_cover hA hε) else 0

/-- Minimal-cardinality characterization of `coveringNumber` for positive radii `0 < ε`. -/
theorem coveringNumber_eq_sInf {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : TotallyBounded A) {ε : ℝ} (hε : 0 < ε) :
    coveringNumber hA ε =
      sInf {k : ℕ | ∃ T : Finset X, T.card = k ∧ (T : Set X) ⊆ A ∧
        A ⊆ ⋃ t ∈ T, Metric.ball t ε} := by
  classical
  have hex := exists_finite_open_cover hA hε
  refine le_antisymm ?_ ?_
  · refine le_csInf hex ?_
    rintro k ⟨T, hTcard, hTA, hTcov⟩
    simpa [coveringNumber, hε] using Nat.find_min' hex ⟨T, hTcard, hTA, hTcov⟩
  · have hmem : coveringNumber hA ε ∈
        {k : ℕ | ∃ T : Finset X, T.card = k ∧ (T : Set X) ⊆ A ∧
          A ⊆ ⋃ t ∈ T, Metric.ball t ε} := by
      simpa [coveringNumber, hε] using Nat.find_spec hex
    exact Nat.sInf_le hmem

/-- For non-positive radii `ε ≤ 0`, `coveringNumber hA ε` defaults to `0`. -/
theorem coveringNumber_eq_zero_of_nonpos {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : TotallyBounded A) {ε : ℝ} (hε : ε ≤ 0) :
    coveringNumber hA ε = 0 := by
  classical
  simp [coveringNumber, not_lt.mpr hε]

private lemma exists_minimal_open_cover {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : TotallyBounded A) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset X, T.card = coveringNumber hA ε ∧ (T : Set X) ⊆ A ∧
      A ⊆ ⋃ t ∈ T, Metric.ball t ε := by
  classical
  have hspec := Nat.find_spec (exists_finite_open_cover hA hε)
  simpa [coveringNumber, hε] using hspec

private lemma coveringNumber_pos_of_nonempty {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : TotallyBounded A) (hAne : A.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    1 ≤ coveringNumber hA ε := by
  obtain ⟨T, hTcard, _, hTcov⟩ := exists_minimal_open_cover hA hε
  obtain ⟨x, hx⟩ := hAne
  obtain ⟨t, htT, _⟩ := Set.mem_iUnion₂.mp (hTcov hx)
  rw [← hTcard]
  exact Finset.card_pos.mpr ⟨t, htT⟩

private lemma coveringNumber_anti {X : Type*} [PseudoMetricSpace X] {A : Set X}
    (hA : TotallyBounded A) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    coveringNumber hA b ≤ coveringNumber hA a := by
  classical
  have hb : 0 < b := lt_of_lt_of_le ha hab
  obtain ⟨T, hTcard, hTA, hTcov⟩ := exists_minimal_open_cover hA ha
  have hTcov_b : A ⊆ ⋃ t ∈ T, Metric.ball t b := by
    intro x hx
    obtain ⟨t, htT, hxt⟩ := Set.mem_iUnion₂.mp (hTcov hx)
    exact Set.mem_iUnion₂.mpr ⟨t, htT, Metric.ball_subset_ball hab hxt⟩
  have hfind : Nat.find (exists_finite_open_cover hA hb) ≤ T.card :=
    Nat.find_min' (exists_finite_open_cover hA hb) ⟨T, rfl, hTA, hTcov_b⟩
  simpa [coveringNumber, hb, hTcard] using hfind

private lemma exists_dyadic_level {c ε : ℝ} (hε : 0 < ε) (hεc : ε < c / 4) :
    ∃ k : ℕ, c / (2 : ℝ) ^ (k + 2) ≤ ε ∧ ε < c / (2 : ℝ) ^ (k + 1) := by
  have hc : 0 < c := by linarith
  have h1 : 1 < c / (2 * ε) := by
    rw [one_lt_div (by positivity)]
    linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (c / (2 * ε)) (by norm_num : (1 : ℝ) < 2)
  have hrec : ∀ m : ℕ, c / (2 * ε) ≤ (2 : ℝ) ^ m →
      ∃ j : ℕ, c / (2 : ℝ) ^ (j + 2) ≤ ε ∧ ε < c / (2 : ℝ) ^ (j + 1) := by
    intro m
    induction m with
    | zero =>
        intro h0
        simp only [pow_zero] at h0
        linarith
    | succ m ih =>
        intro hm1
        by_cases hm : c / (2 * ε) ≤ (2 : ℝ) ^ m
        · exact ih hm
        · push Not at hm
          refine ⟨m, ?_, ?_⟩
          · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 2))]
            have hk' : c ≤ (2 : ℝ) ^ (m + 1) * (2 * ε) :=
              (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hm1
            calc
              c ≤ (2 : ℝ) ^ (m + 1) * (2 * ε) := hk'
              _ = ε * (2 : ℝ) ^ (m + 2) := by rw [pow_succ]; ring
          · rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))]
            have hm' : (2 : ℝ) ^ m * (2 * ε) < c :=
              (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hm
            calc
              ε * (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * (2 * ε) := by rw [pow_succ]; ring
              _ < c := hm'
  exact hrec k hk.le

private lemma rademacher_finset_massart {α : Type*} {n : ℕ} (hn : 0 < n) (S : Fin n → α)
    (G : Finset (α → ℝ)) (hG : G.Nonempty) {R : ℝ} (hR : 0 ≤ R)
    (hnorm : ∀ g ∈ G, empiricalNorm S g ≤ R) :
    (Fintype.card (Signs n) : ℝ)⁻¹ *
      ∑ σ : Signs n, G.sup' hG (fun g ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * g (S k)) ≤
      (R / Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (G.card : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let Φ : (α → ℝ) → (Fin n → ℝ) := fun g k ↦ g (S k)
  have hΦ_norm : ∀ g ∈ G, ∑ k : Fin n, (Φ g k) ^ 2 ≤ (Real.sqrt (n : ℝ) * R) ^ 2 := by
    intro g hg
    have hgR := hnorm g hg
    rw [empiricalNorm_def] at hgR
    have hsq := Real.sq_sqrt (show 0 ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, (g (S k)) ^ 2 by positivity)
    have hle : (n : ℝ)⁻¹ * ∑ k : Fin n, (g (S k)) ^ 2 ≤ R ^ 2 := by
      rw [← hsq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hgR 2
    calc
      ∑ k : Fin n, (Φ g k) ^ 2 = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, (g (S k)) ^ 2) := by
        simp only [Φ]
        field_simp [hnR.ne']
      _ ≤ (n : ℝ) * R ^ 2 := mul_le_mul_of_nonneg_left hle hnR.le
      _ = (Real.sqrt (n : ℝ) * R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hnR.le]
  have hmass := ProbabilityTheory.expect_sup'_sum_rademacher_le
    (A := G.image Φ) (hA := hG.image Φ) (R := Real.sqrt (n : ℝ) * R)
    (by positivity) fun v hv ↦ by
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hΦ_norm g hg⟩
  have hcard : ((G.image Φ).card : ℝ) ≤ (G.card : ℝ) := by
    exact_mod_cast Finset.card_image_le
  have hsup_eq : ∀ ε : Fin n → ℤˣ,
      (G.image Φ).sup' (hG.image Φ) (fun v ↦ ∑ k : Fin n, ((ε k : ℤ) : ℝ) * v k) =
        (n : ℝ) * G.sup' hG (fun g ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * g (S k)) := by
    intro ε
    rw [Finset.sup'_image]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun g hg ↦ ?_
      simp only [Function.comp_apply]
      have hterm : (∑ k : Fin n, ((ε k : ℤ) : ℝ) * (Φ g k)) =
          (n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * g (S k)) := by
        simp only [Φ]; field_simp [hnR.ne']
      rw [hterm]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun g ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * g (S k)) hg) hnR.le
    · obtain ⟨g₀, hg₀, hmax⟩ := Finset.exists_mem_eq_sup' hG
        (fun g ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * g (S k))
      rw [hmax]
      have hterm : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * g₀ (S k)) =
          ∑ k : Fin n, ((ε k : ℤ) : ℝ) * (Φ g₀ k) := by
        simp only [Φ]; field_simp [hnR.ne']
      rw [hterm]
      exact Finset.le_sup' (fun g ↦ ∑ k : Fin n, ((ε k : ℤ) : ℝ) * (Φ g k)) hg₀
  have hexp_eq :
      (Fintype.card (Signs n) : ℝ)⁻¹ *
        ∑ σ : Signs n, G.sup' hG (fun g ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * g (S k)) =
      (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ,
        (G.image Φ).sup' (hG.image Φ) (fun v ↦ ∑ k : Fin n, ((ε k : ℤ) : ℝ) * v k) := by
    have hbr :
        (𝔼 σ : Signs n, G.sup' hG (fun g ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * g (S k))) =
          𝔼 ε : Fin n → ℤˣ,
            G.sup' hG (fun g ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, ((ε k : ℤ) : ℝ) * g (S k)) :=
      Fintype.expect_equiv (signsEquivUnits n) _ _ fun σ ↦ by
        simp [signsEquivUnits_apply_coe_real]
    simp_rw [hsup_eq, ← Finset.mul_expect]
    rw [← hbr, Fintype.expect_eq_sum_div_card]
    field_simp [hnR.ne']
  rw [hexp_eq]
  have hlog : Real.log ((G.image Φ).card : ℝ) ≤ Real.log (G.card : ℝ) := by
    have hpos : (0 : ℝ) < ((G.image Φ).card : ℝ) := by
      exact_mod_cast (hG.image Φ).card_pos
    exact Real.log_le_log hpos hcard
  calc
    (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ,
        (G.image Φ).sup' (hG.image Φ) (fun v ↦ ∑ k : Fin n, ((ε k : ℤ) : ℝ) * v k)
      ≤ (n : ℝ)⁻¹ * ((Real.sqrt (n : ℝ) * R) * Real.sqrt (2 * Real.log ((G.image Φ).card : ℝ))) :=
          mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hnR.le)
    _ ≤ (n : ℝ)⁻¹ * ((Real.sqrt (n : ℝ) * R) * Real.sqrt (2 * Real.log (G.card : ℝ))) := by
          gcongr
    _ = (R / Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (G.card : ℝ)) := by
          have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR.le
          have hsqne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
          calc
            (n : ℝ)⁻¹ * ((Real.sqrt (n : ℝ) * R) * Real.sqrt (2 * Real.log (G.card : ℝ)))
              = (Real.sqrt (n : ℝ) ^ 2)⁻¹ *
                  ((Real.sqrt (n : ℝ) * R) * Real.sqrt (2 * Real.log (G.card : ℝ))) := by rw [hsqn]
            _ = (R / Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (G.card : ℝ)) := by
                  field_simp [hsqne]

/-! ### 3. Dudley's Entropy Integral Bound -/

/-- **Dudley's entropy integral bound** for one-sided empirical Rademacher complexity over
empirical $L^2(S)$ covering numbers. -/
theorem dudley_entropy_integral_bound
    {α : Type v} {n : ℕ} {ι : Type u} [Nonempty ι] {F : ι → α → ℝ} {S : Fin n → α} {c ε : ℝ}
    (ε_pos : 0 < ε) (h' : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace F S)))
    (m_pos : 0 < n) (cs : ∀ f : ι, empiricalNorm S (F f) ≤ c)
    (ε_le_c_div_2 : ε < c / 2) :
    empiricalRademacherComplexityWithoutAbs n F S ≤
      4 * ε + (12 / Real.sqrt n) *
        (∫ (x : ℝ) in ε..(c / 2), √(Real.log (coveringNumber h' x))) := by
  classical
  let covN : ℝ → ℕ := coveringNumber h'
  have hc_pos : 0 < c := by linarith
  have hcovN_pos : ∀ u : ℝ, 0 < u → 1 ≤ covN u := fun u hu ↦
    coveringNumber_pos_of_nonempty h'
      ⟨toEmpiricalFunctionSpace F S (Classical.arbitrary ι), trivial⟩ hu
  have hcovN_anti : ∀ {a b : ℝ}, 0 < a → a ≤ b → covN b ≤ covN a := fun {a b} ha hab ↦
    coveringNumber_anti h' ha hab
  have hint_pos_sub : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntervalIntegrable (fun u : ℝ ↦ √(Real.log (covN u : ℝ))) volume a b := by
    intro a b ha hab
    refine AntitoneOn.intervalIntegrable ?_
    intro x hx y hy hxy
    rw [Set.uIcc_of_le hab] at hx hy
    apply Real.sqrt_le_sqrt
    apply Real.log_le_log
    · have : (1 : ℝ) ≤ covN y := by exact_mod_cast hcovN_pos y (lt_of_lt_of_le ha hy.1)
      linarith
    · exact_mod_cast hcovN_anti (lt_of_lt_of_le ha hx.1) hxy
  by_cases hε_quarter : c / 4 ≤ ε
  · have hrad_le : empiricalRademacherComplexityWithoutAbs n F S ≤ 4 * ε := by
      rw [empiricalRademacherComplexity_without_abs_def]
      have hsup : ∀ σ : Signs n,
          (⨆ i, (n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * F i (S k)) ≤ 4 * ε := by
        intro σ
        refine Real.iSup_le (fun i ↦ ?_) (by positivity)
        calc
          (n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * F i (S k)
            ≤ |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * F i (S k)| := le_abs_self _
          _ ≤ empiricalNorm S (F i) := abs_rademacher_avg_le_empiricalNorm S (F i) σ
          _ ≤ c := cs i
          _ ≤ 4 * ε := by linarith
      calc
        (Fintype.card (Signs n) : ℝ)⁻¹ *
            ∑ σ : Signs n, ⨆ i, (n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * F i (S k)
          ≤ (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ _σ : Signs n, (4 * ε) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hsup σ)
                (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = 4 * ε := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀]
              simp
    have hint_nonneg :
        0 ≤ ∫ x in ε..(c / 2), √(Real.log (covN x : ℝ)) :=
      intervalIntegral.integral_nonneg ε_le_c_div_2.le fun _ _ ↦ Real.sqrt_nonneg _
    have hcoeff_nonneg : 0 ≤ 12 / Real.sqrt (n : ℝ) := by positivity
    linarith [mul_nonneg hcoeff_nonneg hint_nonneg]
  · push Not at hε_quarter
    obtain ⟨K, hK_low, hK_high⟩ := exists_dyadic_level ε_pos hε_quarter
    let rad : ℕ → ℝ := fun j ↦ c / (2 : ℝ) ^ j
    have hrad_pos : ∀ j : ℕ, 0 < rad j := fun j ↦ by
      dsimp [rad]
      positivity
    obtain ⟨C, hC_card, hC_ne, hC_cov⟩ :
        ∃ C : ℕ → Finset (EmpiricalFunctionSpace F S),
          (∀ j : ℕ, (C j).card = covN (rad j)) ∧
          (∀ j : ℕ, (C j).Nonempty) ∧
          (∀ j : ℕ, ∀ i : ι, ∃ v ∈ C j, dist (toEmpiricalFunctionSpace F S i) v ≤ rad j) := by
      let hcov := fun j : ℕ ↦ exists_minimal_open_cover h' (hrad_pos j)
      refine ⟨fun j ↦ (hcov j).choose, fun j ↦ (hcov j).choose_spec.1, fun j ↦ ?_, fun j i ↦ ?_⟩
      · rw [← Finset.card_pos, (hcov j).choose_spec.1]
        exact Nat.succ_le_iff.mp (hcovN_pos (rad j) (hrad_pos j))
      · obtain ⟨v, hv_mem, hv_ball⟩ := Set.mem_iUnion₂.mp
          ((hcov j).choose_spec.2.2 (mem_univ (toEmpiricalFunctionSpace F S i)))
        exact ⟨v, hv_mem, (Metric.mem_ball.mp hv_ball).le⟩
    have hrad_prev : ∀ j : ℕ, 2 ≤ j → rad (j - 1) = 2 * rad j := by
      intro j hj
      rcases j with _ | m
      · omega
      · simp only [rad, Nat.add_sub_cancel]
        rw [pow_succ']
        ring
    obtain ⟨π, hπ_mem, hπ_dist⟩ :
        ∃ π : ℕ → ι → EmpiricalFunctionSpace F S,
          (∀ j i, π j i ∈ C j) ∧
          (∀ j i, dist (toEmpiricalFunctionSpace F S i) (π j i) ≤ rad j) :=
      ⟨fun j i ↦ (hC_cov j i).choose, fun j i ↦ (hC_cov j i).choose_spec.1,
        fun j i ↦ (hC_cov j i).choose_spec.2⟩
    let φ : (α → ℝ) → Signs n → ℝ := fun g σ ↦
      (n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * g (S k)
    let approxFn : ℕ → ι → α → ℝ := fun M i ↦
      if M = 0 then 0 else empiricalSpaceFunc (π M i)
    let tailFn : ι → α → ℝ := fun i ↦ F i - approxFn K i
    let chainTerm : ℕ → ι → α → ℝ := fun j i ↦
      if j = 1 then empiricalSpaceFunc (π 1 i)
      else empiricalSpaceFunc (π j i) - empiricalSpaceFunc (π (j - 1) i)
    have htele : ∀ i : ι, ∀ σ : Signs n,
        φ (F i) σ = φ (tailFn i) σ + ∑ j ∈ Finset.Icc 1 K, φ (chainTerm j i) σ := by
      intro i σ
      have hchain_sum : ∀ M : ℕ, ∀ k : Fin n,
          (∑ j ∈ Finset.Icc 1 M, chainTerm j i (S k)) = approxFn M i (S k) := by
        intro M k
        induction M with
        | zero => simp [approxFn]
        | succ m ih =>
            have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
            rw [hIcc, Finset.sum_insert hnotmem, ih]
            rcases m with _ | m'
            · simp [chainTerm, approxFn]
            · have hne : m' + 2 ≠ 1 := by omega
              have hne1 : m' + 1 ≠ 0 := by omega
              have hne2 : m' + 2 ≠ 0 := by omega
              have hsub : m' + 2 - 1 = m' + 1 := by omega
              simp only [chainTerm, approxFn, hne, hne1, hne2, hsub, ↓reduceIte, Pi.sub_apply]
              ring
      have hsum_k : ∀ k : Fin n,
          F i (S k) = tailFn i (S k) + ∑ j ∈ Finset.Icc 1 K, chainTerm j i (S k) := by
        intro k
        rw [hchain_sum K k]
        simp only [tailFn, Pi.sub_apply]
        ring
      simp only [φ]
      have hlin :
          (∑ k : Fin n, ((σ k : ℤ) : ℝ) * F i (S k)) =
            (∑ k : Fin n, ((σ k : ℤ) : ℝ) * tailFn i (S k)) +
              ∑ j ∈ Finset.Icc 1 K, ∑ k : Fin n, ((σ k : ℤ) : ℝ) * chainTerm j i (S k) := by
        simp_rw [hsum_k, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hlin, mul_add]
      congr 1
      exact Finset.mul_sum _ _ _
    have htail_bound : ∀ i : ι, ∀ σ : Signs n, φ (tailFn i) σ ≤ 4 * ε := by
      intro i σ
      have hnorm_tail : empiricalNorm S (tailFn i) ≤ 4 * ε := by
        rcases K with _ | m
        · have hc4 : c ≤ 4 * ε := by
            have h0 : c / (2 : ℝ) ^ (0 + 2) ≤ ε := hK_low
            norm_num at h0
            linarith
          have hzero : tailFn i = F i := by simp [tailFn, approxFn]
          rw [hzero]
          exact (cs i).trans hc4
        · have hdist : empiricalNorm S (tailFn i) ≤ rad (m + 1) := by
            have htf : tailFn i = F i - empiricalSpaceFunc (π (m + 1) i) := by
              simp [tailFn, approxFn]
            rw [htf, ← empiricalDist_def]
            have heq : empiricalDist S (F i) (empiricalSpaceFunc (π (m + 1) i)) =
                dist (toEmpiricalFunctionSpace F S i) (π (m + 1) i) := by
              change _ = dist (empiricalEvalVec S (F i)) (π (m + 1) i).1
              rw [← empiricalEvalVec_empiricalSpaceFunc (π (m + 1) i), dist_empiricalEvalVec]
            rw [heq]
            exact hπ_dist (m + 1) i
          have hrad4 : rad (m + 1) ≤ 4 * ε := by
            have hm : c / (2 : ℝ) ^ (m + 1 + 2) ≤ ε := hK_low
            have h2 : rad (m + 1) = 4 * (c / (2 : ℝ) ^ (m + 1 + 2)) := by
              dsimp [rad]
              rw [pow_add]
              ring
            linarith
          exact hdist.trans hrad4
      calc
        φ (tailFn i) σ ≤ |φ (tailFn i) σ| := le_abs_self _
        _ ≤ empiricalNorm S (tailFn i) := abs_rademacher_avg_le_empiricalNorm S (tailFn i) σ
        _ ≤ 4 * ε := hnorm_tail
    let G₁ : Finset (α → ℝ) := (C 1).image empiricalSpaceFunc
    have hG₁_ne : G₁.Nonempty := (hC_ne 1).image _
    have hG₁_norm : ∀ g ∈ G₁, empiricalNorm S g ≤ c := by
      intro g hg
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hg
      exact cs v.2.choose
    have hroot_mass := rademacher_finset_massart m_pos S G₁ hG₁_ne hc_pos.le hG₁_norm
    have hG₁_card : (G₁.card : ℝ) ≤ (covN (rad 1) : ℝ) := by
      rw [← hC_card 1]
      exact_mod_cast Finset.card_image_le
    have hroot_exp :
        (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (chainTerm 1 i) σ ≤
          (12 / Real.sqrt (n : ℝ)) * ∫ x in (rad 2)..(rad 1), √(Real.log (covN x : ℝ)) := by
      have hsup_le : ∀ σ : Signs n,
          (⨆ i, φ (chainTerm 1 i) σ) ≤ G₁.sup' hG₁_ne (fun g ↦ φ g σ) := fun σ ↦
        ciSup_le fun i ↦ by
          have hc1 : chainTerm 1 i = empiricalSpaceFunc (π 1 i) := by simp [chainTerm]
          rw [hc1]
          exact Finset.le_sup' (fun g ↦ φ g σ)
            ((Finset.mem_image (f := empiricalSpaceFunc)).mpr ⟨π 1 i, hπ_mem 1 i, rfl⟩)
      have havg_le :
          (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (chainTerm 1 i) σ ≤
            (c / Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (G₁.card : ℝ)) :=
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hsup_le σ)
          (inv_nonneg.mpr (Nat.cast_nonneg _))).trans hroot_mass
      have hlog1 : Real.log (G₁.card : ℝ) ≤ Real.log (covN (rad 1) : ℝ) := by
        have hpos : (0 : ℝ) < (G₁.card : ℝ) := by exact_mod_cast hG₁_ne.card_pos
        exact Real.log_le_log hpos hG₁_card
      have hlog_nn : 0 ≤ Real.log (covN (rad 1) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hcovN_pos (rad 1) (hrad_pos 1))
      have hsqrt2 : Real.sqrt (2 * Real.log (covN (rad 1) : ℝ)) ≤
          3 * Real.sqrt (Real.log (covN (rad 1) : ℝ)) := by
        rw [Real.sqrt_mul (by norm_num)]
        have h2 : Real.sqrt 2 ≤ 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
          exact Real.sqrt_le_sqrt (by norm_num)
        exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      have hint1 :
          (rad 1 - rad 2) * √(Real.log (covN (rad 1) : ℝ)) ≤
            ∫ x in (rad 2)..(rad 1), √(Real.log (covN x : ℝ)) := by
        have hrad21 : rad 2 ≤ rad 1 := by
          dsimp [rad]
          gcongr <;> norm_num
        rw [← smul_eq_mul, ← intervalIntegral.integral_const]
        refine intervalIntegral.integral_mono_on hrad21
          intervalIntegrable_const (hint_pos_sub (hrad_pos 2) hrad21) fun x hx ↦ ?_
        apply Real.sqrt_le_sqrt
        apply Real.log_le_log
        · have : (1 : ℝ) ≤ covN (rad 1) := by exact_mod_cast hcovN_pos (rad 1) (hrad_pos 1)
          linarith
        · exact_mod_cast hcovN_anti (lt_of_lt_of_le (hrad_pos 2) hx.1) hx.2
      have hrad_diff1 : (12 / Real.sqrt (n : ℝ)) * (rad 1 - rad 2) = 3 * c / Real.sqrt (n : ℝ) := by
        dsimp [rad]
        ring
      calc
        (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (chainTerm 1 i) σ
          ≤ (c / Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (G₁.card : ℝ)) := havg_le
        _ ≤ (c / Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (covN (rad 1) : ℝ)) := by gcongr
        _ ≤ (c / Real.sqrt (n : ℝ)) * (3 * Real.sqrt (Real.log (covN (rad 1) : ℝ))) := by gcongr
        _ = ((12 / Real.sqrt (n : ℝ)) * (rad 1 - rad 2)) * √(Real.log (covN (rad 1) : ℝ)) := by
            rw [hrad_diff1]
            ring
        _ = (12 / Real.sqrt (n : ℝ)) * ((rad 1 - rad 2) * √(Real.log (covN (rad 1) : ℝ))) := by ring
        _ ≤ (12 / Real.sqrt (n : ℝ)) * ∫ x in (rad 2)..(rad 1), √(Real.log (covN x : ℝ)) :=
            mul_le_mul_of_nonneg_left hint1 (by positivity)
    have hstep_exp : ∀ j : ℕ, 2 ≤ j →
        (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (chainTerm j i) σ ≤
          (12 / Real.sqrt (n : ℝ)) *
            ∫ x in (rad (j + 1))..(rad j), √(Real.log (covN x : ℝ)) := by
      intro j hj
      have hj1 : j ≠ 1 := by omega
      have hchain_eq : ∀ i, chainTerm j i =
          empiricalSpaceFunc (π j i) - empiricalSpaceFunc (π (j - 1) i) := fun i ↦ by
        simp [chainTerm, hj1]
      have hprev := hrad_prev j hj
      have hpair_dist : ∀ i : ι, dist (π j i) (π (j - 1) i) ≤ 3 * rad j := by
        intro i
        calc
          dist (π j i) (π (j - 1) i)
            ≤ dist (π j i) (toEmpiricalFunctionSpace F S i) +
                dist (toEmpiricalFunctionSpace F S i) (π (j - 1) i) := dist_triangle _ _ _
          _ ≤ rad j + rad (j - 1) := by
              rw [dist_comm (π j i)]
              exact add_le_add (hπ_dist j i) (hπ_dist (j - 1) i)
          _ = 3 * rad j := by linarith
      obtain ⟨Gj, hGj_ne, hGj_norm, hGj_card, hGj_mem⟩ :
          ∃ Gj : Finset (α → ℝ),
            Gj.Nonempty ∧
            (∀ g ∈ Gj, empiricalNorm S g ≤ 3 * rad j) ∧
            ((Gj.card : ℝ) ≤ ((covN (rad j) : ℝ)) ^ 2) ∧
            (∀ i : ι, chainTerm j i ∈ Gj) := by
        let Pj := ((C j) ×ˢ (C (j - 1))).filter (fun p ↦ dist p.1 p.2 ≤ 3 * rad j)
        have hPj_mem : ∀ i : ι, (π j i, π (j - 1) i) ∈ Pj := fun i ↦
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hπ_mem j i, hπ_mem (j - 1) i⟩, hpair_dist i⟩
        let Gj₀ : Finset (α → ℝ) :=
          Pj.image (fun p ↦ empiricalSpaceFunc p.1 - empiricalSpaceFunc p.2)
        have hGj₀_mem : ∀ i : ι, chainTerm j i ∈ Gj₀ := fun i ↦
          (Finset.mem_image (f := fun p ↦ empiricalSpaceFunc p.1 - empiricalSpaceFunc p.2)).mpr
            ⟨_, hPj_mem i, (hchain_eq i).symm⟩
        have hGj₀_ne : Gj₀.Nonempty := ⟨chainTerm j (Classical.arbitrary ι),
          hGj₀_mem (Classical.arbitrary ι)⟩
        have hGj₀_norm : ∀ g ∈ Gj₀, empiricalNorm S g ≤ 3 * rad j := by
          intro g hg
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
          rw [← empiricalDist_def, ← dist_eq_empiricalDist_empiricalSpaceFunc]
          exact (Finset.mem_filter.mp hp).2
        have hGj₀_card : (Gj₀.card : ℝ) ≤ ((covN (rad j) : ℝ)) ^ 2 := by
          have h1 : Gj₀.card ≤ Pj.card := Finset.card_image_le
          have h2 : Pj.card ≤ ((C j) ×ˢ (C (j - 1))).card := Finset.card_filter_le _ _
          have h3 : ((C j) ×ˢ (C (j - 1))).card = (C j).card * (C (j - 1)).card :=
            Finset.card_product _ _
          have h4 : (C (j - 1)).card ≤ (C j).card := by
            rw [hC_card (j - 1), hC_card j]
            exact hcovN_anti (hrad_pos j) (by linarith [hrad_pos j])
          have h5 : Gj₀.card ≤ (covN (rad j)) ^ 2 := by
            rw [← hC_card j, sq]
            exact h1.trans (h2.trans (h3.trans_le
              ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ h4))))
          exact_mod_cast h5
        exact ⟨Gj₀, hGj₀_ne, hGj₀_norm, hGj₀_card, hGj₀_mem⟩
      have hGj_mass := rademacher_finset_massart m_pos S Gj hGj_ne (by positivity) hGj_norm
      have hsup_le : ∀ σ : Signs n,
          (⨆ i, φ (chainTerm j i) σ) ≤ Gj.sup' hGj_ne (fun g ↦ φ g σ) := fun σ ↦
        ciSup_le fun i ↦ Finset.le_sup' (fun g ↦ φ g σ) (hGj_mem i)
      have havg_le :
          (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (chainTerm j i) σ ≤
            (3 * rad j / Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (Gj.card : ℝ)) :=
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hsup_le σ)
          (inv_nonneg.mpr (Nat.cast_nonneg _))).trans hGj_mass
      have hlogj : Real.log (Gj.card : ℝ) ≤ Real.log (((covN (rad j) : ℝ)) ^ 2) := by
        have hpos : (0 : ℝ) < (Gj.card : ℝ) := by exact_mod_cast hGj_ne.card_pos
        exact Real.log_le_log hpos hGj_card
      have hlog_sq : Real.log (((covN (rad j) : ℝ)) ^ 2) = 2 * Real.log (covN (rad j) : ℝ) :=
        Real.log_pow (covN (rad j) : ℝ) 2
      have hlog_nn : 0 ≤ Real.log (covN (rad j) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hcovN_pos (rad j) (hrad_pos j))
      have hsqrt4 : Real.sqrt (2 * (2 * Real.log (covN (rad j) : ℝ))) =
          2 * Real.sqrt (Real.log (covN (rad j) : ℝ)) := by
        rw [show 2 * (2 * Real.log (covN (rad j) : ℝ)) =
            2 ^ 2 * Real.log (covN (rad j) : ℝ) by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      have hintj :
          (rad j - rad (j + 1)) * √(Real.log (covN (rad j) : ℝ)) ≤
            ∫ x in (rad (j + 1))..(rad j), √(Real.log (covN x : ℝ)) := by
        have hrad_step : rad (j + 1) ≤ rad j := by
          dsimp [rad]
          gcongr <;> norm_num
        rw [← smul_eq_mul, ← intervalIntegral.integral_const]
        refine intervalIntegral.integral_mono_on hrad_step
          intervalIntegrable_const (hint_pos_sub (hrad_pos (j + 1)) hrad_step) fun x hx ↦ ?_
        apply Real.sqrt_le_sqrt
        apply Real.log_le_log
        · have : (1 : ℝ) ≤ covN (rad j) := by exact_mod_cast hcovN_pos (rad j) (hrad_pos j)
          linarith
        · exact_mod_cast hcovN_anti (lt_of_lt_of_le (hrad_pos (j + 1)) hx.1) hx.2
      have hrad_diffj : (12 / Real.sqrt (n : ℝ)) * (rad j - rad (j + 1)) =
          6 * rad j / Real.sqrt (n : ℝ) := by
        dsimp [rad]
        rw [pow_succ']
        ring
      calc
        (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (chainTerm j i) σ
          ≤ (3 * rad j / Real.sqrt (n : ℝ)) * Real.sqrt (2 * Real.log (Gj.card : ℝ)) := havg_le
        _ ≤ (3 * rad j / Real.sqrt (n : ℝ)) *
              Real.sqrt (2 * (2 * Real.log (covN (rad j) : ℝ))) := by
            rw [← hlog_sq]
            gcongr
        _ = (3 * rad j / Real.sqrt (n : ℝ)) * (2 * Real.sqrt (Real.log (covN (rad j) : ℝ))) := by
            rw [hsqrt4]
        _ = ((12 / Real.sqrt (n : ℝ)) * (rad j - rad (j + 1))) *
              √(Real.log (covN (rad j) : ℝ)) := by
            rw [hrad_diffj]
            ring
        _ = (12 / Real.sqrt (n : ℝ)) *
              ((rad j - rad (j + 1)) * √(Real.log (covN (rad j) : ℝ))) := by ring
        _ ≤ (12 / Real.sqrt (n : ℝ)) *
              ∫ x in (rad (j + 1))..(rad j), √(Real.log (covN x : ℝ)) :=
            mul_le_mul_of_nonneg_left hintj (by positivity)
    have hchain_exp : ∀ j ∈ Finset.Icc 1 K,
        (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (chainTerm j i) σ ≤
          (12 / Real.sqrt (n : ℝ)) *
            ∫ x in (rad (j + 1))..(rad j), √(Real.log (covN x : ℝ)) := by
      intro j hj
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).1 with rfl | hj2
      · exact hroot_exp
      · exact hstep_exp j hj2
    have hchain_bdd : ∀ j ∈ Finset.Icc 1 K, ∀ σ : Signs n,
        BddAbove (Set.range fun i' ↦ φ (chainTerm j i') σ) := by
      intro j hj σ
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).1 with rfl | hj2
      · refine ⟨c, forall_mem_range.mpr fun i' ↦ ?_⟩
        have hc1 : chainTerm 1 i' = empiricalSpaceFunc (π 1 i') := by simp [chainTerm]
        rw [hc1]
        exact (le_abs_self _).trans ((abs_rademacher_avg_le_empiricalNorm S _ σ).trans
          (hG₁_norm _ (Finset.mem_image.mpr ⟨π 1 i', hπ_mem 1 i', rfl⟩)))
      · have hj1 : j ≠ 1 := by omega
        refine ⟨3 * rad j, forall_mem_range.mpr fun i' ↦ ?_⟩
        have hce : chainTerm j i' =
            empiricalSpaceFunc (π j i') - empiricalSpaceFunc (π (j - 1) i') := by
          simp [chainTerm, hj1]
        rw [hce]
        refine (le_abs_self _).trans ((abs_rademacher_avg_le_empiricalNorm S _ σ).trans ?_)
        rw [← empiricalDist_def, ← dist_eq_empiricalDist_empiricalSpaceFunc]
        have hprev := hrad_prev j hj2
        calc
          dist (π j i') (π (j - 1) i')
            ≤ dist (π j i') (toEmpiricalFunctionSpace F S i') +
                dist (toEmpiricalFunctionSpace F S i') (π (j - 1) i') := dist_triangle _ _ _
          _ ≤ rad j + rad (j - 1) := by
              rw [dist_comm (π j i')]
              exact add_le_add (hπ_dist j i') (hπ_dist (j - 1) i')
          _ = 3 * rad j := by linarith
    have hsup_split : ∀ σ : Signs n,
        (⨆ i, φ (F i) σ) ≤
          (⨆ i, φ (tailFn i) σ) + ∑ j ∈ Finset.Icc 1 K, ⨆ i, φ (chainTerm j i) σ := by
      intro σ
      refine ciSup_le fun i ↦ ?_
      rw [htele i σ]
      have htail_le : φ (tailFn i) σ ≤ ⨆ i', φ (tailFn i') σ :=
        le_ciSup ⟨4 * ε, forall_mem_range.mpr fun i' ↦ htail_bound i' σ⟩ i
      have hchain_le :
          (∑ j ∈ Finset.Icc 1 K, φ (chainTerm j i) σ) ≤
            ∑ j ∈ Finset.Icc 1 K, ⨆ i', φ (chainTerm j i') σ :=
        Finset.sum_le_sum fun j hj ↦ le_ciSup (hchain_bdd j hj σ) i
      linarith
    have htail_avg :
        (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (tailFn i) σ ≤ 4 * ε := by
      calc
        (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (tailFn i) σ
          ≤ (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ _σ : Signs n, (4 * ε) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun σ _ ↦ ciSup_le fun i ↦ htail_bound i σ)
                (inv_nonneg.mpr (Nat.cast_nonneg _))
        _ = 4 * ε := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀]
              simp
    have hint_sum :
        (∑ j ∈ Finset.Icc 1 K,
          ∫ x in (rad (j + 1))..(rad j), √(Real.log (covN x : ℝ))) ≤
          ∫ x in ε..(c / 2), √(Real.log (covN x : ℝ)) := by
      have hadj : ∀ M : ℕ,
          (∑ j ∈ Finset.Icc 1 M,
            ∫ x in (rad (j + 1))..(rad j), √(Real.log (covN x : ℝ))) =
            ∫ x in (rad (M + 1))..(rad 1), √(Real.log (covN x : ℝ)) := by
        intro M
        induction M with
        | zero => simp
        | succ m ih =>
            have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x
              simp only [Finset.mem_Icc, Finset.mem_insert]
              omega
            have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
            rw [hIcc, Finset.sum_insert hnotmem, ih]
            have hrad_le1 : rad (m + 2) ≤ rad (m + 1) := by
              dsimp [rad]
              gcongr
              · norm_num
              · omega
            have hrad_le2 : rad (m + 1) ≤ rad 1 := by
              dsimp [rad]
              gcongr
              · norm_num
              · omega
            exact intervalIntegral.integral_add_adjacent_intervals
              (hint_pos_sub (hrad_pos (m + 2)) hrad_le1)
              (hint_pos_sub (hrad_pos (m + 1)) hrad_le2)
      rw [hadj K]
      have hrad1_eq : rad 1 = c / 2 := by simp [rad]
      rw [hrad1_eq]
      have hradK1_le : rad (K + 1) ≤ c / 2 := by
        have h1 : rad (K + 1) ≤ rad 1 := by
          dsimp [rad]
          gcongr
          · norm_num
          · omega
        linarith
      have hsub_int := intervalIntegral.integral_add_adjacent_intervals
        (hint_pos_sub ε_pos hK_high.le)
        (hint_pos_sub (hrad_pos (K + 1)) hradK1_le)
      have hnonneg_low :
          0 ≤ ∫ x in ε..(rad (K + 1)), √(Real.log (covN x : ℝ)) :=
        intervalIntegral.integral_nonneg hK_high.le fun _ _ ↦ Real.sqrt_nonneg _
      calc
        (∫ x in (rad (K + 1))..(c / 2), √(Real.log (covN x : ℝ)))
          = 0 + ∫ x in (rad (K + 1))..(c / 2), √(Real.log (covN x : ℝ)) := (zero_add _).symm
        _ ≤ (∫ x in ε..(rad (K + 1)), √(Real.log (covN x : ℝ))) +
              ∫ x in (rad (K + 1))..(c / 2), √(Real.log (covN x : ℝ)) :=
            add_le_add_left hnonneg_low _
        _ = ∫ x in ε..(c / 2), √(Real.log (covN x : ℝ)) := hsub_int
    rw [empiricalRademacherComplexity_without_abs_def]
    have hmain_sum :
        (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (F i) σ ≤
          ((Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (tailFn i) σ) +
            ∑ j ∈ Finset.Icc 1 K,
              (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (chainTerm j i) σ := by
      have h1 :
          (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (F i) σ ≤
            (Fintype.card (Signs n) : ℝ)⁻¹ *
              ∑ σ : Signs n,
                ((⨆ i, φ (tailFn i) σ) + ∑ j ∈ Finset.Icc 1 K, ⨆ i, φ (chainTerm j i) σ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hsup_split σ)
          (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (Signs n))))
      simp_rw [Finset.sum_add_distrib] at h1
      rw [Finset.sum_comm] at h1
      rw [mul_add] at h1
      simpa only [Finset.mul_sum] using h1
    calc
      (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (F i) σ
        ≤ ((Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (tailFn i) σ) +
            ∑ j ∈ Finset.Icc 1 K,
              (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ (chainTerm j i) σ :=
          hmain_sum
      _ ≤ 4 * ε +
            ∑ j ∈ Finset.Icc 1 K,
              (12 / Real.sqrt (n : ℝ)) *
                ∫ x in (rad (j + 1))..(rad j), √(Real.log (covN x : ℝ)) :=
          add_le_add htail_avg (Finset.sum_le_sum fun j hj ↦ hchain_exp j hj)
      _ = 4 * ε +
            (12 / Real.sqrt (n : ℝ)) *
              ∑ j ∈ Finset.Icc 1 K,
                ∫ x in (rad (j + 1))..(rad j), √(Real.log (covN x : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * ε +
            (12 / Real.sqrt (n : ℝ)) *
              ∫ x in ε..(c / 2), √(Real.log (covN x : ℝ)) := by
          gcongr

/-- Two-sided Dudley entropy integral bound for `empiricalRademacherComplexity n F S` when the
function class contains the zero function. -/
theorem dudley_entropy_integral_bound_abs
    {α : Type v} {n : ℕ} {ι : Type u} [Nonempty ι] {F : ι → α → ℝ} {S : Fin n → α} {c ε : ℝ}
    (h0 : ∃ i₀ : ι, F i₀ = 0)
    (ε_pos : 0 < ε) (h' : TotallyBounded (Set.univ : Set (EmpiricalFunctionSpace F S)))
    (m_pos : 0 < n) (cs : ∀ f : ι, empiricalNorm S (F f) ≤ c)
    (ε_le_c_div_2 : ε < c / 2) :
    empiricalRademacherComplexity n F S ≤
      2 * (4 * ε + (12 / Real.sqrt n) *
        (∫ (x : ℝ) in ε..(c / 2), √(Real.log (coveringNumber h' x)))) := by
  obtain ⟨i₀, hi₀⟩ := h0
  let φ : ι → Signs n → ℝ := fun i σ ↦
    (n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * F i (S k)
  let flipAll : Signs n ≃ Signs n :=
    { toFun := fun σ k ↦ ⟨-(σ k : ℤ), by
        have hs := (σ k).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        omega⟩
      invFun := fun σ k ↦ ⟨-(σ k : ℤ), by
        have hs := (σ k).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        omega⟩
      left_inv := fun σ ↦ by ext k; simp
      right_inv := fun σ ↦ by ext k; simp }
  have hflip_val : ∀ (σ : Signs n) (i : ι), φ i (flipAll σ) = -φ i σ := by
    intro σ i
    simp [φ, flipAll, Finset.sum_neg_distrib]
  have hbdd_φ : ∀ (σ : Signs n), BddAbove (Set.range fun i ↦ φ i σ) := fun σ ↦
    ⟨c, forall_mem_range.mpr fun i ↦
      (le_abs_self _).trans ((abs_rademacher_avg_le_empiricalNorm S (F i) σ).trans (cs i))⟩
  have hnonneg_sup : ∀ (σ : Signs n), 0 ≤ ⨆ i, φ i σ := by
    intro σ
    have h0_val : φ i₀ σ = 0 := by simp [φ, hi₀]
    rw [← h0_val]
    exact le_ciSup (hbdd_φ σ) i₀
  have hsup_abs : ∀ (σ : Signs n),
      (⨆ i, |φ i σ|) ≤ (⨆ i, φ i σ) + (⨆ i, φ i (flipAll σ)) := by
    intro σ
    refine ciSup_le fun i ↦ ?_
    rcases le_total 0 (φ i σ) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      linarith [le_ciSup (hbdd_φ σ) i, hnonneg_sup (flipAll σ)]
    · rw [abs_of_nonpos hneg, ← hflip_val σ i]
      linarith [le_ciSup (hbdd_φ (flipAll σ)) i, hnonneg_sup σ]
  have htwo : empiricalRademacherComplexity n F S ≤
      2 * empiricalRademacherComplexityWithoutAbs n F S := by
    rw [empiricalRademacherComplexity_def, empiricalRademacherComplexity_without_abs_def]
    have hsum_flip :
        (∑ σ : Signs n, ⨆ i, φ i (flipAll σ)) = ∑ σ : Signs n, ⨆ i, φ i σ :=
      Equiv.sum_comp flipAll (fun σ : Signs n ↦ ⨆ i, φ i σ)
    calc
      (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, |φ i σ|
        ≤ (Fintype.card (Signs n) : ℝ)⁻¹ *
            ∑ σ : Signs n, ((⨆ i, φ i σ) + (⨆ i, φ i (flipAll σ))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hsup_abs σ)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 2 * ((Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ : Signs n, ⨆ i, φ i σ) := by
            rw [Finset.sum_add_distrib, hsum_flip]
            ring
  exact htwo.trans (mul_le_mul_of_nonneg_left
    (dudley_entropy_integral_bound ε_pos h' m_pos cs ε_le_c_div_2) (by norm_num))

end Papers.arxiv_2503_19605
