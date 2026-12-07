module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Getter, "Digital implementations of
   deep feature extractors are intrinsically informative", arXiv:2502.15004 (v3),
   https://arxiv.org/abs/2502.15004, DOI: https://doi.org/10.1109/SampTA64769.2025.11133552.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15004.LCAScattering
public import Papers.arxiv_2502_15004.LCAAuxiliaryFilter
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count

/-!
# General LCA Group Scattering Energy Decay (Theorem III.4 and Appendix D)

Formalizes Section III.B (Theorem III.4) and Appendix D of Max Getter, *"Digital implementations
of deep feature extractors are intrinsically informative"* (`arXiv:2502.15004v3`), plus concrete
intended-domain non-vacuity witnesses on $G_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$
and $G_4 = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise InnerProductSpace BigOperators

namespace Papers.arxiv_2502_15004

universe u v

/-- $A \subseteq \widehat{G}$ is covered by $\le n$ translates of $U$ (Theorem III.4). -/
def IsCoveredByTranslates {G : Type u} [CommGroup G] [TopologicalSpace G]
    (A U : Set (PontryaginDual G)) (n : ℕ) : Prop :=
  ∃ F : Finset (PontryaginDual G), F.card ≤ n ∧ A ⊆ ⋃ ξ ∈ F, (fun η ↦ ξ * η) '' U

namespace IsCoveredByTranslates

variable {G : Type u} [CommGroup G] [TopologicalSpace G]

theorem mono {A U : Set (PontryaginDual G)} {m n : ℕ}
    (h : IsCoveredByTranslates A U m) (hmn : m ≤ n) : IsCoveredByTranslates A U n :=
  let ⟨F, hF, hcov⟩ := h; ⟨F, hF.trans hmn, hcov⟩

theorem empty_left (U : Set (PontryaginDual G)) (n : ℕ) :
    IsCoveredByTranslates (∅ : Set (PontryaginDual G)) U n :=
  ⟨∅, Nat.zero_le n, empty_subset _⟩

theorem eq_empty_of_zero {A U : Set (PontryaginDual G)} (h : IsCoveredByTranslates A U 0) :
    A = ∅ := by
  rcases h with ⟨F, hF, hcov⟩
  rw [Nat.le_zero, Finset.card_eq_zero] at hF
  simpa [hF] using hcov

end IsCoveredByTranslates

/-- Extended floor $\lfloor x \rfloor \in \mathbb{N}_\infty$ of $x \in [0, \infty]$:
equals $\infty$ when $x = \infty$ and $\lfloor x.\mathrm{toReal} \rfloor$ otherwise. -/
def ennrealFloor (x : ℝ≥0∞) : ℕ∞ :=
  if x = ∞ then ⊤ else (Nat.floor x.toReal : ℕ∞)

@[simp] theorem ennrealFloor_top : ennrealFloor ∞ = ⊤ := by simp [ennrealFloor]

theorem ennrealFloor_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ∞) :
    ennrealFloor x = (Nat.floor x.toReal : ℕ∞) := by simp [ennrealFloor, hx]

theorem ennrealFloor_mono : Monotone ennrealFloor := by
  intro a b hab
  by_cases hb : b = ∞
  · rw [hb, ennrealFloor_top]; exact le_top
  · have ha : a ≠ ∞ := (hab.trans_lt (lt_top_iff_ne_top.mpr hb)).ne
    rw [ennrealFloor_of_ne_top ha, ennrealFloor_of_ne_top hb]
    exact WithTop.coe_le_coe.mpr (Nat.floor_mono (ENNReal.toReal_mono hb hab))

/-- On discrete $G$, every symmetric open neighborhood $\Gamma$ of $1$ is precompact. -/
theorem IsSymmetricOpenNhds.isPrecompact_of_discreteTopology {G : Type u} [CommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] {Γ : Set (PontryaginDual G)}
    (hΓ : IsSymmetricOpenNhds Γ) : IsPrecompactSymmetricOpenNhds Γ :=
  ⟨hΓ, isClosed_closure.isCompact⟩

namespace LCAFilterBank

alias IsCoveredByTranslates := Papers.arxiv_2502_15004.IsCoveredByTranslates

/-! ### Section 1: Existence of $\Gamma$ and Covering Number $\mathcal{N}(\Psi, \Gamma^2)$ -/

section BasicCovering

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]
  {μG : Measure G} {ι : Type v} [Countable ι]

/-- Existence of symmetric open $\Gamma$ with $\Gamma^8 \subseteq \Gamma_\Psi$ (Theorem III.4). -/
theorem exists_isSymmetricOpenNhds_pow_eight_subset_frequencyGap
    [IsTopologicalGroup G] [LocallyCompactSpace G] {B : LCAFilterBank μG ι}
    (hGap : B.HasFrequencyGapNeighborhood) :
    ∃ Γ : Set (PontryaginDual G), IsSymmetricOpenNhds Γ ∧ Γ ^ 8 ⊆ B.frequencyGap :=
  exists_isSymmetricOpenNhds_pow_eight_subset hGap

/-- Existence of precompact symmetric open $\Gamma$ with $\Gamma^8 \subseteq \Gamma_\Psi$. -/
theorem exists_isPrecompactSymmetricOpenNhds_pow_eight_subset_frequencyGap
    [IsTopologicalGroup G] [LocallyCompactSpace G] {B : LCAFilterBank μG ι}
    (hGap : B.HasFrequencyGapNeighborhood) :
    ∃ Γ : Set (PontryaginDual G), IsPrecompactSymmetricOpenNhds Γ ∧ Γ ^ 8 ⊆ B.frequencyGap :=
  exists_isPrecompactSymmetricOpenNhds_pow_eight_subset hGap

/-- Covering number $\mathcal{N}(\Psi, U) \in \mathbb{N}_\infty$ of $\Psi$ by $U$ (Thm III.4). -/
def coveringNumber (B : LCAFilterBank μG ι) (U : Set (PontryaginDual G)) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ n : ℕ, m = (n : ℕ∞) ∧ ∀ i : ι,
    IsCoveredByTranslates (Function.support (B.ψHat i)) U n}

/-- Bound $\mathcal{N}(\Psi, U) \le n$ when every filter support is $n$-covered. -/
theorem coveringNumber_le_of_forall_isCoveredByTranslates (B : LCAFilterBank μG ι)
    (U : Set (PontryaginDual G)) {n : ℕ}
    (h : ∀ i : ι, IsCoveredByTranslates (Function.support (B.ψHat i)) U n) :
    B.coveringNumber U ≤ (n : ℕ∞) := sInf_le ⟨n, rfl, h⟩

/-- $\mathcal{N}(\Psi, U) = \infty$ iff no $n \in \mathbb{N}$ covers all supports. -/
theorem coveringNumber_eq_top_iff (B : LCAFilterBank μG ι) (U : Set (PontryaginDual G)) :
    B.coveringNumber U = ⊤ ↔
      ¬ ∃ n : ℕ, ∀ i : ι, IsCoveredByTranslates (Function.support (B.ψHat i)) U n := by
  rw [coveringNumber, sInf_eq_top]; constructor
  · rintro h ⟨n, hn⟩; exact WithTop.coe_ne_top (h (n : ℕ∞) ⟨n, rfl, hn⟩)
  · rintro h _ ⟨n, rfl, hn⟩; exact (h ⟨n, hn⟩).elim

/-- When $\mathcal{N}(\Psi, U) \ne \infty$, it is attained at some $n \in \mathbb{N}$. -/
theorem exists_nat_coveringNumber_eq_of_ne_top (B : LCAFilterBank μG ι)
    (U : Set (PontryaginDual G)) (h : B.coveringNumber U ≠ ⊤) :
    ∃ n : ℕ, B.coveringNumber U = (n : ℕ∞) ∧
      ∀ i : ι, IsCoveredByTranslates (Function.support (B.ψHat i)) U n := by
  classical
  have hne : ∃ n : ℕ, ∀ i : ι, IsCoveredByTranslates (Function.support (B.ψHat i)) U n := by
    by_contra hnot; exact h ((B.coveringNumber_eq_top_iff U).mpr hnot)
  refine ⟨Nat.find hne, le_antisymm (B.coveringNumber_le_of_forall_isCoveredByTranslates U
    (Nat.find_spec hne)) (le_sInf ?_), Nat.find_spec hne⟩
  rintro _ ⟨m, rfl, hm⟩; exact Nat.cast_le.mpr (Nat.find_min' hne hm)

/-- If $\mathcal{N}(\Psi, U) = n$, each support is covered by $\le n$ translates of $U$. -/
theorem forall_isCoveredByTranslates_of_coveringNumber_eq_coe (B : LCAFilterBank μG ι)
    (U : Set (PontryaginDual G)) {n : ℕ} (hn : B.coveringNumber U = (n : ℕ∞)) :
    ∀ i : ι, IsCoveredByTranslates (Function.support (B.ψHat i)) U n := by
  obtain ⟨m, hm, hcov⟩ := B.exists_nat_coveringNumber_eq_of_ne_top U (hn ▸ WithTop.coe_ne_top)
  cases WithTop.coe_inj.mp (hm.symm.trans hn); exact hcov

/-- If $\mathrm{supp}(\widehat{\psi}_i) \ne \emptyset$, then $\mathcal{N}(\Psi, U) \ne 0$. -/
theorem coveringNumber_ne_zero_of_support_nonempty (B : LCAFilterBank μG ι)
    (U : Set (PontryaginDual G)) {i : ι} (hi : (Function.support (B.ψHat i)).Nonempty) :
    B.coveringNumber U ≠ 0 := fun h0 ↦ hi.ne_empty
  (B.forall_isCoveredByTranslates_of_coveringNumber_eq_coe U (n := 0) h0 i).eq_empty_of_zero

end BasicCovering

/-! ### Section 2: Decay Factor, Ruzsa Bound Eq. (10), Appendix D, and Theorem III.4 -/

section GeneralLCADecay

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
  {μG : Measure G} [μG.IsHaarMeasure] [μG.Regular] {ι : Type v} [Countable ι]

/-- Under the Littlewood–Paley condition (Eq. (8)), any symmetric open neighborhood
$\Gamma = \Gamma^{-1}$ of $1 \in \widehat{G}$ with $\Gamma^8 \subseteq \Gamma_\Psi$
automatically satisfies $\mu_{\widehat{G}}(\Gamma^k) < \infty$ for all $k \le 8$. -/
theorem IsLittlewoodPaley.measure_pow_lt_top_of_pow_eight_subset
    {B : LCAFilterBank μG ι} (hLP : B.IsLittlewoodPaley)
    {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ_sub : Γ ^ 8 ⊆ B.frequencyGap) {k : ℕ} (hk : k ≤ 8) :
    (PontryaginDual.plancherelMeasure μG) (Γ ^ k) < ∞ :=
  (measure_mono ((hΓ.pow_mono hk).trans hΓ_sub)).trans_lt hLP.measure_frequencyGap_lt_top

/-- The **LCA scattering decay factor** $\alpha(\Psi, \Gamma)$ (Theorem III.4, line 365).
Equals $1$ when $\mathcal{N}(\Psi, \Gamma^2) = \infty$, $0$ when $\mathcal{N}(\Psi, \Gamma^2) = 0$
(all high-pass filters vanish identically), and
$1 - \mu_{\widehat{G}}(\Gamma^2)^2 / (\mathcal{N}(\Psi, \Gamma^2)\,\mu_{\widehat{G}}(\Gamma^4)^2)$
otherwise. -/
def lcaDecayFactor (B : LCAFilterBank μG ι) (Γ : Set (PontryaginDual G)) : ℝ :=
  match B.coveringNumber (Γ ^ 2) with
  | ⊤ => 1
  | (n : ℕ) =>
    if n = 0 then 0
    else 1 - (((PontryaginDual.plancherelMeasure μG) (Γ ^ 2)).toReal ^ 2) /
      ((n : ℝ) * (((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal ^ 2))

theorem lcaDecayFactor_of_coveringNumber_eq_top (B : LCAFilterBank μG ι)
    {Γ : Set (PontryaginDual G)} (h : B.coveringNumber (Γ ^ 2) = ⊤) :
    B.lcaDecayFactor Γ = 1 := by rw [lcaDecayFactor, h]; rfl

theorem lcaDecayFactor_of_coveringNumber_eq_zero (B : LCAFilterBank μG ι)
    {Γ : Set (PontryaginDual G)} (h : B.coveringNumber (Γ ^ 2) = 0) :
    B.lcaDecayFactor Γ = 0 := by
  have h0 : B.coveringNumber (Γ ^ 2) = ((0 : ℕ) : ℕ∞) := h
  rw [lcaDecayFactor, h0]; rfl

theorem lcaDecayFactor_of_coveringNumber_eq_coe_of_ne_zero (B : LCAFilterBank μG ι)
    {Γ : Set (PontryaginDual G)} {n : ℕ} (h : B.coveringNumber (Γ ^ 2) = (n : ℕ∞)) (hn : n ≠ 0) :
    B.lcaDecayFactor Γ = 1 - (((PontryaginDual.plancherelMeasure μG) (Γ ^ 2)).toReal ^ 2) /
      ((n : ℝ) * (((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal ^ 2)) := by
  simp [lcaDecayFactor, h, hn]

/-- For any symmetric open neighborhood $\Gamma$ of $1$ with $\mu_{\widehat{G}}(\Gamma^4) < \infty$,
$\alpha(\Psi, \Gamma) \in [0, 1]$ (Theorem III.4). -/
theorem lcaDecayFactor_mem_Icc (B : LCAFilterBank μG ι)
    {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞) :
    B.lcaDecayFactor Γ ∈ Set.Icc (0 : ℝ) 1 := by
  cases hN : B.coveringNumber (Γ ^ 2) with
  | top => rw [B.lcaDecayFactor_of_coveringNumber_eq_top hN]; exact ⟨zero_le_one, le_rfl⟩
  | coe n =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [B.lcaDecayFactor_of_coveringNumber_eq_zero hN]; exact ⟨le_rfl, zero_le_one⟩
    · rw [B.lcaDecayFactor_of_coveringNumber_eq_coe_of_ne_zero hN hn]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      have hΓ2_lt : (PontryaginDual.plancherelMeasure μG) (Γ ^ 2) < ∞ :=
        (measure_mono (hΓ.pow_mono (by decide : 2 ≤ 4))).trans_lt hΓ4
      have h2 : 0 < ((PontryaginDual.plancherelMeasure μG) (Γ ^ 2)).toReal :=
        ENNReal.toReal_pos (hΓ.measure_pow_ne_zero μG 2) hΓ2_lt.ne
      have h4 : 0 < ((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal :=
        ENNReal.toReal_pos (hΓ.measure_pow_ne_zero μG 4) hΓ4.ne
      have h24 : ((PontryaginDual.plancherelMeasure μG) (Γ ^ 2)).toReal ≤
          ((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal :=
        ENNReal.toReal_mono hΓ4.ne (measure_mono (hΓ.pow_mono (by decide : 2 ≤ 4)))
      have hsq : ((PontryaginDual.plancherelMeasure μG) (Γ ^ 2)).toReal ^ 2 ≤
          (n : ℝ) * ((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal ^ 2 :=
        (pow_le_pow_left₀ h2.le h24 2).trans
          (by simpa using mul_le_mul_of_nonneg_right hn1 (sq_nonneg _))
      have hnn : 0 ≤ (((PontryaginDual.plancherelMeasure μG) (Γ ^ 2)).toReal ^ 2) /
          ((n : ℝ) * (((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal ^ 2)) := by positivity
      have hle : (((PontryaginDual.plancherelMeasure μG) (Γ ^ 2)).toReal ^ 2) /
          ((n : ℝ) * (((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal ^ 2)) ≤ 1 :=
        (div_le_one (by positivity)).mpr hsq
      exact ⟨by linarith, by linarith⟩

theorem lcaDecayFactor_nonneg (B : LCAFilterBank μG ι) {Γ : Set (PontryaginDual G)}
    (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞) : 0 ≤ B.lcaDecayFactor Γ :=
  (B.lcaDecayFactor_mem_Icc hΓ hΓ4).1

theorem lcaDecayFactor_le_one (B : LCAFilterBank μG ι) {Γ : Set (PontryaginDual G)}
    (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞) : B.lcaDecayFactor Γ ≤ 1 :=
  (B.lcaDecayFactor_mem_Icc hΓ hΓ4).2

/-- Whenever $\mathcal{N}(\Psi, \Gamma^2) < \infty$ and $\mu_{\widehat{G}}(\Gamma^4) < \infty$,
$\alpha(\Psi, \Gamma) < 1$ (Theorem III.4, line 372). -/
theorem lcaDecayFactor_lt_one_of_ne_top (B : LCAFilterBank μG ι)
    {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞)
    (htop : B.coveringNumber (Γ ^ 2) ≠ ⊤) : B.lcaDecayFactor Γ < 1 := by
  cases hN : B.coveringNumber (Γ ^ 2) with
  | top => exact (htop hN).elim
  | coe n =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [B.lcaDecayFactor_of_coveringNumber_eq_zero hN]; exact zero_lt_one
    · rw [B.lcaDecayFactor_of_coveringNumber_eq_coe_of_ne_zero hN hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hΓ2_lt : (PontryaginDual.plancherelMeasure μG) (Γ ^ 2) < ∞ :=
        (measure_mono (hΓ.pow_mono (by decide : 2 ≤ 4))).trans_lt hΓ4
      have h2 : 0 < ((PontryaginDual.plancherelMeasure μG) (Γ ^ 2)).toReal :=
        ENNReal.toReal_pos (hΓ.measure_pow_ne_zero μG 2) hΓ2_lt.ne
      have h4 : 0 < ((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal :=
        ENNReal.toReal_pos (hΓ.measure_pow_ne_zero μG 4) hΓ4.ne
      have hquot : 0 < (((PontryaginDual.plancherelMeasure μG) (Γ ^ 2)).toReal ^ 2) /
          ((n : ℝ) * (((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal ^ 2)) := by positivity
      linarith

/-- Ruzsa covering bound for a single filter support $\mathrm{supp}(\widehat{\psi}_i)$. -/
theorem isCoveredByTranslates_support_of_measure_mul_support_lt_top (B : LCAFilterBank μG ι)
    {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ_fin : (PontryaginDual.plancherelMeasure μG) Γ < ∞) (i : ι)
    (hfin : (PontryaginDual.plancherelMeasure μG) (Γ * Function.support (B.ψHat i)) < ∞) :
    IsCoveredByTranslates (Function.support (B.ψHat i)) (Γ ^ 2)
      (Nat.floor (((PontryaginDual.plancherelMeasure μG) (Γ * Function.support (B.ψHat i))).toReal /
        ((PontryaginDual.plancherelMeasure μG) Γ).toReal)) := by
  let ⟨F, _, hcard, hcov⟩ := ruzsa_covering_finset μG hΓ hΓ_fin hfin
  exact ⟨F, hcard, hcov⟩

/-- **Theorem III.4, Eq. (10) (Supremum Form)** (lines 368–371):
$\mathcal{N}(\Psi, \Gamma^2) \le \sup_{i \in I} \lfloor \mu_{\widehat{G}}(\Gamma \cdot
\mathrm{supp}(\widehat{\psi}_i)) / \mu_{\widehat{G}}(\Gamma) \rfloor$, without any auxiliary
finiteness hypothesis on $\Gamma \cdot \mathrm{supp}(\widehat{\psi}_i)$. -/
theorem coveringNumber_le_iSup_floor (B : LCAFilterBank μG ι)
    {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ_fin : (PontryaginDual.plancherelMeasure μG) Γ < ∞) :
    B.coveringNumber (Γ ^ 2) ≤
      ⨆ i : ι, ennrealFloor
        ((PontryaginDual.plancherelMeasure μG) (Γ * Function.support (B.ψHat i)) /
          (PontryaginDual.plancherelMeasure μG) Γ) := by
  let μDual := PontryaginDual.plancherelMeasure μG
  let g : ι → ℕ∞ := fun i ↦ ennrealFloor (μDual (Γ * Function.support (B.ψHat i)) / μDual Γ)
  cases hS : (⨆ i : ι, g i) with
  | top => exact le_top
  | coe N =>
    refine B.coveringNumber_le_of_forall_isCoveredByTranslates (Γ ^ 2) fun i ↦ ?_
    have hi : g i ≤ (N : ℕ∞) := hS ▸ le_iSup g i
    have hdiv_ne_top : μDual (Γ * Function.support (B.ψHat i)) / μDual Γ ≠ ∞ := by
      intro htop
      have hgi : g i = ⊤ := by simp [g, htop]
      rw [hgi] at hi
      exact WithTop.coe_ne_top (top_unique hi)
    have hfin : μDual (Γ * Function.support (B.ψHat i)) < ∞ := by
      rw [lt_top_iff_ne_top]
      intro htop
      exact hdiv_ne_top (htop ▸ ENNReal.top_div_of_ne_top hΓ_fin.ne)
    have hgi_eq : g i = (Nat.floor ((μDual (Γ * Function.support (B.ψHat i))).toReal /
        (μDual Γ).toReal) : ℕ∞) := by
      dsimp only [g]
      rw [ennrealFloor_of_ne_top hdiv_ne_top, ENNReal.toReal_div]
    rw [hgi_eq] at hi
    exact (B.isCoveredByTranslates_support_of_measure_mul_support_lt_top hΓ hΓ_fin i hfin).mono
      (WithTop.coe_le_coe.mp hi)

/-- **Theorem III.4, Eq. (10)** directly under the Littlewood–Paley condition (Eq. (8)) and
$\Gamma^8 \subseteq \Gamma_\Psi$. -/
theorem coveringNumber_le_iSup_floor_of_pow_eight_subset
    {B : LCAFilterBank μG ι} (hLP : B.IsLittlewoodPaley)
    {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ_sub : Γ ^ 8 ⊆ B.frequencyGap) :
    B.coveringNumber (Γ ^ 2) ≤
      ⨆ i : ι, ennrealFloor
        ((PontryaginDual.plancherelMeasure μG) (Γ * Function.support (B.ψHat i)) /
          (PontryaginDual.plancherelMeasure μG) Γ) := by
  have h1 := hLP.measure_pow_lt_top_of_pow_eight_subset hΓ hΓ_sub (k := 1) (by decide)
  rw [pow_one] at h1
  exact B.coveringNumber_le_iSup_floor hΓ h1

/-- **Theorem III.4, Eq. (10) (Uniform Bound Form)** (lines 368–371, 500). -/
theorem coveringNumber_le_of_forall_measure_mul_support_le (B : LCAFilterBank μG ι)
    {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ_fin : (PontryaginDual.plancherelMeasure μG) Γ < ∞) {M : ℝ≥0∞} (hM_lt : M < ∞)
    (hM : ∀ i : ι, (PontryaginDual.plancherelMeasure μG) (Γ * Function.support (B.ψHat i)) ≤ M) :
    B.coveringNumber (Γ ^ 2) ≤
      (Nat.floor (M.toReal / ((PontryaginDual.plancherelMeasure μG) Γ).toReal) : ℕ∞) :=
  B.coveringNumber_le_of_forall_isCoveredByTranslates (Γ ^ 2) fun i ↦
    (B.isCoveredByTranslates_support_of_measure_mul_support_lt_top hΓ hΓ_fin i
      ((hM i).trans_lt hM_lt)).mono
      (Nat.floor_mono (div_le_div_of_nonneg_right (ENNReal.toReal_mono hM_lt.ne (hM i))
        ENNReal.toReal_nonneg))

/-- If $\sup_{i \in I} \mu_{\widehat{G}}(\Gamma \cdot \mathrm{supp}(\widehat{\psi}_i)) < \infty$
and $\mu_{\widehat{G}}(\Gamma) < \infty$, then $\mathcal{N}(\Psi, \Gamma^2) < \infty$. -/
theorem coveringNumber_lt_top_of_iSup_measure_mul_support_lt_top (B : LCAFilterBank μG ι)
    {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ_fin : (PontryaginDual.plancherelMeasure μG) Γ < ∞)
    (hsup : (⨆ i : ι, (PontryaginDual.plancherelMeasure μG)
      (Γ * Function.support (B.ψHat i))) < ∞) :
    B.coveringNumber (Γ ^ 2) < ⊤ :=
  (B.coveringNumber_le_of_forall_measure_mul_support_le hΓ hΓ_fin hsup
    (fun i ↦ le_iSup (fun j : ι ↦ (PontryaginDual.plancherelMeasure μG)
      (Γ * Function.support (B.ψHat j))) i)).trans_lt (WithTop.coe_lt_top _)

private lemma norm_sq_lp_eq_integral_general {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hu : (Lp.memLp u).toLp u = u := Lp.ext (Lp.memLp u).coeFn_toLp
  simpa [hu] using norm_sq_toLp_eq_integral (Lp.memLp u)

/-- By Eq. (8) and $\Gamma^8 \subseteq \Gamma_\Psi$, $\widehat{\phi}^2 \le |\widehat{\chi}|^2$. -/
theorem ae_auxDualFilter_sq_le_norm_χHat_sq {B : LCAFilterBank μG ι}
    (hLP : B.IsLittlewoodPaley) {Γ : Set (PontryaginDual G)}
    (hΓ : IsSymmetricOpenNhds Γ) (hΓ_sub : Γ ^ 8 ⊆ B.frequencyGap) :
    ∀ᵐ ξ ∂(PontryaginDual.plancherelMeasure μG), (auxDualFilter μG Γ ξ) ^ 2 ≤ ‖B.χHat ξ‖ ^ 2 := by
  have hΓ4 := hLP.measure_pow_lt_top_of_pow_eight_subset hΓ hΓ_sub (k := 4) (by decide)
  filter_upwards [B.ae_norm_χHat_sq_eq_one_on_frequencyGap hLP] with ξ hξ
  by_cases hmem : ξ ∈ Γ ^ 8
  · rw [hξ (hΓ_sub hmem)]
    nlinarith [auxDualFilter_nonneg μG Γ ξ, auxDualFilter_le_one μG Γ hΓ hΓ4 ξ]
  · rw [auxDualFilter_eq_zero_of_not_mem_pow_eight μG Γ hΓ hmem, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- **Appendix D, Eq. (18)** (lines 482–485): $\||u| * \phi\|_2^2 \le \||u| * \chi\|_2^2$. -/
theorem norm_convOp_auxTimeFilter_modulusLp_sq_le_norm_convOp_χ_sq
    {B : LCAFilterBank μG ι} (hLP : B.IsLittlewoodPaley) {Γ : Set (PontryaginDual G)}
    (hΓ : IsSymmetricOpenNhds Γ) (hΓ_sub : Γ ^ 8 ⊆ B.frequencyGap) (u : Lp ℂ 2 μG) :
    ‖convOp μG (integrable_ofReal_auxTimeFilter μG Γ hΓ
      (hLP.measure_pow_lt_top_of_pow_eight_subset hΓ hΓ_sub (by decide))) (modulusLp μG u)‖ ^ 2 ≤
      ‖convOp μG B.hχ₁ (modulusLp μG u)‖ ^ 2 := by
  have hΓ4 := hLP.measure_pow_lt_top_of_pow_eight_subset hΓ hΓ_sub (k := 4) (by decide)
  let w := modulusLp μG u
  rw [norm_convOp_sq_eq_integral μG (integrable_ofReal_auxTimeFilter μG Γ hΓ hΓ4) w,
    norm_convOp_sq_eq_integral μG B.hχ₁ w]
  refine integral_mono_ae
    (integrable_norm_sq_lcaFourierEquiv_mul μG (integrable_ofReal_auxTimeFilter μG Γ hΓ hΓ4) w)
    (integrable_norm_sq_lcaFourierEquiv_mul μG B.hχ₁ w) ?_
  filter_upwards [B.ae_auxDualFilter_sq_le_norm_χHat_sq hLP hΓ hΓ_sub] with ξ hξ
  change ‖(lcaFourierEquiv μG w : PontryaginDual G → ℂ) ξ‖ ^ 2 *
      ‖PontryaginDual.l1FourierTransform μG (fun x ↦ (auxTimeFilter μG Γ hΓ hΓ4 x : ℂ)) ξ‖ ^ 2 ≤
    ‖(lcaFourierEquiv μG w : PontryaginDual G → ℂ) ξ‖ ^ 2 * ‖B.χHat ξ‖ ^ 2
  rw [l1FourierTransform_auxTimeFilter_eq μG Γ hΓ hΓ4 ξ, Complex.norm_real,
    Real.norm_of_nonneg (auxDualFilter_nonneg μG Γ ξ)]
  exact mul_le_mul_of_nonneg_left hξ (sq_nonneg _)

private lemma norm_sq_l1FourierTransform_char_mul_auxTimeFilter
    {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞)
    (u : Lp ℂ 2 μG) (ξ_k : PontryaginDual G) :
    (fun ξ ↦ ‖(lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ‖ ^ 2 *
      (auxDualFilter μG Γ (ξ_k⁻¹ * ξ)) ^ 2) =
    (fun ξ ↦ ‖(lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ‖ ^ 2 *
      ‖PontryaginDual.l1FourierTransform μG
        (fun x ↦ (ξ_k x : ℂ) * (auxTimeFilter μG Γ hΓ hΓ4 x : ℂ)) ξ‖ ^ 2) := by
  ext ξ
  rw [l1FourierTransform_char_mul, l1FourierTransform_auxTimeFilter_eq μG Γ hΓ hΓ4,
    Complex.norm_real, Real.norm_of_nonneg (auxDualFilter_nonneg μG Γ _)]

/-- **Appendix D, Eq. (19) (Integral Form)** (lines 487–491). -/
theorem setIntegral_auxDualFilter_sq_le_norm_convOp_modulusLp_sq
    {B : LCAFilterBank μG ι} (hLP : B.IsLittlewoodPaley) {Γ : Set (PontryaginDual G)}
    (hΓ : IsSymmetricOpenNhds Γ) (hΓ_sub : Γ ^ 8 ⊆ B.frequencyGap)
    (u : Lp ℂ 2 μG) (ξ_k : PontryaginDual G) : ∫ ξ in (fun η ↦ ξ_k * η) '' (Γ ^ 2),
        ‖(lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ‖ ^ 2 * (auxDualFilter μG Γ (ξ_k⁻¹ * ξ)) ^ 2
        ∂(PontryaginDual.plancherelMeasure μG) ≤ ‖convOp μG B.hχ₁ (modulusLp μG u)‖ ^ 2 := by
  have hΓ4 := hLP.measure_pow_lt_top_of_pow_eight_subset hΓ hΓ_sub (k := 4) (by decide)
  have hmod := norm_convOp_char_mul_sq_le_norm_convOp_modulusLp_sq μG ξ_k u
    (integrable_auxTimeFilter μG Γ hΓ hΓ4) (.of_forall (auxTimeFilter_nonneg μG Γ hΓ hΓ4))
  have hχ := B.norm_convOp_auxTimeFilter_modulusLp_sq_le_norm_convOp_χ_sq hLP hΓ hΓ_sub u
  have hcongr := norm_sq_l1FourierTransform_char_mul_auxTimeFilter hΓ hΓ4 u ξ_k
  have hint : Integrable (fun ξ ↦ ‖(lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ‖ ^ 2 *
      (auxDualFilter μG Γ (ξ_k⁻¹ * ξ)) ^ 2) (PontryaginDual.plancherelMeasure μG) := hcongr ▸
    integrable_norm_sq_lcaFourierEquiv_mul μG
      (integrable_char_mul μG ξ_k (integrable_ofReal_auxTimeFilter μG Γ hΓ hΓ4)) u
  refine (setIntegral_le_integral hint
    (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
  rw [hcongr, ← norm_convOp_sq_eq_integral μG
    (integrable_char_mul μG ξ_k (integrable_ofReal_auxTimeFilter μG Γ hΓ hΓ4)) u]
  exact hmod.trans hχ

/-- **Appendix D, Eq. (19) Combined with Eq. (17)** (lines 487–496). -/
theorem measure_ratio_sq_mul_setIntegral_le_norm_convOp_modulusLp_sq
    {B : LCAFilterBank μG ι} (hLP : B.IsLittlewoodPaley) {Γ : Set (PontryaginDual G)}
    (hΓ : IsSymmetricOpenNhds Γ) (hΓ_sub : Γ ^ 8 ⊆ B.frequencyGap)
    (f : Lp ℂ 2 μG) (i : ι) (ξ_k : PontryaginDual G) :
    (((PontryaginDual.plancherelMeasure μG) (Γ ^ 2)).toReal /
      ((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal) ^ 2 *
      (∫ ξ in (fun η ↦ ξ_k * η) '' (Γ ^ 2),
        ‖(lcaFourierEquiv μG (convOp μG (B.hψ₁ i) f) : PontryaginDual G → ℂ) ξ‖ ^ 2
        ∂(PontryaginDual.plancherelMeasure μG)) ≤
      ‖convOp μG B.hχ₁ (modulusLp μG (convOp μG (B.hψ₁ i) f))‖ ^ 2 := by
  have hΓ4 := hLP.measure_pow_lt_top_of_pow_eight_subset hΓ hΓ_sub (k := 4) (by decide)
  let μDual := PontryaginDual.plancherelMeasure μG
  let u := convOp μG (B.hψ₁ i) f
  let U : Set (PontryaginDual G) := (fun η ↦ ξ_k * η) '' (Γ ^ 2)
  let c : ℝ := (μDual (Γ ^ 2)).toReal / (μDual (Γ ^ 4)).toReal
  have hc : 0 ≤ c := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hU : MeasurableSet U := (isOpenMap_mul_left ξ_k (Γ ^ 2) (hΓ.isOpen_pow 2)).measurableSet
  have hu : Integrable (fun ξ ↦ ‖(lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ‖ ^ 2) μDual :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (lcaFourierEquiv μG u))).mp (Lp.memLp (lcaFourierEquiv μG u))
  have haux : Integrable (fun ξ ↦ ‖(lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ‖ ^ 2 *
      (auxDualFilter μG Γ (ξ_k⁻¹ * ξ)) ^ 2) μDual :=
    (norm_sq_l1FourierTransform_char_mul_auxTimeFilter hΓ hΓ4 u ξ_k) ▸
      integrable_norm_sq_lcaFourierEquiv_mul μG
        (integrable_char_mul μG ξ_k (integrable_ofReal_auxTimeFilter μG Γ hΓ hΓ4)) u
  have hmono : ∫ ξ in U, ‖(lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ‖ ^ 2 * c ^ 2 ∂μDual ≤
      ∫ ξ in U, ‖(lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ‖ ^ 2 *
        (auxDualFilter μG Γ (ξ_k⁻¹ * ξ)) ^ 2 ∂μDual := by
    refine setIntegral_mono_on (hu.mul_const (c ^ 2)).integrableOn haux.integrableOn hU ?_
    rintro _ ⟨η, hη, rfl⟩
    have hmem : ξ_k⁻¹ * (ξ_k * η) ∈ Γ ^ 2 := by simpa using hη
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hc (auxDualFilter_ge_of_mem_pow_two μG Γ hΓ hΓ4 hmem) 2) (sq_nonneg _)
  rw [integral_mul_const, mul_comm] at hmono
  exact hmono.trans (B.setIntegral_auxDualFilter_sq_le_norm_convOp_modulusLp_sq hLP hΓ hΓ_sub u ξ_k)

private lemma norm_convOp_sq_le_sum_setIntegral_of_cover (B : LCAFilterBank μG ι)
    {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (f : Lp ℂ 2 μG) (i : ι) {F : Finset (PontryaginDual G)}
    (hcov : Function.support (B.ψHat i) ⊆ ⋃ ξ_k ∈ F, (fun η ↦ ξ_k * η) '' (Γ ^ 2)) :
    ‖convOp μG (B.hψ₁ i) f‖ ^ 2 ≤ ∑ ξ_k ∈ F, ∫ ξ in (fun η ↦ ξ_k * η) '' (Γ ^ 2),
        ‖(lcaFourierEquiv μG (convOp μG (B.hψ₁ i) f) : PontryaginDual G → ℂ) ξ‖ ^ 2
        ∂(PontryaginDual.plancherelMeasure μG) := by
  let μDual := PontryaginDual.plancherelMeasure μG
  let u := convOp μG (B.hψ₁ i) f
  let g : PontryaginDual G → ℝ := fun ξ ↦ ‖(lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ‖ ^ 2
  let U : PontryaginDual G → Set (PontryaginDual G) := fun ξ_k ↦ (fun η ↦ ξ_k * η) '' (Γ ^ 2)
  have hU (ξ_k : PontryaginDual G) : MeasurableSet (U ξ_k) :=
    (isOpenMap_mul_left ξ_k (Γ ^ 2) (hΓ.isOpen_pow 2)).measurableSet
  have hg : Integrable g μDual := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (lcaFourierEquiv μG u))).mp (Lp.memLp (lcaFourierEquiv μG u))
  have hae : ∀ᵐ ξ ∂μDual, g ξ ≤ ∑ ξ_k ∈ F, (U ξ_k).indicator g ξ := by
    filter_upwards [lcaFourierEquiv_convOp_ae μG (B.hψ₁ i) f] with ξ hξ
    by_cases hsupp : ξ ∈ Function.support (B.ψHat i)
    · obtain ⟨ξ₀, hξ₀F, hξU⟩ := mem_iUnion₂.mp (hcov hsupp)
      calc g ξ = (U ξ₀).indicator g ξ := (Set.indicator_of_mem hξU g).symm
        _ ≤ ∑ ξ_k ∈ F, (U ξ_k).indicator g ξ :=
          Finset.single_le_sum (fun ξ_k _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ξ) hξ₀F
    · have hψ0 : B.ψHat i ξ = 0 := Function.notMem_support.mp hsupp
      have hg0 : g ξ = 0 := by
        change ‖(lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ‖ ^ 2 = 0
        rw [hξ, show PontryaginDual.l1FourierTransform μG (B.ψ i) ξ = 0 from hψ0]; simp
      rw [hg0]; exact Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ξ
  calc ‖u‖ ^ 2 = ∫ ξ, g ξ ∂μDual := by
        rw [← (lcaFourierEquiv μG).norm_map u, norm_sq_lp_eq_integral_general]
    _ ≤ ∫ ξ, (∑ ξ_k ∈ F, (U ξ_k).indicator g ξ) ∂μDual :=
        integral_mono_ae hg (integrable_finsetSum F fun ξ_k _ ↦ hg.indicator (hU ξ_k)) hae
    _ = ∑ ξ_k ∈ F, ∫ ξ in U ξ_k, g ξ ∂μDual := by
        rw [integral_finsetSum F fun ξ_k _ ↦ hg.indicator (hU ξ_k)]
        exact Finset.sum_congr rfl fun ξ_k _ ↦ integral_indicator (hU ξ_k)

/-- When $\mathcal{N}(\Psi, U) = 0$, every high-pass convolution operator $\mathcal{C}_{\psi_i}$
vanishes identically on $L^2(G)$. -/
theorem convOp_eq_zero_of_coveringNumber_eq_zero (B : LCAFilterBank μG ι)
    {U : Set (PontryaginDual G)} (h0 : B.coveringNumber U = 0) (i : ι) (u : Lp ℂ 2 μG) :
    convOp μG (B.hψ₁ i) u = 0 := by
  have hsupp := (B.forall_isCoveredByTranslates_of_coveringNumber_eq_coe
    U (n := 0) h0 i).eq_empty_of_zero
  refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
  rw [norm_convOp_sq_eq_integral μG (B.hψ₁ i) u]
  refine integral_eq_zero_of_ae (.of_forall fun ξ ↦ ?_)
  have hψ0 : B.ψHat i ξ = 0 := Function.notMem_support.mp (hsupp ▸ Set.notMem_empty ξ)
  change ‖(lcaFourierEquiv μG u : PontryaginDual G → ℂ) ξ‖ ^ 2 * ‖B.ψHat i ξ‖ ^ 2 = 0
  simp [hψ0]

/-- When $\mathcal{N}(\Psi, U) = 0$, $W_N(f) = 0$ for all $N \ge 1$ and $f \in L^2(G)$. -/
theorem layerEnergy_eq_zero_of_coveringNumber_eq_zero (B : LCAFilterBank μG ι)
    {U : Set (PontryaginDual G)} (h0 : B.coveringNumber U = 0)
    {N : ℕ} (hN : 1 ≤ N) (f : Lp ℂ 2 μG) : B.toFeatureExtractor.layerEnergy N f = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hprop_zero (p : Path (fun _ ↦ ι) (m + 1)) : B.toFeatureExtractor.propagate p f = 0 := by
    cases p with
    | snoc q i =>
      change modulusLp μG (convOp μG (B.hψ₁ i) (B.toFeatureExtractor.propagate q f)) = 0
      rw [B.convOp_eq_zero_of_coveringNumber_eq_zero h0 i, modulusLp_zero]
  simp [FeatureExtractor.layerEnergy_def, hprop_zero]

/-- **Appendix D, Eq. (16)**: $(1 - \alpha)\|f * \psi_i\|_2^2 \le \||f * \psi_i| * \chi\|_2^2$. -/
theorem one_sub_lcaDecayFactor_mul_norm_convOp_sq_le
    {B : LCAFilterBank μG ι} (hLP : B.IsLittlewoodPaley) {Γ : Set (PontryaginDual G)}
    (hΓ : IsSymmetricOpenNhds Γ) (hΓ_sub : Γ ^ 8 ⊆ B.frequencyGap)
    (i : ι) (f : Lp ℂ 2 μG) : (1 - B.lcaDecayFactor Γ) * ‖convOp μG (B.hψ₁ i) f‖ ^ 2 ≤
      ‖convOp μG B.hχ₁ (modulusLp μG (convOp μG (B.hψ₁ i) f))‖ ^ 2 := by
  let μDual := PontryaginDual.plancherelMeasure μG
  cases hN : B.coveringNumber (Γ ^ 2) with
  | top => rw [B.lcaDecayFactor_of_coveringNumber_eq_top hN, sub_self, zero_mul]; exact sq_nonneg _
  | coe n =>
    rcases eq_or_ne n 0 with rfl | hn
    · rw [B.convOp_eq_zero_of_coveringNumber_eq_zero hN i f, norm_zero, zero_pow two_ne_zero,
        mul_zero]
      exact sq_nonneg _
    · rw [B.lcaDecayFactor_of_coveringNumber_eq_coe_of_ne_zero hN hn, sub_sub_cancel]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      obtain ⟨F, hF_card, hF_cov⟩ :=
        B.forall_isCoveredByTranslates_of_coveringNumber_eq_coe (Γ ^ 2) hN i
      let c : ℝ := (μDual (Γ ^ 2)).toReal / (μDual (Γ ^ 4)).toReal
      have hmul : c ^ 2 * ‖convOp μG (B.hψ₁ i) f‖ ^ 2 ≤
          (n : ℝ) * ‖convOp μG B.hχ₁ (modulusLp μG (convOp μG (B.hψ₁ i) f))‖ ^ 2 := by
        calc c ^ 2 * ‖convOp μG (B.hψ₁ i) f‖ ^ 2
            ≤ ∑ ξ_k ∈ F, c ^ 2 * ∫ ξ in (fun η ↦ ξ_k * η) '' (Γ ^ 2),
                ‖(lcaFourierEquiv μG (convOp μG (B.hψ₁ i) f) : PontryaginDual G → ℂ) ξ‖ ^ 2
                ∂μDual := by
              rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
                (B.norm_convOp_sq_le_sum_setIntegral_of_cover hΓ f i hF_cov) (sq_nonneg c)
          _ ≤ ∑ _ξ_k ∈ F, ‖convOp μG B.hχ₁ (modulusLp μG (convOp μG (B.hψ₁ i) f))‖ ^ 2 :=
              Finset.sum_le_sum fun ξ_k _ ↦
                B.measure_ratio_sq_mul_setIntegral_le_norm_convOp_modulusLp_sq hLP hΓ hΓ_sub f i ξ_k
          _ ≤ (n : ℝ) * ‖convOp μG B.hχ₁ (modulusLp μG (convOp μG (B.hψ₁ i) f))‖ ^ 2 := by
              simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF_card) (sq_nonneg _)
      have hdiv : ((μDual (Γ ^ 2)).toReal ^ 2) / ((n : ℝ) * ((μDual (Γ ^ 4)).toReal ^ 2)) =
          c ^ 2 / (n : ℝ) := by dsimp [c]; rw [div_pow, div_div, mul_comm _ (n : ℝ)]
      rwa [hdiv, div_mul_eq_mul_div, div_le_iff₀' hn_pos]

/-- For $g \in \mathcal{R}^{(N)}$ ($N \ge 1$), $(1-\alpha)\|g\|_2^2 \le \|g*\chi\|_2^2$. -/
theorem one_sub_lcaDecayFactor_mul_norm_sq_le_norm_A_sq_of_mem_layerRange
    {B : LCAFilterBank μG ι} (hLP : B.IsLittlewoodPaley) {Γ : Set (PontryaginDual G)}
    (hΓ : IsSymmetricOpenNhds Γ) (hΓ_sub : Γ ^ 8 ⊆ B.frequencyGap)
    {N : ℕ} (hN : 1 ≤ N) {g : Lp ℂ 2 μG} (hg : g ∈ B.toFeatureExtractor.layerRange N) :
    (1 - B.lcaDecayFactor Γ) * ‖g‖ ^ 2 ≤ ‖B.toFeatureExtractor.A N g‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  obtain ⟨i, u, -, rfl⟩ := B.exists_eq_modulusLp_convOp_of_mem_layerRange_succ m hg
  simpa [toFeatureExtractor_A, norm_modulusLp] using
    B.one_sub_lcaDecayFactor_mul_norm_convOp_sq_le hLP hΓ hΓ_sub i u

/-- If $\mathcal{R}^{(N)} \setminus \{0\} \ne \emptyset$, $\iota_N \ge 1 - \alpha(\Psi, \Gamma)$. -/
theorem one_sub_lcaDecayFactor_le_iotaRatio
    {B : LCAFilterBank μG ι} (hLP : B.IsLittlewoodPaley) {Γ : Set (PontryaginDual G)}
    (hΓ : IsSymmetricOpenNhds Γ) (hΓ_sub : Γ ^ 8 ⊆ B.frequencyGap)
    {N : ℕ} (hN : 1 ≤ N) (hne : (B.toFeatureExtractor.layerRange N \ {0}).Nonempty) :
    1 - B.lcaDecayFactor Γ ≤ B.toFeatureExtractor.iotaRatio N := by
  refine le_csInf (hne.image _) ?_; rintro _ ⟨g, ⟨hgR, hg0⟩, rfl⟩
  rw [le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (Set.mem_singleton_iff.not.mp hg0)))]
  exact B.one_sub_lcaDecayFactor_mul_norm_sq_le_norm_A_sq_of_mem_layerRange hLP hΓ hΓ_sub hN hgR

/-- Layerwise energy contraction: $W_{N+1}(f) \le \alpha(\Psi, \Gamma)\,W_N(f)$ for $N \ge 1$. -/
theorem layerEnergy_succ_le_lcaDecayFactor_mul
    {B : LCAFilterBank μG ι} (hPF : B.IsSemiDiscreteParsevalFrame) {Γ : Set (PontryaginDual G)}
    (hΓ : IsSymmetricOpenNhds Γ) (hΓ_sub : Γ ^ 8 ⊆ B.frequencyGap)
    {N : ℕ} (hN : 1 ≤ N) (f : Lp ℂ 2 μG) : B.toFeatureExtractor.layerEnergy (N + 1) f ≤
      B.lcaDecayFactor Γ * B.toFeatureExtractor.layerEnergy N f := by
  have hF := hPF.isEnergyConserving
  have h2 : (∑' p : Path (fun _ ↦ ι) N,
        (‖B.toFeatureExtractor.propagate p f‖ ^ 2 -
          ‖B.toFeatureExtractor.A N (B.toFeatureExtractor.propagate p f)‖ ^ 2)) ≤
      ∑' p : Path (fun _ ↦ ι) N, B.lcaDecayFactor Γ * ‖B.toFeatureExtractor.propagate p f‖ ^ 2 := by
    refine Summable.tsum_le_tsum (fun p ↦ ?_)
      ((hF.summable_norm_propagate_sq N f).sub (hF.summable_norm_layerOutput_sq N f))
      ((hF.summable_norm_propagate_sq N f).mul_left (B.lcaDecayFactor Γ))
    linarith [B.one_sub_lcaDecayFactor_mul_norm_sq_le_norm_A_sq_of_mem_layerRange
      hPF.isLittlewoodPaley hΓ hΓ_sub hN (B.toFeatureExtractor.propagate_mem_layerRange p f)]
  rw [tsum_mul_left] at h2
  exact (B.toFeatureExtractor.layerEnergy_succ_le_tsum_sub hF N f).trans h2

/-- **Theorem III.4, Eq. (9)**: for any symmetric open neighborhood $\Gamma = \Gamma^{-1}$ of
$1 \in \widehat{G}$ with $\Gamma^8 \subseteq \Gamma_\Psi$,
$W_N(f) \le \alpha(\Psi, \Gamma)^{N-1}(\|f\|^2 - \|f * \chi\|^2)$ for all $N \ge 1$ and
$f \in L^2(G)$. -/
theorem layerEnergy_le_lcaDecayFactor_pow
    {B : LCAFilterBank μG ι} (hPF : B.IsSemiDiscreteParsevalFrame) {Γ : Set (PontryaginDual G)}
    (hΓ : IsSymmetricOpenNhds Γ) (hΓ_sub : Γ ^ 8 ⊆ B.frequencyGap)
    {N : ℕ} (hN : 1 ≤ N) (f : Lp ℂ 2 μG) : B.toFeatureExtractor.layerEnergy N f ≤
      (B.lcaDecayFactor Γ) ^ (N - 1) * (‖f‖ ^ 2 - ‖convOp μG B.hχ₁ f‖ ^ 2) := by
  have hΓ4 := hPF.isLittlewoodPaley.measure_pow_lt_top_of_pow_eight_subset hΓ hΓ_sub (k := 4)
    (by decide)
  rw [← hPF.layerEnergy_one_eq f]
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ', mul_assoc]
    exact (B.layerEnergy_succ_le_lcaDecayFactor_mul hPF hΓ hΓ_sub hk f).trans
      (mul_le_mul_of_nonneg_left ih (B.lcaDecayFactor_nonneg hΓ hΓ4))

/-- **Theorem III.4, Global Exponential Decay** (line 372): whenever
$\sup_{i \in I} \mu_{\widehat{G}}(\Gamma \cdot \mathrm{supp}(\widehat{\psi}_i)) < \infty$ and
$\mu_{\widehat{G}}(\Gamma^4) < \infty$, $\alpha(\Psi, \Gamma) < 1$. -/
theorem lcaDecayFactor_lt_one_of_iSup_measure_mul_support_lt_top (B : LCAFilterBank μG ι)
    {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞)
    (hsup : (⨆ i : ι, (PontryaginDual.plancherelMeasure μG)
      (Γ * Function.support (B.ψHat i))) < ∞) :
    B.lcaDecayFactor Γ < 1 := by
  have hΓ_fin : (PontryaginDual.plancherelMeasure μG) Γ < ∞ := by
    have h14 := hΓ.pow_mono (by decide : 1 ≤ 4)
    rw [pow_one] at h14
    exact (measure_mono h14).trans_lt hΓ4
  exact B.lcaDecayFactor_lt_one_of_ne_top hΓ hΓ4
    (B.coveringNumber_lt_top_of_iSup_measure_mul_support_lt_top hΓ hΓ_fin hsup).ne

/-- **Theorem III.4, Global Exponential Decay** directly under the Littlewood–Paley condition
(Eq. (8)), $\Gamma^8 \subseteq \Gamma_\Psi$, and
$\sup_{i \in I} \mu_{\widehat{G}}(\Gamma \cdot \mathrm{supp}(\widehat{\psi}_i)) < \infty$. -/
theorem lcaDecayFactor_lt_one_of_pow_eight_subset_of_iSup_lt_top
    {B : LCAFilterBank μG ι} (hLP : B.IsLittlewoodPaley)
    {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ_sub : Γ ^ 8 ⊆ B.frequencyGap)
    (hsup : (⨆ i : ι, (PontryaginDual.plancherelMeasure μG)
      (Γ * Function.support (B.ψHat i))) < ∞) :
    B.lcaDecayFactor Γ < 1 :=
  B.lcaDecayFactor_lt_one_of_iSup_measure_mul_support_lt_top hΓ
    (hLP.measure_pow_lt_top_of_pow_eight_subset hΓ hΓ_sub (k := 4) (by decide)) hsup

/-- For discrete $G$, $\widehat{G}$ is compact and $\mu_{\widehat{G}}(\widehat{G}) < \infty$. -/
theorem measure_univ_dual_lt_top_of_discreteTopology [DiscreteTopology G] :
    (PontryaginDual.plancherelMeasure μG) Set.univ < ∞ := isCompact_univ.measure_lt_top

/-- For discrete $G$, $\mathcal{N}(\Psi, \Gamma^2) < \infty$ for symmetric open $\Gamma$. -/
theorem coveringNumber_lt_top_of_discreteTopology [DiscreteTopology G]
    (B : LCAFilterBank μG ι) {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ) :
    B.coveringNumber (Γ ^ 2) < ⊤ := by
  have hfin := measure_univ_dual_lt_top_of_discreteTopology (μG := μG)
  exact B.coveringNumber_lt_top_of_iSup_measure_mul_support_lt_top hΓ
    ((measure_mono (subset_univ _)).trans_lt hfin)
    ((iSup_le fun _ ↦ measure_mono (subset_univ _)).trans_lt hfin)

/-- For discrete $G$, $\alpha(\Psi, \Gamma) < 1$ for every symmetric open neighborhood $\Gamma$
of $1 \in \widehat{G}$ (Theorem III.4, line 372). -/
theorem lcaDecayFactor_lt_one_of_discreteTopology [DiscreteTopology G]
    (B : LCAFilterBank μG ι) {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ) :
    B.lcaDecayFactor Γ < 1 :=
  B.lcaDecayFactor_lt_one_of_ne_top hΓ
    ((measure_mono (subset_univ _)).trans_lt
      (measure_univ_dual_lt_top_of_discreteTopology (μG := μG)))
    (B.coveringNumber_lt_top_of_discreteTopology hΓ).ne

/-- **Theorem III.4, Discrete LCA Group Corollary** (lines 372 and 502): for every discrete LCA
group $G$ and semi-discrete Parseval frame filter bank satisfying Assumption III.1, there exists
a symmetric open neighborhood $\Gamma = \Gamma^{-1}$ of $1 \in \widehat{G}$ with
$\Gamma^8 \subseteq \Gamma_\Psi$ such that $\alpha(\Psi, \Gamma) \in [0, 1)$ and
$W_N(f) \le \alpha(\Psi, \Gamma)^{N-1}(\|f\|^2 - \|f * \chi\|^2)$ for all $N \ge 1$ and
$f \in L^2(G)$. -/
theorem exists_decay_lt_one_of_discreteTopology [DiscreteTopology G]
    {B : LCAFilterBank μG ι} (hPF : B.IsSemiDiscreteParsevalFrame)
    (hGap : B.HasFrequencyGapNeighborhood) :
    ∃ (Γ : Set (PontryaginDual G)), IsSymmetricOpenNhds Γ ∧ Γ ^ 8 ⊆ B.frequencyGap ∧
      B.lcaDecayFactor Γ ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ f : Lp ℂ 2 μG, B.toFeatureExtractor.layerEnergy N f ≤
        (B.lcaDecayFactor Γ) ^ (N - 1) * (‖f‖ ^ 2 - ‖convOp μG B.hχ₁ f‖ ^ 2) := by
  obtain ⟨Γ, hΓ, hΓ_sub⟩ :=
    B.exists_isSymmetricOpenNhds_pow_eight_subset_frequencyGap hGap
  have hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞ :=
    (measure_mono (subset_univ _)).trans_lt
      (measure_univ_dual_lt_top_of_discreteTopology (μG := μG))
  exact ⟨Γ, hΓ, hΓ_sub,
    ⟨B.lcaDecayFactor_nonneg hΓ hΓ4, B.lcaDecayFactor_lt_one_of_discreteTopology hΓ⟩,
    fun N hN f ↦ B.layerEnergy_le_lcaDecayFactor_pow hPF hΓ hΓ_sub hN f⟩

end GeneralLCADecay

end LCAFilterBank

/-! ### Section 3: Concrete Non-Vacuity Witnesses on $G_2$ and $G_4$ -/

section ConcreteNonVacuityWitness

/-- The concrete finite cyclic group $G_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
abbrev ZMod2Group : Type := Multiplicative (ZMod 2)

/-- Discrete topology on $G_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
local instance instTopologicalSpaceZMod2Group : TopologicalSpace ZMod2Group := ⊥
local instance instDiscreteTopologyZMod2Group : DiscreteTopology ZMod2Group := ⟨rfl⟩
/-- Discrete measurable space on $G_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
local instance instMeasurableSpaceZMod2Group : MeasurableSpace ZMod2Group := ⊤
local instance instBorelSpaceZMod2Group : BorelSpace ZMod2Group :=
  ⟨by rw [borel_eq_top_of_discrete]; rfl⟩
/-- Borel measurable space on $\widehat{G}_2$. -/
local instance instMeasurableSpacePontryaginDualZMod2Group :
    MeasurableSpace (PontryaginDual ZMod2Group) := borel (PontryaginDual ZMod2Group)
local instance instBorelSpacePontryaginDualZMod2Group :
    BorelSpace (PontryaginDual ZMod2Group) := ⟨rfl⟩

/-- The counting Haar measure on $G_2 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
noncomputable def zmod2Measure : Measure ZMod2Group := Measure.count

local instance instIsFiniteMeasureZMod2Measure : IsFiniteMeasure zmod2Measure :=
  inferInstanceAs (IsFiniteMeasure (Measure.count : Measure ZMod2Group))

local instance instIsHaarMeasureZMod2Measure : zmod2Measure.IsHaarMeasure where
  map_mul_left_eq_self g := by
    ext s hs; have himg : (g * ·) ⁻¹' s = (g⁻¹ * ·) '' s := by ext x; simp
    change (Measure.count.map (g * ·)) s = Measure.count s
    rw [Measure.map_apply (measurable_const_mul g) hs,
      Measure.count_apply (hs.preimage (measurable_const_mul g)),
      Measure.count_apply hs, himg, (mul_right_injective g⁻¹).encard_image]
  lt_top_of_isCompact _ _ := measure_lt_top zmod2Measure _
  open_pos U _ hU := Measure.count_ne_zero hU

local instance instRegularZMod2Measure : zmod2Measure.Regular where
  outerRegular A _ _ hr := ⟨A, Subset.rfl, isOpen_discrete A, hr⟩
  innerRegular U _ _ hr := ⟨U, Subset.rfl, (Set.toFinite U).isCompact, hr⟩

private def g₁ : ZMod2Group := Multiplicative.ofAdd 1
private lemma univ_zmod2Group : (Finset.univ : Finset ZMod2Group) = {1, g₁} := by decide
private lemma one_ne_g₁ : (1 : ZMod2Group) ≠ g₁ := by decide
private lemma g₁_mul_g₁ : g₁ * g₁ = (1 : ZMod2Group) := by decide
private lemma zmod2Group_eq_one_or_g₁ (x : ZMod2Group) : x = 1 ∨ x = g₁ := by fin_cases x <;> decide

/-- The low-pass averaging filter $\chi(0) = 1/2, \chi(1) = 1/2$ on $G_2$. -/
def zmod2LowPass (_ : ZMod2Group) : ℂ := (2 : ℂ)⁻¹

/-- The high-pass difference filter $\psi(0) = 1/2, \psi(1) = -1/2$ on $G_2$. -/
def zmod2HighPass (x : ZMod2Group) : ℂ := if x = 1 then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹

/-- Concrete 1-channel Haar wavelet filter bank on $G_2$. -/
noncomputable def zmod2FilterBank : LCAFilterBank zmod2Measure Unit :=
  ⟨zmod2LowPass, .of_finite, .of_discrete, fun _ ↦ zmod2HighPass,
    fun _ ↦ .of_finite, fun _ ↦ .of_discrete⟩

/-- The nontrivial sign character $\xi_1 \in \widehat{G}_2$ with $\xi_1(0) = 1, \xi_1(1) = -1$. -/
noncomputable def zmod2SignChar : PontryaginDual ZMod2Group where
  toFun x := if x = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    rcases zmod2Group_eq_one_or_g₁ x with rfl | rfl <;>
      rcases zmod2Group_eq_one_or_g₁ y with rfl | rfl <;> ext <;> simp [one_ne_g₁.symm, g₁_mul_g₁]
  continuous_toFun := continuous_of_discreteTopology

private lemma zmod2SignChar_g₁ : (zmod2SignChar g₁ : ℂ) = -1 := by
  change ((if g₁ = 1 then (1 : Circle) else -1 : Circle) : ℂ) = -1; simp [one_ne_g₁.symm]

private lemma l1FourierTransform_zmod2 (f : ZMod2Group → ℂ) (ξ : PontryaginDual ZMod2Group) :
    PontryaginDual.l1FourierTransform zmod2Measure f ξ = f 1 + f g₁ * star (ξ g₁ : ℂ) := by
  rw [PontryaginDual.l1FourierTransform_def]
  change (∫ x, f x * star (ξ x : ℂ) ∂(Measure.count : Measure ZMod2Group)) = _
  rw [integral_count, univ_zmod2Group, Finset.sum_pair one_ne_g₁, map_one, Circle.coe_one,
    star_one, mul_one]

private lemma char_g₁_eq_one_or_neg_one (ξ : PontryaginDual ZMod2Group) :
    (ξ g₁ : ℂ) = 1 ∨ (ξ g₁ : ℂ) = -1 :=
  sq_eq_one_iff.mp (by rw [sq, ← Circle.coe_mul, ← map_mul, g₁_mul_g₁, map_one, Circle.coe_one])

/-- `zmod2FilterBank` satisfies the Littlewood–Paley condition (Eq. (8)). -/
theorem zmod2FilterBank_isLittlewoodPaley : zmod2FilterBank.IsLittlewoodPaley := by
  refine ⟨.of_forall fun _ ↦ Summable.of_finite, .of_forall fun ξ ↦ ?_⟩
  rw [tsum_fintype, Fintype.sum_unique]
  change ‖PontryaginDual.l1FourierTransform zmod2Measure zmod2LowPass ξ‖ ^ 2 +
    ‖PontryaginDual.l1FourierTransform zmod2Measure zmod2HighPass ξ‖ ^ 2 = 1
  rw [l1FourierTransform_zmod2, l1FourierTransform_zmod2]; dsimp [zmod2LowPass, zmod2HighPass]
  rcases char_g₁_eq_one_or_neg_one ξ with h1 | h1 <;> simp [one_ne_g₁.symm, h1] <;> norm_num

/-- `zmod2FilterBank` forms a semi-discrete Parseval frame (Eq. (7)). -/
theorem zmod2FilterBank_isSemiDiscreteParsevalFrame : zmod2FilterBank.IsSemiDiscreteParsevalFrame :=
  zmod2FilterBank_isLittlewoodPaley.isSemiDiscreteParsevalFrame

/-- `zmod2FilterBank` satisfies Assumption III.1 ($\Gamma_\Psi \in \mathcal{N}(1)$). -/
theorem zmod2FilterBank_hasFrequencyGapNeighborhood : zmod2FilterBank.HasFrequencyGapNeighborhood :=
  (isOpen_discrete _).mem_nhds (by
    rw [LCAFilterBank.mem_frequencyGap_iff]; intro _
    change PontryaginDual.l1FourierTransform zmod2Measure zmod2HighPass 1 = 0
    rw [l1FourierTransform_zmod2]; dsimp [zmod2HighPass]; simp [one_ne_g₁.symm])

private lemma zmod2FilterBank_ψHat_signChar : zmod2FilterBank.ψHat () zmod2SignChar = 1 := by
  change PontryaginDual.l1FourierTransform zmod2Measure zmod2HighPass zmod2SignChar = 1
  rw [l1FourierTransform_zmod2, zmod2SignChar_g₁]; dsimp [zmod2HighPass]
  simp [one_ne_g₁.symm]; norm_num

private lemma zmod2FilterBank_support_ψHat :
    Function.support (zmod2FilterBank.ψHat ()) = {zmod2SignChar} := by
  ext ξ; simp only [Function.mem_support, Set.mem_singleton_iff]
  refine ⟨fun hne ↦ ?_, by rintro rfl; rw [zmod2FilterBank_ψHat_signChar]; exact one_ne_zero⟩
  ext x; rcases zmod2Group_eq_one_or_g₁ x with rfl | rfl
  · rw [map_one, map_one]
  · rcases char_g₁_eq_one_or_neg_one ξ with h1 | h1
    · refine (hne ?_).elim
      change PontryaginDual.l1FourierTransform zmod2Measure zmod2HighPass ξ = 0
      rw [l1FourierTransform_zmod2, h1]; dsimp [zmod2HighPass]; simp [one_ne_g₁.symm]
    · rw [h1, zmod2SignChar_g₁]

/-- Concrete non-trivial test signal $f = \psi \in L^2(G_2)$ for `zmod2FilterBank`. -/
noncomputable def zmod2TestSignal : Lp ℂ 2 zmod2Measure :=
  (zmod2FilterBank.hψ₂ ()).toLp zmod2HighPass

/-- At depth $1$, the internal energy $W_1(f)$ of `zmod2TestSignal` is strictly positive. -/
theorem zmod2FilterBank_layerEnergy_one_pos :
    0 < zmod2FilterBank.toFeatureExtractor.layerEnergy 1 zmod2TestSignal := by
  let μDual := PontryaginDual.plancherelMeasure zmod2Measure
  let F : PontryaginDual ZMod2Group → ℝ := fun ξ ↦
    ‖(lcaFourierEquiv zmod2Measure zmod2TestSignal : PontryaginDual ZMod2Group → ℂ) ξ‖ ^ 2 *
      ‖zmod2FilterBank.ψHat () ξ‖ ^ 2
  have hPF := zmod2FilterBank_isSemiDiscreteParsevalFrame
  have hW1 : zmod2FilterBank.toFeatureExtractor.layerEnergy 1 zmod2TestSignal =
      ‖convOp zmod2Measure (zmod2FilterBank.hψ₁ ()) zmod2TestSignal‖ ^ 2 := by
    have h2 := (hPF zmod2TestSignal).2; rw [tsum_fintype, Fintype.sum_unique] at h2
    linarith [hPF.layerEnergy_one_eq zmod2TestSignal]
  rw [hW1, norm_convOp_sq_eq_integral]
  have hpos_meas : 0 < (μDual {zmod2SignChar}).toReal :=
    ENNReal.toReal_pos (LCAFilterBank.plancherelMeasure_singleton_ne_zero zmod2SignChar)
      (LCAFilterBank.plancherelMeasure_singleton_lt_top zmod2SignChar).ne
  have hle : ∫ ξ in ({zmod2SignChar} : Set (PontryaginDual ZMod2Group)), F ξ ∂μDual ≤
      ∫ ξ, F ξ ∂μDual := setIntegral_le_integral
    (integrable_norm_sq_lcaFourierEquiv_mul zmod2Measure (zmod2FilterBank.hψ₁ ()) zmod2TestSignal)
    (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hFour : (lcaFourierEquiv zmod2Measure zmod2TestSignal :
      PontryaginDual ZMod2Group → ℂ) zmod2SignChar = zmod2FilterBank.ψHat () zmod2SignChar :=
    (LCAFilterBank.ae_plancherelMeasure_iff_forall (μG := zmod2Measure)).mp
      (lcaFourierEquiv_toLp_ae zmod2Measure
        (zmod2FilterBank.hψ₁ ()) (zmod2FilterBank.hψ₂ ())) zmod2SignChar
  have hval : F zmod2SignChar = 1 := by
    dsimp [F]; rw [hFour, zmod2FilterBank_ψHat_signChar, norm_one]; norm_num
  have hcongr : ∫ ξ in ({zmod2SignChar} : Set (PontryaginDual ZMod2Group)), F ξ ∂μDual =
      ∫ _ in ({zmod2SignChar} : Set (PontryaginDual ZMod2Group)), (1 : ℝ) ∂μDual :=
    setIntegral_congr_fun isClosed_singleton.measurableSet fun ξ hξ ↦ by
      rw [Set.mem_singleton_iff.mp hξ]; exact hval
  rw [setIntegral_const, Measure.real, smul_eq_mul, mul_one] at hcongr
  exact (hpos_meas.trans_eq hcongr.symm).trans_le hle

/-- **Intended-Domain Non-Vacuity Theorem ($G_2$)**: `zmod2FilterBank` on $G_2$ satisfies
Eqs. (7)–(8), Assumption III.1, $W_1(f) > 0$, and Theorems III.2 and III.4 with
$\alpha(\Psi, \Gamma) < 1$. -/
theorem zmod2FilterBank_nonvacuous_exponential_decay :
    zmod2FilterBank.IsSemiDiscreteParsevalFrame ∧ zmod2FilterBank.IsLittlewoodPaley ∧
    zmod2FilterBank.HasFrequencyGapNeighborhood ∧
    0 < zmod2FilterBank.toFeatureExtractor.layerEnergy 1 zmod2TestSignal ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ f : Lp ℂ 2 zmod2Measure,
      zmod2FilterBank.toFeatureExtractor.layerEnergy N f ≤ (1 - (2 : ℝ)⁻¹) ^ (N - 1) *
          (‖f‖ ^ 2 - ‖convOp zmod2Measure zmod2FilterBank.hχ₁ f‖ ^ 2)) ∧
    ∃ (Γ : Set (PontryaginDual ZMod2Group)),
      IsSymmetricOpenNhds Γ ∧ Γ ^ 8 ⊆ zmod2FilterBank.frequencyGap ∧
      zmod2FilterBank.lcaDecayFactor Γ < 1 ∧ ∀ (N : ℕ), 1 ≤ N → ∀ f : Lp ℂ 2 zmod2Measure,
        zmod2FilterBank.toFeatureExtractor.layerEnergy N f ≤
          (zmod2FilterBank.lcaDecayFactor Γ) ^ (N - 1) *
            (‖f‖ ^ 2 - ‖convOp zmod2Measure zmod2FilterBank.hχ₁ f‖ ^ 2) := by
  refine ⟨zmod2FilterBank_isSemiDiscreteParsevalFrame, zmod2FilterBank_isLittlewoodPaley,
    zmod2FilterBank_hasFrequencyGapNeighborhood, zmod2FilterBank_layerEnergy_one_pos, ?_, ?_⟩
  · intro N hN f; refine LCAFilterBank.layerEnergy_le_one_sub_inv_pow_of_compactSpace
      zmod2FilterBank_isSemiDiscreteParsevalFrame zmod2FilterBank_hasFrequencyGapNeighborhood
      (S := 2) (fun _ ↦ ⟨{zmod2SignChar}, ?_, by decide⟩) hN f
    rw [zmod2FilterBank_support_ψHat, Finset.coe_singleton]
  · let Γ : Set (PontryaginDual ZMod2Group) := {1}
    have hΓs : IsSymmetricOpenNhds Γ := ⟨isOpen_discrete Γ, Set.mem_singleton 1, inv_one⟩
    have hΓ8 : Γ ^ 8 ⊆ zmod2FilterBank.frequencyGap := by
      rw [show Γ ^ 8 = {1} from one_pow 8, Set.singleton_subset_iff]
      exact zmod2FilterBank.one_mem_frequencyGap zmod2FilterBank_hasFrequencyGapNeighborhood
    exact ⟨Γ, hΓs, hΓ8, zmod2FilterBank.lcaDecayFactor_lt_one_of_discreteTopology hΓs,
      fun N hN f ↦ zmod2FilterBank.layerEnergy_le_lcaDecayFactor_pow
        zmod2FilterBank_isSemiDiscreteParsevalFrame hΓs hΓ8 hN f⟩

/-! #### Non-Degenerate Witness on $G_4 = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ -/

/-- The concrete finite cyclic group $G_4 = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$. -/
abbrev ZMod4Group : Type := Multiplicative (ZMod 4)

/-- Discrete topology on $G_4 = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$. -/
local instance instTopologicalSpaceZMod4Group : TopologicalSpace ZMod4Group := ⊥
local instance instDiscreteTopologyZMod4Group : DiscreteTopology ZMod4Group := ⟨rfl⟩
/-- Discrete measurable space on $G_4 = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$. -/
local instance instMeasurableSpaceZMod4Group : MeasurableSpace ZMod4Group := ⊤
local instance instBorelSpaceZMod4Group : BorelSpace ZMod4Group :=
  ⟨by rw [borel_eq_top_of_discrete]; rfl⟩
/-- Borel measurable space on $\widehat{G}_4$. -/
local instance instMeasurableSpacePontryaginDualZMod4Group :
    MeasurableSpace (PontryaginDual ZMod4Group) := borel (PontryaginDual ZMod4Group)
local instance instBorelSpacePontryaginDualZMod4Group :
    BorelSpace (PontryaginDual ZMod4Group) := ⟨rfl⟩

/-- The counting Haar measure on $G_4 = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$. -/
noncomputable def zmod4Measure : Measure ZMod4Group := Measure.count

local instance instIsFiniteMeasureZMod4Measure : IsFiniteMeasure zmod4Measure :=
  inferInstanceAs (IsFiniteMeasure (Measure.count : Measure ZMod4Group))

local instance instIsHaarMeasureZMod4Measure : zmod4Measure.IsHaarMeasure where
  map_mul_left_eq_self g := by
    ext s hs; have himg : (g * ·) ⁻¹' s = (g⁻¹ * ·) '' s := by ext x; simp
    change (Measure.count.map (g * ·)) s = Measure.count s
    rw [Measure.map_apply (measurable_const_mul g) hs,
      Measure.count_apply (hs.preimage (measurable_const_mul g)),
      Measure.count_apply hs, himg, (mul_right_injective g⁻¹).encard_image]
  lt_top_of_isCompact _ _ := measure_lt_top zmod4Measure _
  open_pos U _ hU := Measure.count_ne_zero hU

local instance instRegularZMod4Measure : zmod4Measure.Regular where
  outerRegular A _ _ hr := ⟨A, Subset.rfl, isOpen_discrete A, hr⟩
  innerRegular U _ _ hr := ⟨U, Subset.rfl, (Set.toFinite U).isCompact, hr⟩

/-- The canonical generator $g_4 = \mathrm{ofAdd}(1) \in G_4$. -/
def zmod4Gen : ZMod4Group := Multiplicative.ofAdd 1

private lemma zmod4Gen_pow_four : zmod4Gen ^ 4 = (1 : ZMod4Group) := by decide

private lemma zmod4Group_eq_pow (x : ZMod4Group) :
    x = 1 ∨ x = zmod4Gen ∨ x = zmod4Gen ^ 2 ∨ x = zmod4Gen ^ 3 := by fin_cases x <;> decide

private lemma zmod4_sum_eq {α : Type*} [AddCommMonoid α] (f : ZMod4Group → α) :
    ∑ x : ZMod4Group, f x = f 1 + f zmod4Gen + f (zmod4Gen ^ 2) + f (zmod4Gen ^ 3) := by
  have huniv : (Finset.univ : Finset ZMod4Group) = {1, zmod4Gen, zmod4Gen ^ 2, zmod4Gen ^ 3} := by
    decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

private lemma zmod4_sum_char (ξ : PontryaginDual ZMod4Group) [Decidable (ξ = 1)] :
    ∑ x : ZMod4Group, star (ξ x : ℂ) = if ξ = 1 then 4 else 0 := by
  let ζ : ℂ := star (ξ zmod4Gen : ℂ)
  have hsum : ∑ x : ZMod4Group, star (ξ x : ℂ) = 1 + ζ + ζ ^ 2 + ζ ^ 3 := by
    rw [zmod4_sum_eq]
    simp only [map_one, Circle.coe_one, star_one, map_pow, Circle.coe_pow, star_pow, ζ]
  rw [hsum]
  by_cases hξ : ξ = 1
  · subst hξ; simp [ζ]; norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hξ h).elim)]
    have hζ_ne_one : ζ ≠ 1 := by
      intro h1
      apply hξ; ext x
      have hξg : (ξ zmod4Gen : ℂ) = 1 := by simpa [ζ] using congrArg star h1
      rcases zmod4Group_eq_pow x with rfl | rfl | rfl | rfl
      · simp
      · exact hξg
      · rw [map_pow, Circle.coe_pow, hξg, one_pow]; simp
      · rw [map_pow, Circle.coe_pow, hξg, one_pow]; simp
    have hζ4 : ζ ^ 4 = 1 := by
      dsimp only [ζ]; rw [← star_pow, ← Circle.coe_pow, ← map_pow, zmod4Gen_pow_four, map_one,
        Circle.coe_one, star_one]
    have hfac : (1 - ζ) * (1 + ζ + ζ ^ 2 + ζ ^ 3) = 0 := by
      calc (1 - ζ) * (1 + ζ + ζ ^ 2 + ζ ^ 3) = 1 - ζ ^ 4 := by ring
        _ = 0 := by rw [hζ4, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ_ne_one.symm)

/-- The uniform low-pass filter $\chi(x) = 1/4$ on $G_4$. -/
def zmod4LowPass (_ : ZMod4Group) : ℂ := (4 : ℂ)⁻¹

/-- The high-pass projection filter $\psi(x) = \delta_1(x) - 1/4$ on $G_4$. -/
def zmod4HighPass (x : ZMod4Group) : ℂ := (if x = 1 then 1 else 0) - (4 : ℂ)⁻¹

/-- Concrete 1-channel scattering filter bank on $G_4$ with $\mathcal{N}(\Psi, \{1\}^2) = 3$ and
strictly interior decay factor $\alpha(\Psi, \{1\}) = 2/3 \in (0, 1)$. -/
noncomputable def zmod4FilterBank : LCAFilterBank zmod4Measure Unit :=
  ⟨zmod4LowPass, .of_finite, .of_discrete, fun _ ↦ zmod4HighPass,
    fun _ ↦ .of_finite, fun _ ↦ .of_discrete⟩

private lemma zmod4FilterBank_χHat (ξ : PontryaginDual ZMod4Group) [Decidable (ξ = 1)] :
    zmod4FilterBank.χHat ξ = if ξ = 1 then 1 else 0 := by
  change PontryaginDual.l1FourierTransform zmod4Measure zmod4LowPass ξ = _
  rw [PontryaginDual.l1FourierTransform_def]
  change (∫ x, (4 : ℂ)⁻¹ * star (ξ x : ℂ) ∂(Measure.count : Measure ZMod4Group)) = _
  rw [integral_count, ← Finset.mul_sum, zmod4_sum_char]
  split_ifs <;> norm_num

private lemma zmod4FilterBank_ψHat (ξ : PontryaginDual ZMod4Group) [Decidable (ξ = 1)] :
    zmod4FilterBank.ψHat () ξ = if ξ = 1 then 0 else 1 := by
  change PontryaginDual.l1FourierTransform zmod4Measure zmod4HighPass ξ = _
  rw [PontryaginDual.l1FourierTransform_def]
  change (∫ x, ((if x = 1 then (1 : ℂ) else 0) - (4 : ℂ)⁻¹) * star (ξ x : ℂ)
    ∂(Measure.count : Measure ZMod4Group)) = _
  rw [integral_count]
  have hsplit : ∑ x : ZMod4Group,
        ((if x = 1 then (1 : ℂ) else 0) - (4 : ℂ)⁻¹) * star (ξ x : ℂ) =
      (∑ x : ZMod4Group, (if x = 1 then (1 : ℂ) else 0) * star (ξ x : ℂ)) -
        (4 : ℂ)⁻¹ * (∑ x : ZMod4Group, star (ξ x : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
  rw [hsplit, zmod4_sum_char]
  have hdelta : (∑ x : ZMod4Group, (if x = 1 then (1 : ℂ) else 0) * star (ξ x : ℂ)) = 1 := by
    simp
  rw [hdelta]; split_ifs <;> norm_num

/-- `zmod4FilterBank` satisfies the Littlewood–Paley condition (Eq. (8)). -/
theorem zmod4FilterBank_isLittlewoodPaley : zmod4FilterBank.IsLittlewoodPaley := by
  classical
  refine ⟨.of_forall fun _ ↦ Summable.of_finite, .of_forall fun ξ ↦ ?_⟩
  rw [tsum_fintype, Fintype.sum_unique, zmod4FilterBank_χHat, zmod4FilterBank_ψHat]
  split_ifs <;> simp

/-- `zmod4FilterBank` forms a semi-discrete Parseval frame (Eq. (7)). -/
theorem zmod4FilterBank_isSemiDiscreteParsevalFrame : zmod4FilterBank.IsSemiDiscreteParsevalFrame :=
  zmod4FilterBank_isLittlewoodPaley.isSemiDiscreteParsevalFrame

/-- `zmod4FilterBank` satisfies Assumption III.1 ($\Gamma_\Psi = \{1\} \in \mathcal{N}(1)$). -/
theorem zmod4FilterBank_hasFrequencyGapNeighborhood : zmod4FilterBank.HasFrequencyGapNeighborhood :=
  (isOpen_discrete _).mem_nhds (by
    classical
    rw [LCAFilterBank.mem_frequencyGap_iff]; intro _; rw [zmod4FilterBank_ψHat]; simp)

/-- On $G_4$ with $\Gamma = \{1\}$, the covering number is $\mathcal{N}(\Psi, \Gamma^2) = 3$. -/
theorem zmod4FilterBank_coveringNumber_singleton :
    zmod4FilterBank.coveringNumber (({1} : Set (PontryaginDual ZMod4Group)) ^ 2) = 3 := by
  classical
  have hcard_dual : Fintype.card (PontryaginDual ZMod4Group) = 4 :=
    (LCAFilterBank.card_pontryaginDual_eq_card zmod4Measure).trans
      (by decide : Fintype.card ZMod4Group = 4)
  have hsupp : Function.support (zmod4FilterBank.ψHat ()) =
      ((Finset.univ.erase (1 : PontryaginDual ZMod4Group) : Finset _) : Set _) := by
    ext ξ; simp [Function.mem_support, zmod4FilterBank_ψHat]
  have hcard_erase : (Finset.univ.erase (1 : PontryaginDual ZMod4Group)).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_dual]
  have hpow : ({1} : Set (PontryaginDual ZMod4Group)) ^ 2 = {1} := one_pow 2
  rw [hpow]
  refine le_antisymm ?_ (le_sInf ?_)
  · refine zmod4FilterBank.coveringNumber_le_of_forall_isCoveredByTranslates {1} (fun _ ↦ ?_)
    refine ⟨Finset.univ.erase 1, hcard_erase.le, ?_⟩
    rw [hsupp]; intro ξ hξ
    exact Set.mem_biUnion (Finset.mem_coe.mp hξ) ⟨1, Set.mem_singleton 1, mul_one ξ⟩
  · rintro _ ⟨n, rfl, hn⟩
    obtain ⟨F, hFcard, hFcov⟩ := hn ()
    have hsub : (Finset.univ.erase (1 : PontryaginDual ZMod4Group)) ⊆ F := by
      intro ξ hξ
      have hmem := hFcov (hsupp ▸ Finset.mem_coe.mpr hξ)
      rcases Set.mem_iUnion₂.mp hmem with ⟨η, hηF, ζ, hζ1, hmul⟩
      dsimp only at hmul
      rw [Set.mem_singleton_iff.mp hζ1, mul_one] at hmul
      exact hmul ▸ hηF
    have h3le : 3 ≤ n := by
      calc 3 = (Finset.univ.erase (1 : PontryaginDual ZMod4Group)).card := hcard_erase.symm
        _ ≤ F.card := Finset.card_le_card hsub
        _ ≤ n := hFcard
    exact Nat.cast_le.mpr h3le

/-- On $G_4$ with $\Gamma = \{1\}$, the Theorem III.4 decay factor is strictly interior:
$\alpha(\Psi, \{1\}) = 2 / 3 \in (0, 1)$. -/
theorem zmod4FilterBank_lcaDecayFactor_singleton :
    zmod4FilterBank.lcaDecayFactor ({1} : Set (PontryaginDual ZMod4Group)) = 2 / 3 := by
  have hΓ : IsSymmetricOpenNhds ({1} : Set (PontryaginDual ZMod4Group)) :=
    ⟨isOpen_discrete _, Set.mem_singleton 1, inv_one⟩
  rw [zmod4FilterBank.lcaDecayFactor_of_coveringNumber_eq_coe_of_ne_zero
    zmod4FilterBank_coveringNumber_singleton (by decide)]
  have h2 : ({1} : Set (PontryaginDual ZMod4Group)) ^ 2 = {1} := one_pow 2
  have h4 : ({1} : Set (PontryaginDual ZMod4Group)) ^ 4 = {1} := one_pow 4
  rw [h2, h4]
  have hpos : 0 < ((PontryaginDual.plancherelMeasure zmod4Measure)
      ({1} : Set (PontryaginDual ZMod4Group))).toReal :=
    ENNReal.toReal_pos (LCAFilterBank.plancherelMeasure_singleton_ne_zero 1)
      (LCAFilterBank.plancherelMeasure_singleton_lt_top 1).ne
  have hne : ((PontryaginDual.plancherelMeasure zmod4Measure)
      ({1} : Set (PontryaginDual ZMod4Group))).toReal ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  field_simp [hne]; ring

/-- Concrete non-trivial test signal $f = \delta_1 - \delta_{g_4} \in L^2(G_4)$ with
$W_1(f) = 2 > 0$ and $W_2(f) = 1 > 0$. -/
def zmod4TestFun (x : ZMod4Group) : ℂ :=
  if x = 1 then 1 else if x = zmod4Gen then -1 else 0

/-- $L^2(G_4)$ version of `zmod4TestFun`. -/
noncomputable def zmod4TestSignal : Lp ℂ 2 zmod4Measure :=
  (MemLp.of_discrete (f := zmod4TestFun) (p := 2) (μ := zmod4Measure)).toLp zmod4TestFun

private lemma l1FourierTransform_zmod4_eval_one (f : ZMod4Group → ℂ) :
    PontryaginDual.l1FourierTransform zmod4Measure f 1 = ∑ x : ZMod4Group, f x := by
  rw [PontryaginDual.l1FourierTransform_def]
  change (∫ x, f x * star ((1 : PontryaginDual ZMod4Group) x : ℂ)
    ∂(Measure.count : Measure ZMod4Group)) = _
  rw [integral_count]
  simp

private lemma plancherelMeasure_zmod4_singleton_one :
    ((PontryaginDual.plancherelMeasure zmod4Measure)
      ({1} : Set (PontryaginDual ZMod4Group))).toReal = 1 / 4 := by
  classical
  let μDual := PontryaginDual.plancherelMeasure zmod4Measure
  let χLp : Lp ℂ 2 zmod4Measure := zmod4FilterBank.hχ₂.toLp zmod4FilterBank.χ
  have hnorm_time : ‖χLp‖ ^ 2 = 1 / 4 := by
    dsimp only [χLp]
    rw [norm_sq_toLp_eq_integral zmod4FilterBank.hχ₂]
    change (∫ _x : ZMod4Group, ‖(4 : ℂ)⁻¹‖ ^ 2 ∂(Measure.count : Measure ZMod4Group)) = 1 / 4
    rw [integral_count, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card ZMod4Group = 4 := by decide
    rw [hcard]; norm_num
  have hnorm_freq : ‖χLp‖ ^ 2 = (μDual ({1} : Set (PontryaginDual ZMod4Group))).toReal := by
    rw [← (lcaFourierEquiv zmod4Measure).norm_map χLp]
    have htoLp : (Lp.memLp (lcaFourierEquiv zmod4Measure χLp)).toLp
        (lcaFourierEquiv zmod4Measure χLp) = lcaFourierEquiv zmod4Measure χLp :=
      Lp.ext (Lp.memLp _).coeFn_toLp
    rw [← htoLp, norm_sq_toLp_eq_integral (Lp.memLp _)]
    have hae : (fun ξ ↦ ‖(lcaFourierEquiv zmod4Measure χLp : PontryaginDual ZMod4Group → ℂ) ξ‖ ^ 2)
        =ᵐ[μDual] ({1} : Set (PontryaginDual ZMod4Group)).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [lcaFourierEquiv_toLp_ae zmod4Measure
        zmod4FilterBank.hχ₁ zmod4FilterBank.hχ₂] with ξ hξ
      dsimp only [χLp]; rw [hξ]
      change ‖zmod4FilterBank.χHat ξ‖ ^ 2 = _
      rw [zmod4FilterBank_χHat]
      by_cases h1 : ξ = 1 <;> simp [h1]
    rw [integral_congr_ae hae, integral_indicator_const (1 : ℝ) isClosed_singleton.measurableSet,
      Measure.real_def, smul_eq_mul, mul_one]
  linarith

/-- On $G_4$, `zmod4TestSignal` has strictly positive depth-1 and depth-2 scattering energies
$W_1(f) = 2 > 0$ and $W_2(f) = 1 > 0$. -/
theorem zmod4FilterBank_layerEnergy_one_and_two_pos :
    zmod4FilterBank.toFeatureExtractor.layerEnergy 1 zmod4TestSignal = 2 ∧
      zmod4FilterBank.toFeatureExtractor.layerEnergy 2 zmod4TestSignal = 1 := by
  classical
  let μDual := PontryaginDual.plancherelMeasure zmod4Measure
  have hPF := zmod4FilterBank_isSemiDiscreteParsevalFrame
  have hf1 : Integrable zmod4TestFun zmod4Measure := .of_finite
  have hf2 : MemLp zmod4TestFun 2 zmod4Measure := .of_discrete
  have hnorm_f : ‖zmod4TestSignal‖ ^ 2 = 2 := by
    rw [zmod4TestSignal, norm_sq_toLp_eq_integral hf2]
    change (∫ x : ZMod4Group, ‖zmod4TestFun x‖ ^ 2 ∂(Measure.count : Measure ZMod4Group)) = 2
    rw [integral_count, zmod4_sum_eq]
    simp only [zmod4TestFun, ↓reduceIte, show zmod4Gen ≠ 1 by decide,
      show zmod4Gen ^ 2 ≠ 1 by decide, show zmod4Gen ^ 2 ≠ zmod4Gen by decide,
      show zmod4Gen ^ 3 ≠ 1 by decide, show zmod4Gen ^ 3 ≠ zmod4Gen by decide,
      norm_one, norm_neg, norm_zero]
    norm_num
  have hhat_f_one : PontryaginDual.l1FourierTransform zmod4Measure zmod4TestFun 1 = 0 := by
    rw [l1FourierTransform_zmod4_eval_one, zmod4_sum_eq]
    simp only [zmod4TestFun, ↓reduceIte, show zmod4Gen ≠ 1 by decide,
      show zmod4Gen ^ 2 ≠ 1 by decide, show zmod4Gen ^ 2 ≠ zmod4Gen by decide,
      show zmod4Gen ^ 3 ≠ 1 by decide, show zmod4Gen ^ 3 ≠ zmod4Gen by decide]
    ring
  have hconv_χ_f : convOp zmod4Measure zmod4FilterBank.hχ₁ zmod4TestSignal = 0 := by
    refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
    rw [norm_convOp_sq_eq_integral zmod4Measure zmod4FilterBank.hχ₁ zmod4TestSignal]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [lcaFourierEquiv_toLp_ae zmod4Measure hf1 hf2] with ξ hξ
    change ‖(lcaFourierEquiv zmod4Measure zmod4TestSignal : PontryaginDual ZMod4Group → ℂ) ξ‖ ^ 2 *
      ‖zmod4FilterBank.χHat ξ‖ ^ 2 = 0
    rw [zmod4FilterBank_χHat]
    by_cases h1 : ξ = 1
    · subst h1; rw [zmod4TestSignal, hξ, hhat_f_one]; simp
    · simp [h1]
  have hW1 : zmod4FilterBank.toFeatureExtractor.layerEnergy 1 zmod4TestSignal = 2 := by
    rw [hPF.layerEnergy_one_eq zmod4TestSignal, hconv_χ_f, norm_zero, zero_pow two_ne_zero,
      sub_zero, hnorm_f]
  have hconv_ψ_f : convOp zmod4Measure (zmod4FilterBank.hψ₁ ()) zmod4TestSignal =
      zmod4TestSignal := by
    apply (lcaFourierEquiv zmod4Measure).injective
    apply Lp.ext
    filter_upwards [lcaFourierEquiv_convOp_ae zmod4Measure (zmod4FilterBank.hψ₁ ()) zmod4TestSignal,
      lcaFourierEquiv_toLp_ae zmod4Measure hf1 hf2] with ξ h1 h2
    rw [h1]
    change (lcaFourierEquiv zmod4Measure zmod4TestSignal : PontryaginDual ZMod4Group → ℂ) ξ *
      zmod4FilterBank.ψHat () ξ = _
    rw [zmod4FilterBank_ψHat]
    by_cases hξ : ξ = 1
    · subst hξ; rw [zmod4TestSignal, h2, hhat_f_one]; simp
    · simp [hξ]
  let u : Lp ℂ 2 zmod4Measure := modulusLp zmod4Measure zmod4TestSignal
  have hu_eq : u = (MemLp.of_discrete (f := fun x ↦ (‖zmod4TestFun x‖ : ℂ)) (p := 2)
      (μ := zmod4Measure)).toLp (fun x ↦ (‖zmod4TestFun x‖ : ℂ)) := by
    apply Lp.ext
    filter_upwards [coeFn_modulusLp zmod4Measure zmod4TestSignal, hf2.coeFn_toLp,
      (MemLp.of_discrete (f := fun x ↦ (‖zmod4TestFun x‖ : ℂ)) (p := 2)
        (μ := zmod4Measure)).coeFn_toLp] with x h1 h2 h3
    rw [h1, zmod4TestSignal, h2, h3]
  have hhat_u_one :
      PontryaginDual.l1FourierTransform zmod4Measure (fun x ↦ (‖zmod4TestFun x‖ : ℂ)) 1 = 2 := by
    rw [l1FourierTransform_zmod4_eval_one, zmod4_sum_eq]
    simp only [zmod4TestFun, ↓reduceIte, show zmod4Gen ≠ 1 by decide,
      show zmod4Gen ^ 2 ≠ 1 by decide, show zmod4Gen ^ 2 ≠ zmod4Gen by decide,
      show zmod4Gen ^ 3 ≠ 1 by decide, show zmod4Gen ^ 3 ≠ zmod4Gen by decide,
      norm_one, norm_neg, norm_zero, Complex.ofReal_one, Complex.ofReal_zero]
    norm_num
  have hnorm_u_χ : ‖convOp zmod4Measure zmod4FilterBank.hχ₁ u‖ ^ 2 = 1 := by
    rw [norm_convOp_sq_eq_integral zmod4Measure zmod4FilterBank.hχ₁ u]
    have hae : (fun ξ ↦ ‖(lcaFourierEquiv zmod4Measure u : PontryaginDual ZMod4Group → ℂ) ξ‖ ^ 2 *
          ‖zmod4FilterBank.χHat ξ‖ ^ 2) =ᵐ[μDual]
        ({1} : Set (PontryaginDual ZMod4Group)).indicator (fun _ ↦ (4 : ℝ)) := by
      have hu1 : Integrable (fun x ↦ (‖zmod4TestFun x‖ : ℂ)) zmod4Measure := .of_finite
      have hu2 : MemLp (fun x ↦ (‖zmod4TestFun x‖ : ℂ)) 2 zmod4Measure := .of_discrete
      filter_upwards [lcaFourierEquiv_toLp_ae zmod4Measure hu1 hu2] with ξ hξ
      rw [zmod4FilterBank_χHat]
      by_cases h1 : ξ = 1
      · subst h1; rw [hu_eq, hξ, hhat_u_one]; norm_num
      · simp [h1]
    change (∫ ξ, ‖(lcaFourierEquiv zmod4Measure u : PontryaginDual ZMod4Group → ℂ) ξ‖ ^ 2 *
      ‖zmod4FilterBank.χHat ξ‖ ^ 2 ∂μDual) = 1
    rw [integral_congr_ae hae, integral_indicator_const (4 : ℝ) isClosed_singleton.measurableSet,
      Measure.real_def, smul_eq_mul, plancherelMeasure_zmod4_singleton_one]
    norm_num
  have hW2 : zmod4FilterBank.toFeatureExtractor.layerEnergy 2 zmod4TestSignal = 1 := by
    have hE2 : zmod4FilterBank.toFeatureExtractor.layerEnergy 2 zmod4TestSignal =
        ‖convOp zmod4Measure (zmod4FilterBank.hψ₁ ()) u‖ ^ 2 := by
      rw [FeatureExtractor.layerEnergy_def, tsum_fintype]
      have hcard : ∀ p : Path (fun _ : ℕ ↦ Unit) 2,
          p = Path.snoc (Path.snoc Path.nil ()) () := by
        intro p
        cases p with
        | snoc q i =>
          cases q with
          | snoc r j =>
            cases r with
            | nil => cases i; cases j; rfl
      have huniq : (Finset.univ : Finset (Path (fun _ : ℕ ↦ Unit) 2)) =
          {Path.snoc (Path.snoc Path.nil ()) ()} := by
        ext p; simp [hcard p]
      rw [huniq, Finset.sum_singleton]
      change ‖modulusLp zmod4Measure (convOp zmod4Measure (zmod4FilterBank.hψ₁ ())
        (modulusLp zmod4Measure (convOp zmod4Measure (zmod4FilterBank.hψ₁ ()) zmod4TestSignal)))‖
        ^ 2 = _
      rw [hconv_ψ_f, norm_modulusLp]
    have hPFu := (hPF u).2
    rw [tsum_fintype, Fintype.sum_unique] at hPFu
    have hnorm_u : ‖u‖ ^ 2 = 2 := by
      dsimp only [u]; rw [norm_modulusLp, hnorm_f]
    linarith
  exact ⟨hW1, hW2⟩

/-- **Non-Degenerate Intended-Domain Non-Vacuity Theorem ($G_4$)**: `zmod4FilterBank` on
$G_4 = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ satisfies Eqs. (7)–(8), Assumption III.1,
strictly positive energies at depths $1$ and $2$ ($W_1(f) = 2 > 0$, $W_2(f) = 1 > 0$), a strictly
interior Theorem III.4 decay factor $\alpha(\Psi, \{1\}) = 2/3 \in (0, 1)$, and the exponential
decay bounds of Theorems III.2 and III.4. -/
theorem zmod4FilterBank_nonvacuous_strict_interior_decay :
    zmod4FilterBank.IsSemiDiscreteParsevalFrame ∧ zmod4FilterBank.IsLittlewoodPaley ∧
    zmod4FilterBank.HasFrequencyGapNeighborhood ∧
    0 < zmod4FilterBank.toFeatureExtractor.layerEnergy 1 zmod4TestSignal ∧
    0 < zmod4FilterBank.toFeatureExtractor.layerEnergy 2 zmod4TestSignal ∧
    zmod4FilterBank.lcaDecayFactor ({1} : Set (PontryaginDual ZMod4Group)) = 2 / 3 ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ f : Lp ℂ 2 zmod4Measure,
      zmod4FilterBank.toFeatureExtractor.layerEnergy N f ≤ (2 / 3 : ℝ) ^ (N - 1) *
        (‖f‖ ^ 2 - ‖convOp zmod4Measure zmod4FilterBank.hχ₁ f‖ ^ 2)) := by
  have hΓ : IsSymmetricOpenNhds ({1} : Set (PontryaginDual ZMod4Group)) :=
    ⟨isOpen_discrete _, Set.mem_singleton 1, inv_one⟩
  have hΓ8 : ({1} : Set (PontryaginDual ZMod4Group)) ^ 8 ⊆ zmod4FilterBank.frequencyGap := by
    rw [show ({1} : Set (PontryaginDual ZMod4Group)) ^ 8 = {1} from one_pow 8,
      Set.singleton_subset_iff]
    exact zmod4FilterBank.one_mem_frequencyGap zmod4FilterBank_hasFrequencyGapNeighborhood
  have ⟨hW1, hW2⟩ := zmod4FilterBank_layerEnergy_one_and_two_pos
  refine ⟨zmod4FilterBank_isSemiDiscreteParsevalFrame, zmod4FilterBank_isLittlewoodPaley,
    zmod4FilterBank_hasFrequencyGapNeighborhood, by linarith, by linarith,
    zmod4FilterBank_lcaDecayFactor_singleton, fun N hN f ↦ ?_⟩
  simpa only [zmod4FilterBank_lcaDecayFactor_singleton] using
    zmod4FilterBank.layerEnergy_le_lcaDecayFactor_pow
      zmod4FilterBank_isSemiDiscreteParsevalFrame hΓ hΓ8 hN f

end ConcreteNonVacuityWitness

end Papers.arxiv_2502_15004
