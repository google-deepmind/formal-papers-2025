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

public import Papers.arxiv_2502_15004.LCAConvolution

/-!
# Symmetric Dual Neighborhoods, Ruzsa's Covering Lemma, and Appendix D Auxiliary Filter

This module formalizes the harmonic-analytic and additive-combinatorial ingredients of Theorem III.4
and Appendix D of Max Getter, *"Digital implementations of deep feature extractors are intrinsically
informative"* (`arXiv:2502.15004v3`):

1. **Symmetric open and precompact dual neighborhoods** (`IsSymmetricOpenNhds`,
   `IsPrecompactSymmetricOpenNhds`, `exists_isPrecompactSymmetricOpenNhds_pow_eight_subset`,
   `exists_isSymmetricOpenNhds_pow_eight_subset`): for every neighborhood $U \in \mathcal{N}(1)$ in
   the Pontryagin dual $\widehat{G}$ of an LCA group $G$, there exists a precompact open symmetric
   neighborhood $\Gamma = \Gamma^{-1}$ of $1 \in \widehat{G}$ such that $\Gamma^8 \subseteq U$ and
   $0 < \mu_{\widehat{G}}(\Gamma^k) < \infty$ for all $k \ge 1$.
2. **Ruzsa's covering lemma on LCA groups** (`ruzsa_covering_finset`, Theorem III.4 Eq. (10) and
   Appendix D line 500): for any symmetric open neighborhood $\Gamma \subseteq \widehat{G}$ of
   finite Haar measure and any $A \subseteq \widehat{G}$ with
   $\mu_{\widehat{G}}(\Gamma \cdot A) < \infty$, there exists a finite subset $F \subseteq A$ with
   $\#F \le \lfloor \mu_{\widehat{G}}(\Gamma \cdot A) / \mu_{\widehat{G}}(\Gamma) \rfloor$ such that
   $A \subseteq \bigcup_{\xi \in F} \xi \Gamma^2$.
3. **Appendix D auxiliary filter $\phi \in L^1(G) \cap L^2(G)$** (`auxWaveLp`, `auxTimeFilter`,
   `auxDualFilter`, `l1FourierTransform_auxTimeFilter_eq`, `auxDualFilter_ge_of_mem_pow_two`):
   constructs $\phi \ge 0$ in $L^1(G) \cap L^2(G)$ whose Fourier transform is the normalized dual
   autoconvolution $\widehat{\phi} = (\mathbf{1}_{\Gamma^4} * \mathbf{1}_{\Gamma^4}) /
   \mu_{\widehat{G}}(\Gamma^4)$, proves $0 \le \widehat{\phi} \le 1$,
   $\mathrm{supp}(\widehat{\phi}) \subseteq \Gamma^8$, and establishes Appendix D Eq. (17)
   ($\widehat{\phi}(\xi) \ge \mu_{\widehat{G}}(\Gamma^2) / \mu_{\widehat{G}}(\Gamma^4)$ for all
   $\xi \in \Gamma^2$).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise InnerProductSpace BigOperators

namespace Papers.arxiv_2502_15004

universe u

/-! ### Section 1: Symmetric Open and Precompact Neighborhoods in $\widehat{G}$ -/

section SymmetricNhds

variable {G : Type u} [CommGroup G] [TopologicalSpace G]

private lemma set_pow_mono_left {s t : Set (PontryaginDual G)} (hst : s ⊆ t) (k : ℕ) :
    s ^ k ⊆ t ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]
  | succ k ih => rw [pow_succ, pow_succ]; exact Set.mul_subset_mul ih hst

/-- A subset $\Gamma \subseteq \widehat{G}$ is a symmetric open neighborhood of the trivial
character $1 \in \widehat{G}$ if $\Gamma$ is open, $1 \in \Gamma$, and $\Gamma^{-1} = \Gamma$
(Theorem III.4, line 359). -/
@[expose] def IsSymmetricOpenNhds (Γ : Set (PontryaginDual G)) : Prop :=
  IsOpen Γ ∧ (1 : PontryaginDual G) ∈ Γ ∧ Γ⁻¹ = Γ

/-- A subset $\Gamma \subseteq \widehat{G}$ is a precompact symmetric open neighborhood of
$1 \in \widehat{G}$ if it is a symmetric open neighborhood of $1$ with compact closure. -/
@[expose] def IsPrecompactSymmetricOpenNhds (Γ : Set (PontryaginDual G)) : Prop :=
  IsSymmetricOpenNhds Γ ∧ IsCompact (closure Γ)

namespace IsSymmetricOpenNhds

theorem isOpen {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ) : IsOpen Γ := h.1

theorem one_mem {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ) :
    (1 : PontryaginDual G) ∈ Γ := h.2.1

theorem inv_eq {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ) : Γ⁻¹ = Γ := h.2.2

theorem inv_mem {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ)
    {ξ : PontryaginDual G} (hξ : ξ ∈ Γ) : ξ⁻¹ ∈ Γ := by
  rw [← h.inv_eq]; exact Set.inv_mem_inv.mpr hξ

theorem nonempty {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ) : Γ.Nonempty :=
  ⟨1, h.one_mem⟩

theorem mem_nhds_one {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ) :
    Γ ∈ 𝓝 (1 : PontryaginDual G) :=
  h.isOpen.mem_nhds h.one_mem

/-- The identity character $1 \in \widehat{G}$ belongs to $\Gamma^k$ for all $k \in \mathbb{N}$. -/
theorem one_mem_pow {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ) (k : ℕ) :
    (1 : PontryaginDual G) ∈ Γ ^ k := by
  induction k with
  | zero => rw [pow_zero]; exact Set.one_mem_one
  | succ k ih => rw [pow_succ]; exact ⟨1, ih, 1, h.one_mem, mul_one 1⟩

theorem nonempty_pow {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ) (k : ℕ) :
    (Γ ^ k).Nonempty :=
  ⟨1, h.one_mem_pow k⟩

/-- Every power $\Gamma^k$ of a symmetric neighborhood $\Gamma$ satisfies
$(\Gamma^k)^{-1} = \Gamma^k$. -/
theorem inv_pow {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ) (k : ℕ) :
    (Γ ^ k)⁻¹ = Γ ^ k := by
  induction k with
  | zero => rw [pow_zero, inv_one]
  | succ k ih => rw [pow_succ, mul_inv_rev, h.inv_eq, ih, mul_comm]

theorem inv_mem_pow {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ) (k : ℕ)
    {ξ : PontryaginDual G} (hξ : ξ ∈ Γ ^ k) : ξ⁻¹ ∈ Γ ^ k := by
  rw [← h.inv_pow k]; exact Set.inv_mem_inv.mpr hξ

/-- For every $k \ge 1$, $\Gamma^k$ is open in $\widehat{G}$. -/
theorem isOpen_pow {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ)
    (k : ℕ) (hk : 1 ≤ k := by decide) : IsOpen (Γ ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ]; exact h.isOpen.mul_left

/-- For every $k \ge 1$, $\Gamma^k$ is again a symmetric open neighborhood of
$1 \in \widehat{G}$. -/
theorem pow {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ)
    (k : ℕ) (hk : 1 ≤ k := by decide) : IsSymmetricOpenNhds (Γ ^ k) :=
  ⟨h.isOpen_pow k hk, h.one_mem_pow k, h.inv_pow k⟩

/-- Monotonicity of powers $\Gamma^j \subseteq \Gamma^k$ for $j \le k$ (since $1 \in \Gamma$). -/
theorem pow_mono {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ)
    {j k : ℕ} (hjk : j ≤ k) : Γ ^ j ⊆ Γ ^ k := by
  induction hjk with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    intro ξ hξ; rw [pow_succ]; exact ⟨ξ, ih hξ, 1, h.one_mem, mul_one ξ⟩

theorem subset_pow {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ)
    {k : ℕ} (hk : 1 ≤ k := by decide) : Γ ⊆ Γ ^ k := by
  simpa only [pow_one] using h.pow_mono hk

section Measure

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
  (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]

/-- Every symmetric open neighborhood $\Gamma$ of $1 \in \widehat{G}$ has strictly positive
Plancherel Haar measure. -/
theorem measure_pos {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ) :
    0 < (PontryaginDual.plancherelMeasure μG) Γ :=
  h.isOpen.measure_pos (PontryaginDual.plancherelMeasure μG) h.nonempty

theorem measure_ne_zero {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ) :
    (PontryaginDual.plancherelMeasure μG) Γ ≠ 0 :=
  (h.measure_pos μG).ne'

/-- For every $k \ge 1$, $\Gamma^k$ has strictly positive Plancherel Haar measure. -/
theorem measure_pow_pos {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ)
    (k : ℕ) (hk : 1 ≤ k := by decide) :
    0 < (PontryaginDual.plancherelMeasure μG) (Γ ^ k) :=
  (h.isOpen_pow k hk).measure_pos (PontryaginDual.plancherelMeasure μG) (h.nonempty_pow k)

theorem measure_pow_ne_zero {Γ : Set (PontryaginDual G)} (h : IsSymmetricOpenNhds Γ)
    (k : ℕ) (hk : 1 ≤ k := by decide) :
    (PontryaginDual.plancherelMeasure μG) (Γ ^ k) ≠ 0 :=
  (h.measure_pow_pos μG k hk).ne'

end Measure

end IsSymmetricOpenNhds

namespace IsPrecompactSymmetricOpenNhds

theorem isSymmetricOpenNhds {Γ : Set (PontryaginDual G)}
    (h : IsPrecompactSymmetricOpenNhds Γ) : IsSymmetricOpenNhds Γ := h.1

theorem isCompact_closure {Γ : Set (PontryaginDual G)}
    (h : IsPrecompactSymmetricOpenNhds Γ) : IsCompact (closure Γ) := h.2

theorem isOpen {Γ : Set (PontryaginDual G)} (h : IsPrecompactSymmetricOpenNhds Γ) : IsOpen Γ :=
  h.1.isOpen

theorem one_mem {Γ : Set (PontryaginDual G)} (h : IsPrecompactSymmetricOpenNhds Γ) :
    (1 : PontryaginDual G) ∈ Γ := h.1.one_mem

theorem inv_eq {Γ : Set (PontryaginDual G)} (h : IsPrecompactSymmetricOpenNhds Γ) : Γ⁻¹ = Γ :=
  h.1.inv_eq

theorem isOpen_pow {Γ : Set (PontryaginDual G)} (h : IsPrecompactSymmetricOpenNhds Γ)
    (k : ℕ) (hk : 1 ≤ k := by decide) : IsOpen (Γ ^ k) :=
  h.1.isOpen_pow k hk

theorem one_mem_pow {Γ : Set (PontryaginDual G)} (h : IsPrecompactSymmetricOpenNhds Γ) (k : ℕ) :
    (1 : PontryaginDual G) ∈ Γ ^ k := h.1.one_mem_pow k

theorem inv_pow {Γ : Set (PontryaginDual G)} (h : IsPrecompactSymmetricOpenNhds Γ) (k : ℕ) :
    (Γ ^ k)⁻¹ = Γ ^ k := h.1.inv_pow k

theorem inv_mem_pow {Γ : Set (PontryaginDual G)} (h : IsPrecompactSymmetricOpenNhds Γ) (k : ℕ)
    {ξ : PontryaginDual G} (hξ : ξ ∈ Γ ^ k) : ξ⁻¹ ∈ Γ ^ k :=
  h.1.inv_mem_pow k hξ

theorem pow_mono {Γ : Set (PontryaginDual G)} (h : IsPrecompactSymmetricOpenNhds Γ)
    {j k : ℕ} (hjk : j ≤ k) : Γ ^ j ⊆ Γ ^ k := h.1.pow_mono hjk

/-- For every $k \in \mathbb{N}$, $(\overline{\Gamma})^k$ is compact in $\widehat{G}$. -/
theorem isCompact_closure_pow {Γ : Set (PontryaginDual G)}
    (h : IsPrecompactSymmetricOpenNhds Γ) (k : ℕ) : IsCompact (closure Γ ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isCompact_singleton
  | succ k ih => rw [pow_succ]; exact ih.mul h.isCompact_closure

/-- For every $k \in \mathbb{N}$, $\overline{\Gamma^k}$ is compact in $\widehat{G}$. -/
theorem isCompact_closure_of_pow {Γ : Set (PontryaginDual G)}
    (h : IsPrecompactSymmetricOpenNhds Γ) (k : ℕ) : IsCompact (closure (Γ ^ k)) :=
  (h.isCompact_closure_pow k).of_isClosed_subset isClosed_closure
    (closure_minimal (set_pow_mono_left subset_closure k) (h.isCompact_closure_pow k).isClosed)

/-- For every $k \ge 1$, $\Gamma^k$ is again a precompact symmetric open neighborhood of
$1 \in \widehat{G}$. -/
theorem pow {Γ : Set (PontryaginDual G)} (h : IsPrecompactSymmetricOpenNhds Γ)
    (k : ℕ) (hk : 1 ≤ k := by decide) : IsPrecompactSymmetricOpenNhds (Γ ^ k) :=
  ⟨h.1.pow k hk, h.isCompact_closure_of_pow k⟩

section Measure

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
  (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]

/-- For every $k \in \mathbb{N}$, $\Gamma^k$ has finite Plancherel Haar measure
$\mu_{\widehat{G}}(\Gamma^k) < \infty$. -/
theorem measure_pow_lt_top {Γ : Set (PontryaginDual G)}
    (h : IsPrecompactSymmetricOpenNhds Γ) (k : ℕ) :
    (PontryaginDual.plancherelMeasure μG) (Γ ^ k) < ∞ :=
  (measure_mono (set_pow_mono_left subset_closure k)).trans_lt
    (h.isCompact_closure_pow k).measure_lt_top

theorem measure_lt_top {Γ : Set (PontryaginDual G)} (h : IsPrecompactSymmetricOpenNhds Γ) :
    (PontryaginDual.plancherelMeasure μG) Γ < ∞ := by
  simpa only [pow_one] using h.measure_pow_lt_top μG 1

theorem measure_pow_pos {Γ : Set (PontryaginDual G)} (h : IsPrecompactSymmetricOpenNhds Γ)
    (k : ℕ) (hk : 1 ≤ k := by decide) :
    0 < (PontryaginDual.plancherelMeasure μG) (Γ ^ k) :=
  h.1.measure_pow_pos μG k hk

/-- For every $k \ge 1$, the real-valued Plancherel Haar measure
$(\mu_{\widehat{G}}(\Gamma^k)).\mathrm{toReal}$ is strictly positive. -/
theorem toReal_measure_pow_pos {Γ : Set (PontryaginDual G)}
    (h : IsPrecompactSymmetricOpenNhds Γ) (k : ℕ) (hk : 1 ≤ k := by decide) :
    0 < ((PontryaginDual.plancherelMeasure μG) (Γ ^ k)).toReal :=
  ENNReal.toReal_pos (h.1.measure_pow_ne_zero μG k hk) (h.measure_pow_lt_top μG k).ne

theorem toReal_measure_pos {Γ : Set (PontryaginDual G)} (h : IsPrecompactSymmetricOpenNhds Γ) :
    0 < ((PontryaginDual.plancherelMeasure μG) Γ).toReal := by
  simpa only [pow_one] using h.toReal_measure_pow_pos μG 1

theorem toReal_measure_pow_mono {Γ : Set (PontryaginDual G)}
    (h : IsPrecompactSymmetricOpenNhds Γ) {j k : ℕ} (hjk : j ≤ k) :
    ((PontryaginDual.plancherelMeasure μG) (Γ ^ j)).toReal ≤
      ((PontryaginDual.plancherelMeasure μG) (Γ ^ k)).toReal :=
  ENNReal.toReal_mono (h.measure_pow_lt_top μG k).ne (measure_mono (h.pow_mono hjk))

end Measure

end IsPrecompactSymmetricOpenNhds

private lemma exists_nhds_one_sq_subset {W : Set (PontryaginDual G)}
    (hW : W ∈ 𝓝 (1 : PontryaginDual G)) :
    ∃ V ∈ 𝓝 (1 : PontryaginDual G), V ^ 2 ⊆ W := by
  have hmul : (fun p : PontryaginDual G × PontryaginDual G ↦ p.1 * p.2) ⁻¹' W ∈
      𝓝 ((1 : PontryaginDual G), (1 : PontryaginDual G)) :=
    continuous_mul.continuousAt (by simpa only [mul_one] using hW)
  rw [nhds_prod_eq] at hmul
  obtain ⟨V, hV, hVW⟩ := Filter.mem_prod_self_iff.mp hmul
  refine ⟨V, hV, ?_⟩
  rw [sq]; rintro _ ⟨a, ha, b, hb, rfl⟩; exact hVW (mk_mem_prod ha hb)

/-- **Existence of a Precompact Symmetric Open Neighborhood $\Gamma$ with $\Gamma^8 \subseteq U$**
(Theorem III.4, line 359, and Appendix D, line 502): for every neighborhood
$U \in \mathcal{N}(1)$ of the trivial character $1 \in \widehat{G}$, there exists a precompact
symmetric open neighborhood $\Gamma = \Gamma^{-1}$ of $1 \in \widehat{G}$ with
$\Gamma^8 \subseteq U$. -/
theorem exists_isPrecompactSymmetricOpenNhds_pow_eight_subset
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    {U : Set (PontryaginDual G)} (hU : U ∈ 𝓝 (1 : PontryaginDual G)) :
    ∃ Γ : Set (PontryaginDual G), IsPrecompactSymmetricOpenNhds Γ ∧ Γ ^ 8 ⊆ U := by
  obtain ⟨V₁, hV₁, hV₁U⟩ := exists_nhds_one_sq_subset hU
  obtain ⟨V₂, hV₂, hV₂₁⟩ := exists_nhds_one_sq_subset hV₁
  obtain ⟨V₃, hV₃, hV₃₂⟩ := exists_nhds_one_sq_subset hV₂
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : PontryaginDual G)
  obtain ⟨O, hO_sub, hO_open, h1O⟩ := mem_nhds_iff.mp (Filter.inter_mem hV₃ hK_nhds)
  let Γ : Set (PontryaginDual G) := O ∩ O⁻¹
  have hΓ_open : IsOpen Γ := hO_open.inter hO_open.inv
  have h1Γ : (1 : PontryaginDual G) ∈ Γ :=
    ⟨h1O, by simpa only [Set.mem_inv, inv_one] using h1O⟩
  have hΓ_inv : Γ⁻¹ = Γ := by dsimp [Γ]; rw [Set.inter_inv, inv_inv, Set.inter_comm]
  have hΓ_K : Γ ⊆ K := inter_subset_left.trans (hO_sub.trans inter_subset_right)
  have hΓ_comp : IsCompact (closure Γ) :=
    hK_comp.of_isClosed_subset isClosed_closure (closure_minimal hΓ_K hK_comp.isClosed)
  have hΓ_V₃ : Γ ⊆ V₃ := inter_subset_left.trans (hO_sub.trans inter_subset_left)
  have h2 : Γ ^ 2 ⊆ V₂ := (set_pow_mono_left hΓ_V₃ 2).trans hV₃₂
  have h4 : Γ ^ 4 ⊆ V₁ := by
    rw [show Γ ^ 4 = (Γ ^ 2) ^ 2 by rw [← pow_mul]]
    exact (set_pow_mono_left h2 2).trans hV₂₁
  have h8 : Γ ^ 8 ⊆ U := by
    rw [show Γ ^ 8 = (Γ ^ 4) ^ 2 by rw [← pow_mul]]
    exact (set_pow_mono_left h4 2).trans hV₁U
  exact ⟨Γ, ⟨⟨hΓ_open, h1Γ, hΓ_inv⟩, hΓ_comp⟩, h8⟩

/-- **Existence of a Symmetric Open Neighborhood $\Gamma$ with $\Gamma^8 \subseteq U$**
(Theorem III.4, line 359): for every neighborhood $U \in \mathcal{N}(1)$ of $1 \in \widehat{G}$,
there exists a symmetric open neighborhood $\Gamma = \Gamma^{-1}$ of $1 \in \widehat{G}$ with
$\Gamma^8 \subseteq U$. -/
theorem exists_isSymmetricOpenNhds_pow_eight_subset
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    {U : Set (PontryaginDual G)} (hU : U ∈ 𝓝 (1 : PontryaginDual G)) :
    ∃ Γ : Set (PontryaginDual G), IsSymmetricOpenNhds Γ ∧ Γ ^ 8 ⊆ U := by
  obtain ⟨Γ, hΓ, h8⟩ := exists_isPrecompactSymmetricOpenNhds_pow_eight_subset hU
  exact ⟨Γ, hΓ.isSymmetricOpenNhds, h8⟩

end SymmetricNhds

/-! ### Section 2: Ruzsa's Covering Lemma on LCA Groups -/

section RuzsaCovering

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
  (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private lemma disjoint_translate_of_not_mem_pow_two
    {Γ : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    {ξ a : PontryaginDual G} (ha : a ∉ (fun η ↦ ξ * η) '' (Γ ^ 2)) :
    Disjoint ((fun η ↦ ξ * η) '' Γ) ((fun η ↦ a * η) '' Γ) := by
  rw [Set.disjoint_left]
  rintro z ⟨γ₁, hγ₁, rfl⟩ ⟨γ₂, hγ₂, hEq⟩
  dsimp only at hEq
  refine ha ⟨γ₁ * γ₂⁻¹, ?_, ?_⟩
  · rw [sq]; exact ⟨γ₁, hγ₁, γ₂⁻¹, hΓ.inv_mem hγ₂, rfl⟩
  · calc ξ * (γ₁ * γ₂⁻¹) = (ξ * γ₁) * γ₂⁻¹ := (mul_assoc ξ γ₁ γ₂⁻¹).symm
      _ = (a * γ₂) * γ₂⁻¹ := by rw [← hEq]
      _ = a := mul_inv_cancel_right a γ₂

private lemma card_le_floor_of_pairwiseDisjoint
    {Γ A : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ_fin : (PontryaginDual.plancherelMeasure μG) Γ < ∞)
    (hΓA_fin : (PontryaginDual.plancherelMeasure μG) (Γ * A) < ∞)
    {F : Finset (PontryaginDual G)} (hFA : (F : Set (PontryaginDual G)) ⊆ A)
    (hdisj : (F : Set (PontryaginDual G)).PairwiseDisjoint (fun ξ ↦ (fun η ↦ ξ * η) '' Γ)) :
    F.card ≤ Nat.floor (((PontryaginDual.plancherelMeasure μG) (Γ * A)).toReal /
      ((PontryaginDual.plancherelMeasure μG) Γ).toReal) := by
  let μDual := PontryaginDual.plancherelMeasure μG
  have hsub : (⋃ ξ ∈ F, (fun η ↦ ξ * η) '' Γ) ⊆ Γ * A := by
    refine iUnion₂_subset fun ξ hξ ↦ ?_
    rintro _ ⟨γ, hγ, rfl⟩; exact ⟨γ, hγ, ξ, hFA hξ, mul_comm γ ξ⟩
  have hmeas (ξ : PontryaginDual G) : MeasurableSet ((fun η ↦ ξ * η) '' Γ) :=
    (isOpenMap_mul_left ξ Γ hΓ.isOpen).measurableSet
  have himg (ξ : PontryaginDual G) :
      (fun η ↦ ξ * η) '' Γ = (fun η ↦ ξ⁻¹ * η) ⁻¹' Γ := by
    ext η
    exact ⟨by rintro ⟨γ, hγ, rfl⟩; simpa using hγ,
      fun hη ↦ ⟨ξ⁻¹ * η, hη, mul_inv_cancel_left ξ η⟩⟩
  have hbi : μDual (⋃ ξ ∈ F, (fun η ↦ ξ * η) '' Γ) = F.card * μDual Γ := by
    rw [measure_biUnion_finset hdisj (fun ξ _ ↦ hmeas ξ)]
    simp only [himg, measure_preimage_mul, Finset.sum_const, nsmul_eq_mul]
  have hle_enn : (F.card : ℝ≥0∞) * μDual Γ ≤ μDual (Γ * A) := hbi ▸ measure_mono hsub
  have hle_real : (F.card : ℝ) * (μDual Γ).toReal ≤ (μDual (Γ * A)).toReal := by
    have htr := ENNReal.toReal_mono hΓA_fin.ne hle_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
  have hpos : 0 < (μDual Γ).toReal := ENNReal.toReal_pos (hΓ.measure_ne_zero μG) hΓ_fin.ne
  exact Nat.le_floor ((le_div_iff₀ hpos).mpr hle_real)

private lemma exists_insert_of_not_subset
    {Γ A : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ_fin : (PontryaginDual.plancherelMeasure μG) Γ < ∞)
    (hΓA_fin : (PontryaginDual.plancherelMeasure μG) (Γ * A) < ∞)
    {F : Finset (PontryaginDual G)} (hFA : (F : Set (PontryaginDual G)) ⊆ A)
    (hdisj : (F : Set (PontryaginDual G)).PairwiseDisjoint (fun ξ ↦ (fun η ↦ ξ * η) '' Γ))
    (hnot : ¬ A ⊆ ⋃ ξ ∈ F, (fun η ↦ ξ * η) '' (Γ ^ 2)) :
    ∃ F₁ : Finset (PontryaginDual G),
      (F₁ : Set (PontryaginDual G)) ⊆ A ∧
      (F₁ : Set (PontryaginDual G)).PairwiseDisjoint (fun ξ ↦ (fun η ↦ ξ * η) '' Γ) ∧
      F₁.card = F.card + 1 ∧
      F₁.card ≤ Nat.floor (((PontryaginDual.plancherelMeasure μG) (Γ * A)).toReal /
        ((PontryaginDual.plancherelMeasure μG) Γ).toReal) := by
  classical
  obtain ⟨a, haA, ha_not⟩ := Set.not_subset.mp hnot
  have haF : a ∉ F := fun ha_mem ↦
    ha_not (mem_biUnion ha_mem ⟨1, hΓ.one_mem_pow 2, mul_one a⟩)
  have hFA' : ((insert a F : Finset (PontryaginDual G)) : Set (PontryaginDual G)) ⊆ A := by
    rw [Finset.coe_insert]; exact Set.insert_subset haA hFA
  have hdisj' :
      ((insert a F : Finset (PontryaginDual G)) : Set (PontryaginDual G)).PairwiseDisjoint
        (fun ξ ↦ (fun η ↦ ξ * η) '' Γ) := by
    rw [Finset.coe_insert]
    exact hdisj.insert fun ξ hξ _ ↦
      (disjoint_translate_of_not_mem_pow_two hΓ fun hmem ↦
        ha_not (mem_biUnion hξ hmem)).symm
  exact ⟨insert a F, hFA', hdisj', Finset.card_insert_of_notMem haF,
    card_le_floor_of_pairwiseDisjoint μG hΓ hΓ_fin hΓA_fin hFA' hdisj'⟩

private lemma ruzsa_covering_step
    {Γ A : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ_fin : (PontryaginDual.plancherelMeasure μG) Γ < ∞)
    (hΓA_fin : (PontryaginDual.plancherelMeasure μG) (Γ * A) < ∞) :
    ∀ (k : ℕ) (F : Finset (PontryaginDual G)),
      (F : Set (PontryaginDual G)) ⊆ A →
      (F : Set (PontryaginDual G)).PairwiseDisjoint (fun ξ ↦ (fun η ↦ ξ * η) '' Γ) →
      Nat.floor (((PontryaginDual.plancherelMeasure μG) (Γ * A)).toReal /
        ((PontryaginDual.plancherelMeasure μG) Γ).toReal) - F.card ≤ k →
      ∃ F' : Finset (PontryaginDual G),
        (F' : Set (PontryaginDual G)) ⊆ A ∧
        F'.card ≤ Nat.floor (((PontryaginDual.plancherelMeasure μG) (Γ * A)).toReal /
          ((PontryaginDual.plancherelMeasure μG) Γ).toReal) ∧
        A ⊆ ⋃ ξ ∈ F', (fun η ↦ ξ * η) '' (Γ ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro F hFA hdisj hrem
    refine ⟨F, hFA, card_le_floor_of_pairwiseDisjoint μG hΓ hΓ_fin hΓA_fin hFA hdisj, ?_⟩
    by_contra hnot
    obtain ⟨F₁, -, -, hcard₁, hle₁⟩ :=
      exists_insert_of_not_subset μG hΓ hΓ_fin hΓA_fin hFA hdisj hnot
    omega
  | succ k ih =>
    intro F hFA hdisj hrem
    by_cases hcov : A ⊆ ⋃ ξ ∈ F, (fun η ↦ ξ * η) '' (Γ ^ 2)
    · exact ⟨F, hFA,
        card_le_floor_of_pairwiseDisjoint μG hΓ hΓ_fin hΓA_fin hFA hdisj, hcov⟩
    · obtain ⟨F₁, hFA₁, hdisj₁, hcard₁, hle₁⟩ :=
        exists_insert_of_not_subset μG hΓ hΓ_fin hΓA_fin hFA hdisj hcov
      exact ih F₁ hFA₁ hdisj₁ (by omega)

/-- **Ruzsa's Covering Lemma on LCA Groups** (Theorem III.4, Eq. (10), and Appendix D, line 500):
for any symmetric open neighborhood $\Gamma = \Gamma^{-1} \subseteq \widehat{G}$ of $1$ with
$\mu_{\widehat{G}}(\Gamma) < \infty$ and any subset $A \subseteq \widehat{G}$ with
$\mu_{\widehat{G}}(\Gamma \cdot A) < \infty$, there exists a finite subset $F \subseteq A$ with
$\#F \le \lfloor \mu_{\widehat{G}}(\Gamma \cdot A) / \mu_{\widehat{G}}(\Gamma) \rfloor$ such that
$A \subseteq \bigcup_{\xi \in F} \xi \Gamma^2$. -/
theorem ruzsa_covering_finset
    {Γ A : Set (PontryaginDual G)} (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ_fin : (PontryaginDual.plancherelMeasure μG) Γ < ∞)
    (hΓA_fin : (PontryaginDual.plancherelMeasure μG) (Γ * A) < ∞) :
    ∃ F : Finset (PontryaginDual G),
      (F : Set (PontryaginDual G)) ⊆ A ∧
      F.card ≤ Nat.floor (((PontryaginDual.plancherelMeasure μG) (Γ * A)).toReal /
        ((PontryaginDual.plancherelMeasure μG) Γ).toReal) ∧
      A ⊆ ⋃ ξ ∈ F, (fun η ↦ ξ * η) '' (Γ ^ 2) :=
  ruzsa_covering_step μG hΓ hΓ_fin hΓA_fin
    (Nat.floor (((PontryaginDual.plancherelMeasure μG) (Γ * A)).toReal /
      ((PontryaginDual.plancherelMeasure μG) Γ).toReal))
    ∅ (by simp) (by simp) (by simp)

end RuzsaCovering

/-! ### Section 3: Appendix D Auxiliary Function $\phi$ and $\widehat{\phi}$ -/

section AuxiliaryFilter

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
  (μG : Measure G) [μG.IsHaarMeasure] [μG.Regular]

/-- The indicator function $\mathbf{1}_{\Gamma^4} : \widehat{G} \to \mathbb{C}$ of $\Gamma^4$
belongs to $L^2(\widehat{G}, \mu_{\widehat{G}})$ whenever $\Gamma$ is a symmetric open neighborhood
of $1 \in \widehat{G}$ with $\mu_{\widehat{G}}(\Gamma^4) < \infty$. -/
lemma memLp_two_indicator_pow_four (Γ : Set (PontryaginDual G))
    (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞) :
    MemLp ((Γ ^ 4).indicator (1 : PontryaginDual G → ℂ)) 2
      (PontryaginDual.plancherelMeasure μG) :=
  memLp_indicator_const 2 (hΓ.isOpen_pow 4).measurableSet.nullMeasurableSet (1 : ℂ)
    (Or.inr (ne_of_lt hΓ4))

/-- The $L^2(G)$ wave packet `auxWaveLp μG Γ hΓ hΓ4` whose Plancherel Fourier transform is the
indicator $\mathbf{1}_{\Gamma^4}$ on $\widehat{G}$ (Appendix D, line 476). -/
def auxWaveLp (Γ : Set (PontryaginDual G))
    (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞) : Lp ℂ 2 μG :=
  (lcaFourierEquiv μG).symm
    ((memLp_two_indicator_pow_four μG Γ hΓ hΓ4).toLp ((Γ ^ 4).indicator 1))

/-- The Plancherel Fourier transform of `auxWaveLp μG Γ hΓ hΓ4` agrees almost everywhere with
$\mathbf{1}_{\Gamma^4}$. -/
theorem lcaFourierEquiv_auxWaveLp_ae (Γ : Set (PontryaginDual G))
    (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞) :
    (lcaFourierEquiv μG (auxWaveLp μG Γ hΓ hΓ4) : PontryaginDual G → ℂ)
      =ᵐ[PontryaginDual.plancherelMeasure μG]
    (Γ ^ 4).indicator (1 : PontryaginDual G → ℂ) := by
  dsimp [auxWaveLp]
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_two_indicator_pow_four μG Γ hΓ hΓ4).coeFn_toLp

/-- The Appendix D auxiliary time-domain filter
$\phi(x) = \mu_{\widehat{G}}(\Gamma^4)^{-1} |w(x)|^2 \ge 0$ on $G$, where
$\mathcal{F}w = \mathbf{1}_{\Gamma^4}$ (Appendix D, lines 476–477). -/
def auxTimeFilter (Γ : Set (PontryaginDual G))
    (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞) (x : G) : ℝ :=
  ((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal⁻¹ *
    ‖(auxWaveLp μG Γ hΓ hΓ4 : G → ℂ) x‖ ^ 2

/-- The Appendix D auxiliary dual-domain filter
$\widehat{\phi}(\xi) = (\mathbf{1}_{\Gamma^4} * \mathbf{1}_{\Gamma^4})(\xi) /
\mu_{\widehat{G}}(\Gamma^4) = \mu_{\widehat{G}}(\xi \Gamma^4 \cap \Gamma^4) /
\mu_{\widehat{G}}(\Gamma^4)$ on $\widehat{G}$ (Appendix D, line 476). -/
def auxDualFilter (Γ : Set (PontryaginDual G)) (ξ : PontryaginDual G) : ℝ :=
  ((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal⁻¹ *
    ((PontryaginDual.plancherelMeasure μG) ((fun η ↦ ξ * η) '' (Γ ^ 4) ∩ (Γ ^ 4))).toReal

/-- Pointwise nonnegativity $\phi(x) \ge 0$ of the auxiliary time filter (Appendix D, line 477). -/
theorem auxTimeFilter_nonneg (Γ : Set (PontryaginDual G))
    (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞) (x : G) :
    0 ≤ auxTimeFilter μG Γ hΓ hΓ4 x :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (sq_nonneg _)

/-- Integrability $\phi \in L^1(G, \mu_G)$ of the auxiliary time filter. -/
theorem integrable_auxTimeFilter (Γ : Set (PontryaginDual G))
    (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞) :
    Integrable (auxTimeFilter μG Γ hΓ hΓ4) μG :=
  ((memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (auxWaveLp μG Γ hΓ hΓ4))).mp
    (Lp.memLp (auxWaveLp μG Γ hΓ hΓ4))).const_mul _

/-- Integrability of the complex-cast auxiliary time filter $x \mapsto (\phi(x) : \mathbb{C})$. -/
theorem integrable_ofReal_auxTimeFilter (Γ : Set (PontryaginDual G))
    (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞) :
    Integrable (fun x ↦ (auxTimeFilter μG Γ hΓ hΓ4 x : ℂ)) μG :=
  (integrable_auxTimeFilter μG Γ hΓ hΓ4).ofReal

/-- Square-integrability $\phi \in L^2(G, \mu_G)$ of the auxiliary time filter
(Appendix D, line 477). -/
theorem memLp_two_auxTimeFilter (Γ : Set (PontryaginDual G))
    (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞) :
    MemLp (auxTimeFilter μG Γ hΓ hΓ4) 2 μG := by
  let μDual := PontryaginDual.plancherelMeasure μG
  let I₄ : PontryaginDual G → ℂ := (Γ ^ 4).indicator 1
  let w : Lp ℂ 2 μG := auxWaveLp μG Γ hΓ hΓ4
  have hI₄_int : Integrable I₄ μDual :=
    (integrableOn_const hΓ4.ne).integrable_indicator (hΓ.isOpen_pow 4).measurableSet
  have hPl : MeasureTheory.IsPlancherelMeasure μG μDual :=
    isPlancherelMeasure_plancherelMeasure μG
  have hPl_eq : hPl.fourierEquiv = lcaFourierEquiv μG :=
    (hPl.fourierEquiv_unique (lcaFourierEquiv μG) (lcaFourierEquiv_cc_ae μG)).symm
  have hw_hat_ae : (hPl.fourierEquiv w : PontryaginDual G → ℂ) =ᵐ[μDual] I₄ := by
    rw [hPl_eq]; exact lcaFourierEquiv_auxWaveLp_ae μG Γ hΓ hΓ4
  have hw_hat_int : Integrable (hPl.fourierEquiv w) μDual := hI₄_int.congr hw_hat_ae.symm
  have hw_inv_ae : MeasureTheory.lcaInvFourierTransform μDual I₄ =ᵐ[μG] w := by
    refine (hPl.invFourierC0_ae_eq_of_mem_l2 w hw_hat_int).mono fun x hx ↦ ?_
    exact (MeasureTheory.lcaInvFourierTransform_congr_ae μDual
      ((memLp_one_iff_integrable.mpr hw_hat_int).coeFn_toLp.trans hw_hat_ae) x).symm.trans hx
  let B : ℝ := (μDual (Γ ^ 4)).toReal⁻¹ * (∫ η, ‖I₄ η‖ ∂μDual) ^ 2
  have hbound : ∀ᵐ x ∂μG, auxTimeFilter μG Γ hΓ hΓ4 x ≤ B := by
    filter_upwards [hw_inv_ae] with x hx
    dsimp only [auxTimeFilter, B, w]; rw [← hx]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)
    have hle := MeasureTheory.norm_lcaInvFourierTransform_le (φ := I₄) μDual x
    nlinarith [norm_nonneg (MeasureTheory.lcaInvFourierTransform μDual I₄ x)]
  rw [memLp_two_iff_integrable_sq_norm (integrable_auxTimeFilter μG Γ hΓ hΓ4).aestronglyMeasurable]
  refine ((integrable_auxTimeFilter μG Γ hΓ hΓ4).const_mul B).mono'
    ((continuous_pow 2).comp_aestronglyMeasurable
      (integrable_auxTimeFilter μG Γ hΓ hΓ4).aestronglyMeasurable.norm) ?_
  filter_upwards [hbound] with x hx
  have h0 : 0 ≤ auxTimeFilter μG Γ hΓ hΓ4 x := auxTimeFilter_nonneg μG Γ hΓ hΓ4 x
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg h0, sq]
  exact mul_le_mul_of_nonneg_right hx h0

/-- Square-integrability of the complex-cast auxiliary time filter
$x \mapsto (\phi(x) : \mathbb{C})$. -/
theorem memLp_two_ofReal_auxTimeFilter (Γ : Set (PontryaginDual G))
    (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞) :
    MemLp (fun x ↦ (auxTimeFilter μG Γ hΓ hΓ4 x : ℂ)) 2 μG :=
  (Complex.ofRealLI.isometry.lipschitzWith.comp_memLp (by simp)
    (memLp_two_auxTimeFilter μG Γ hΓ hΓ4))

/-- **Fourier Transform of the Appendix D Auxiliary Filter**: for every character
$\xi \in \widehat{G}$, the $L^1$ Fourier transform of $\phi = \text{`auxTimeFilter μG Γ hΓ hΓ4`}$ at
$\xi$ equals $\widehat{\phi}(\xi) = \text{`auxDualFilter μG Γ ξ`}$ (Appendix D, line 476). -/
theorem l1FourierTransform_auxTimeFilter_eq (Γ : Set (PontryaginDual G))
    (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞) (ξ : PontryaginDual G) :
    PontryaginDual.l1FourierTransform μG (fun x ↦ (auxTimeFilter μG Γ hΓ hΓ4 x : ℂ)) ξ =
      (auxDualFilter μG Γ ξ : ℂ) := by
  let μDual := PontryaginDual.plancherelMeasure μG
  let w : Lp ℂ 2 μG := auxWaveLp μG Γ hΓ hΓ4
  let c : ℝ := (μDual (Γ ^ 4)).toReal⁻¹
  let S : Set (PontryaginDual G) := (fun η ↦ ξ * η) '' (Γ ^ 4) ∩ (Γ ^ 4)
  have hS_meas : MeasurableSet S :=
    (isOpenMap_mul_left ξ (Γ ^ 4) (hΓ.isOpen_pow 4)).measurableSet.inter
      (hΓ.isOpen_pow 4).measurableSet
  have htime :
      PontryaginDual.l1FourierTransform μG (fun x ↦ (auxTimeFilter μG Γ hΓ hΓ4 x : ℂ)) ξ =
        (c : ℂ) * ⟪charMulLp μG ξ w, w⟫_ℂ := by
    rw [PontryaginDual.l1FourierTransform_def, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_charMulLp μG ξ w] with x hx
    dsimp only [auxTimeFilter, c, w]
    rw [RCLike.inner_apply', hx, RCLike.star_def, map_mul, ← RCLike.star_def,
      Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', RCLike.star_def]
    ring
  have hpl : ⟪charMulLp μG ξ w, w⟫_ℂ =
      ⟪lcaFourierEquiv μG (charMulLp μG ξ w), lcaFourierEquiv μG w⟫_ℂ :=
    ((lcaFourierEquiv μG).inner_map_map (charMulLp μG ξ w) w).symm
  have hdual :
      ⟪lcaFourierEquiv μG (charMulLp μG ξ w), lcaFourierEquiv μG w⟫_ℂ =
        ((μDual S).toReal : ℂ) := by
    rw [L2.inner_def]
    have hcongr :
        (fun η ↦ ⟪(lcaFourierEquiv μG (charMulLp μG ξ w) : PontryaginDual G → ℂ) η,
          (lcaFourierEquiv μG w : PontryaginDual G → ℂ) η⟫_ℂ) =ᵐ[μDual]
        S.indicator (fun _ ↦ (1 : ℂ)) := by
      filter_upwards [lcaFourierEquiv_charMulLp_ae μG ξ w,
        lcaFourierEquiv_auxWaveLp_ae μG Γ hΓ hΓ4,
        (measurePreserving_mul_left μDual ξ⁻¹).quasiMeasurePreserving.ae
          (lcaFourierEquiv_auxWaveLp_ae μG Γ hΓ hΓ4)] with η h1 h2 h3
      rw [h1, h2]
      change ⟪(lcaFourierEquiv μG w : PontryaginDual G → ℂ) (ξ⁻¹ * η),
        (Γ ^ 4).indicator (1 : PontryaginDual G → ℂ) η⟫_ℂ = S.indicator (fun _ ↦ (1 : ℂ)) η
      rw [h3]
      have hmem_iff : ξ⁻¹ * η ∈ Γ ^ 4 ↔ η ∈ (fun ζ ↦ ξ * ζ) '' (Γ ^ 4) :=
        ⟨fun hmem ↦ ⟨ξ⁻¹ * η, hmem, mul_inv_cancel_left ξ η⟩,
         by rintro ⟨ζ, hζ, rfl⟩; simpa only [inv_mul_cancel_left] using hζ⟩
      by_cases hηS : η ∈ S
      · simp [indicator_of_mem (hmem_iff.mpr hηS.1), indicator_of_mem hηS.2,
          indicator_of_mem hηS]
      · rw [indicator_of_notMem hηS]
        by_cases hR : η ∈ Γ ^ 4
        · have hL : ξ⁻¹ * η ∉ Γ ^ 4 := fun hL ↦ hηS ⟨hmem_iff.mp hL, hR⟩
          simp [indicator_of_notMem hL]
        · simp [indicator_of_notMem hR]
    rw [integral_congr_ae hcongr, integral_indicator_const (1 : ℂ) hS_meas,
      Measure.real_def, Complex.real_smul, mul_one]
  rw [htime, hpl, hdual, ← Complex.ofReal_mul]
  rfl

/-- Pointwise nonnegativity $0 \le \widehat{\phi}(\xi)$ of the auxiliary dual filter. -/
theorem auxDualFilter_nonneg (Γ : Set (PontryaginDual G)) (ξ : PontryaginDual G) :
    0 ≤ auxDualFilter μG Γ ξ :=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

/-- Pointwise upper bound $\widehat{\phi}(\xi) \le 1$ of the auxiliary dual filter. -/
theorem auxDualFilter_le_one (Γ : Set (PontryaginDual G))
    (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞) (ξ : PontryaginDual G) :
    auxDualFilter μG Γ ξ ≤ 1 := by
  dsimp [auxDualFilter]
  have hle :
      ((PontryaginDual.plancherelMeasure μG) ((fun η ↦ ξ * η) '' (Γ ^ 4) ∩ (Γ ^ 4))).toReal ≤
        ((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal :=
    ENNReal.toReal_mono hΓ4.ne (measure_mono inter_subset_right)
  have hpos : 0 < ((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal :=
    ENNReal.toReal_pos (hΓ.measure_pow_ne_zero μG 4) hΓ4.ne
  calc ((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal⁻¹ *
        ((PontryaginDual.plancherelMeasure μG) ((fun η ↦ ξ * η) '' (Γ ^ 4) ∩ (Γ ^ 4))).toReal
      ≤ ((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal⁻¹ *
        ((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- **Support Containment in $\Gamma^8$**: for every $\xi \notin \Gamma^8$,
$\widehat{\phi}(\xi) = 0$. -/
theorem auxDualFilter_eq_zero_of_not_mem_pow_eight (Γ : Set (PontryaginDual G))
    (hΓ : IsSymmetricOpenNhds Γ) {ξ : PontryaginDual G} (hξ : ξ ∉ Γ ^ 8) :
    auxDualFilter μG Γ ξ = 0 := by
  have hempty : (fun η ↦ ξ * η) '' (Γ ^ 4) ∩ (Γ ^ 4) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro η ⟨⟨γ, hγ, rfl⟩, hη⟩
    apply hξ
    rw [show Γ ^ 8 = (Γ ^ 4) * (Γ ^ 4) by rw [← pow_add]]
    exact ⟨ξ * γ, hη, γ⁻¹, hΓ.inv_mem_pow 4 hγ, mul_inv_cancel_right ξ γ⟩
  dsimp [auxDualFilter]
  rw [hempty, measure_empty, ENNReal.toReal_zero, mul_zero]

/-- **Appendix D Eq. (17) Pointwise Lower Bound on $\Gamma^2$**: for every $\xi \in \Gamma^2$,
$\mu_{\widehat{G}}(\Gamma^2) / \mu_{\widehat{G}}(\Gamma^4) \le \widehat{\phi}(\xi)$. -/
theorem auxDualFilter_ge_of_mem_pow_two (Γ : Set (PontryaginDual G))
    (hΓ : IsSymmetricOpenNhds Γ)
    (hΓ4 : (PontryaginDual.plancherelMeasure μG) (Γ ^ 4) < ∞)
    {ξ : PontryaginDual G} (hξ : ξ ∈ Γ ^ 2) :
    ((PontryaginDual.plancherelMeasure μG) (Γ ^ 2)).toReal /
      ((PontryaginDual.plancherelMeasure μG) (Γ ^ 4)).toReal ≤
      auxDualFilter μG Γ ξ := by
  let μDual := PontryaginDual.plancherelMeasure μG
  have hsub : Γ ^ 2 ⊆ (fun η ↦ ξ * η) '' (Γ ^ 4) ∩ (Γ ^ 4) := by
    intro η hη
    refine ⟨⟨ξ⁻¹ * η, ?_, mul_inv_cancel_left ξ η⟩, hΓ.pow_mono (by decide) hη⟩
    rw [show Γ ^ 4 = (Γ ^ 2) * (Γ ^ 2) by rw [← pow_add]]
    exact ⟨ξ⁻¹, hΓ.inv_mem_pow 2 hξ, η, hη, rfl⟩
  have hfin : μDual ((fun η ↦ ξ * η) '' (Γ ^ 4) ∩ (Γ ^ 4)) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt hΓ4).ne
  have hle : (μDual (Γ ^ 2)).toReal ≤ (μDual ((fun η ↦ ξ * η) '' (Γ ^ 4) ∩ (Γ ^ 4))).toReal :=
    ENNReal.toReal_mono hfin (measure_mono hsub)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ENNReal.toReal_nonneg)

end AuxiliaryFilter

end Papers.arxiv_2502_15004
