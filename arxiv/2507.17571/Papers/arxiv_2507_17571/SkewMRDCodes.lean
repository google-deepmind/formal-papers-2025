module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ou-azzou, Anna-Lena Horlemann, Nuh
   Aydin, "Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields", arXiv:2507.17571
   (v2), https://arxiv.org/abs/2507.17571. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17571.MuClosedCodes
public import PaperLib.FieldTheory.Finite.SubfieldLattice

/-!
# Skew MRD Criteria, $\mu$-Closed MRD Constructions, and Concrete Finite-Field Instantiations

This module formalizes rank-distance upper bounds, repaired Maximum Rank Distance (MRD) criteria,
the $\mu$-closed MRD code construction, genuine-carrier counterexamples, concrete finite-field
tower instantiations over $\mathbb{F}_{2^6} / \mathbb{F}_{2^3} / \mathbb{F}_2$, and Example 3.15
from Subsection 3.3 of Hassan Ou-azzou, Anna-Lena Horlemann, and Nuh Aydin, *Bounds and Equivalence
of Skew Polycyclic Codes over Finite Fields* (`arXiv:2507.17571v2`).

## Main declarations

- **Structural Rank-Singleton upper bounds**:
  `minRankDist_skewPolycyclicCodeOfGen_le_natDegree_add_one`,
  `mul_minRankDist_sub_one_le_finrank_mul_natDegree`,
  `minRankDist_skewPolycyclicCodeOfGen_le_min_add_one`,
  `minRankDist_le_mul_card_muCosetReps_add_one`,
  `minRankDist_le_card_muCosetReps_add_one_of_len_eq`.
- **End-to-end repaired MRD criteria and $\mu$-closed MRD construction over $F \to K \to L$**:
  `minRankDist_roos_sandwich_of_betaDefiningSet`, `isMRD_roos_of_le_finrank`,
  `isMRD_roos_of_m_eq_one`, `isMRD_roos_of_len_eq_mul_finrank`,
  `existsUnique_mrd_code_of_muClosed_subset`.
- **Counterexamples and Example 3.15 analysis**:
  `not_eq_minimalPolySet_betaDefiningSet_gf8`, `not_isMRD_of_muCosetReps_of_m_gt_one`,
  `not_exists_roos_params_example_3_15`, `not_minRankDist_ge_four_gf64_len10_dim6`,
  `example_3_15_params_n10_e12`.
- **Concrete $\mathbb{F}_{2^6} / \mathbb{F}_{2^3} / \mathbb{F}_2$ tower instantiations**:
  `gf8InGf64`, `gf8InGf64Frobenius`, `finrank_gf8InGf64`,
  `frobenius_iterate_three_gf64_eq_self_iff`, `not_isMRD_gf64_len4_counterexample`,
  `exists_mrd_code_gf64_len6`.

## Source correspondence

- Subsection 3.3, pre-Proposition 3.13 minimal-polynomial remark (`Version_2.tex:1137`):
  `not_eq_minimalPolySet_betaDefiningSet_gf8`,
  `descent_minimalPolySet_natDegree_and_betaDefiningSet`.
- Subsection 3.3, Proposition 3.13 (`\label{SKEW_MRD}`, `Version_2.tex:1139-1143`):
  `minRankDist_skewPolycyclicCodeOfGen_le_min_add_one`,
  `minRankDist_roos_sandwich_of_betaDefiningSet`, `isMRD_roos_of_le_finrank`,
  `isMRD_roos_of_m_eq_one`, `isMRD_roos_of_len_eq_mul_finrank`,
  `not_isMRD_of_muCosetReps_of_m_gt_one`, `not_isMRD_gf64_len4_counterexample`,
  `exists_mrd_code_gf64_len6`.
- Subsection 3.3, post-Proposition 3.13 MRD construction (`Version_2.tex:1148-1152`):
  `existsUnique_mrd_code_of_muClosed_subset`, `exists_mrd_code_gf64_len6`.
- Subsection 3.3, Example 3.15 (`Version_2.tex:1162-1181`):
  `not_exists_roos_params_example_3_15`, `not_minRankDist_ge_four_gf64_len10_dim6`,
  `example_3_15_params_n10_e12`.

## Formalization Notes

- **Pre-Proposition 3.13 sentence (`Version_2.tex:1137`)**: A monic right divisor $g \mid_r f$ in
  $\mathbb{F}_q[x; \sigma]$ need not equal the minimal polynomial of $T_\beta(g)$ when $g$ has
  right roots outside the $\sigma$-conjugacy class of $\beta$; over $\mathbb{F}_8 / \mathbb{F}_2$
  (`not_eq_minimalPolySet_betaDefiningSet_gf8`), $g = x - 1 \mid_r x^3 - 1$ has $T_\beta(g) =
  \emptyset$ and $m_{T_\beta(g)} = 1 \ne g$.
- **Proposition 3.13 (`\label{SKEW_MRD}`, `Version_2.tex:1139-1143`)**: When $e = m \mu$ with
  $m > 1$ and $n < e$, $|T_\beta(g)| = m |S_{T_\beta(g)}|$ gives the sharp upper bound
  $d_R(C) \le \min(m |S_T|, \lfloor m \mu |S_T| / n \rfloor) + 1$; at $m = 2, \mu = 3, e = 6,
  n = 4$ (`not_isMRD_of_muCosetReps_of_m_gt_one`, `not_isMRD_gf64_len4_counterexample`), all
  standing hypotheses hold with $\delta = 2, r = 0$, $d_R(C) = 2$, and $|S_T| = 1 = \delta + r - 1$,
  yet $C$ is not MRD. The MRD conclusion holds sharply when $n \le \mu$ with
  $m |S_T| = \delta + r - 1$ (`isMRD_roos_of_le_finrank`) and when $n = m \mu$ with
  $|S_T| = \delta + r - 1$ (`isMRD_roos_of_len_eq_mul_finrank`).
- **Example 3.15 (`Version_2.tex:1162-1181`)**: For $T_\beta(g) = \{2, 3, 8, 9\} \subseteq
  \mathbb{Z}_{12}$ ($\mu = 6, m = 2, n = 10, \delta = 3, r = 1$), no Roos parameter tuple embeds
  into $\{2, 3, 8, 9\} \pmod{12}$ (`not_exists_roos_params_example_3_15`), and the Rank-Singleton
  bound forces $d_R(C) \le 3 < 4$ for every $[10, 6]$ linear code over $\mathbb{F}_{2^6} /
  \mathbb{F}_2$ (`not_minRankDist_ge_four_gf64_len10_dim6`).
-/

public section

noncomputable section

open scoped Matrix
open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

/-! ### Structural Rank-Singleton upper bounds -/

section StructuralRankBounds

variable {k F L : Type*} [CommSemiring k] [Field F] [Field L] [Algebra k L] [Algebra F L]
  (σ : L →ₐ[k] L)

/-- For a monic right divisor $g \mid_r x^n - \vec{a}(x)$ with $\deg(g) < n$, the Singleton-like
rank bound yields $d_R(C_g) \le \deg(g) + 1$. -/
theorem minRankDist_skewPolycyclicCodeOfGen_le_natDegree_add_one {n : ℕ} [NeZero n]
    {a : Fin n → L} {g : SkewPoly σ} (hg_monic : g.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd g (modulusPoly σ a)) (hdeg : g.natDegree < n) :
    minRankDist F (skewPolycyclicCodeOfGen σ (n := n) g) ≤ g.natDegree + 1 := by
  have hrs := finrank_add_minRankDist_le (F := F)
    (skewPolycyclicCodeOfGen_ne_bot σ hg_monic hg_dvd hdeg)
  rw [finrank_skewPolycyclicCodeOfGen σ hg_monic hg_dvd] at hrs; omega

/-- Over a finite field extension $K / F$, any monic right divisor $g_K \mid_r x^n - \vec{a}(x)$
with $\deg(g_K) < n$ satisfies $n (d_R(C_{g_K}) - 1) \le [K : F] \deg(g_K)$. -/
theorem mul_minRankDist_sub_one_le_finrank_mul_natDegree {K : Type*} [Field K] [Algebra k K]
    [Algebra F K] [FiniteDimensional F K] (σK : K →ₐ[k] K) {n : ℕ} [NeZero n]
    {a : Fin n → K} {gK : SkewPoly σK} (hg_monic : gK.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd gK (modulusPoly σK a)) (hdeg_lt : gK.natDegree < n) :
    n * (minRankDist F (skewPolycyclicCodeOfGen σK (n := n) gK) - 1) ≤
      Module.finrank F K * gK.natDegree := by
  set C := skewPolycyclicCodeOfGen σK (n := n) gK
  have hne : C ≠ ⊥ := skewPolycyclicCodeOfGen_ne_bot σK hg_monic hg_dvd hdeg_lt
  have hbase := finrank_base_le_length_mul_sub_minRankDist_add_one (F := F) hne
  have hdimF : Module.finrank F C = Module.finrank F K * (n - gK.natDegree) := by
    rw [← Module.finrank_mul_finrank F K C, finrank_skewPolycyclicCodeOfGen σK hg_monic hg_dvd]
  have hC' : C.restrictScalars F ≠ ⊥ := fun h ↦ hne (by
    rw [eq_bot_iff]; intro x hx
    exact (Submodule.mem_bot K).mpr ((Submodule.mem_bot F).mp (h ▸ hx)))
  obtain ⟨hd_pos, hd_min⟩ := one_le_minRankDistOver_and_le_min (F := F) hC'
  rw [← minRankDist_eq_minRankDistOver] at hd_pos hd_min
  have hd_le_m : minRankDist F C ≤ Module.finrank F K := hd_min.trans (min_le_right _ _)
  have hdeg_le : gK.natDegree ≤ n := le_of_lt hdeg_lt
  rw [hdimF] at hbase; zify [hd_pos, hd_le_m, hdeg_le] at hbase ⊢; linarith

/-- Over a finite field extension $K / F$, any monic right divisor $g_K \mid_r x^n - \vec{a}(x)$
with $\deg(g_K) < n$ satisfies
$d_R(C_{g_K}) \le \min(\deg(g_K), \lfloor [K : F] \deg(g_K) / n \rfloor) + 1$. -/
theorem minRankDist_skewPolycyclicCodeOfGen_le_min_add_one {K : Type*} [Field K] [Algebra k K]
    [Algebra F K] [FiniteDimensional F K] (σK : K →ₐ[k] K) {n : ℕ} [NeZero n]
    {a : Fin n → K} {gK : SkewPoly σK} (hg_monic : gK.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd gK (modulusPoly σK a)) (hdeg_lt : gK.natDegree < n) :
    minRankDist F (skewPolycyclicCodeOfGen σK (n := n) gK) ≤
      min gK.natDegree ((Module.finrank F K * gK.natDegree) / n) + 1 := by
  have hle1 := minRankDist_skewPolycyclicCodeOfGen_le_natDegree_add_one (F := F) σK hg_monic
    hg_dvd hdeg_lt
  have hmul := mul_minRankDist_sub_one_le_finrank_mul_natDegree (F := F) σK hg_monic hg_dvd hdeg_lt
  have hle2 : minRankDist F (skewPolycyclicCodeOfGen σK (n := n) gK) - 1 ≤
      (Module.finrank F K * gK.natDegree) / n :=
    (Nat.le_div_iff_mul_le (NeZero.pos n)).mpr (mul_comm _ n ▸ hmul)
  exact Nat.sub_le_iff_le_add.mp (le_min (Nat.sub_le_iff_le_add.mpr hle1) hle2)

/-- When $T_\beta(g)$ is $\mu$-closed modulo $e = m \mu$ ($0 < \mu$) and $\deg(g) = |T_\beta(g)| <
n$, $d_R(C_g) \le m \cdot |S_{T_\beta(g)}| + 1$. -/
theorem minRankDist_le_mul_card_muCosetReps_add_one {n μ m : ℕ} [NeZero n] (hμ : 0 < μ)
    {a : Fin n → L} {g : SkewPoly σ} (θ : L → L) (β : L)
    (hg_monic : g.Monic) (hg_dvd : TauCeti.OreExtension.RightDvd g (modulusPoly σ a))
    (hdeg_lt : g.natDegree < n) (hdeg_eq : g.natDegree = (betaDefiningSet σ θ β (m * μ) g).card)
    (hclosed : IsMuClosed μ (m * μ) (betaDefiningSet σ θ β (m * μ) g)) :
    minRankDist F (skewPolycyclicCodeOfGen σ (n := n) g) ≤
      m * (muCosetReps μ (betaDefiningSet σ θ β (m * μ) g)).card + 1 := by
  rw [← card_eq_mul_card_muCosetReps hμ hclosed, ← hdeg_eq]
  exact minRankDist_skewPolycyclicCodeOfGen_le_natDegree_add_one (F := F) σ hg_monic hg_dvd hdeg_lt

/-- When $C = K[x; \sigma_K] g \subseteq K^n$ has full length $n = m [K : F]$ and
$\deg(g) = m \cdot s_T < n$, the field-basis Rank-Singleton bound forces $d_R(C) \le s_T + 1$. -/
theorem minRankDist_le_card_muCosetReps_add_one_of_len_eq {K : Type*} [Field K] [Algebra k K]
    [Algebra F K] [FiniteDimensional F K] (σK : K →ₐ[k] K) {n m sT : ℕ} [NeZero n]
    (hn : n = m * Module.finrank F K) {a : Fin n → K} {g : SkewPoly σK} (hg_monic : g.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd g (modulusPoly σK a))
    (hdeg_eq : g.natDegree = m * sT) (hdeg_lt : g.natDegree < n) :
    minRankDist F (skewPolycyclicCodeOfGen σK (n := n) g) ≤ sT + 1 := by
  have hup := minRankDist_skewPolycyclicCodeOfGen_le_min_add_one (F := F) σK hg_monic hg_dvd hdeg_lt
  have hdiv : (Module.finrank F K * g.natDegree) / n = sT := by
    rw [hdeg_eq, hn, show Module.finrank F K * (m * sT) = (m * Module.finrank F K) * sT by ring]
    exact Nat.mul_div_right sT (hn ▸ NeZero.pos n)
  exact hup.trans (Nat.add_le_add_right ((min_le_right _ _).trans hdiv.le) 1)

end StructuralRankBounds

/-! ### End-to-end repaired MRD criteria and $\mu$-closed MRD construction over $F \to K \to L$ -/

section TowerMRDCriteria

variable {k F K L : Type*} [CommSemiring k] [Field F] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
  [FiniteDimensional F K] (σ : L →ₐ[k] L) (σK : K →ₐ[k] K)
  (hσ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))

/-- End-to-end Roos rank-distance sandwich over a tower $F \to K \to L$ ($\mu = [K : F]$,
$e = m \mu$): under the skew Roos root condition and $\deg(g_K) = |T_\beta(\widehat{g}_K)| < n$,
$T_\beta(\widehat{g}_K)$ is $\mu$-closed and
$\delta + r \le d_R(C_{g_K}) \le \min(m |S_T|, \lfloor m \mu |S_T| / n \rfloor) + 1$. -/
theorem minRankDist_roos_sandwich_of_betaDefiningSet
    {n m μ a_shift b δ r : ℕ} [NeZero n] (hμ_dim : Module.finrank F K = μ)
    (he : ∀ x : L, (σ : L → L)^[m * μ] x = x) (hcop : Nat.Coprime b (m * μ))
    (hfixF : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    (hfixK : ∀ x : K, (σ : L → L)^[μ] (algebraMap K L x) = algebraMap K L x)
    {α : L} (hα_ne : α ≠ 0) (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {k_seq : Fin (r + 1) → ℕ} (hk : StrictMono k_seq)
    (hspan : k_seq (Fin.last r) - k_seq 0 ≤ δ + r - 2)
    {a : Fin n → K} {gK : SkewPoly σK} (hg_monic : gK.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd gK (modulusPoly σK a)) (hdeg_lt : gK.natDegree < n)
    (hdeg_eq : gK.natDegree =
      (betaDefiningSet σ σ (σ α * α⁻¹) (m * μ) (mapSkewPoly σK σ hσ_ext gK)).card)
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1),
      (a_shift + b * i + k_seq j) % (m * μ) ∈
        betaDefiningSet σ σ (σ α * α⁻¹) (m * μ) (mapSkewPoly σK σ hσ_ext gK)) :
    let T := betaDefiningSet σ σ (σ α * α⁻¹) (m * μ) (mapSkewPoly σK σ hσ_ext gK)
    let S_T := muCosetReps μ T; let C := skewPolycyclicCodeOfGen σK (n := n) gK
    IsMuClosed μ (m * μ) T ∧ δ + r ≤ minRankDist F C ∧
      minRankDist F C ≤ min (m * S_T.card) ((m * μ * S_T.card) / n) + 1 := by
  intro T S_T C
  have hμ_pos : 0 < μ := hμ_dim ▸ Module.finrank_pos
  have hclosed : IsMuClosed μ (m * μ) T :=
    isMuClosed_betaDefiningSet σ σ.toRingHom (fun _ ↦ rfl) he _ fun j _ ↦ by
      rw [coeff_mapSkewPoly]; exact hfixK (coeff gK j)
  have hC_ne : C ≠ ⊥ := skewPolycyclicCodeOfGen_ne_bot σK hg_monic hg_dvd hdeg_lt
  obtain ⟨hroos_ext, hroos_le⟩ := minRankDist_extensionCode_ge_roos (F := F) σ σK hσ_ext he hcop
    hfixF hα_ne hα_ind hk hspan hC_ne hroots
  have hdeg_m : gK.natDegree = m * S_T.card :=
    hdeg_eq.trans (card_eq_mul_card_muCosetReps hμ_pos hclosed)
  have hup := minRankDist_skewPolycyclicCodeOfGen_le_min_add_one (F := F) σK hg_monic hg_dvd hdeg_lt
  have hmul_eq : Module.finrank F K * (m * S_T.card) = m * μ * S_T.card := by rw [hμ_dim]; ring
  rw [hdeg_m, hmul_eq] at hup; exact ⟨hclosed, hroos_ext.trans hroos_le, hup⟩

/-- End-to-end repaired MRD criterion over $K / F$ when $n \le [K : F]$: under the skew Roos root
condition and $\deg(g_K) = |T_\beta(\widehat{g}_K)| < n$, $\delta + r \le d_R(C) \le m |S_T| + 1$,
and $m |S_T| = \delta + r - 1$ ($1 \le \delta + r$) implies $d_R(C) = \delta + r$ and
`IsMRD F C`. -/
theorem isMRD_roos_of_le_finrank
    {n m μ a_shift b δ r : ℕ} [NeZero n] (hμ_dim : Module.finrank F K = μ)
    (hn_le : n ≤ Module.finrank F K) (hdr : 1 ≤ δ + r)
    (he : ∀ x : L, (σ : L → L)^[m * μ] x = x) (hcop : Nat.Coprime b (m * μ))
    (hfixF : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    (hfixK : ∀ x : K, (σ : L → L)^[μ] (algebraMap K L x) = algebraMap K L x)
    {α : L} (hα_ne : α ≠ 0) (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {k_seq : Fin (r + 1) → ℕ} (hk : StrictMono k_seq)
    (hspan : k_seq (Fin.last r) - k_seq 0 ≤ δ + r - 2)
    {a : Fin n → K} {gK : SkewPoly σK} (hg_monic : gK.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd gK (modulusPoly σK a)) (hdeg_lt : gK.natDegree < n)
    (hdeg_eq : gK.natDegree =
      (betaDefiningSet σ σ (σ α * α⁻¹) (m * μ) (mapSkewPoly σK σ hσ_ext gK)).card)
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1),
      (a_shift + b * i + k_seq j) % (m * μ) ∈
        betaDefiningSet σ σ (σ α * α⁻¹) (m * μ) (mapSkewPoly σK σ hσ_ext gK)) :
    let T := betaDefiningSet σ σ (σ α * α⁻¹) (m * μ) (mapSkewPoly σK σ hσ_ext gK)
    let S_T := muCosetReps μ T; let C := skewPolycyclicCodeOfGen σK (n := n) gK
    (δ + r ≤ minRankDist F C ∧ minRankDist F C ≤ m * S_T.card + 1) ∧
      (m * S_T.card = δ + r - 1 → minRankDist F C = δ + r ∧ IsMRD F C) := by
  intro T S_T C
  obtain ⟨hclosed, hroos, hup⟩ := minRankDist_roos_sandwich_of_betaDefiningSet σ σK hσ_ext hμ_dim he
    hcop hfixF hfixK hα_ne hα_ind hk hspan hg_monic hg_dvd hdeg_lt hdeg_eq hroots
  have hup_m : minRankDist F C ≤ m * S_T.card + 1 :=
    (show minRankDist F C ≤ min (m * S_T.card) ((m * μ * S_T.card) / n) + 1 from hup).trans
      (Nat.add_le_add_right (min_le_left _ _) 1)
  refine ⟨⟨hroos, hup_m⟩, fun hcard ↦ ?_⟩
  have hd_eq : minRankDist F C = δ + r := by
    have : δ + r ≤ minRankDist F C := hroos; omega
  have hC_ne : C ≠ ⊥ := skewPolycyclicCodeOfGen_ne_bot σK hg_monic hg_dvd hdeg_lt
  have hdeg_m : gK.natDegree = m * S_T.card :=
    hdeg_eq.trans (card_eq_mul_card_muCosetReps (hμ_dim ▸ Module.finrank_pos) hclosed)
  have hsum : Module.finrank K C + minRankDist F C = n + 1 := by
    rw [finrank_skewPolycyclicCodeOfGen σK hg_monic hg_dvd, hdeg_m, hd_eq]; omega
  exact ⟨hd_eq, (isMRD_iff_finrank_add_minRankDist_eq_of_le hn_le).mpr ⟨hC_ne, hsum⟩⟩

/-- Specialization of `isMRD_roos_of_le_finrank` to $m = 1$ ($e = \mu = [K : F]$, $n \le \mu$):
$\delta + r \le d_R(C) \le |S_T| + 1$, and $|S_T| = \delta + r - 1$ implies $d_R(C) = \delta + r$
and `IsMRD F C`. -/
theorem isMRD_roos_of_m_eq_one
    {n μ a_shift b δ r : ℕ} [NeZero n] (hμ_dim : Module.finrank F K = μ)
    (hn_le : n ≤ Module.finrank F K) (hdr : 1 ≤ δ + r)
    (he : ∀ x : L, (σ : L → L)^[μ] x = x) (hcop : Nat.Coprime b μ)
    (hfixF : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0) (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {k_seq : Fin (r + 1) → ℕ} (hk : StrictMono k_seq)
    (hspan : k_seq (Fin.last r) - k_seq 0 ≤ δ + r - 2)
    {a : Fin n → K} {gK : SkewPoly σK} (hg_monic : gK.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd gK (modulusPoly σK a)) (hdeg_lt : gK.natDegree < n)
    (hdeg_eq : gK.natDegree =
      (betaDefiningSet σ σ (σ α * α⁻¹) μ (mapSkewPoly σK σ hσ_ext gK)).card)
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1),
      (a_shift + b * i + k_seq j) % μ ∈
        betaDefiningSet σ σ (σ α * α⁻¹) μ (mapSkewPoly σK σ hσ_ext gK)) :
    let T := betaDefiningSet σ σ (σ α * α⁻¹) μ (mapSkewPoly σK σ hσ_ext gK)
    let S_T := muCosetReps μ T; let C := skewPolycyclicCodeOfGen σK (n := n) gK
    (δ + r ≤ minRankDist F C ∧ minRankDist F C ≤ S_T.card + 1) ∧
      (S_T.card = δ + r - 1 → minRankDist F C = δ + r ∧ IsMRD F C) := by
  simpa using isMRD_roos_of_le_finrank σ σK hσ_ext hμ_dim hn_le hdr (m := 1) (by simpa using he)
    (by simpa using hcop) hfixF (fun x ↦ he (algebraMap K L x)) hα_ne hα_ind hk hspan hg_monic
    hg_dvd hdeg_lt (by simpa using hdeg_eq) (by simpa using hroots)

/-- End-to-end repaired MRD criterion over $K / F$ at full length $n = m [K : F]$ ($n = e$): under
the skew Roos root condition and $\deg(g_K) = |T_\beta(\widehat{g}_K)| < n$,
$\delta + r \le d_R(C) \le |S_T| + 1$, and $|S_T| = \delta + r - 1$ ($1 \le \delta + r$) implies
$d_R(C) = |S_T| + 1$ and `IsMRD F C`. -/
theorem isMRD_roos_of_len_eq_mul_finrank
    {n m μ a_shift b δ r : ℕ} [NeZero n] (hμ_dim : Module.finrank F K = μ)
    (hn : n = m * Module.finrank F K) (hdr : 1 ≤ δ + r)
    (he : ∀ x : L, (σ : L → L)^[m * μ] x = x) (hcop : Nat.Coprime b (m * μ))
    (hfixF : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    (hfixK : ∀ x : K, (σ : L → L)^[μ] (algebraMap K L x) = algebraMap K L x)
    {α : L} (hα_ne : α ≠ 0) (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {k_seq : Fin (r + 1) → ℕ} (hk : StrictMono k_seq)
    (hspan : k_seq (Fin.last r) - k_seq 0 ≤ δ + r - 2)
    {a : Fin n → K} {gK : SkewPoly σK} (hg_monic : gK.Monic)
    (hg_dvd : TauCeti.OreExtension.RightDvd gK (modulusPoly σK a)) (hdeg_lt : gK.natDegree < n)
    (hdeg_eq : gK.natDegree =
      (betaDefiningSet σ σ (σ α * α⁻¹) (m * μ) (mapSkewPoly σK σ hσ_ext gK)).card)
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1),
      (a_shift + b * i + k_seq j) % (m * μ) ∈
        betaDefiningSet σ σ (σ α * α⁻¹) (m * μ) (mapSkewPoly σK σ hσ_ext gK)) :
    let T := betaDefiningSet σ σ (σ α * α⁻¹) (m * μ) (mapSkewPoly σK σ hσ_ext gK)
    let S_T := muCosetReps μ T; let C := skewPolycyclicCodeOfGen σK (n := n) gK
    (δ + r ≤ minRankDist F C ∧ minRankDist F C ≤ S_T.card + 1) ∧
      (S_T.card = δ + r - 1 → minRankDist F C = S_T.card + 1 ∧ IsMRD F C) := by
  intro T S_T C
  obtain ⟨hclosed, hroos, _⟩ := minRankDist_roos_sandwich_of_betaDefiningSet σ σK hσ_ext hμ_dim he
    hcop hfixF hfixK hα_ne hα_ind hk hspan hg_monic hg_dvd hdeg_lt hdeg_eq hroots
  change δ + r ≤ minRankDist F C at hroos
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ NeZero.ne n (by rw [hn, hm0, zero_mul])
  have hdeg_m : gK.natDegree = m * S_T.card :=
    hdeg_eq.trans (card_eq_mul_card_muCosetReps (hμ_dim ▸ Module.finrank_pos) hclosed)
  have hup : minRankDist F C ≤ S_T.card + 1 :=
    minRankDist_le_card_muCosetReps_add_one_of_len_eq (F := F) σK hn hg_monic hg_dvd hdeg_m hdeg_lt
  refine ⟨⟨hroos, hup⟩, fun hcard ↦ ?_⟩
  have hd_eq : minRankDist F C = S_T.card + 1 := by omega
  have hne : C ≠ ⊥ := skewPolycyclicCodeOfGen_ne_bot σK hg_monic hg_dvd hdeg_lt
  have hdimF : Module.finrank F C = n * (Module.finrank F K - S_T.card) := by
    rw [← Module.finrank_mul_finrank F K C, finrank_skewPolycyclicCodeOfGen σK hg_monic hg_dvd, hn,
      hdeg_m, ← Nat.mul_sub_left_distrib]; ring
  have hnm : Module.finrank F K ≤ n := hn ▸ Nat.le_mul_of_pos_left _ hm_pos
  have hs_lt : S_T.card < Module.finrank F K :=
    (Nat.mul_lt_mul_left hm_pos).mp (by omega : m * S_T.card < m * Module.finrank F K)
  refine ⟨hd_eq, inferInstance, hne, ?_⟩
  rw [max_eq_left hnm, min_eq_right hnm, hdimF, hd_eq]; congr 1; omega

/-- End-to-end $\mu$-closed skew polycyclic MRD code construction over $K / F$: given
$f_K = x^n - \vec{a}(x) \in K[x; \sigma_K]$ ($n \le m \mu$, $\mu = [K : F]$) and a $\mu$-closed
subset $T \subseteq T_\beta(\widehat{f}_K)$ satisfying the skew Roos root condition and
$m |S_T| < n$, the unique monic descent $g_K \in K[x; \sigma_K]$ of
`minimalPolySet σ (betaRootSet σ (σ α * α⁻¹) T)` right-divides $f_K$, generates a code $C_{g_K}$ of
$K$-dimension $n - m |S_T|$ and rank distance $\ge \delta + r$, and yields `IsMRD F C_{g_K}` with
$d_R(C_{g_K}) = \delta + r$ whenever either $n \le [K : F]$ and $m |S_T| = \delta + r - 1$ or
$n = m [K : F]$ and $|S_T| = \delta + r - 1$. -/
theorem existsUnique_mrd_code_of_muClosed_subset
    {n m μ a_shift b δ r : ℕ} [NeZero n] (hμ_dim : Module.finrank F K = μ)
    (hn_le : n ≤ m * μ) (hdr : 1 ≤ δ + r)
    (he : ∀ x : L, (σ : L → L)^[m * μ] x = x) (hcop : Nat.Coprime b (m * μ))
    (hfixF : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    (hfixK : ∀ x : L, (σ : L → L)^[μ] x = x ↔ x ∈ Set.range (algebraMap K L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin (m * μ) ↦ (σ : L → L)^[(u : ℕ)] α))
    {k_seq : Fin (r + 1) → ℕ} (hk : StrictMono k_seq)
    (hspan : k_seq (Fin.last r) - k_seq 0 ≤ δ + r - 2)
    (a : Fin n → K) {T : Finset ℕ} (hT : IsMuClosed μ (m * μ) T)
    (hsub : T ⊆ betaDefiningSet σ σ (σ α * α⁻¹) (m * μ)
      (mapSkewPoly σK σ hσ_ext (modulusPoly σK a)))
    (hdeg_lt : m * (muCosetReps μ T).card < n)
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1), (a_shift + b * i + k_seq j) % (m * μ) ∈ T) :
    let β := σ α * α⁻¹
    (∃! gK : SkewPoly σK, mapSkewPoly σK σ hσ_ext gK = minimalPolySet σ (betaRootSet σ β T)) ∧
    ∀ gK : SkewPoly σK, mapSkewPoly σK σ hσ_ext gK = minimalPolySet σ (betaRootSet σ β T) →
      let C := skewPolycyclicCodeOfGen σK (n := n) gK
      gK.Monic ∧ TauCeti.OreExtension.RightDvd gK (modulusPoly σK a) ∧
      Module.finrank K C = n - m * (muCosetReps μ T).card ∧ δ + r ≤ minRankDist F C ∧
      ((n ≤ Module.finrank F K ∧ m * (muCosetReps μ T).card = δ + r - 1) ∨
        (n = m * Module.finrank F K ∧ (muCosetReps μ T).card = δ + r - 1) →
          minRankDist F C = δ + r ∧ IsMRD F C) := by
  intro β
  obtain ⟨hexu, hprop⟩ := existsUnique_descent_minimalPolySet_rightDvd_of_subset σ σK hσ_ext
    σ.toRingHom (fun _ ↦ rfl) he hfixK β (modulusPoly σK a) hT hsub
  refine ⟨hexu, fun gK hgK ↦ ?_⟩; intro C
  obtain ⟨hg_monic, hg_dvd⟩ := hprop gK hgK
  have hμ_pos : 0 < μ := hμ_dim ▸ Module.finrank_pos
  obtain ⟨_, hg_deg, hdef⟩ := descent_minimalPolySet_natDegree_and_betaDefiningSet σ σK hσ_ext
    hμ_pos hfixF hα_ne hα_ind hT hgK
  have hdimC : Module.finrank K C = n - m * (muCosetReps μ T).card := by
    rw [finrank_skewPolycyclicCodeOfGen σK hg_monic hg_dvd, hg_deg]
  have hα_ind_n := hα_ind.comp (Fin.castLE hn_le) (Fin.castLE_injective hn_le)
  have hdeg_lt' : gK.natDegree < n := hg_deg ▸ hdeg_lt
  have hdeg_eq : gK.natDegree =
      (betaDefiningSet σ σ β (m * μ) (mapSkewPoly σK σ hσ_ext gK)).card := by
    rw [hdef, hg_deg, card_eq_mul_card_muCosetReps hμ_pos hT]
  have hroots' : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1),
      (a_shift + b * i + k_seq j) % (m * μ) ∈
        betaDefiningSet σ σ β (m * μ) (mapSkewPoly σK σ hσ_ext gK) := by rwa [hdef]
  have hfixK_alg : ∀ x : K, (σ : L → L)^[μ] (algebraMap K L x) = algebraMap K L x :=
    fun x ↦ (hfixK _).mpr ⟨x, rfl⟩
  obtain ⟨_, hroos, _⟩ := minRankDist_roos_sandwich_of_betaDefiningSet σ σK hσ_ext hμ_dim he hcop
    hfixF hfixK_alg hα_ne hα_ind_n hk hspan hg_monic hg_dvd hdeg_lt' hdeg_eq hroots'
  refine ⟨hg_monic, hg_dvd, hdimC, hroos, ?_⟩
  rintro (⟨hn_le_K, hcard⟩ | ⟨hn_eq, hcard⟩)
  · have hres := (isMRD_roos_of_le_finrank σ σK hσ_ext hμ_dim hn_le_K hdr he hcop hfixF hfixK_alg
      hα_ne hα_ind_n hk hspan hg_monic hg_dvd hdeg_lt' hdeg_eq hroots').2
    change m * (muCosetReps μ (betaDefiningSet σ σ β (m * μ) (mapSkewPoly σK σ hσ_ext gK))).card =
      δ + r - 1 → minRankDist F C = δ + r ∧ IsMRD F C at hres
    rw [hdef] at hres; exact hres hcard
  · have hres := (isMRD_roos_of_len_eq_mul_finrank σ σK hσ_ext hμ_dim hn_eq hdr he hcop hfixF
      hfixK_alg hα_ne hα_ind_n hk hspan hg_monic hg_dvd hdeg_lt' hdeg_eq hroots').2
    change (muCosetReps μ (betaDefiningSet σ σ β (m * μ) (mapSkewPoly σK σ hσ_ext gK))).card =
      δ + r - 1 → minRankDist F C =
        (muCosetReps μ (betaDefiningSet σ σ β (m * μ) (mapSkewPoly σK σ hσ_ext gK))).card + 1 ∧
        IsMRD F C at hres
    rw [hdef] at hres; obtain ⟨hd_eq, hmrd⟩ := hres hcard; exact ⟨by omega, hmrd⟩

end TowerMRDCriteria

/-! ### Counterexamples and Example 3.15 analysis -/

section CounterexamplesAndExample3_15

/-- Over $\mathbb{F}_8 / \mathbb{F}_2$ ($m = 1$, $n = \mu = e = 3$) with normal element $\alpha$ and
$\beta = \sigma(\alpha)\alpha^{-1}$, the cyclic modulus $f = x^3 - 1$ has $f(0) \ne 0$ and right
exponent $3$, while the monic right divisor $g = x - 1 \mid_r x^3 - 1$ has empty $\beta$-defining
set $T_\beta(g) = \emptyset$, so $m_{T_\beta(g)} = 1 \ne g$. -/
theorem not_eq_minimalPolySet_betaDefiningSet_gf8 :
    let L := GaloisField 2 3
    let σ := FiniteField.frobeniusAlgHom (ZMod 2) L
    let α := IsGalois.normalBasis (ZMod 2) L 1
    let β := σ α * α⁻¹
    let f : SkewPoly σ := modulusPoly σ (constacyclicVec 3 1)
    let g : SkewPoly σ := (X : SkewPoly σ) - 1
    coeff f 0 ≠ 0 ∧ IsRightExponent σ f 3 ∧ g.Monic ∧ TauCeti.OreExtension.RightDvd g f ∧
      betaDefiningSet σ σ β 3 g = ∅ ∧
      minimalPolySet σ (betaRootSet σ β (betaDefiningSet σ σ β 3 g)) = 1 ∧
      g ≠ minimalPolySet σ (betaRootSet σ β (betaDefiningSet σ σ β 3 g)) := by
  intro L σ α β f g
  obtain ⟨hf0, hexp⟩ := coeff_zero_ne_zero_and_isRightExponent_cyclicModulus σ 3
  have hg_eq : g = (X : SkewPoly σ) - C 1 := by change (X : SkewPoly σ) - 1 = _; rw [C_one]
  have hf_eq : f = (X : SkewPoly σ) ^ 3 - C 1 := by
    change modulusPoly σ (constacyclicVec 3 1) = _
    rw [modulusPoly_constacyclicVec, constacyclicModulus_def]
  have hg_mon : g.Monic := hg_eq ▸ monic_X_sub_C (σ := σ) (δ := 0) (1 : L)
  have hg_dvd : TauCeti.OreExtension.RightDvd g f := by
    rw [hg_eq, rightDvd_X_sub_C_iff, hf_eq, map_sub, skewEval_X_pow, skewEval_C,
      normPower_one_arg, sub_self]
  have hα_ne : α ≠ 0 := normalBasis_galoisField_ne_zero 2 3
  have hα_ind := linearIndependent_frobeniusAlgHom_iterate_normalBasis 2 (n := 3) (by decide)
  have hdef_empty : betaDefiningSet σ σ β 3 g = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_
    obtain ⟨_, hev⟩ := (mem_betaDefiningSet_iff σ).mp hi
    rw [hg_eq, map_sub, skewEval_X, skewEval_C, sub_eq_zero] at hev
    have hpow : (σ.toRingHom ^ i) β = 1 := by rwa [RingHom.coe_pow]
    have hβ1 : β = 1 := (σ.toRingHom ^ i).injective (hpow.trans (map_one _).symm)
    have hσα : σ α = α := by
      have hmul := congrArg (· * α) hβ1; dsimp [β] at hmul
      rwa [inv_mul_cancel_right₀ hα_ne, one_mul] at hmul
    have hv : (fun u : Fin 3 ↦ (σ : L → L)^[(u : ℕ)] α) 1 =
        (fun u : Fin 3 ↦ (σ : L → L)^[(u : ℕ)] α) 0 := by simpa using hσα
    exact absurd (hα_ind.injective hv) (by decide)
  have hmin_empty : minimalPolySet σ (betaRootSet σ β ∅) = 1 := by
    have hroot_empty : betaRootSet σ β ∅ = (∅ : Set L) := by ext x; simp [mem_betaRootSet_iff]
    rw [hroot_empty]
    have hSalg : IsSigmaAlgebraic σ (∅ : Set L) := by
      simpa using isSigmaAlgebraic_coe_finset σ (∅ : Finset L)
    obtain ⟨hm_mon, _⟩ := minimalPolySet_monic_and_span σ hSalg
    have hdvd1 := (rightDvd_minimalPolySet_iff σ hSalg 1).mpr (by simp)
    have hdeg0 : (minimalPolySet σ (∅ : Set L)).natDegree = 0 := by
      have hle := hdvd1.natDegree_le one_ne_zero; rw [← C_one, natDegree_C] at hle; omega
    rw [eq_C_coeff_zero_of_natDegree_eq_zero hdeg0, ← hdeg0, ← leadingCoeff_def,
      monic_iff.mp hm_mon, C_one]
  have hg_ne_one : g ≠ 1 := fun h1 ↦ by
    have hdeg := congrArg natDegree h1
    rw [hg_eq, natDegree_X_sub_C, ← C_one, natDegree_C] at hdeg; exact one_ne_zero hdeg
  exact ⟨hf0, hexp, hg_mon, hg_dvd, hdef_empty, hdef_empty.symm ▸ hmin_empty,
    hdef_empty.symm ▸ hmin_empty.symm ▸ hg_ne_one⟩

private theorem exists_modulusPoly_eq_of_monic_of_natDegree_eq {k K : Type*} [CommSemiring k]
    [Field K] [Algebra k K] (σK : K →ₐ[k] K) {n : ℕ} {f : SkewPoly σK}
    (hf_monic : f.Monic) (hf_deg : f.natDegree = n) :
    ∃ a : Fin n → K, modulusPoly σK a = f := by
  let a : Fin n → K := skewPolyToVec σK n ((X : SkewPoly σK) ^ n - f)
  have ha_eq : vecToSkewPoly σK a = (X : SkewPoly σK) ^ n - f := by
    by_cases h0 : (X : SkewPoly σK) ^ n - f = 0
    · simp [a, h0]
    · refine eq_vecToSkewPoly_of_natDegree_lt σK (lt_of_le_of_ne
        ((natDegree_sub_le _ _).trans (max_le (by simp) hf_deg.le)) fun heq ↦ ?_)
      have hlc : coeff ((X : SkewPoly σK) ^ n - f) n = 0 := by
        rw [coeff_sub, coeff_X_pow]; simp only [↓reduceIte]
        have hflc : coeff f n = 1 := by rw [← hf_deg, ← leadingCoeff_def, monic_iff.mp hf_monic]
        rw [hflc, sub_self]
      exact (leadingCoeff_eq_zero.not.mpr h0) (by rwa [leadingCoeff_def, heq])
  exact ⟨a, by rw [modulusPoly_def, ha_eq, sub_sub_cancel]⟩

/-- Genuine-carrier $m = 2 > 1$ counterexample ($\mu = 3$, $e = 6$, $n = 4$) satisfying every
standing and local hypothesis: $f_K = x^4 - \vec{a}(x) = \mathrm{lclm}(M_\beta, M_{\sigma(\beta)})$
has $f_K(0) \ne 0$ and right exponent $6$; $g_K = M_\beta \mid_r f_K$ is monic of degree $2$ and
equals the minimal polynomial of its $3$-closed $\beta$-defining set $T_\beta(\widehat{g}_K) =
\{0, 3\}$; the Roos rank bound holds at $\delta = 2, r = 0$ with $d_R(\widehat{C}) \ge 2$,
$d_R(C) = 2$, and $|S_T| = 1 = \delta + r - 1$; yet $\dim_F(C) = 6 \ne 8$, so $C$ is not MRD. -/
theorem not_isMRD_of_muCosetReps_of_m_gt_one {k F K L : Type*} [CommSemiring k] [Field F]
    [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra F K] [Algebra K L] [Algebra F L]
    [IsScalarTower F K L] (σ : L →ₐ[k] L) (σK : K →ₐ[k] K)
    (hσ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    (hdimK : Module.finrank F K = 3)
    (hfixF : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    (he : ∀ x : L, (σ : L → L)^[6] x = x)
    (hfixK : ∀ x : L, (σ : L → L)^[3] x = x ↔ x ∈ Set.range (algebraMap K L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin 6 ↦ (σ : L → L)^[(u : ℕ)] α)) :
    ∃ (a : Fin 4 → K) (gK : SkewPoly σK),
      let fK := modulusPoly σK a
      let ghat := mapSkewPoly σK σ hσ_ext gK
      let T := betaDefiningSet σ σ (σ α * α⁻¹) 6 ghat
      let C := skewPolycyclicCodeOfGen σK (n := 4) gK
      (coeff fK 0 ≠ 0 ∧ IsRightExponent σK fK 6) ∧
      (gK.Monic ∧ TauCeti.OreExtension.RightDvd gK fK ∧ gK.natDegree = 2) ∧
      (T = ({0, 3} : Finset ℕ) ∧ IsMuClosed 3 6 T ∧
        ghat = minimalPolySet σ (betaRootSet σ (σ α * α⁻¹) T)) ∧
      (muCosetReps 3 T).card = 1 ∧
      (2 ≤ minRankDist F (skewPolycyclicCodeOfGen σ (n := 4) ghat) ∧ minRankDist F C = 2) ∧
      ¬ IsMRD F C := by
  have : FiniteDimensional F K := .of_finrank_pos (by omega)
  let β : L := σ α * α⁻¹; let T_f : Finset ℕ := {0, 1, 3, 4}; let T_g : Finset ℕ := {0, 3}
  have hTf_closed : IsMuClosed 3 (2 * 3) T_f := ⟨by decide, by decide⟩
  have hTg_closed : IsMuClosed 3 (2 * 3) T_g := ⟨by decide, by decide⟩
  have hmin6 := minimalPolySet_betaRootSet_range_eq_X_pow_sub_one σ hfixF hα_ne hα_ind (he α)
  have hTf_sub6 : T_f ⊆ betaDefiningSet σ σ β (2 * 3)
      (mapSkewPoly σK σ hσ_ext ((X : SkewPoly σK) ^ 6 - 1)) := by
    have hmap6 : mapSkewPoly σK σ hσ_ext ((X : SkewPoly σK) ^ 6 - 1) = (X : SkewPoly σ) ^ 6 - 1 :=
      by simp [map_sub, map_pow]
    rw [hmap6, ← hmin6, betaDefiningSet_minimalPolySet_betaRootSet σ hfixF hα_ne hα_ind fun _ hj ↦
      Finset.mem_range.mp hj]; decide
  obtain ⟨⟨fK, hfK_eq, _⟩, hfK_prop⟩ := existsUnique_descent_minimalPolySet_rightDvd_of_subset
    σ σK hσ_ext σ.toRingHom (fun _ ↦ rfl) he hfixK β ((X : SkewPoly σK) ^ 6 - 1) hTf_closed hTf_sub6
  obtain ⟨hfK_mon, hfK_dvd6⟩ := hfK_prop fK hfK_eq
  obtain ⟨_, hfK_deg_mul, hfK_def⟩ := descent_minimalPolySet_natDegree_and_betaDefiningSet
    σ σK hσ_ext (by decide : 0 < 3) hfixF hα_ne hα_ind hTf_closed hfK_eq
  obtain ⟨a, ha_eq⟩ := exists_modulusPoly_eq_of_monic_of_natDegree_eq σK hfK_mon
    (hfK_deg_mul.trans (by decide) : fK.natDegree = 4)
  have hf0 : coeff fK 0 ≠ 0 := fun h0 ↦ by
    rcases hfK_dvd6 with ⟨q, hq⟩
    have hc := congrArg (fun p ↦ coeff p 0) hq.symm
    rw [coeff_mul_zero_derivation,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦
        coeff q i * (σK : K → K)^[i] (coeff fK j),
      Finset.sum_range_one, Nat.sub_zero, Function.iterate_zero_apply, h0, mul_zero,
      coeff_sub, coeff_X_pow, ite_eq_right (by decide), ← C_one, coeff_C, ite_eq_left rfl,
      zero_sub, eq_comm, neg_eq_zero] at hc
    exact one_ne_zero hc
  have hexp6 : IsRightExponent σK fK 6 := by
    refine (isRightExponent_iff_of_coeff_zero_ne_zero σK hf0 6).mpr ?_
    rw [isRightExponentNonzero_def]; refine ⟨by decide, hfK_dvd6, fun d hd_pos hdvd_d ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hdvd_L := mapSkewPoly_rightDvd σK σ hσ_ext hdvd_d
    have hmap_d : mapSkewPoly σK σ hσ_ext ((X : SkewPoly σK) ^ d - 1) =
        (X : SkewPoly σ) ^ d - C 1 := by simp [map_sub, map_pow, C_one]
    rw [hmap_d] at hdvd_L
    have h0_mem : 0 ∈ betaDefiningSet σ σ β (2 * 3) (mapSkewPoly σK σ hσ_ext fK) := by
      rw [hfK_def]; decide
    have hβ_dvd := rightDvd_X_sub_C_iff.mpr ((mem_betaDefiningSet_iff σ).mp h0_mem).2
    have hev_d := rightDvd_X_sub_C_iff.mp (hβ_dvd.trans hdvd_L)
    rw [map_sub, skewEval_X_pow, skewEval_C, Function.iterate_zero_apply,
      normPower_sigma_mul_inv σ hα_ne d, sub_eq_zero] at hev_d
    have hσd : (σ : L → L)^[d] α = α := by
      have hm := congrArg (· * α) hev_d; rwa [inv_mul_cancel_right₀ hα_ne, one_mul] at hm
    have hv : (fun u : Fin 6 ↦ (σ : L → L)^[(u : ℕ)] α) ⟨d, hlt⟩ =
        (fun u : Fin 6 ↦ (σ : L → L)^[(u : ℕ)] α) 0 := by simpa using hσd
    exact Nat.ne_of_gt hd_pos (congrArg Fin.val (hα_ind.injective hv))
  have hTg_sub_Tf : T_g ⊆ betaDefiningSet σ σ β (2 * 3) (mapSkewPoly σK σ hσ_ext fK) := by
    rw [hfK_def]; decide
  obtain ⟨⟨gK, hgK_eq, _⟩, hgK_prop⟩ := existsUnique_descent_minimalPolySet_rightDvd_of_subset
    σ σK hσ_ext σ.toRingHom (fun _ ↦ rfl) he hfixK β fK hTg_closed hTg_sub_Tf
  obtain ⟨hgK_mon, hgK_dvd_f⟩ := hgK_prop gK hgK_eq
  obtain ⟨_, hgK_deg_mul, hgK_def⟩ := descent_minimalPolySet_natDegree_and_betaDefiningSet
    σ σK hσ_ext (by decide : 0 < 3) hfixF hα_ne hα_ind hTg_closed hgK_eq
  have hgK_deg : gK.natDegree = 2 := hgK_deg_mul.trans (by decide)
  have hgK_dvd : TauCeti.OreExtension.RightDvd gK (modulusPoly σK a) := ha_eq ▸ hgK_dvd_f
  have hα_ind4 : LinearIndependent F (fun u : Fin 4 ↦ (σ : L → L)^[(u : ℕ)] α) :=
    hα_ind.comp (Fin.castLE (by decide : 4 ≤ 6)) (Fin.castLE_injective _)
  let k_seq : Fin 1 → ℕ := fun _ ↦ 0
  have hC_ne : skewPolycyclicCodeOfGen σK (n := 4) gK ≠ ⊥ :=
    skewPolycyclicCodeOfGen_ne_bot σK hgK_mon hgK_dvd (by omega)
  obtain ⟨hroos_ext, _⟩ := minRankDist_extensionCode_ge_roos (F := F) (a := 0) (e := 2 * 3)
    σ σK hσ_ext he (by decide : Nat.Coprime 1 6) hfixF hα_ne hα_ind4
    (show StrictMono k_seq from fun _ _ hij ↦ by omega)
    (show k_seq (Fin.last 0) - k_seq 0 ≤ 2 + 0 - 2 by simp [k_seq]) hC_ne
    (fun i hi _ ↦ by
      have hi0 : i = 0 := (by omega)
      subst hi0; rw [hgK_def]; dsimp [k_seq]; decide)
  have hle_ext := minRankDist_extensionCode_le (F := F) σK σ hσ_ext hC_ne
  have hup := minRankDist_skewPolycyclicCodeOfGen_le_min_add_one (F := F) σK hgK_mon hgK_dvd
    (by omega)
  rw [hdimK, hgK_deg] at hup
  have hd_eq : minRankDist F (skewPolycyclicCodeOfGen σK (n := 4) gK) = 2 := by omega
  have hnot_mrd : ¬ IsMRD F (skewPolycyclicCodeOfGen σK (n := 4) gK) := by
    rintro ⟨_, _, heq⟩
    have hdimF : Module.finrank F (skewPolycyclicCodeOfGen σK (n := 4) gK) = 6 := by
      rw [← Module.finrank_mul_finrank F K, hdimK,
        finrank_skewPolycyclicCodeOfGen σK hgK_mon hgK_dvd, hgK_deg]
    rw [hdimF, hdimK, hd_eq] at heq; norm_num at heq
  exact ⟨a, gK, ⟨ha_eq ▸ hf0, ha_eq ▸ hexp6⟩, ⟨hgK_mon, hgK_dvd, hgK_deg⟩,
    ⟨hgK_def, hgK_def ▸ hTg_closed, by rw [hgK_def]; exact hgK_eq⟩,
    by rw [hgK_def]; decide, ⟨hroos_ext, hd_eq⟩, hnot_mrd⟩

/-- No Roos parameters $a, b, k_0 < k_1$ with $\gcd(b, 12) = 1$ and $k_1 - k_0 \le 2$
($\delta = 3, r = 1$) satisfy
$\{(a + b i + k_j) \bmod 12 \mid i < 2,\ j \in \{0, 1\}\} \subseteq \{2, 3, 8, 9\}$. -/
theorem not_exists_roos_params_example_3_15 :
    ¬ ∃ (a b k₀ k₁ : ℕ), Nat.Coprime b 12 ∧ k₀ < k₁ ∧ k₁ - k₀ ≤ 2 ∧
      (∀ i < 2, (a + b * i + k₀) % 12 ∈ ({2, 3, 8, 9} : Finset ℕ) ∧
        (a + b * i + k₁) % 12 ∈ ({2, 3, 8, 9} : Finset ℕ)) := by
  let S : Finset ℕ := {2, 3, 8, 9}
  have hfin1 : ∀ (x bf : Fin 12), Nat.Coprime bf.1 12 →
      ¬ (x.1 ∈ S ∧ (x.1 + bf.1) % 12 ∈ S ∧ (x.1 + 1) % 12 ∈ S ∧ (x.1 + bf.1 + 1) % 12 ∈ S) := by
    decide
  have hfin2 : ∀ (x bf : Fin 12), Nat.Coprime bf.1 12 →
      ¬ (x.1 ∈ S ∧ (x.1 + bf.1) % 12 ∈ S ∧ (x.1 + 2) % 12 ∈ S ∧ (x.1 + bf.1 + 2) % 12 ∈ S) := by
    decide
  rintro ⟨a, b, k₀, k₁, hcop, hk01, hdiff, hmem⟩
  have h0 := hmem 0 (by decide); have h1 := hmem 1 (by decide)
  let x : Fin 12 := ⟨(a + k₀) % 12, Nat.mod_lt _ (by decide)⟩
  let bf : Fin 12 := ⟨b % 12, Nat.mod_lt _ (by decide)⟩
  have hcop' : Nat.Coprime bf.1 12 := by
    dsimp [bf]; rw [Nat.Coprime, ← Nat.gcd_rec 12 b, Nat.gcd_comm]; exact hcop
  have hx0 : x.1 ∈ S := by simpa [x, S] using h0.1
  have hx1 : (x.1 + bf.1) % 12 ∈ S :=
    (show (x.1 + bf.1) % 12 = (a + b * 1 + k₀) % 12 by dsimp [x, bf]; omega) ▸ h1.1
  have hxd : ∀ d : ℕ, k₁ = k₀ + d → (x.1 + d) % 12 ∈ S ∧ (x.1 + bf.1 + d) % 12 ∈ S :=
    fun d _ ↦ ⟨(show (x.1 + d) % 12 = (a + b * 0 + k₁) % 12 by dsimp [x]; omega) ▸ h0.2,
      (show (x.1 + bf.1 + d) % 12 = (a + b * 1 + k₁) % 12 by dsimp [x, bf]; omega) ▸ h1.2⟩
  rcases (by omega : k₁ = k₀ + 1 ∨ k₁ = k₀ + 2) with hk1 | hk2
  · obtain ⟨hd0, hd1⟩ := hxd 1 hk1; exact hfin1 x bf hcop' ⟨hx0, hx1, hd0, hd1⟩
  · obtain ⟨hd0, hd1⟩ := hxd 2 hk2; exact hfin2 x bf hcop' ⟨hx0, hx1, hd0, hd1⟩

/-- Every nonzero $K$-linear code $C \subseteq K^{10}$ of $K$-dimension $6$ over a degree-$6$
extension $K / F$ satisfies $36 = \dim_F(C) \le 10 (6 - d_R(C) + 1)$, forcing $d_R(C) \le 3 < 4$. -/
theorem not_minRankDist_ge_four_gf64_len10_dim6 {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (hm : Module.finrank F K = 6)
    {C : Submodule K (Fin 10 → K)} (hC : C ≠ ⊥) (hdim : Module.finrank K C = 6) :
    minRankDist F C ≤ 3 ∧ ¬ (4 ≤ minRankDist F C) := by
  have hdimF : Module.finrank F C = 36 := by rw [← Module.finrank_mul_finrank F K C, hm, hdim]
  have hbase := finrank_base_le_length_mul_sub_minRankDist_add_one (F := F) hC
  rw [hdimF, hm] at hbase; exact ⟨by omega, by omega⟩

/-- For $n = 10, \mu = 6, m = 2, e = m \mu = 12$, $T = \{2, 3, 8, 9\}$ is $6$-closed modulo $12$,
$S_T = \{2, 3\}$ has cardinality $2$, $|T| = m |S_T| = 4$, $n - |T| = 6$, and $\delta + r = 4$
($\delta = 3, r = 1$) strictly exceeds $|S_T| + 1 = 3$. -/
theorem example_3_15_params_n10_e12 :
    let n := 10; let μ := 6; let m := 2; let e := m * μ; let δ := 3; let r := 1
    let T : Finset ℕ := {2, 3, 8, 9}
    e = 12 ∧ IsMuClosed μ e T ∧ muCosetReps μ T = ({2, 3} : Finset ℕ) ∧
      (muCosetReps μ T).card = 2 ∧ T.card = m * (muCosetReps μ T).card ∧ T.card = 4 ∧
      n - T.card = 6 ∧ δ + r = 4 ∧ (muCosetReps μ T).card + 1 < δ + r :=
  ⟨rfl, ⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide, rfl,
    by decide⟩

end CounterexamplesAndExample3_15

/-! ### Concrete $\mathbb{F}_{2^6} / \mathbb{F}_{2^3} / \mathbb{F}_2$ tower instantiations -/

section ConcreteGf64Tower

/-- The degree-$3$ intermediate field $\mathbb{F}_{2^3} = \{x \in \mathbb{F}_{2^6} : x^{2^3} = x\}$
inside `GaloisField 2 6` over `ZMod 2`. -/
abbrev gf8InGf64 : IntermediateField (ZMod 2) (GaloisField 2 6) :=
  IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3

/-- The `ZMod 2`-Frobenius automorphism restricted to the intermediate field `gf8InGf64`. -/
def gf8InGf64Frobenius : gf8InGf64 →ₐ[ZMod 2] gf8InGf64 where
  toFun x := ⟨FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 6) x.1, by
    have hx := IntermediateField.mem_frobeniusPow.mp x.2
    rw [IntermediateField.mem_frobeniusPow, ← map_pow, hx]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.1 y.1)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  commutes' c := Subtype.ext ((FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 6)).commutes c)

@[simp, grind =]
theorem coe_gf8InGf64Frobenius_apply (x : gf8InGf64) :
    (gf8InGf64Frobenius x : GaloisField 2 6) =
      FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 6) x.1 := by rfl

theorem gf8InGf64Frobenius_ext (x : gf8InGf64) :
    FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 6)
      (algebraMap gf8InGf64 (GaloisField 2 6) x) =
      algebraMap gf8InGf64 (GaloisField 2 6) (gf8InGf64Frobenius x) := by rfl

/-- The intermediate field `gf8InGf64` has degree $3$ over `ZMod 2`. -/
theorem finrank_gf8InGf64 : Module.finrank (ZMod 2) gf8InGf64 = 3 := by
  refine IntermediateField.finrank_frobeniusPow_of_dvd ?_
  rw [GaloisField.finrank 2 (by decide : 6 ≠ 0)]; decide

private theorem frobeniusAlgHom_iterate_apply_pow (d : ℕ) (x : GaloisField 2 6) :
    (FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 6) :
      GaloisField 2 6 → GaloisField 2 6)^[d] x = x ^ Nat.card (ZMod 2) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih,
      congrFun (FiniteField.coe_frobeniusAlgHom (ZMod 2) (GaloisField 2 6)) _,
      ← Nat.card_eq_fintype_card, ← pow_mul, ← pow_succ]

/-- An element of `GaloisField 2 6` is fixed by the $3$rd iterate of the `ZMod 2`-Frobenius iff it
lies in the image of `gf8InGf64`. -/
theorem frobenius_iterate_three_gf64_eq_self_iff (x : GaloisField 2 6) :
    (FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 6) :
      GaloisField 2 6 → GaloisField 2 6)^[3] x = x ↔
      x ∈ Set.range (algebraMap gf8InGf64 (GaloisField 2 6)) := by
  rw [frobeniusAlgHom_iterate_apply_pow 3 x, ← IntermediateField.mem_frobeniusPow]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩

/-- Unconditional concrete instantiation of `not_isMRD_of_muCosetReps_of_m_gt_one` over the genuine
finite-field tower $\mathbb{F}_2 \subseteq \mathbb{F}_{2^3} \subseteq \mathbb{F}_{2^6}$ with zero
unverified hypotheses. -/
theorem not_isMRD_gf64_len4_counterexample :
    let θ := FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 6)
    let α := IsGalois.normalBasis (ZMod 2) (GaloisField 2 6) 1
    ∃ (a : Fin 4 → gf8InGf64) (gK : SkewPoly gf8InGf64Frobenius),
      let fK := modulusPoly gf8InGf64Frobenius a
      let ghat := mapSkewPoly gf8InGf64Frobenius θ gf8InGf64Frobenius_ext gK
      let T := betaDefiningSet θ θ (θ α * α⁻¹) 6 ghat
      let C := skewPolycyclicCodeOfGen gf8InGf64Frobenius (n := 4) gK
      (coeff fK 0 ≠ 0 ∧ IsRightExponent gf8InGf64Frobenius fK 6) ∧
      (gK.Monic ∧ TauCeti.OreExtension.RightDvd gK fK ∧ gK.natDegree = 2) ∧
      (T = ({0, 3} : Finset ℕ) ∧ IsMuClosed 3 6 T ∧
        ghat = minimalPolySet θ (betaRootSet θ (θ α * α⁻¹) T)) ∧
      (muCosetReps 3 T).card = 1 ∧
      (2 ≤ minRankDist (ZMod 2) (skewPolycyclicCodeOfGen θ (n := 4) ghat) ∧
        minRankDist (ZMod 2) C = 2) ∧
      ¬ IsMRD (ZMod 2) C :=
  not_isMRD_of_muCosetReps_of_m_gt_one
    (FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 6)) gf8InGf64Frobenius
    gf8InGf64Frobenius_ext finrank_gf8InGf64 (frobeniusAlgHom_galoisField_eq_self_iff 2 6)
    (frobeniusAlgHom_iterate_galoisField_eq_self 2 (by decide : 6 ≠ 0))
    frobenius_iterate_three_gf64_eq_self_iff (normalBasis_galoisField_ne_zero 2 6)
    (linearIndependent_frobeniusAlgHom_iterate_normalBasis 2 (by decide : 6 ≠ 0))

/-- Concrete nontrivial length-$6$ MRD skew cyclic code over the finite-field tower
$\mathbb{F}_2 \subseteq \mathbb{F}_{2^3} \subseteq \mathbb{F}_{2^6}$ ($m = 2$, $\mu = 3$,
$n = e = 6$, $T = \{0, 3\}$, $\delta = 2$, $r = 0$, $|S_T| = 1$), jointly witnessing the
Hamming Roos bound, the rank Roos bound, and the repaired full-length MRD construction. -/
theorem exists_mrd_code_gf64_len6 :
    let _ := Classical.decEq (GaloisField 2 6)
    let θ := FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 6)
    let α := IsGalois.normalBasis (ZMod 2) (GaloisField 2 6) 1
    let fK : SkewPoly gf8InGf64Frobenius := modulusPoly gf8InGf64Frobenius (constacyclicVec 6 1)
    coeff fK 0 ≠ 0 ∧ IsRightExponent gf8InGf64Frobenius fK 6 ∧
      ∃ gK : SkewPoly gf8InGf64Frobenius,
        let ghat := mapSkewPoly gf8InGf64Frobenius θ gf8InGf64Frobenius_ext gK
        let C := skewPolycyclicCodeOfGen gf8InGf64Frobenius (n := 6) gK
        gK.Monic ∧ TauCeti.OreExtension.RightDvd gK fK ∧ Module.finrank gf8InGf64 C = 4 ∧
        betaDefiningSet θ θ (θ α * α⁻¹) 6 ghat = ({0, 3} : Finset ℕ) ∧
        2 ≤ minHammingDist C ∧
        2 ≤ minRankDist (ZMod 2) (skewPolycyclicCodeOfGen θ (n := 6) ghat) ∧
        (minRankDist (ZMod 2) C = 2 ∧ IsMRD (ZMod 2) C) := by
  intro _ θ α fK
  obtain ⟨hf0, hexp6⟩ := coeff_zero_ne_zero_and_isRightExponent_cyclicModulus gf8InGf64Frobenius 6
  have hα_ne := normalBasis_galoisField_ne_zero 2 6
  have hα_ind := linearIndependent_frobeniusAlgHom_iterate_normalBasis 2 (n := 6) (by decide)
  have he := frobeniusAlgHom_iterate_galoisField_eq_self 2 (by decide : 6 ≠ 0)
  have hfixF := frobeniusAlgHom_galoisField_eq_self_iff 2 6
  let T : Finset ℕ := {0, 3}; have hT : IsMuClosed 3 (2 * 3) T := ⟨by decide, by decide⟩
  have hfK_eq : fK = (X : SkewPoly gf8InGf64Frobenius) ^ 6 - 1 := by
    change modulusPoly gf8InGf64Frobenius (constacyclicVec 6 1) = _
    rw [modulusPoly_constacyclicVec, constacyclicModulus_def, C_one]
  have hfK_map :
      mapSkewPoly gf8InGf64Frobenius θ gf8InGf64Frobenius_ext fK = (X : SkewPoly θ) ^ 6 - 1 := by
    rw [hfK_eq, map_sub, map_pow, mapSkewPoly_X, map_one]
  have hsub : T ⊆ betaDefiningSet θ θ (θ α * α⁻¹) (2 * 3)
      (mapSkewPoly gf8InGf64Frobenius θ gf8InGf64Frobenius_ext fK) := by
    rw [hfK_map, ← minimalPolySet_betaRootSet_range_eq_X_pow_sub_one θ hfixF hα_ne hα_ind (he α),
      betaDefiningSet_minimalPolySet_betaRootSet θ hfixF hα_ne hα_ind fun _ hj ↦
        Finset.mem_range.mp hj]
    decide
  let k_seq : Fin 1 → ℕ := fun _ ↦ 0
  have hk : StrictMono k_seq := fun i j hij ↦ by omega
  have hspan : k_seq (Fin.last 0) - k_seq 0 ≤ 2 + 0 - 2 := by simp [k_seq]
  have hroots_T : ∀ i : ℕ, i < 2 - 1 → ∀ j : Fin 1, (0 + 1 * i + k_seq j) % (2 * 3) ∈ T := by
    intro i hi _
    have hi0 : i = 0 := (by omega)
    subst hi0; dsimp [k_seq]; decide
  obtain ⟨⟨gK, hgK_eq, _⟩, hprop⟩ := existsUnique_mrd_code_of_muClosed_subset θ gf8InGf64Frobenius
    gf8InGf64Frobenius_ext finrank_gf8InGf64 (le_refl 6) (by decide : 1 ≤ 2 + 0) he
    (by decide : Nat.Coprime 1 6) hfixF frobenius_iterate_three_gf64_eq_self_iff hα_ne hα_ind
    hk hspan (constacyclicVec 6 1) hT hsub (by decide) hroots_T
  obtain ⟨hg_mon, hg_dvd, hdimC, _, hmrd_imp⟩ := hprop gK hgK_eq
  obtain ⟨_, hg_deg, hdef_g⟩ := descent_minimalPolySet_natDegree_and_betaDefiningSet θ
    gf8InGf64Frobenius gf8InGf64Frobenius_ext (by decide : 0 < 3) hfixF hα_ne hα_ind hT hgK_eq
  have hmrd := hmrd_imp (Or.inr ⟨finrank_gf8InGf64.symm ▸ rfl, by decide⟩)
  have hC_ne : skewPolycyclicCodeOfGen gf8InGf64Frobenius (n := 6) gK ≠ ⊥ :=
    skewPolycyclicCodeOfGen_ne_bot gf8InGf64Frobenius hg_mon hg_dvd (by rw [hg_deg]; decide)
  have hroots_g : ∀ i : ℕ, i < 2 - 1 → ∀ j : Fin 1,
      (0 + 1 * i + k_seq j) % 6 ∈ betaDefiningSet θ θ (θ α * α⁻¹) 6
        (mapSkewPoly gf8InGf64Frobenius θ gf8InGf64Frobenius_ext gK) := by
    intro i hi j
    change (0 + 1 * i + k_seq j) % (2 * 3) ∈ betaDefiningSet θ θ (θ α * α⁻¹) (2 * 3)
      (mapSkewPoly gf8InGf64Frobenius θ gf8InGf64Frobenius_ext gK)
    rw [hdef_g]; exact hroots_T i hi j
  obtain ⟨hham_ext, hham_le⟩ := minHammingDist_extensionCode_ge_roos (a := 0) (e := 6)
    θ gf8InGf64Frobenius gf8InGf64Frobenius_ext he (by decide : Nat.Coprime 1 6) hfixF hα_ne
    hα_ind hk hspan hC_ne hroots_g
  obtain ⟨hrank_ext, _⟩ := minRankDist_extensionCode_ge_roos (F := ZMod 2) (a := 0) (e := 6)
    θ gf8InGf64Frobenius gf8InGf64Frobenius_ext he (by decide : Nat.Coprime 1 6) hfixF hα_ne
    hα_ind hk hspan hC_ne hroots_g
  exact ⟨hf0, hexp6, gK, hg_mon, hg_dvd, hdimC.trans (by decide), hdef_g,
    hham_ext.trans hham_le, hrank_ext, hmrd⟩

end ConcreteGf64Tower

end Papers.arxiv_2507_17571
