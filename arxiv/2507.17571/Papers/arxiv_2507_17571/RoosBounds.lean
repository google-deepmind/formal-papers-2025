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

public import Papers.arxiv_2507_17571.ExtensionCodes
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.NormalBasis

import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Skew Roos, BCH, and Hartmann–Tzeng Bounds for Hamming and Rank Metrics

This module establishes the skew Roos-like, BCH-like, and Hartmann–Tzeng-like lower bounds on
minimum Hamming distance and minimum rank distance from Subsections 3.1–3.2 of Hassan Ou-azzou,
Anna-Lena Horlemann, and Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic Codes over Finite
Fields* (`arXiv:2507.17571v2`), together with finite-field normal-basis properties and a concrete
counterexample to the literal $j = 0, \ldots, r - 1$ index bound.

## Main declarations

- **Hamming bounds**: `normPower_iterate_comm_sigma_mul_inv`,
  `skewEval_iterate_beta_vecToSkewPoly_eq_zero_iff`, `hammingWeight_ge_of_roos_vanishing`,
  `hammingWeight_ge_roos`, `minHammingDist_ge_roos`, `minHammingDist_extensionCode_ge_roos`,
  `minHammingDist_ge_bch`, `minHammingDist_extensionCode_ge_bch`,
  `minHammingDist_ge_hartmannTzeng`, `minHammingDist_extensionCode_ge_hartmannTzeng`.
- **Rank bounds**: `linearIndependent_vecMulGL_orbit`, `rankWeight_ge_of_roos_vanishing`,
  `rankWeight_ge_roos`, `minRankDist_ge_roos`, `minRankDist_extensionCode_ge_roos`,
  `minRankDist_constacyclic_extensionCode_ge_roos`, `minRankDist_ge_bch`,
  `minRankDist_extensionCode_ge_bch`, `minRankDist_ge_hartmannTzeng`,
  `minRankDist_extensionCode_ge_hartmannTzeng`.
- **Finite-field normal bases & index-bound counterexample**: `normalBasis_galoisField_ne_zero`,
  `frobeniusAlgHom_iterate_galoisField_eq_self`, `frobeniusAlgHom_galoisField_eq_self_iff`,
  `linearIndependent_frobeniusAlgHom_iterate_normalBasis`,
  `coeff_zero_ne_zero_and_isRightExponent_cyclicModulus`, `roos_j_lt_r_counterexample_gf4`.

## Source correspondence

- Subsection 3.1, Theorem 3.4 (`\label{thm:Roos}`, `Version_2.tex:915-936`):
  `normPower_iterate_comm_sigma_mul_inv`, `skewEval_iterate_beta_vecToSkewPoly_eq_zero_iff`,
  `hammingWeight_ge_of_roos_vanishing`, `hammingWeight_ge_roos`, `minHammingDist_ge_roos`,
  `minHammingDist_extensionCode_ge_roos`.
- Subsection 3.1, Corollary 3.5 (`\label{CorBch}`, `Version_2.tex:954-967`):
  `minHammingDist_ge_bch`, `minHammingDist_extensionCode_ge_bch`,
  `minHammingDist_ge_hartmannTzeng`, `minHammingDist_extensionCode_ge_hartmannTzeng`.
- Subsection 3.2, Theorem 3.6 (`\label{Rank_bound}`, `Version_2.tex:976-1015`):
  `linearIndependent_vecMulGL_orbit`, `rankWeight_ge_of_roos_vanishing`, `rankWeight_ge_roos`,
  `minRankDist_ge_roos`, `minRankDist_extensionCode_ge_roos`.
- Subsection 3.2, Remark 3.7 (`\label{Rmq_gamma}`, `Version_2.tex:1019-1022`):
  `minRankDist_constacyclic_extensionCode_ge_roos`.
- Subsection 3.2, Corollary 3.8 (`\label{CorRank_Bch}`, `Version_2.tex:1032-1042`):
  `minRankDist_ge_bch`, `minRankDist_extensionCode_ge_bch`, `minRankDist_ge_hartmannTzeng`,
  `minRankDist_extensionCode_ge_hartmannTzeng`.

## Formalization Notes

- **Theorems 3.4 and 3.6 (`Version_2.tex:919-920, 979`)**: Both theorem statements write the column
  range as $j = 0, \ldots, r - 1$, whereas Lemma 3.3 (`Version_2.tex:898-902`) and Theorem 3.6's
  proof (`Version_2.tex:983, 993`) require all $r + 1$ columns $j = 0, \ldots, r$ (`Fin (r + 1)`).
  Over $\mathbb{F}_4 / \mathbb{F}_2$ at $\delta = 2, r = 1$ (`roos_j_lt_r_counterexample_gf4`),
  $g = x - \beta \mid_r x^2 - 1$ with $k = (0, 1)$ satisfies the literal $j < r$ hypothesis yet
  has $d_H(C_g) = d_R(C_g) = 2 < 3 = \delta + r$. All Roos bounds here use `j : Fin (r + 1)`.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

private lemma skewPolycyclicCodeOfGen_mapSkewPoly_ne_bot {k K L : Type*} [CommSemiring k]
    [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    (σ : L →ₐ[k] L) (σK : K →ₐ[k] K)
    (hθ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {n : ℕ} {g : SkewPoly σK} (hC_ne : skewPolycyclicCodeOfGen σK (n := n) g ≠ ⊥) :
    skewPolycyclicCodeOfGen σ (n := n) (mapSkewPoly σK σ hθ_ext g) ≠ ⊥ := by
  obtain ⟨c, hcC, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
  intro hbot
  rw [Submodule.eq_bot_iff] at hbot
  have hmem := comp_algebraMap_mem_skewPolycyclicCodeOfGen σK σ hθ_ext hcC
  exact hc_ne (funext fun i ↦ (algebraMap K L).injective (by simpa using congrFun (hbot _ hmem) i))

/-! ### §3.1 Skew Roos, BCH, and Hartmann–Tzeng Hamming bounds -/

section HammingRoosBounds

variable {k F L : Type*} [CommSemiring k] [Field F] [Field L] [Algebra k L] [Algebra F L]
  (σ : L →ₐ[k] L)

/-- For $\beta = \sigma(\alpha) \alpha^{-1}$ with $\alpha \ne 0$ and $\theta : L \to+* L$ commuting
with $\sigma$,
$N_u^\sigma(\theta^m(\beta)) = \theta^m(\sigma^u(\alpha)) (\theta^m(\alpha))^{-1}$. -/
theorem normPower_iterate_comm_sigma_mul_inv {α : L} (hα : α ≠ 0) (θ : L →+* L)
    (hcomm : ∀ x : L, θ (σ x) = σ (θ x)) (m u : ℕ) :
    normPower σ 0 ((θ : L → L)^[m] (σ α * α⁻¹)) u =
      (θ : L → L)^[m] ((σ : L → L)^[u] α) * ((θ : L → L)^[m] α)⁻¹ := by
  have hθpow : (θ : L → L)^[m] = ⇑(θ ^ m) := (RingHom.coe_pow θ m).symm
  have hαm_ne : (θ : L → L)^[m] α ≠ 0 := by
    rw [hθpow]; exact (map_ne_zero_iff (θ ^ m) (RingHom.injective (θ ^ m))).mpr hα
  have hcomm_m := Function.Commute.iterate_left hcomm m
  have hcomm_mu := Function.Commute.iterate_right hcomm_m u
  have hβm : (θ : L → L)^[m] (σ α * α⁻¹) =
      σ ((θ : L → L)^[m] α) * ((θ : L → L)^[m] α)⁻¹ := by
    rw [hθpow, map_mul, map_inv₀, ← hθpow, hcomm_m]
  rw [hβm, normPower_sigma_mul_inv σ hαm_ne u, hcomm_mu]

/-- For $\beta = \sigma(\alpha) \alpha^{-1}$ ($\alpha \ne 0$) and $\theta$ commuting with $\sigma$,
$c(x) = \sum_{u < n} c_u x^u$ vanishes at $\theta^m(\beta)$ iff
$\sum_{u < n} c_u \theta^m(\sigma^u(\alpha)) = 0$. -/
theorem skewEval_iterate_beta_vecToSkewPoly_eq_zero_iff {n : ℕ} {α : L} (hα : α ≠ 0)
    (θ : L →+* L) (hcomm : ∀ x : L, θ (σ x) = σ (θ x)) (c : Fin n → L) (m : ℕ) :
    skewEval ((θ : L → L)^[m] (σ α * α⁻¹)) (vecToSkewPoly σ c) = 0 ↔
      ∑ u : Fin n, c u * (θ : L → L)^[m] ((σ : L → L)^[(u : ℕ)] α) = 0 := by
  have hαm_ne : (θ : L → L)^[m] α ≠ 0 := by
    rw [← RingHom.coe_pow θ m]
    exact (map_ne_zero_iff (θ ^ m) (RingHom.injective (θ ^ m))).mpr hα
  rw [skewEval_vecToSkewPoly]
  have hsum : (∑ u : Fin n, c u * normPower σ 0 ((θ : L → L)^[m] (σ α * α⁻¹)) (u : ℕ)) =
      (∑ u : Fin n, c u * (θ : L → L)^[m] ((σ : L → L)^[(u : ℕ)] α)) * ((θ : L → L)^[m] α)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [normPower_iterate_comm_sigma_mul_inv σ hα θ hcomm m (u : ℕ), mul_assoc]
  rw [hsum, mul_eq_zero, inv_eq_zero]
  exact ⟨fun h ↦ h.resolve_right hαm_ne, fun h ↦ Or.inl h⟩

/-- **Core Vector-Level Roos Hamming-Weight Lower Bound**:
If $\gamma : \mathrm{Fin}\ n \to L$ is $F$-linearly independent, $\theta : L \to+* L$ has period $e$
and fixed field $F$, $\gcd(b, e) = 1$, $k_0 < \cdots < k_r$ satisfies
$k_r - k_0 \le \delta + r - 2$, and $d \ne 0$ satisfies
$\sum_{u < n} d_u \theta^{a + b i + k_j}(\gamma_u) = 0$ for all $i < \delta - 1$ and
$j \le r$, then $w_H(d) \ge \delta + r$. -/
theorem hammingWeight_ge_of_roos_vanishing [DecidableEq L] {n e b δ r : ℕ}
    (a : ℕ) (θ : L →+* L) (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L))
    {γ : Fin n → L} (hγ : LinearIndependent F γ) {k : Fin (r + 1) → ℕ} (hk : StrictMono k)
    (hspan : k (Fin.last r) - k 0 ≤ δ + r - 2) {d : Fin n → L} (hd_ne : d ≠ 0)
    (hvan : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1),
      ∑ u : Fin n, d u * (θ : L → L)^[a + b * i + k j] (γ u) = 0) :
    δ + r ≤ hammingWeight d := by
  have hs_le : k 0 + r ≤ k (Fin.last r) := by
    have h1 := StrictMono.add_sub_le_of_le hk (Fin.zero_le (Fin.last r))
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_last] at h1
    exact h1
  by_cases hδ : δ ≤ 1
  · rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · rcases (by omega : δ = 0 ∨ δ = 1) with rfl | rfl
      · exact Nat.zero_le _
      · simp only [Nat.add_zero, hammingWeight_eq_hammingNorm]
        exact Nat.pos_of_ne_zero (hammingNorm_eq_zero.not.mpr hd_ne)
    · omega
  · classical
    by_contra hlt; push Not at hlt
    let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ d u ≠ 0
    have hcard : S.card = hammingWeight d := rfl
    have hw_le : S.card ≤ (δ - 1) + r := by omega
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let emb : Fin S.card ↪ Fin n := eS.toEmbedding.trans (Function.Embedding.subtype _)
    have hfix_alg : ∀ c : F, θ (algebraMap F L c) = algebraMap F L c :=
      fun c ↦ (hfix _).mpr ⟨c, rfl⟩
    have hγ_S : LinearIndependent F (fun h : Fin S.card ↦ (θ : L → L)^[a] (γ (emb h))) :=
      (linearIndependent_iterate_ringHom_of_fixed hγ θ hfix_alg a).comp emb emb.injective
    have hd_S : (fun h : Fin S.card ↦ d (emb h)) = 0 := by
      refine vecMul_roosMatrix_eq_zero_of_le hw_le θ he hcop hfix hγ_S hk (by omega)
        (fun h ↦ d (emb h)) fun i hi j ↦ ?_
      have hsub : (∑ h : Fin S.card, d (emb h) *
          (θ : L → L)^[b * i + k j] ((θ : L → L)^[a] (γ (emb h)))) =
          ∑ u : Fin n, d u * (θ : L → L)^[a + b * i + k j] (γ u) := by
        have hterm : ∀ h : Fin S.card,
            d (emb h) * (θ : L → L)^[b * i + k j] ((θ : L → L)^[a] (γ (emb h))) =
              d (emb h) * (θ : L → L)^[a + b * i + k j] (γ (emb h)) := fun h ↦ by
          rw [← Function.iterate_add_apply, add_comm (b * i + k j) a, ← add_assoc]
        simp_rw [hterm]
        let f : Fin n → L := fun u ↦ d u * (θ : L → L)^[a + b * i + k j] (γ u)
        refine (eS.sum_comp (fun u : S ↦ f u.1)).trans ((Finset.sum_coe_sort S f).trans ?_)
        refine Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ ?_
        have hdu : d u = 0 := by
          by_contra hne; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
        dsimp [f]; rw [hdu, zero_mul]
      rw [hsub, hvan i hi j]
    refine hd_ne (funext fun u ↦ ?_)
    by_contra hdu
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hdu⟩
    let h : Fin S.card := eS.symm ⟨u, huS⟩
    have hemb : emb h = u := congrArg Subtype.val (eS.apply_symm_apply ⟨u, huS⟩)
    have h0 := congrFun hd_S h; dsimp at h0; rw [hemb] at h0; exact hdu h0

/-- Under $(a + b i + k_j) \bmod e \in T_\beta(g)$ for $0 \le i < \delta - 1$ and $0 \le j \le r$,
every nonzero codeword $c \in C_g$ satisfies $w_H(c) \ge \delta + r$. -/
theorem hammingWeight_ge_roos [DecidableEq L] {n e a b δ r : ℕ}
    (θ : L →+* L) (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {k : Fin (r + 1) → ℕ} (hk : StrictMono k) (hspan : k (Fin.last r) - k 0 ≤ δ + r - 2)
    {g : SkewPoly σ}
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1),
      (a + b * i + k j) % e ∈ betaDefiningSet σ θ (σ α * α⁻¹) e g)
    {c : Fin n → L} (hc : c ∈ skewPolycyclicCodeOfGen σ g) (hc_ne : c ≠ 0) :
    δ + r ≤ hammingWeight c := by
  refine hammingWeight_ge_of_roos_vanishing a θ he hcop hfix hα_ind hk hspan hc_ne fun i hi j ↦ ?_
  rw [← skewEval_iterate_beta_vecToSkewPoly_eq_zero_iff σ hα_ne θ hcomm,
    iterate_mod_eq_of_iterate_eq_self he]
  exact skewEval_vecToSkewPoly_eq_zero_of_mem_betaDefiningSet σ hc (hroots i hi j)

/-- Under the skew Roos root condition over $L$, every nonzero subcode $C \le C_g$ satisfies
$d_H(C) \ge \delta + r$. -/
theorem minHammingDist_ge_roos [DecidableEq L] {n e a b δ r : ℕ}
    (θ : L →+* L) (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L)) {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {k : Fin (r + 1) → ℕ} (hk : StrictMono k) (hspan : k (Fin.last r) - k 0 ≤ δ + r - 2)
    {g : SkewPoly σ}
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1),
      (a + b * i + k j) % e ∈ betaDefiningSet σ θ (σ α * α⁻¹) e g)
    {C : Submodule L (Fin n → L)} (hC_sub : C ≤ skewPolycyclicCodeOfGen σ g) (hC_ne : C ≠ ⊥) :
    δ + r ≤ minHammingDist C := by
  have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
  obtain ⟨c, hcC, hc_ne, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) hC'
  have hwt' : hammingWeight c = minHammingDist C := by
    simpa [hammingWeight_eq_hammingNorm, minHammingDist_def] using hwt
  rw [← hwt']
  exact hammingWeight_ge_roos σ θ hcomm he hcop hfix hα_ne hα_ind hk hspan hroots (hC_sub hcC) hc_ne

/-- For $C = K[x; \sigma_K] g$ and extension code $\widehat{C} = L[x; \sigma] \widehat{g}$ where
$\sigma$ extends $\sigma_K$, the skew Roos root condition gives
$\delta + r \le d_H(\widehat{C}) \le d_H(C)$. -/
theorem minHammingDist_extensionCode_ge_roos {K : Type*} [Field K] [Algebra k K] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (σK : K →ₐ[k] K)
    (hθ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {n e a b δ r : ℕ} (he : ∀ x : L, (σ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {k_seq : Fin (r + 1) → ℕ} (hk : StrictMono k_seq)
    (hspan : k_seq (Fin.last r) - k_seq 0 ≤ δ + r - 2)
    {g : SkewPoly σK} (hC_ne : skewPolycyclicCodeOfGen σK (n := n) g ≠ ⊥)
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1),
      (a + b * i + k_seq j) % e ∈
        betaDefiningSet σ σ (σ α * α⁻¹) e (mapSkewPoly σK σ hθ_ext g)) :
    let Chat := skewPolycyclicCodeOfGen σ (n := n) (mapSkewPoly σK σ hθ_ext g)
    δ + r ≤ minHammingDist Chat ∧
      minHammingDist Chat ≤ minHammingDist (skewPolycyclicCodeOfGen σK (n := n) g) := by
  dsimp only
  have hle := minHammingDist_extensionCode_le σK σ hθ_ext hC_ne
  have hChat_ne := skewPolycyclicCodeOfGen_mapSkewPoly_ne_bot σ σK hθ_ext hC_ne
  have hge := minHammingDist_ge_roos σ σ.toRingHom (fun _ ↦ rfl) he hcop hfix hα_ne hα_ind hk
    hspan hroots le_rfl hChat_ne
  exact ⟨hge, hle⟩

/-- Skew BCH-like Hamming bound: if $(a + i b) \bmod e \in T_\beta(g)$ for $0 \le i < \delta - 1$
($\gcd(b, e) = 1$), then $d_H(C) \ge \delta$. -/
theorem minHammingDist_ge_bch [DecidableEq L] {n e a b δ : ℕ}
    (θ : L →+* L) (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L)) {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α)) {g : SkewPoly σ}
    (hroots : ∀ i : ℕ, i < δ - 1 → (a + b * i) % e ∈ betaDefiningSet σ θ (σ α * α⁻¹) e g)
    {C : Submodule L (Fin n → L)} (hC_sub : C ≤ skewPolycyclicCodeOfGen σ g) (hC_ne : C ≠ ⊥) :
    δ ≤ minHammingDist C := by
  let k : Fin 1 → ℕ := fun _ ↦ 0
  have hk : StrictMono k := fun i j hij ↦ by omega
  have hspan : k (Fin.last 0) - k 0 ≤ δ + 0 - 2 := by simp [k]
  simpa using minHammingDist_ge_roos σ θ hcomm he hcop hfix hα_ne hα_ind hk hspan
    (fun i hi _ ↦ by simpa [k] using hroots i hi) hC_sub hC_ne

/-- Extension-chain skew BCH-like Hamming bound: $\delta \le d_H(\widehat{C}) \le d_H(C)$. -/
theorem minHammingDist_extensionCode_ge_bch {K : Type*} [Field K] [Algebra k K] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (σK : K →ₐ[k] K)
    (hθ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {n e a b δ : ℕ} (he : ∀ x : L, (σ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {g : SkewPoly σK} (hC_ne : skewPolycyclicCodeOfGen σK (n := n) g ≠ ⊥)
    (hroots : ∀ i : ℕ, i < δ - 1 →
      (a + b * i) % e ∈ betaDefiningSet σ σ (σ α * α⁻¹) e (mapSkewPoly σK σ hθ_ext g)) :
    let Chat := skewPolycyclicCodeOfGen σ (n := n) (mapSkewPoly σK σ hθ_ext g)
    δ ≤ minHammingDist Chat ∧
      minHammingDist Chat ≤ minHammingDist (skewPolycyclicCodeOfGen σK (n := n) g) := by
  let k : Fin 1 → ℕ := fun _ ↦ 0
  have hk : StrictMono k := fun i j hij ↦ by omega
  have hspan : k (Fin.last 0) - k 0 ≤ δ + 0 - 2 := by simp [k]
  simpa using minHammingDist_extensionCode_ge_roos σ σK hθ_ext he hcop hfix hα_ne hα_ind hk hspan
    hC_ne fun i hi _ ↦ by simpa [k] using hroots i hi

/-- Skew Hartmann–Tzeng Hamming bound: if $(a + i b + r c) \bmod e \in T_\beta(g)$ for
$0 \le i < \delta - 1$ and $0 \le r \le s$ with $\gcd(e, b) = 1$ and $\gcd(e, c) < \delta$
($e > 0$), then $d_H(C) \ge \delta + s$. -/
theorem minHammingDist_ge_hartmannTzeng [DecidableEq L] {n e a b c δ s : ℕ}
    (he_pos : 0 < e) (θ : L →+* L) (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L)) {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    (hce : Nat.gcd e c < δ) {g : SkewPoly σ}
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ r : Fin (s + 1),
      (a + b * i + (r : ℕ) * c) % e ∈ betaDefiningSet σ θ (σ α * α⁻¹) e g)
    {C : Submodule L (Fin n → L)} (hC_sub : C ≤ skewPolycyclicCodeOfGen σ g) (hC_ne : C ≠ ⊥) :
    δ + s ≤ minHammingDist C := by
  classical
  have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC_ne (Submodule.toAddSubgroup_injective h)
  obtain ⟨d, hdC, hd_ne, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) hC'
  have hwt' : hammingWeight d = minHammingDist C := by
    simpa [hammingWeight_eq_hammingNorm, minHammingDist_def] using hwt
  rw [← hwt']
  by_contra hlt; push Not at hlt
  let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ d u ≠ 0
  have hcard : S.card = hammingWeight d := rfl
  have hw_le : S.card ≤ δ + s - 1 := by omega
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let emb : Fin S.card ↪ Fin n := eS.toEmbedding.trans (Function.Embedding.subtype _)
  have hγ_S : LinearIndependent F (fun h : Fin S.card ↦ (σ : L → L)^[(emb h : ℕ)] α) :=
    hα_ind.comp emb emb.injective
  have hd_S : (fun h : Fin S.card ↦ d (emb h)) = 0 := by
    refine hartmannTzeng_wronskian_eq_zero (a := a) he_pos θ he hcop hfix hce hw_le hγ_S
      fun i hi r ↦ ?_
    have hev := skewEval_vecToSkewPoly_eq_zero_of_mem_betaDefiningSet σ (hC_sub hdC) (hroots i hi r)
    rw [← iterate_mod_eq_of_iterate_eq_self he,
      skewEval_iterate_beta_vecToSkewPoly_eq_zero_iff σ hα_ne θ hcomm] at hev
    rw [← hev]
    let f : Fin n → L :=
      fun u ↦ d u * (θ : L → L)^[a + b * i + (r : ℕ) * c] ((σ : L → L)^[(u : ℕ)] α)
    refine (eS.sum_comp (fun u : S ↦ f u.1)).trans ((Finset.sum_coe_sort S f).trans ?_)
    refine Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ ?_
    have hdu : d u = 0 := by
      by_contra hne; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
    dsimp [f]; rw [hdu, zero_mul]
  refine hd_ne (funext fun u ↦ ?_)
  by_contra hdu
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hdu⟩
  let h : Fin S.card := eS.symm ⟨u, huS⟩
  have hemb : emb h = u := congrArg Subtype.val (eS.apply_symm_apply ⟨u, huS⟩)
  have h0 := congrFun hd_S h; dsimp at h0; rw [hemb] at h0; exact hdu h0

/-- Extension-chain skew Hartmann–Tzeng Hamming bound:
$\delta + s \le d_H(\widehat{C}) \le d_H(C)$. -/
theorem minHammingDist_extensionCode_ge_hartmannTzeng {K : Type*} [Field K] [Algebra k K]
    [Algebra K L] [DecidableEq K] [DecidableEq L] (σK : K →ₐ[k] K)
    (hθ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {n e a b c δ s : ℕ} (he_pos : 0 < e) (he : ∀ x : L, (σ : L → L)^[e] x = x)
    (hcop : Nat.Coprime b e) (hfix : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    (hce : Nat.gcd e c < δ)
    {g : SkewPoly σK} (hC_ne : skewPolycyclicCodeOfGen σK (n := n) g ≠ ⊥)
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ r : Fin (s + 1),
      (a + b * i + (r : ℕ) * c) % e ∈
        betaDefiningSet σ σ (σ α * α⁻¹) e (mapSkewPoly σK σ hθ_ext g)) :
    let Chat := skewPolycyclicCodeOfGen σ (n := n) (mapSkewPoly σK σ hθ_ext g)
    δ + s ≤ minHammingDist Chat ∧
      minHammingDist Chat ≤ minHammingDist (skewPolycyclicCodeOfGen σK (n := n) g) := by
  dsimp only
  have hle := minHammingDist_extensionCode_le σK σ hθ_ext hC_ne
  have hChat_ne := skewPolycyclicCodeOfGen_mapSkewPoly_ne_bot σ σK hθ_ext hC_ne
  have hge := minHammingDist_ge_hartmannTzeng σ he_pos σ.toRingHom (fun _ ↦ rfl) he hcop hfix
    hα_ne hα_ind hce hroots le_rfl hChat_ne
  exact ⟨hge, hle⟩

end HammingRoosBounds

/-! ### §3.2 Skew Roos, BCH, and Hartmann–Tzeng rank bounds -/

section RankRoosBounds

variable {k F L : Type*} [CommSemiring k] [Field F] [Field L] [Algebra k L] [Algebra F L]
  (σ : L →ₐ[k] L)

/-- If $\gamma_0, \ldots, \gamma_{n-1} \in L$ are $F$-linearly independent and
$M \in \mathrm{GL}_n(F)$, then $\tilde{\gamma}_h = \sum_{u < n} M_{h, u} \gamma_u$ is also
$F$-linearly independent. -/
theorem linearIndependent_vecMulGL_orbit {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) {γ : Fin n → L} (hγ : LinearIndependent F γ) :
    LinearIndependent F (fun h : Fin n ↦ ∑ u : Fin n, algebraMap F L (M.1 h u) * γ u) := by
  rw [Fintype.linearIndependent_iff]; intro t ht
  have hswap : (∑ h : Fin n, t h • ∑ u : Fin n, algebraMap F L (M.1 h u) * γ u) =
      ∑ u : Fin n, (∑ h : Fin n, t h * M.1 h u) • γ u := by
    calc
      ∑ h : Fin n, t h • ∑ u : Fin n, algebraMap F L (M.1 h u) * γ u
          = ∑ h : Fin n, ∑ u : Fin n, (t h * M.1 h u) • γ u := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      _ = ∑ u : Fin n, (∑ h : Fin n, t h * M.1 h u) • γ u := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_smul]
  rw [hswap] at ht
  have hmul : vecMulGL (K := F) M t = 0 := by
    ext u; simpa [vecMulGL_def] using Fintype.linearIndependent_iff.mp hγ _ ht u
  have ht0 : t = 0 :=
    (vecMulGLEquiv (K := F) M).injective (hmul.trans (map_zero (vecMulGLEquiv (K := F) M)).symm)
  exact congrFun ht0

private theorem vecMulGL_vanishing_identity {n : ℕ}
    (M N : Matrix.GeneralLinearGroup (Fin n) F) (hMN : M = N⁻¹)
    (θ : L →+* L) (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L))
    (γ : Fin n → L) (c : Fin n → L) (m : ℕ) :
    let d := vecMulGL N c
    let γ' : Fin n → L := fun h ↦ ∑ u : Fin n, algebraMap F L (M.1 h u) * γ u
    ∑ h : Fin n, d h * (θ : L → L)^[m] (γ' h) =
      ∑ u : Fin n, c u * (θ : L → L)^[m] (γ u) := by
  intro d γ'
  have hc_eq : c = vecMulGL M d := by
    dsimp [d]; rw [hMN, vecMulGL_mul, mul_inv_cancel, vecMulGL_one]
  have hfix_alg : ∀ x : F, θ (algebraMap F L x) = algebraMap F L x := fun x ↦ (hfix _).mpr ⟨x, rfl⟩
  have hfix_iter : ∀ (t : ℕ) (x : F), (θ : L → L)^[t] (algebraMap F L x) = algebraMap F L x :=
    fun t x ↦ by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih, hfix_alg]
  have hθ_γ' : ∀ (t : ℕ) (h : Fin n), (θ : L → L)^[t] (γ' h) =
      ∑ u : Fin n, algebraMap F L (M.1 h u) * (θ : L → L)^[t] (γ u) := fun t h ↦ by
    change (θ : L → L)^[t] (∑ u : Fin n, algebraMap F L (M.1 h u) * γ u) = _
    rw [← RingHom.coe_pow θ t, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [map_mul, RingHom.coe_pow, hfix_iter t (M.1 h u)]
  calc
    ∑ h : Fin n, d h * (θ : L → L)^[m] (γ' h)
        = ∑ h : Fin n, ∑ u : Fin n, (d h * algebraMap F L (M.1 h u)) * (θ : L → L)^[m] (γ u) := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [hθ_γ', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    _ = ∑ u : Fin n, c u * (θ : L → L)^[m] (γ u) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_mul, hc_eq]; rfl

/-- **Core Vector-Level Roos Rank-Weight Lower Bound**:
Under the hypotheses of `hammingWeight_ge_of_roos_vanishing`, every nonzero vector
$c \in L^n$ satisfying $\sum_{u < n} c_u \theta^{a + b i + k_j}(\gamma_u) = 0$ for all
$0 \le i < \delta - 1$ and $j \in \mathrm{Fin}\ (r + 1)$ has rank weight $w_r(c) \ge \delta + r$. -/
theorem rankWeight_ge_of_roos_vanishing {n e b δ r : ℕ}
    (a : ℕ) (θ : L →+* L) (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L))
    {γ : Fin n → L} (hγ : LinearIndependent F γ) {k : Fin (r + 1) → ℕ} (hk : StrictMono k)
    (hspan : k (Fin.last r) - k 0 ≤ δ + r - 2) {c : Fin n → L} (hc_ne : c ≠ 0)
    (hvan : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1),
      ∑ u : Fin n, c u * (θ : L → L)^[a + b * i + k j] (γ u) = 0) :
    δ + r ≤ rankWeight F c := by
  classical
  obtain ⟨N, hN⟩ := exists_hammingWeight_vecMulGL_eq_rankWeight (F := F) c
  rw [← hN]
  let d : Fin n → L := vecMulGL N c
  let M : Matrix.GeneralLinearGroup (Fin n) F := N⁻¹
  have hd_ne : d ≠ 0 := fun hd0 ↦
    hc_ne ((vecMulGLEquiv (F := F) (K := L) N).injective (hd0.trans (map_zero _).symm))
  let γ' : Fin n → L := fun h ↦ ∑ u : Fin n, algebraMap F L (M.1 h u) * γ u
  refine hammingWeight_ge_of_roos_vanishing a θ he hcop hfix
    (linearIndependent_vecMulGL_orbit M hγ) hk hspan hd_ne fun i hi j ↦ ?_
  rw [vecMulGL_vanishing_identity M N rfl θ hfix γ c (a + b * i + k j)]
  exact hvan i hi j

/-- Under the skew Roos root condition over $L$, every nonzero codeword $c \in C_g$ has rank weight
$w_r(c) \ge \delta + r$ over $F$. -/
theorem rankWeight_ge_roos {n e a b δ r : ℕ}
    (θ : L →+* L) (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L)) {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {k : Fin (r + 1) → ℕ} (hk : StrictMono k) (hspan : k (Fin.last r) - k 0 ≤ δ + r - 2)
    {g : SkewPoly σ}
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1),
      (a + b * i + k j) % e ∈ betaDefiningSet σ θ (σ α * α⁻¹) e g)
    {c : Fin n → L} (hc : c ∈ skewPolycyclicCodeOfGen σ g) (hc_ne : c ≠ 0) :
    δ + r ≤ rankWeight F c := by
  refine rankWeight_ge_of_roos_vanishing a θ he hcop hfix hα_ind hk hspan hc_ne fun i hi j ↦ ?_
  rw [← skewEval_iterate_beta_vecToSkewPoly_eq_zero_iff σ hα_ne θ hcomm,
    iterate_mod_eq_of_iterate_eq_self he]
  exact skewEval_vecToSkewPoly_eq_zero_of_mem_betaDefiningSet σ hc (hroots i hi j)

/-- Under the skew Roos root condition over $L$, every nonzero subcode $C \le C_g$ satisfies
$d_R(C) \ge \delta + r$ over $F = L^\theta$. -/
theorem minRankDist_ge_roos {n e a b δ r : ℕ}
    (θ : L →+* L) (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L)) {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {k : Fin (r + 1) → ℕ} (hk : StrictMono k) (hspan : k (Fin.last r) - k 0 ≤ δ + r - 2)
    {g : SkewPoly σ}
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1),
      (a + b * i + k j) % e ∈ betaDefiningSet σ θ (σ α * α⁻¹) e g)
    {C : Submodule L (Fin n → L)} (hC_sub : C ≤ skewPolycyclicCodeOfGen σ g) (hC_ne : C ≠ ⊥) :
    δ + r ≤ minRankDist F C := by
  rw [le_minRankDist_iff hC_ne]; intro c hcC hc_ne
  exact rankWeight_ge_roos σ θ hcomm he hcop hfix hα_ne hα_ind hk hspan hroots (hC_sub hcC) hc_ne

/-- For $C = K[x; \sigma_K] g$ and extension code $\widehat{C} = L[x; \sigma] \widehat{g}$, the
skew Roos root condition gives $\delta + r \le d_R(\widehat{C}) \le d_R(C)$ over $F = L^\sigma$. -/
theorem minRankDist_extensionCode_ge_roos {K : Type*} [Field K] [Algebra k K] [Algebra K L]
    [Algebra F K] [IsScalarTower F K L] (σK : K →ₐ[k] K)
    (hθ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {n e a b δ r : ℕ} (he : ∀ x : L, (σ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {k_seq : Fin (r + 1) → ℕ} (hk : StrictMono k_seq)
    (hspan : k_seq (Fin.last r) - k_seq 0 ≤ δ + r - 2)
    {g : SkewPoly σK} (hC_ne : skewPolycyclicCodeOfGen σK (n := n) g ≠ ⊥)
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1),
      (a + b * i + k_seq j) % e ∈
        betaDefiningSet σ σ (σ α * α⁻¹) e (mapSkewPoly σK σ hθ_ext g)) :
    let Chat := skewPolycyclicCodeOfGen σ (n := n) (mapSkewPoly σK σ hθ_ext g)
    δ + r ≤ minRankDist F Chat ∧
      minRankDist F Chat ≤ minRankDist F (skewPolycyclicCodeOfGen σK (n := n) g) := by
  dsimp only
  have hle := minRankDist_extensionCode_le (F := F) σK σ hθ_ext hC_ne
  have hChat_ne := skewPolycyclicCodeOfGen_mapSkewPoly_ne_bot σ σK hθ_ext hC_ne
  have hge := minRankDist_ge_roos σ σ.toRingHom (fun _ ↦ rfl) he hcop hfix hα_ne hα_ind hk
    hspan hroots le_rfl hChat_ne
  exact ⟨hge, hle⟩

/-- Unrestricted rank Roos bound for skew constacyclic codes: when $C = K[x; \sigma_K] g$ has
$g \mid_r x^n - a$ with $a = N_n^{\sigma_K}(\gamma)$ for an arbitrary element $\gamma \in K$ (not
necessarily in $F$), decomposing $x^e - 1$ over $L$ yields
$\delta + r \le d_R(\widehat{C}) \le d_R(C)$ without any restriction $\gamma \in F$. -/
theorem minRankDist_constacyclic_extensionCode_ge_roos {K : Type*} [Field K] [Algebra k K]
    [Algebra K L] [Algebra F K] [IsScalarTower F K L] (σK : K →ₐ[k] K)
    (hθ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {n e a_shift b δ r : ℕ} [NeZero n] (γ : K)
    (he : ∀ x : L, (σ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {k_seq : Fin (r + 1) → ℕ} (hk : StrictMono k_seq)
    (hspan : k_seq (Fin.last r) - k_seq 0 ≤ δ + r - 2)
    {g : SkewPoly σK} (hg_dvd : TauCeti.OreExtension.RightDvd g
      (constacyclicModulus σK n (normPower σK 0 γ n)))
    (hC_ne : skewPolycyclicCodeOfGen σK (n := n) g ≠ ⊥)
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ j : Fin (r + 1),
      (a_shift + b * i + k_seq j) % e ∈
        betaDefiningSet σ σ (σ α * α⁻¹) e (mapSkewPoly σK σ hθ_ext g)) :
    let Chat := skewPolycyclicCodeOfGen σ (n := n) (mapSkewPoly σK σ hθ_ext g)
    IsRightSkewConstacyclicCode σK (normPower σK 0 γ n) (skewPolycyclicCodeOfGen σK (n := n) g) ∧
      δ + r ≤ minRankDist F Chat ∧
      minRankDist F Chat ≤ minRankDist F (skewPolycyclicCodeOfGen σK (n := n) g) := by
  refine ⟨?_, minRankDist_extensionCode_ge_roos σ σK hθ_ext he hcop hfix hα_ne hα_ind hk hspan
    hC_ne hroots⟩
  rw [isRightSkewConstacyclicCode_def]
  have hg_mod : TauCeti.OreExtension.RightDvd g
      (modulusPoly σK (constacyclicVec n (normPower σK 0 γ n))) := by
    rwa [modulusPoly_constacyclicVec σK]
  exact isRightSkewPolycyclicCode_skewPolycyclicCodeOfGen σK hg_mod

/-- Skew BCH-like rank bound: if $(a + i b) \bmod e \in T_\beta(g)$ for $0 \le i < \delta - 1$
($\gcd(b, e) = 1$), then $d_R(C) \ge \delta$. -/
theorem minRankDist_ge_bch {n e a b δ : ℕ}
    (θ : L →+* L) (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L)) {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α)) {g : SkewPoly σ}
    (hroots : ∀ i : ℕ, i < δ - 1 → (a + b * i) % e ∈ betaDefiningSet σ θ (σ α * α⁻¹) e g)
    {C : Submodule L (Fin n → L)} (hC_sub : C ≤ skewPolycyclicCodeOfGen σ g) (hC_ne : C ≠ ⊥) :
    δ ≤ minRankDist F C := by
  let k : Fin 1 → ℕ := fun _ ↦ 0
  have hk : StrictMono k := fun i j hij ↦ by omega
  have hspan : k (Fin.last 0) - k 0 ≤ δ + 0 - 2 := by simp [k]
  simpa using minRankDist_ge_roos σ θ hcomm he hcop hfix hα_ne hα_ind hk hspan
    (fun i hi _ ↦ by simpa [k] using hroots i hi) hC_sub hC_ne

/-- Extension-chain skew BCH-like rank bound: $\delta \le d_R(\widehat{C}) \le d_R(C)$. -/
theorem minRankDist_extensionCode_ge_bch {K : Type*} [Field K] [Algebra k K] [Algebra K L]
    [Algebra F K] [IsScalarTower F K L] (σK : K →ₐ[k] K)
    (hθ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {n e a b δ : ℕ} (he : ∀ x : L, (σ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    {g : SkewPoly σK} (hC_ne : skewPolycyclicCodeOfGen σK (n := n) g ≠ ⊥)
    (hroots : ∀ i : ℕ, i < δ - 1 →
      (a + b * i) % e ∈ betaDefiningSet σ σ (σ α * α⁻¹) e (mapSkewPoly σK σ hθ_ext g)) :
    let Chat := skewPolycyclicCodeOfGen σ (n := n) (mapSkewPoly σK σ hθ_ext g)
    δ ≤ minRankDist F Chat ∧
      minRankDist F Chat ≤ minRankDist F (skewPolycyclicCodeOfGen σK (n := n) g) := by
  let k : Fin 1 → ℕ := fun _ ↦ 0
  have hk : StrictMono k := fun i j hij ↦ by omega
  have hspan : k (Fin.last 0) - k 0 ≤ δ + 0 - 2 := by simp [k]
  simpa using minRankDist_extensionCode_ge_roos σ σK hθ_ext he hcop hfix hα_ne hα_ind hk hspan
    hC_ne fun i hi _ ↦ by simpa [k] using hroots i hi

/-- Skew Hartmann–Tzeng rank bound: if $(a + i b + r c) \bmod e \in T_\beta(g)$ for
$0 \le i < \delta - 1$ and $0 \le r \le s$ with $\gcd(e, b) = 1$ and $\gcd(e, c) < \delta$
($e > 0$), then $d_R(C) \ge \delta + s$. -/
theorem minRankDist_ge_hartmannTzeng {n e a b c δ s : ℕ}
    (he_pos : 0 < e) (θ : L →+* L) (hcomm : ∀ x : L, θ (σ x) = σ (θ x))
    (he : ∀ x : L, (θ : L → L)^[e] x = x) (hcop : Nat.Coprime b e)
    (hfix : ∀ x : L, θ x = x ↔ x ∈ Set.range (algebraMap F L)) {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    (hce : Nat.gcd e c < δ) {g : SkewPoly σ}
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ r : Fin (s + 1),
      (a + b * i + (r : ℕ) * c) % e ∈ betaDefiningSet σ θ (σ α * α⁻¹) e g)
    {C : Submodule L (Fin n → L)} (hC_sub : C ≤ skewPolycyclicCodeOfGen σ g) (hC_ne : C ≠ ⊥) :
    δ + s ≤ minRankDist F C := by
  classical
  rw [le_minRankDist_iff hC_ne]; intro v hvC hv_ne
  obtain ⟨N, hN⟩ := exists_hammingWeight_vecMulGL_eq_rankWeight (F := F) v
  rw [← hN]
  let d : Fin n → L := vecMulGL N v
  let M : Matrix.GeneralLinearGroup (Fin n) F := N⁻¹
  have hd_ne : d ≠ 0 := fun hd0 ↦
    hv_ne ((vecMulGLEquiv (F := F) (K := L) N).injective (hd0.trans (map_zero _).symm))
  by_contra hlt; push Not at hlt
  let S : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ d u ≠ 0
  have hcard : S.card = hammingWeight d := rfl
  have hw_le : S.card ≤ δ + s - 1 := by
    change hammingWeight d < δ + s at hlt
    omega
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let emb : Fin S.card ↪ Fin n := eS.toEmbedding.trans (Function.Embedding.subtype _)
  let γ : Fin n → L := fun u ↦ (σ : L → L)^[(u : ℕ)] α
  let γ' : Fin n → L := fun h ↦ ∑ u : Fin n, algebraMap F L (M.1 h u) * γ u
  have hγ'_S : LinearIndependent F (fun h : Fin S.card ↦ γ' (emb h)) :=
    (linearIndependent_vecMulGL_orbit M hα_ind).comp emb emb.injective
  have hd_S : (fun h : Fin S.card ↦ d (emb h)) = 0 := by
    refine hartmannTzeng_wronskian_eq_zero (a := a) he_pos θ he hcop hfix hce hw_le hγ'_S
      fun i hi r ↦ ?_
    have hev := skewEval_vecToSkewPoly_eq_zero_of_mem_betaDefiningSet σ (hC_sub hvC) (hroots i hi r)
    rw [← iterate_mod_eq_of_iterate_eq_self he,
      skewEval_iterate_beta_vecToSkewPoly_eq_zero_iff σ hα_ne θ hcomm] at hev
    have hid := vecMulGL_vanishing_identity M N rfl θ hfix γ v (a + b * i + (r : ℕ) * c)
    dsimp only at hid
    change ∑ h : Fin n, d h * (θ : L → L)^[a + b * i + (r : ℕ) * c] (γ' h) =
        ∑ u : Fin n, v u * (θ : L → L)^[a + b * i + (r : ℕ) * c] (γ u) at hid
    rw [hev] at hid
    rw [← hid]
    let f : Fin n → L := fun h ↦ d h * (θ : L → L)^[a + b * i + (r : ℕ) * c] (γ' h)
    refine (eS.sum_comp (fun h : S ↦ f h.1)).trans ((Finset.sum_coe_sort S f).trans ?_)
    refine Finset.sum_subset (Finset.subset_univ S) fun h _ hh ↦ ?_
    have hdh : d h = 0 := by
      by_contra hne; exact hh (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hne⟩)
    dsimp [f]; rw [hdh, zero_mul]
  refine hd_ne (funext fun h ↦ ?_)
  by_contra hdh
  have hhS : h ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ h, hdh⟩
  let j : Fin S.card := eS.symm ⟨h, hhS⟩
  have hemb : emb j = h := congrArg Subtype.val (eS.apply_symm_apply ⟨h, hhS⟩)
  have h0 := congrFun hd_S j; dsimp at h0; rw [hemb] at h0; exact hdh h0

/-- Extension-chain skew Hartmann–Tzeng rank bound:
$\delta + s \le d_R(\widehat{C}) \le d_R(C)$. -/
theorem minRankDist_extensionCode_ge_hartmannTzeng {K : Type*} [Field K] [Algebra k K]
    [Algebra K L] [Algebra F K] [IsScalarTower F K L] (σK : K →ₐ[k] K)
    (hθ_ext : ∀ x : K, σ (algebraMap K L x) = algebraMap K L (σK x))
    {n e a b c δ s : ℕ} (he_pos : 0 < e) (he : ∀ x : L, (σ : L → L)^[e] x = x)
    (hcop : Nat.Coprime b e) (hfix : ∀ x : L, σ x = x ↔ x ∈ Set.range (algebraMap F L))
    {α : L} (hα_ne : α ≠ 0)
    (hα_ind : LinearIndependent F (fun u : Fin n ↦ (σ : L → L)^[(u : ℕ)] α))
    (hce : Nat.gcd e c < δ)
    {g : SkewPoly σK} (hC_ne : skewPolycyclicCodeOfGen σK (n := n) g ≠ ⊥)
    (hroots : ∀ i : ℕ, i < δ - 1 → ∀ r : Fin (s + 1),
      (a + b * i + (r : ℕ) * c) % e ∈
        betaDefiningSet σ σ (σ α * α⁻¹) e (mapSkewPoly σK σ hθ_ext g)) :
    let Chat := skewPolycyclicCodeOfGen σ (n := n) (mapSkewPoly σK σ hθ_ext g)
    δ + s ≤ minRankDist F Chat ∧
      minRankDist F Chat ≤ minRankDist F (skewPolycyclicCodeOfGen σK (n := n) g) := by
  dsimp only
  have hle := minRankDist_extensionCode_le (F := F) σK σ hθ_ext hC_ne
  have hChat_ne := skewPolycyclicCodeOfGen_mapSkewPoly_ne_bot σ σK hθ_ext hC_ne
  have hge := minRankDist_ge_hartmannTzeng σ he_pos σ.toRingHom (fun _ ↦ rfl) he hcop hfix hα_ne
    hα_ind hce hroots le_rfl hChat_ne
  exact ⟨hge, hle⟩

end RankRoosBounds

/-! ### Finite-field normal elements and Roos index-bound counterexample -/

section GaloisFieldNormalElement

/-- The canonical normal-basis generator of `GaloisField p n` over `ZMod p` is nonzero. -/
theorem normalBasis_galoisField_ne_zero (p n : ℕ) [Fact p.Prime] :
    IsGalois.normalBasis (ZMod p) (GaloisField p n) 1 ≠ 0 :=
  (IsGalois.normalBasis (ZMod p) (GaloisField p n)).ne_zero 1

/-- Iterating the `ZMod p`-Frobenius endomorphism $n$ times on `GaloisField p n` ($n \ne 0$) is
the identity. -/
theorem frobeniusAlgHom_iterate_galoisField_eq_self (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0)
    (x : GaloisField p n) :
    (FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p n) :
      GaloisField p n → GaloisField p n)^[n] x = x := by
  let σ := FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p n)
  have hord : orderOf σ = n :=
    (FiniteField.orderOf_frobeniusAlgHom _ _).trans (GaloisField.finrank p hn)
  have hpow : σ ^ n = 1 := (congrArg (σ ^ ·) hord.symm).trans (pow_orderOf_eq_one σ)
  exact (congrFun (AlgHom.coe_pow σ n) x).symm.trans (DFunLike.congr_fun hpow x)

/-- The fixed subfield of the `ZMod p`-Frobenius endomorphism on `GaloisField p n` is the image
of `ZMod p`. -/
theorem frobeniusAlgHom_galoisField_eq_self_iff (p n : ℕ) [Fact p.Prime] (x : GaloisField p n) :
    FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p n) x = x ↔
      x ∈ Set.range (algebraMap (ZMod p) (GaloisField p n)) := by
  rw [congrFun (FiniteField.coe_frobeniusAlgHom (ZMod p) (GaloisField p n)) x,
    TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]

/-- The Frobenius orbit $\{\alpha, \sigma(\alpha), \ldots, \sigma^{n-1}(\alpha)\}$ of
`IsGalois.normalBasis (ZMod p) (GaloisField p n) 1` is `ZMod p`-linearly independent. -/
theorem linearIndependent_frobeniusAlgHom_iterate_normalBasis (p : ℕ) [Fact p.Prime] {n : ℕ}
    (hn : n ≠ 0) :
    LinearIndependent (ZMod p) (fun u : Fin n ↦
      (FiniteField.frobeniusAlgHom (ZMod p) (GaloisField p n) :
        GaloisField p n → GaloisField p n)^[(u : ℕ)]
        (IsGalois.normalBasis (ZMod p) (GaloisField p n) 1)) := by
  let K := ZMod p; let L := GaloisField p n
  let φ : Gal(L/K) := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  let e : Fin (Module.finrank K L) ≃ Fin n := finCongr (GaloisField.finrank p hn)
  let ι : Fin n → Gal(L/K) := fun u ↦ φ ^ (u : ℕ)
  have hι : Function.Injective ι := fun u₁ u₂ hu ↦ by
    have hpow : (fun v : Fin (Module.finrank K L) ↦ φ ^ v.1) (e.symm u₁) =
        (fun v : Fin (Module.finrank K L) ↦ φ ^ v.1) (e.symm u₂) := by simpa [e, ι] using hu
    exact e.symm.injective ((FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow K L).1 hpow)
  have hiter : ∀ (m : ℕ) (x : L),
      (φ ^ m) x = (FiniteField.frobeniusAlgHom K L : L → L)^[m] x := fun m ↦ by
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x; rw [pow_succ', AlgEquiv.mul_apply, ih, Function.iterate_succ_apply']; rfl
  have hfun : (fun u : Fin n ↦
      (FiniteField.frobeniusAlgHom K L : L → L)^[(u : ℕ)] (IsGalois.normalBasis K L 1)) =
      fun u : Fin n ↦ IsGalois.normalBasis K L (ι u) := by
    ext u; rw [IsGalois.normalBasis_apply (ι u), hiter (u : ℕ)]
  rw [hfun]; exact (IsGalois.normalBasis K L).linearIndependent.comp ι hι

/-- For any positive integer $e$, the cyclic modulus $x^e - 1$ has nonzero constant term $-1$ and
right exponent $e$. -/
theorem coeff_zero_ne_zero_and_isRightExponent_cyclicModulus {k L : Type*} [CommSemiring k]
    [Field L] [Algebra k L] (σ : L →ₐ[k] L) (e : ℕ) [NeZero e] :
    let f : SkewPoly σ := modulusPoly σ (constacyclicVec e 1)
    coeff f 0 ≠ 0 ∧ IsRightExponent σ f e := by
  intro f
  have hf_eq : f = (X : SkewPoly σ) ^ e - 1 := by
    dsimp [f]; rw [modulusPoly_constacyclicVec, constacyclicModulus_def, C_one]
  have hf0 : coeff f 0 ≠ 0 := by
    rw [hf_eq, coeff_sub, coeff_X_pow, ite_eq_right (NeZero.ne e), ← C_one, coeff_C,
      ite_eq_left rfl, zero_sub, neg_ne_zero]; exact one_ne_zero
  refine ⟨hf0, (isRightExponent_iff_of_coeff_zero_ne_zero σ hf0 e).mpr ?_⟩
  rw [isRightExponentNonzero_def]
  refine ⟨NeZero.pos e, hf_eq ▸ ⟨1, (one_mul _).symm⟩, fun d hd hdvd ↦ ?_⟩
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have hd_eq : (X : SkewPoly σ) ^ d - 1 = modulusPoly σ (constacyclicVec d 1) := by
    rw [modulusPoly_constacyclicVec, constacyclicModulus_def, C_one]
  have hle := hdvd.natDegree_le (hd_eq ▸ (monic_modulusPoly σ _).ne_zero)
  rwa [natDegree_modulusPoly, hd_eq, natDegree_modulusPoly] at hle

/-- Concrete counterexample over $\mathbb{F}_4 / \mathbb{F}_2$ ($e = n = 2$, $\delta = 2$, $r = 1$,
$k = (0, 1)$, $g = x - \beta \mid_r x^2 - 1$) showing that restricting the Roos root condition to
$j < r$ ($j = 0, \ldots, r - 1$) instead of $j \le r$ fails for both Hamming and rank distance:
all standing hypotheses and the literal $j < r$ root condition hold, yet
$d_H(C_g) = d_R(C_g) = 2 < 3 = \delta + r$. -/
theorem roos_j_lt_r_counterexample_gf4 :
    let _ := Classical.decEq (GaloisField 2 2)
    let σ := FiniteField.frobeniusAlgHom (ZMod 2) (GaloisField 2 2)
    let α := IsGalois.normalBasis (ZMod 2) (GaloisField 2 2) 1
    let β := σ α * α⁻¹
    let f : SkewPoly σ := modulusPoly σ (constacyclicVec 2 1)
    let g : SkewPoly σ := X - C β
    let k_seq : Fin 2 → ℕ := ![0, 1]
    let C_g := skewPolycyclicCodeOfGen σ (n := 2) g
    α ≠ 0 ∧
      LinearIndependent (ZMod 2) (fun u : Fin 2 ↦ (σ : _ → _)^[(u : ℕ)] α) ∧
      (∀ x : GaloisField 2 2, (σ : _ → _)^[2] x = x) ∧
      (∀ x : GaloisField 2 2, σ x = x ↔ x ∈ Set.range (algebraMap (ZMod 2) (GaloisField 2 2))) ∧
      coeff f 0 ≠ 0 ∧ IsRightExponent σ f 2 ∧
      g.Monic ∧ TauCeti.OreExtension.RightDvd g f ∧ C_g ≠ ⊥ ∧
      Nat.Coprime 1 2 ∧ StrictMono k_seq ∧ k_seq (Fin.last 1) - k_seq 0 ≤ 2 + 1 - 2 ∧
      (∀ i < 2 - 1, ∀ j : Fin 1,
        (0 + 1 * i + k_seq j.castSucc) % 2 ∈ betaDefiningSet σ σ β 2 g) ∧
      minHammingDist C_g = 2 ∧ minRankDist (ZMod 2) C_g = 2 ∧
      ¬ (2 + 1 ≤ minHammingDist C_g) ∧ ¬ (2 + 1 ≤ minRankDist (ZMod 2) C_g) := by
  intro _ σ α β f g k_seq C_g
  have hα_ne : α ≠ 0 := normalBasis_galoisField_ne_zero 2 2
  have hα_ind : LinearIndependent (ZMod 2) (fun u : Fin 2 ↦ (σ : _ → _)^[(u : ℕ)] α) :=
    linearIndependent_frobeniusAlgHom_iterate_normalBasis 2 (by decide)
  have he : ∀ x : GaloisField 2 2, (σ : _ → _)^[2] x = x :=
    frobeniusAlgHom_iterate_galoisField_eq_self 2 (by decide)
  have hfix : ∀ x : GaloisField 2 2,
      σ x = x ↔ x ∈ Set.range (algebraMap (ZMod 2) (GaloisField 2 2)) :=
    frobeniusAlgHom_galoisField_eq_self_iff 2 2
  obtain ⟨hf0, hexp⟩ := coeff_zero_ne_zero_and_isRightExponent_cyclicModulus σ 2
  have hg_mon : g.Monic := monic_X_sub_C β
  have hg_dvd : TauCeti.OreExtension.RightDvd g f := by
    rw [show g = X - C β from rfl, rightDvd_X_sub_C_iff]; dsimp [f]
    rw [modulusPoly_constacyclicVec, constacyclicModulus_def, map_sub, skewEval_X_pow,
      skewEval_C, normPower_sigma_mul_inv σ hα_ne 2, he α, mul_inv_cancel₀ hα_ne, sub_self]
  have hg_deg : g.natDegree < 2 := by dsimp [g]; rw [natDegree_X_sub_C]; decide
  have hC_ne : C_g ≠ ⊥ := skewPolycyclicCodeOfGen_ne_bot σ hg_mon hg_dvd hg_deg
  have hk_mono : StrictMono k_seq := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [k_seq] at hij ⊢
  have hk_span : k_seq (Fin.last 1) - k_seq 0 ≤ 2 + 1 - 2 := by simp [k_seq]
  have hroots_lt : ∀ i < 2 - 1, ∀ j : Fin 1,
      (0 + 1 * i + k_seq j.castSucc) % 2 ∈ betaDefiningSet σ σ β 2 g := fun i hi j ↦ by
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hi0; subst hj0
    simp only [k_seq, Fin.castSucc_zero, Matrix.cons_val_zero, mul_zero, add_zero, Nat.zero_mod]
    rw [mem_betaDefiningSet_iff]; refine ⟨by decide, ?_⟩
    dsimp [g]; rw [map_sub, skewEval_X, skewEval_C, sub_self]
  have hdim : Module.finrank (GaloisField 2 2) C_g = 1 := by
    dsimp [C_g]; rw [finrank_skewPolycyclicCodeOfGen σ hg_mon hg_dvd,
      show g.natDegree = 1 from natDegree_X_sub_C β]
  have hdH_le : minHammingDist C_g ≤ 2 := by have hs := minHammingDist_le_singleton hC_ne; omega
  have hdR_ge : 2 ≤ minRankDist (ZMod 2) C_g :=
    minRankDist_ge_bch (a := 0) (b := 1) (δ := 2) σ σ.toRingHom (fun _ ↦ rfl) he (by decide) hfix
      hα_ne hα_ind (fun i hi ↦ by
        change (0 + 1 * i) % 2 ∈ betaDefiningSet σ (⇑σ) β 2 g
        simpa only [k_seq, Fin.castSucc_zero, Matrix.cons_val_zero, add_zero]
          using hroots_lt i hi 0) le_rfl hC_ne
  have hdR_le_dH : minRankDist (ZMod 2) C_g ≤ minHammingDist C_g :=
    minRankDist_le_minHammingDist (F := ZMod 2) hC_ne
  exact ⟨hα_ne, hα_ind, he, hfix, hf0, hexp, hg_mon, hg_dvd, hC_ne, by decide, hk_mono, hk_span,
    hroots_lt, by omega, by omega, by omega, by omega⟩

end GaloisFieldNormalElement

end Papers.arxiv_2507_17571
