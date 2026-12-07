module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Mathias Løkkegaard
   Laursen, "Infinite products with algebraic numbers", arXiv:2502.03154,
   https://arxiv.org/abs/2502.03154v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.Relrank

/-!
# Extended Algebraic Degree and Field Towers for Infinite Products

This module develops the field-theoretic definitions and tower degree APIs for *Infinite products
with algebraic numbers* by Simon Kristensen and Mathias Løkkegaard Laursen (`arXiv:2502.03154v1`),
verified under standard Lean axioms:

1. **Extended algebraic degree (`Papers.arxiv_2502_03154.algDeg`)**: For an intermediate field
   `K` of a field extension `E / F` and an element `x : E`, `algDeg K x : ℕ∞` is
   `(Module.rank K K⟮x⟯).toENat`. It equals `(minpoly K x).natDegree` when `x` is integral over `K`
   and `⊤` when `x` is transcendental over `K`, avoiding totalized `natDegree 0 = 0` collapse on
   transcendental inputs. We establish characterization lemmas for upper and strict lower bounds
   against `D : ℕ`, antitonicity in `K`, stabilization along directed `ℕ`-chains
   (`exists_algDeg_le_of_iSup_le`, `exists_algDeg_eq_iSup`), and absolute degree bounds for
   differences `x - y` over finite-degree base fields (`isAlgebraic_sub_and_natDegree_minpoly_le`).
2. **Sequential field towers (`seqTower`, `seqRelDeg`, `seqAbsDeg`)**: For `α : ℕ → ℂ`, models
   $\mathbb{K}_0 = \mathbb{Q}$, $\mathbb{K}_n = \mathbb{Q}(\alpha_1, \dots, \alpha_n)$,
   $d_n = \deg_{\mathbb{K}_{n-1}} \alpha_n$, and
   $D_n = \prod_{i=1}^n d_i = [\mathbb{K}_n : \mathbb{Q}]$,
   the directed union $\mathbb{K} = \mathbb{Q}(\alpha_1, \alpha_2, \dots)$, and partial product
   membership $\prod_{k=1}^N (1 + b_k / \alpha_k) \in \mathbb{K}_N$.
3. **Antidiagonal field towers (`diagTower`, `diagRelDeg`, `diagAbsDeg`)**: For `α : ℕ → ℕ → ℂ`,
   models $\mathbb{K}_0 = \mathbb{Q}$,
   $\mathbb{K}_{n+1} = \mathbb{K}_n(\alpha_{1,n+1}, \alpha_{2,n}, \dots, \alpha_{n+1,1})$,
   relative degrees $[\mathbb{K}_n : \mathbb{K}_{n-1}]$, absolute degrees
   $D_n = [\mathbb{K}_n : \mathbb{Q}] = \prod_{i=1}^n [\mathbb{K}_i : \mathbb{K}_{i-1}]$, the
   directed union $\mathbb{K} = \mathbb{Q}(\alpha_{m,n} : m, n \ge 1)$, and antidiagonal partial
   product membership
   $\prod_{m=1}^N (1 + \sum_{n=1}^{N-m+1} b_{n,m} / \alpha_{n,m}) \in \mathbb{K}_N$.

## Main declarations

- `Papers.arxiv_2502_03154.algDeg`, `Papers.arxiv_2502_03154.algDeg_of_isIntegral`,
  `Papers.arxiv_2502_03154.algDeg_of_not_isIntegral`,
  `Papers.arxiv_2502_03154.algDeg_le_coe_iff`, `Papers.arxiv_2502_03154.coe_lt_algDeg_iff`,
  `Papers.arxiv_2502_03154.algDeg_anti`,
  `Papers.arxiv_2502_03154.exists_algDeg_le_of_iSup_le`,
  `Papers.arxiv_2502_03154.exists_algDeg_eq_iSup`,
  `Papers.arxiv_2502_03154.isAlgebraic_sub_and_natDegree_minpoly_le`
- `Papers.arxiv_2502_03154.seqTower`, `Papers.arxiv_2502_03154.seqRelDeg`,
  `Papers.arxiv_2502_03154.seqAbsDeg`, `Papers.arxiv_2502_03154.iSup_seqTower_eq_adjoin`,
  `Papers.arxiv_2502_03154.finrank_seqTower_eq_seqAbsDeg`,
  `Papers.arxiv_2502_03154.prod_one_add_div_mem_seqTower`
- `Papers.arxiv_2502_03154.diagTower`, `Papers.arxiv_2502_03154.diagRelDeg`,
  `Papers.arxiv_2502_03154.diagAbsDeg`, `Papers.arxiv_2502_03154.diagTower_succ`,
  `Papers.arxiv_2502_03154.iSup_diagTower_eq_adjoin`,
  `Papers.arxiv_2502_03154.diagAbsDeg_eq_prod`,
  `Papers.arxiv_2502_03154.prod_one_add_sum_div_mem_diagTower`

## Source correspondence

- `main.tex` (`arXiv:2502.03154v1`):
  - Theorem 1 (`thm:main1`) and Lemma 15 (`lem:lower bound 1`, lines 128–144, 363–405): `algDeg`,
    `seqTower`, `seqRelDeg`, `seqAbsDeg`, `iSup_seqTower_eq_adjoin`,
    `exists_algDeg_le_of_iSup_le`, `isAlgebraic_sub_and_natDegree_minpoly_le`,
    `finrank_seqTower_eq_seqAbsDeg`, `prod_one_add_div_mem_seqTower`.
  - Theorem 2 (`thm:main2`) and Lemma 18 (`lem:lower bound 2`, lines 150–176, 856–863, 990–1045):
    `diagTower`, `diagRelDeg`, `diagAbsDeg`, `diagTower_succ`, `iSup_diagTower_eq_adjoin`,
    `diagAbsDeg_eq_prod`, `prod_one_add_sum_div_mem_diagTower`.
-/

public section

namespace Papers.arxiv_2502_03154

open IntermediateField

section AlgDeg

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Extended algebraic degree `[K(x) : K]` in `ℕ∞` of `x : E` over an intermediate field `K` of
`E / F`. Equal to `(minpoly K x).natDegree` when `x` is integral over `K`, and `⊤` when `x` is
transcendental over `K`. -/
noncomputable def algDeg (K : IntermediateField F E) (x : E) : ℕ∞ :=
  (Module.rank K K⟮x⟯).toENat

lemma algDeg_def (K : IntermediateField F E) (x : E) :
    algDeg K x = (Module.rank K K⟮x⟯).toENat := by rfl

@[simp, grind =]
lemma algDeg_of_isIntegral {K : IntermediateField F E} {x : E} (hx : IsIntegral K x) :
    algDeg K x = (minpoly K x).natDegree := by
  have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional hx
  rw [algDeg_def, ← Module.finrank_eq_rank, Cardinal.toENat_nat, adjoin.finrank hx]

@[simp, grind =]
lemma algDeg_of_not_isIntegral {K : IntermediateField F E} {x : E} (hx : ¬ IsIntegral K x) :
    algDeg K x = ⊤ := by
  rw [algDeg_def, Cardinal.toENat_eq_top]
  by_contra! hlt
  have : Module.Finite K K⟮x⟯ := Module.rank_lt_aleph0_iff.mp hlt
  have hgen : IsIntegral K (AdjoinSimple.gen K x) :=
    Algebra.IsIntegral.isIntegral (AdjoinSimple.gen K x)
  exact hx ((AdjoinSimple.isIntegral_gen K x).mp hgen)

@[grind =]
lemma toNat_algDeg_of_isIntegral {K : IntermediateField F E} {x : E} (hx : IsIntegral K x) :
    (algDeg K x).toNat = (minpoly K x).natDegree := by
  rw [algDeg_of_isIntegral hx, ENat.toNat_natCast]

@[grind =]
lemma toNat_algDeg_of_not_isIntegral {K : IntermediateField F E} {x : E} (hx : ¬ IsIntegral K x) :
    (algDeg K x).toNat = 0 := by
  rw [algDeg_of_not_isIntegral hx, ENat.toNat_top]

@[simp, grind =]
lemma algDeg_le_coe_iff {K : IntermediateField F E} {x : E} {D : ℕ} :
    algDeg K x ≤ (D : ℕ∞) ↔ IsIntegral K x ∧ (minpoly K x).natDegree ≤ D := by
  by_cases hx : IsIntegral K x
  · simp [hx]
  · simp [hx]

@[simp, grind =]
lemma coe_lt_algDeg_iff {K : IntermediateField F E} {x : E} {D : ℕ} :
    (D : ℕ∞) < algDeg K x ↔ (IsIntegral K x → D < (minpoly K x).natDegree) := by
  rw [← not_iff_not, not_lt, algDeg_le_coe_iff]
  push Not
  rfl

/-- For every intermediate field `K` and element `x`, the extended degree `algDeg K x` is at
least `1`. -/
lemma one_le_algDeg (K : IntermediateField F E) (x : E) : 1 ≤ algDeg K x := by
  by_cases hx : IsIntegral K x
  · rw [algDeg_of_isIntegral hx]
    exact Nat.one_le_cast.mpr (minpoly.natDegree_pos hx)
  · rw [algDeg_of_not_isIntegral hx]
    exact le_top

@[simp]
lemma algDeg_mem {K : IntermediateField F E} {x : E} (hx : x ∈ K) : algDeg K x = 1 := by
  have hbot : K⟮x⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr ⟨⟨x, hx⟩, rfl⟩
  rw [algDeg_def, hbot, IntermediateField.rank_bot, map_one]

@[simp]
lemma algDeg_bot_of_isAlgebraic {x : E} (hx : IsAlgebraic F x) :
    algDeg (⊥ : IntermediateField F E) x = (minpoly F x).natDegree := by
  have hintF : IsIntegral F x := hx.isIntegral
  have hintBot : IsIntegral (⊥ : IntermediateField F E) x := IsIntegral.tower_top hintF
  rw [algDeg_of_isIntegral hintBot]
  congr 1
  have : FiniteDimensional (⊥ : IntermediateField F E) (⊥ : IntermediateField F E)⟮x⟯ :=
    adjoin.finiteDimensional hintBot
  have : IsScalarTower F (⊥ : IntermediateField F E) (⊥ : IntermediateField F E)⟮x⟯ :=
    ((⊥ : IntermediateField F E)⟮x⟯).isScalarTower
  have hmul := Module.finrank_mul_finrank F (⊥ : IntermediateField F E)
    (⊥ : IntermediateField F E)⟮x⟯
  rw [IntermediateField.finrank_bot, one_mul, adjoin.finrank hintBot] at hmul
  have hrest : ((⊥ : IntermediateField F E)⟮x⟯).restrictScalars F = F⟮x⟯ := by
    rw [restrictScalars_adjoin_eq_sup, bot_sup_eq]
  have hfinF : Module.finrank F (⊥ : IntermediateField F E)⟮x⟯ =
      Module.finrank F F⟮x⟯ := by
    change Module.finrank F (((⊥ : IntermediateField F E)⟮x⟯).restrictScalars F) = _
    rw [hrest]
  rw [hmul, hfinF, adjoin.finrank hintF]

@[simp]
lemma algDeg_bot_of_not_isAlgebraic {x : E} (hx : ¬ IsAlgebraic F x) :
    algDeg (⊥ : IntermediateField F E) x = ⊤ := by
  refine algDeg_of_not_isIntegral fun hintBot ↦ hx ?_
  exact (isIntegral_trans _ hintBot).isAlgebraic

/-- Enlarging the base intermediate field can only decrease the extended algebraic degree. -/
lemma algDeg_anti {K L : IntermediateField F E} (hKL : K ≤ L) (x : E) :
    algDeg L x ≤ algDeg K x := by
  by_cases hx : IsIntegral K x
  · let p : Polynomial L := (minpoly K x).map (inclusion hKL).toRingHom
    have hp_monic : p.Monic := (minpoly.monic hx).map (inclusion hKL).toRingHom
    have hp_aeval : Polynomial.aeval x p = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap L E).comp (inclusion hKL).toRingHom = algebraMap K E := by
        ext y
        rfl
      rw [hcomp, ← Polynomial.aeval_def, minpoly.aeval]
    have hxL : IsIntegral L x := ⟨p, hp_monic, hp_aeval⟩
    rw [algDeg_of_isIntegral hxL, algDeg_of_isIntegral hx, Nat.cast_le]
    have hdvd : minpoly L x ∣ p := minpoly.dvd L x hp_aeval
    exact (Polynomial.natDegree_le_of_dvd hdvd hp_monic.ne_zero).trans Polynomial.natDegree_map_le
  · rw [algDeg_of_not_isIntegral hx]
    exact le_top

/-- Compactness of finite algebraic degree along a monotone sequence of intermediate fields: if `x`
has degree at most `D` over `⨆ n, K_seq n`, then `x` already has degree at most `D` over `K_seq N`
for all sufficiently large `N ≥ 1`. -/
theorem exists_algDeg_le_of_iSup_le {K_seq : ℕ → IntermediateField F E}
    (hmono : Monotone K_seq) {x : E} {D : ℕ}
    (hdeg : algDeg (⨆ n, K_seq n) x ≤ (D : ℕ∞)) :
    ∃ N₀ ≥ 1, ∀ N ≥ N₀, algDeg (K_seq N) x ≤ (D : ℕ∞) := by
  obtain ⟨hx, hnat⟩ := algDeg_le_coe_iff.mp hdeg
  set K_inf : IntermediateField F E := ⨆ n, K_seq n
  set g : Polynomial E := (minpoly K_inf x).map (algebraMap K_inf E)
  set K' : IntermediateField F E := adjoin F (g.coeffs : Set E)
  have hK'_le : K' ≤ K_inf := by
    refine adjoin_le_iff.mpr fun c hc ↦ ?_
    rw [Finset.mem_coe, Polynomial.mem_coeffs_iff] at hc
    obtain ⟨k, -, rfl⟩ := hc
    rw [Polynomial.coeff_map]
    exact ((minpoly K_inf x).coeff k).2
  have hpK'_monic : (g.toSubring K'.toSubring (subset_adjoin F _)).Monic :=
    (g.monic_toSubring K'.toSubring (subset_adjoin F _)).mpr
      ((minpoly.monic hx).map (algebraMap K_inf E))
  have hpK'_aeval : Polynomial.aeval x (g.toSubring K'.toSubring (subset_adjoin F _)) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      show algebraMap ↥K'.toSubring E = K'.toSubring.subtype from rfl,
      g.map_toSubring K'.toSubring (subset_adjoin F _), Polynomial.eval_map_algebraMap]
    exact minpoly.aeval K_inf x
  have hxK' : IsIntegral K' x := ⟨_, hpK'_monic, hpK'_aeval⟩
  have hdegK' : algDeg K' x ≤ (D : ℕ∞) := by
    rw [algDeg_le_coe_iff]
    refine ⟨hxK', ?_⟩
    have hdvd := minpoly.dvd K' x hpK'_aeval
    refine (Polynomial.natDegree_le_of_dvd hdvd hpK'_monic.ne_zero).trans ?_
    rw [Polynomial.natDegree_toSubring]
    exact Polynomial.natDegree_map_le.trans hnat
  obtain ⟨s, hs⟩ :=
    (adjoin_finset_isCompactElement (F := F) g.coeffs).exists_finset_of_le_iSup K_seq hK'_le
  refine ⟨max 1 (s.sup id), le_max_left 1 _, fun N hN ↦ ?_⟩
  have hK'_le_N : K' ≤ K_seq N := by
    refine hs.trans (iSup₂_le fun i hi ↦ hmono ?_)
    exact ((Finset.le_sup (f := id) hi).trans (le_max_right 1 _)).trans hN
  exact (algDeg_anti hK'_le_N x).trans hdegK'

/-- Along a monotone sequence of intermediate fields, `algDeg (K_seq N) x` stabilizes to
`algDeg (⨆ n, K_seq n) x` for all sufficiently large `N ≥ 1`. -/
theorem exists_algDeg_eq_iSup {K_seq : ℕ → IntermediateField F E}
    (hmono : Monotone K_seq) (x : E) :
    ∃ N₀ ≥ 1, ∀ N ≥ N₀, algDeg (K_seq N) x = algDeg (⨆ n, K_seq n) x := by
  rcases eq_top_or_lt_top (algDeg (⨆ n, K_seq n) x) with htop | hlt
  · refine ⟨1, le_rfl, fun N _ ↦ ?_⟩
    rw [htop, eq_top_iff, ← htop]
    exact algDeg_anti (le_iSup K_seq N) x
  · obtain ⟨D, hD⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    obtain ⟨N₀, hN₀, hle⟩ := exists_algDeg_le_of_iSup_le hmono hD.symm.le
    refine ⟨N₀, hN₀, fun N hN ↦ le_antisymm ?_ (algDeg_anti (le_iSup K_seq N) x)⟩
    rw [← hD]
    exact hle N hN

/-- If `K / F` is finite-dimensional, `y ∈ K`, and `algDeg K x ≤ D`, then both `x` and `x - y` are
algebraic over `F` and the minimal polynomial of `x - y` over `F` has degree at most `[K : F] * D`.
-/
theorem isAlgebraic_sub_and_natDegree_minpoly_le {K : IntermediateField F E}
    [FiniteDimensional F K] {x y : E} {D : ℕ} (hy : y ∈ K) (hx : algDeg K x ≤ (D : ℕ∞)) :
    IsAlgebraic F x ∧ IsAlgebraic F (x - y) ∧
      (minpoly F (x - y)).natDegree ≤ Module.finrank F K * D := by
  obtain ⟨hx_int, hdeg⟩ := algDeg_le_coe_iff.mp hx
  have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional hx_int
  have : IsScalarTower F K K⟮x⟯ := K⟮x⟯.isScalarTower
  have hfin_top : FiniteDimensional F K⟮x⟯ := Module.Finite.trans K K⟮x⟯
  let L : IntermediateField F E := K⟮x⟯.restrictScalars F
  have : FiniteDimensional F L := hfin_top
  have hxL : x ∈ L := mem_adjoin_simple_self K x
  have hyL : y ∈ L := K⟮x⟯.algebraMap_mem ⟨y, hy⟩
  have hxyL : x - y ∈ L := L.sub_mem hxL hyL
  have hx_alg : IsAlgebraic F x :=
    IntermediateField.isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic (⟨x, hxL⟩ : L))
  have hxy_alg : IsAlgebraic F (x - y) :=
    IntermediateField.isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic (⟨x - y, hxyL⟩ : L))
  refine ⟨hx_alg, hxy_alg, ?_⟩
  rw [← adjoin.finrank hxy_alg.isIntegral]
  have hle : Module.finrank F F⟮x - y⟯ ≤ Module.finrank F L :=
    IntermediateField.finrank_le_of_le_right (adjoin_simple_le_iff.mpr hxyL)
  have hmul : Module.finrank F L = Module.finrank F K * Module.finrank K K⟮x⟯ :=
    (Module.finrank_mul_finrank F K K⟮x⟯).symm
  rw [hmul, adjoin.finrank hx_int] at hle
  exact hle.trans (Nat.mul_le_mul_left (Module.finrank F K) hdeg)

/-- If `K / F` is finite-dimensional and `algDeg K x ≤ D`, then `x` is algebraic over `F`. -/
lemma isAlgebraic_of_algDeg_le_coe {K : IntermediateField F E} [FiniteDimensional F K]
    {x : E} {D : ℕ} (hx : algDeg K x ≤ (D : ℕ∞)) : IsAlgebraic F x :=
  (isAlgebraic_sub_and_natDegree_minpoly_le K.zero_mem hx).1

end AlgDeg

section SeqTower

/-- Sequential field tower $\mathbb{K}_n = \mathbb{Q}(\alpha_1, \dots, \alpha_n)$ in $\mathbb{C}$
over $\mathbb{Q}$. -/
noncomputable def seqTower (α : ℕ → ℂ) (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (α '' Set.Icc 1 n)

/-- Relative degree $d_n = \deg_{\mathbb{K}_{n-1}} \alpha_n$ along `seqTower α` (truncated to `ℕ`
via `ENat.toNat`). -/
noncomputable def seqRelDeg (α : ℕ → ℂ) (n : ℕ) : ℕ :=
  (algDeg (seqTower α (n - 1)) (α n)).toNat

/-- Cumulative product degree $D_n = \prod_{i=1}^n d_i$ along `seqTower α`. -/
noncomputable def seqAbsDeg (α : ℕ → ℂ) (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 n, seqRelDeg α i

lemma seqTower_def (α : ℕ → ℂ) (n : ℕ) :
    seqTower α n = IntermediateField.adjoin ℚ (α '' Set.Icc 1 n) := by rfl

lemma seqRelDeg_def (α : ℕ → ℂ) (n : ℕ) :
    seqRelDeg α n = (algDeg (seqTower α (n - 1)) (α n)).toNat := by rfl

lemma seqAbsDeg_def (α : ℕ → ℂ) (n : ℕ) :
    seqAbsDeg α n = ∏ i ∈ Finset.Icc 1 n, seqRelDeg α i := by rfl

@[simp]
lemma seqTower_zero (α : ℕ → ℂ) : seqTower α 0 = ⊥ := by
  have hIcc : (Set.Icc 1 0 : Set ℕ) = ∅ := Set.Icc_eq_empty (by omega)
  rw [seqTower_def, hIcc, Set.image_empty, adjoin_empty]

/-- Step relation $\mathbb{K}_{n+1} = \mathbb{K}_n(\alpha_{n+1})$ for `seqTower`. -/
lemma seqTower_succ (α : ℕ → ℂ) (n : ℕ) :
    seqTower α (n + 1) = ((seqTower α n)⟮α (n + 1)⟯).restrictScalars ℚ := by
  have hset : Set.Icc 1 (n + 1) = Set.Icc 1 n ∪ {n + 1} := by
    ext k
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff]
    omega
  rw [restrictScalars_adjoin_eq_sup, seqTower_def, seqTower_def, hset, Set.image_union,
    Set.image_singleton, adjoin_union]

/-- Monotonicity of the sequential field tower `seqTower α`. -/
lemma seqTower_mono (α : ℕ → ℂ) : Monotone (seqTower α) := fun _ _ hmn ↦
  adjoin.mono ℚ _ _ (Set.image_mono (Set.Icc_subset_Icc_right hmn))

lemma mem_seqTower_of_mem_Icc {α : ℕ → ℂ} {i n : ℕ} (hi : i ∈ Finset.Icc 1 n) :
    α i ∈ seqTower α n :=
  subset_adjoin ℚ _ ⟨i, Set.mem_Icc.mpr (Finset.mem_Icc.mp hi), rfl⟩

lemma mem_seqTower {α : ℕ → ℂ} {i n : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    α i ∈ seqTower α n :=
  mem_seqTower_of_mem_Icc (Finset.mem_Icc.mpr ⟨hi1, hin⟩)

/-- The supremum of `seqTower α n` over all `n : ℕ` equals $\mathbb{Q}(\alpha_1, \alpha_2, \dots)$.
-/
theorem iSup_seqTower_eq_adjoin (α : ℕ → ℂ) :
    (⨆ n, seqTower α n) = IntermediateField.adjoin ℚ (α '' Set.Ici 1) := by
  simp_rw [seqTower_def, ← adjoin_iUnion, ← Set.image_iUnion]
  congr 2
  ext k
  simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ici]
  exact ⟨fun ⟨_, hk1, _⟩ ↦ hk1, fun hk1 ↦ ⟨k, hk1, le_rfl⟩⟩

@[simp]
lemma seqAbsDeg_zero (α : ℕ → ℂ) : seqAbsDeg α 0 = 1 := by
  have hIcc : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by omega)
  rw [seqAbsDeg_def, hIcc, Finset.prod_empty]

/-- Multiplicative step relation $D_{n+1} = D_n \cdot d_{n+1}$ for `seqAbsDeg`. -/
lemma seqAbsDeg_succ (α : ℕ → ℂ) (n : ℕ) :
    seqAbsDeg α (n + 1) = seqAbsDeg α n * seqRelDeg α (n + 1) := by
  rw [seqAbsDeg_def, seqAbsDeg_def]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.prod_insert hnotmem, mul_comm]

lemma seqRelDeg_eq_natDegree_minpoly {α : ℕ → ℂ} {n : ℕ} (hα : IsAlgebraic ℚ (α n)) :
    seqRelDeg α n = (minpoly (seqTower α (n - 1)) (α n)).natDegree := by
  rw [seqRelDeg_def, toNat_algDeg_of_isIntegral (IsIntegral.tower_top hα.isIntegral)]

lemma coe_seqRelDeg_of_isAlgebraic {α : ℕ → ℂ} {n : ℕ} (hα : IsAlgebraic ℚ (α n)) :
    (seqRelDeg α n : ℕ∞) = algDeg (seqTower α (n - 1)) (α n) := by
  have hint : IsIntegral (seqTower α (n - 1)) (α n) := IsIntegral.tower_top hα.isIntegral
  rw [seqRelDeg_eq_natDegree_minpoly hα, algDeg_of_isIntegral hint]

/-- Finite-dimensionality of `seqTower α n` over `ℚ` when `α i` is algebraic for `1 ≤ i ≤ n`. -/
theorem finiteDimensional_seqTower_of_mem_Icc {α : ℕ → ℂ} {n : ℕ}
    (hα : ∀ i ∈ Finset.Icc 1 n, IsAlgebraic ℚ (α i)) :
    FiniteDimensional ℚ (seqTower α n) := by
  rw [seqTower_def]
  have : Finite (α '' Set.Icc 1 n) := ((Set.finite_Icc 1 n).image α).to_subtype
  refine finiteDimensional_adjoin fun z hz ↦ ?_
  obtain ⟨i, hi, rfl⟩ := hz
  exact (hα i (Finset.mem_Icc.mpr hi)).isIntegral

/-- Finite-dimensionality of `seqTower α n` over `ℚ` when every `α i` (`i ≥ 1`) is algebraic. -/
theorem finiteDimensional_seqTower {α : ℕ → ℂ}
    (hα : ∀ i, 1 ≤ i → IsAlgebraic ℚ (α i)) (n : ℕ) :
    FiniteDimensional ℚ (seqTower α n) :=
  finiteDimensional_seqTower_of_mem_Icc fun i hi ↦ hα i (Finset.mem_Icc.mp hi).1

lemma one_le_seqRelDeg_of_isAlgebraic {α : ℕ → ℂ} {i : ℕ} (hα : IsAlgebraic ℚ (α i)) :
    1 ≤ seqRelDeg α i := by
  rw [seqRelDeg_eq_natDegree_minpoly hα]
  exact minpoly.natDegree_pos (IsIntegral.tower_top hα.isIntegral)

/-- Positivity $1 \le d_i$ of the relative degree when every `α k` (`k ≥ 1`) is algebraic. -/
lemma one_le_seqRelDeg {α : ℕ → ℂ} (hα : ∀ k, 1 ≤ k → IsAlgebraic ℚ (α k))
    {i : ℕ} (hi : 1 ≤ i) : 1 ≤ seqRelDeg α i :=
  one_le_seqRelDeg_of_isAlgebraic (hα i hi)

lemma one_le_seqAbsDeg_of_mem_Icc {α : ℕ → ℂ} {n : ℕ}
    (hα : ∀ i ∈ Finset.Icc 1 n, IsAlgebraic ℚ (α i)) :
    1 ≤ seqAbsDeg α n := by
  rw [seqAbsDeg_def]
  exact Finset.one_le_prod fun i hi ↦ one_le_seqRelDeg_of_isAlgebraic (hα i hi)

/-- Positivity $1 \le D_n$ of the cumulative degree when every `α i` (`i ≥ 1`) is algebraic. -/
lemma one_le_seqAbsDeg {α : ℕ → ℂ} (hα : ∀ i, 1 ≤ i → IsAlgebraic ℚ (α i)) (n : ℕ) :
    1 ≤ seqAbsDeg α n :=
  one_le_seqAbsDeg_of_mem_Icc fun i hi ↦ hα i (Finset.mem_Icc.mp hi).1

lemma seqAbsDeg_mono {α : ℕ → ℂ} (hα : ∀ i, 1 ≤ i → IsAlgebraic ℚ (α i)) :
    Monotone (seqAbsDeg α) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [seqAbsDeg_succ]
    exact Nat.le_mul_of_pos_right _ (one_le_seqRelDeg hα (Nat.succ_pos n))

lemma seqRelDeg_le_seqAbsDeg {α : ℕ → ℂ} (hα : ∀ i, 1 ≤ i → IsAlgebraic ℚ (α i))
    {n : ℕ} (hn : 1 ≤ n) : seqRelDeg α n ≤ seqAbsDeg α n := by
  rw [← Nat.sub_add_cancel hn, seqAbsDeg_succ]
  exact Nat.le_mul_of_pos_left _ (one_le_seqAbsDeg hα (n - 1))

/-- Exact tower degree identity $[\mathbb{K}_n : \mathbb{Q}] = D_n$ when `α i` is algebraic for
`1 ≤ i ≤ n`. -/
theorem finrank_seqTower_eq_seqAbsDeg_of_mem_Icc {α : ℕ → ℂ} {n : ℕ}
    (hα : ∀ i ∈ Finset.Icc 1 n, IsAlgebraic ℚ (α i)) :
    Module.finrank ℚ (seqTower α n) = seqAbsDeg α n := by
  induction n with
  | zero =>
    rw [seqTower_zero, seqAbsDeg_zero, IntermediateField.finrank_bot]
  | succ n ih =>
    have hα_n : ∀ i ∈ Finset.Icc 1 n, IsAlgebraic ℚ (α i) := fun i hi ↦
      hα i (Finset.Icc_subset_Icc_right (Nat.le_succ n) hi)
    have hα_succ : IsAlgebraic ℚ (α (n + 1)) :=
      hα (n + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩)
    have hint : IsIntegral (seqTower α n) (α (n + 1)) :=
      IsIntegral.tower_top hα_succ.isIntegral
    have : IsScalarTower ℚ (seqTower α n) (seqTower α n)⟮α (n + 1)⟯ :=
      ((seqTower α n)⟮α (n + 1)⟯).isScalarTower
    rw [seqTower_succ, seqAbsDeg_succ, ← ih hα_n,
      seqRelDeg_eq_natDegree_minpoly hα_succ, Nat.add_sub_cancel]
    change Module.finrank ℚ (seqTower α n)⟮α (n + 1)⟯ = _
    rw [← adjoin.finrank hint]
    exact (Module.finrank_mul_finrank ℚ (seqTower α n) (seqTower α n)⟮α (n + 1)⟯).symm

/-- Exact tower degree identity $[\mathbb{K}_n : \mathbb{Q}] = D_n$ when every `α i` (`i ≥ 1`) is
algebraic. -/
theorem finrank_seqTower_eq_seqAbsDeg {α : ℕ → ℂ}
    (hα : ∀ i, 1 ≤ i → IsAlgebraic ℚ (α i)) (n : ℕ) :
    Module.finrank ℚ (seqTower α n) = seqAbsDeg α n :=
  finrank_seqTower_eq_seqAbsDeg_of_mem_Icc fun i hi ↦ hα i (Finset.mem_Icc.mp hi).1

/-- Membership of the partial product $\prod_{k=1}^N (1 + b_k / \alpha_k)$ in `seqTower α N` for
elements `b k ∈ seqTower α N`. -/
lemma prod_one_add_div_mem_seqTower_of_mem {α b : ℕ → ℂ} {N : ℕ}
    (hb : ∀ k ∈ Finset.Icc 1 N, b k ∈ seqTower α N) :
    (∏ k ∈ Finset.Icc 1 N, (1 + b k / α k)) ∈ seqTower α N :=
  (seqTower α N).prod_mem fun k hk ↦
    (seqTower α N).add_mem (seqTower α N).one_mem
      ((seqTower α N).div_mem (hb k hk) (mem_seqTower_of_mem_Icc hk))

/-- Membership of the partial product $\prod_{k=1}^N (1 + b_k / \alpha_k)$ in `seqTower α N` for a
natural-number sequence `b : ℕ → ℕ`. -/
lemma prod_one_add_div_mem_seqTower (α : ℕ → ℂ) (b : ℕ → ℕ) (N : ℕ) :
    (∏ k ∈ Finset.Icc 1 N, (1 + (b k : ℂ) / α k)) ∈ seqTower α N :=
  prod_one_add_div_mem_seqTower_of_mem fun k _ ↦ (seqTower α N).natCast_mem (b k)

/-- Membership of the partial product $\prod_{k=1}^N (1 + b_k / \alpha_k)$ in `seqTower α N` for an
integer sequence `b : ℕ → ℤ`. -/
lemma prod_one_add_intCast_div_mem_seqTower (α : ℕ → ℂ) (b : ℕ → ℤ) (N : ℕ) :
    (∏ k ∈ Finset.Icc 1 N, (1 + (b k : ℂ) / α k)) ∈ seqTower α N :=
  prod_one_add_div_mem_seqTower_of_mem fun k _ ↦ (seqTower α N).intCast_mem (b k)

end SeqTower

section DiagTower

/-- Antidiagonal field tower $\mathbb{K}_n = \mathbb{Q}(\alpha_{i,j} : i, j \ge 1, i + j \le n + 1)$
in $\mathbb{C}$ over $\mathbb{Q}$. -/
noncomputable def diagTower (α : ℕ → ℕ → ℂ) (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    {z | ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i + j ≤ n + 1 ∧ z = α i j}

/-- Relative degree $[\mathbb{K}_n : \mathbb{K}_{n-1}]$ along `diagTower α`. -/
noncomputable def diagRelDeg (α : ℕ → ℕ → ℂ) (n : ℕ) : ℕ :=
  (diagTower α (n - 1)).relfinrank (diagTower α n)

/-- Absolute degree $D_n = [\mathbb{K}_n : \mathbb{Q}]$ along `diagTower α`. -/
noncomputable def diagAbsDeg (α : ℕ → ℕ → ℂ) (n : ℕ) : ℕ :=
  Module.finrank ℚ (diagTower α n)

lemma diagTower_def (α : ℕ → ℕ → ℂ) (n : ℕ) :
    diagTower α n = IntermediateField.adjoin ℚ
      {z | ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i + j ≤ n + 1 ∧ z = α i j} := by rfl

lemma diagRelDeg_def (α : ℕ → ℕ → ℂ) (n : ℕ) :
    diagRelDeg α n = (diagTower α (n - 1)).relfinrank (diagTower α n) := by rfl

lemma diagAbsDeg_def (α : ℕ → ℕ → ℂ) (n : ℕ) :
    diagAbsDeg α n = Module.finrank ℚ (diagTower α n) := by rfl

@[simp]
lemma diagTower_zero (α : ℕ → ℕ → ℂ) : diagTower α 0 = ⊥ := by
  have hempty : {z | ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i + j ≤ 0 + 1 ∧ z = α i j} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, j, hi, hj, hij, -⟩
    omega
  rw [diagTower_def, hempty, adjoin_empty]

/-- Monotonicity of the antidiagonal field tower `diagTower α`. -/
lemma diagTower_mono (α : ℕ → ℕ → ℂ) : Monotone (diagTower α) := fun _ _ hmn ↦
  adjoin.mono ℚ _ _ fun _ ⟨i, j, hi, hj, hij, hz⟩ ↦ ⟨i, j, hi, hj, by omega, hz⟩

lemma diagRelDeg_eq_finrank_extendScalars (α : ℕ → ℕ → ℂ) (n : ℕ) :
    diagRelDeg α n =
      Module.finrank (diagTower α (n - 1)) (extendScalars (diagTower_mono α (Nat.sub_le n 1))) :=
  relfinrank_eq_finrank_of_le (diagTower_mono α (Nat.sub_le n 1))

/-- Antidiagonal step relation
$\mathbb{K}_{n+1} = \mathbb{K}_n(\alpha_{1,n+1}, \alpha_{2,n}, \dots, \alpha_{n+1,1})$. -/
theorem diagTower_succ (α : ℕ → ℕ → ℂ) (n : ℕ) :
    diagTower α (n + 1) =
      IntermediateField.adjoin ℚ ((diagTower α n : Set ℂ) ∪
        {z | ∃ j ∈ Finset.Icc 1 (n + 1), z = α (n + 2 - j) j}) := by
  rw [adjoin_union, adjoin_self, diagTower_def, diagTower_def, ← adjoin_union]
  congr 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.mem_Icc]
  constructor
  · rintro ⟨i, j, hi, hj, hij, rfl⟩
    by_cases hle : i + j ≤ n + 1
    · exact Or.inl ⟨i, j, hi, hj, hle, rfl⟩
    · refine Or.inr ⟨j, ⟨hj, by omega⟩, ?_⟩
      have hi_eq : i = n + 2 - j := by omega
      rw [hi_eq]
  · rintro (⟨i, j, hi, hj, hij, rfl⟩ | ⟨j, ⟨hj1, hjn⟩, rfl⟩)
    · exact ⟨i, j, hi, hj, by omega, rfl⟩
    · exact ⟨n + 2 - j, j, by omega, hj1, by omega, rfl⟩

lemma mem_diagTower {α : ℕ → ℕ → ℂ} {i j n : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j ≤ n + 1) :
    α i j ∈ diagTower α n :=
  subset_adjoin ℚ _ ⟨i, j, hi, hj, hij, rfl⟩

/-- The supremum of `diagTower α n` over all `n : ℕ` equals
$\mathbb{Q}(\alpha_{n,m} : n, m \ge 1)$. -/
theorem iSup_diagTower_eq_adjoin (α : ℕ → ℕ → ℂ) :
    (⨆ n, diagTower α n) =
      IntermediateField.adjoin ℚ {z | ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ z = α n m} := by
  simp_rw [diagTower_def, ← adjoin_iUnion]
  congr 1
  ext z
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, i, j, hi, hj, _, hz⟩ ↦ ⟨i, j, hi, hj, hz⟩,
    fun ⟨i, j, hi, hj, hz⟩ ↦ ⟨i + j, i, j, hi, hj, by omega, hz⟩⟩

@[simp]
lemma diagAbsDeg_zero (α : ℕ → ℕ → ℂ) : diagAbsDeg α 0 = 1 := by
  rw [diagAbsDeg_def, diagTower_zero, IntermediateField.finrank_bot]

@[simp]
lemma diagRelDeg_zero (α : ℕ → ℕ → ℂ) : diagRelDeg α 0 = 1 := by
  rw [diagRelDeg_def]
  exact relfinrank_self (diagTower α 0)

/-- Multiplicative tower relation $D_{n+1} = D_n \cdot [\mathbb{K}_{n+1} : \mathbb{K}_n]$ for
`diagAbsDeg`. -/
lemma diagAbsDeg_succ (α : ℕ → ℕ → ℂ) (n : ℕ) :
    diagAbsDeg α (n + 1) = diagAbsDeg α n * diagRelDeg α (n + 1) := by
  rw [diagAbsDeg_def, diagAbsDeg_def, diagRelDeg_def]
  exact (finrank_bot_mul_relfinrank (diagTower_mono α (Nat.le_succ n))).symm

/-- Product expansion $D_n = \prod_{i=1}^n [\mathbb{K}_i : \mathbb{K}_{i-1}]$ for `diagAbsDeg`. -/
theorem diagAbsDeg_eq_prod (α : ℕ → ℕ → ℂ) (n : ℕ) :
    diagAbsDeg α n = ∏ i ∈ Finset.Icc 1 n, diagRelDeg α i := by
  induction n with
  | zero =>
    have hIcc : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by omega)
    rw [diagAbsDeg_zero, hIcc, Finset.prod_empty]
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    rw [diagAbsDeg_succ, ih, hIcc, Finset.prod_insert hnotmem, mul_comm]

/-- Finite-dimensionality of `diagTower α n` over `ℚ` when every `α i j` (`i, j ≥ 1`) is
algebraic. -/
theorem finiteDimensional_diagTower {α : ℕ → ℕ → ℂ}
    (hα : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsAlgebraic ℚ (α n m)) (n : ℕ) :
    FiniteDimensional ℚ (diagTower α n) := by
  rw [diagTower_def]
  let S : Set ℂ := {z | ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i + j ≤ n + 1 ∧ z = α i j}
  have hS_fin : S.Finite := by
    refine (((Set.finite_Icc 1 (n + 1)).prod (Set.finite_Icc 1 (n + 1))).image
      (fun p : ℕ × ℕ ↦ α p.1 p.2)).subset ?_
    rintro _ ⟨i, j, hi, hj, hij, rfl⟩
    exact ⟨(i, j), ⟨⟨hi, by omega⟩, ⟨hj, by omega⟩⟩, rfl⟩
  have : Finite S := hS_fin.to_subtype
  refine finiteDimensional_adjoin fun z hz ↦ ?_
  obtain ⟨i, j, hi, hj, -, rfl⟩ := hz
  exact (hα i j hi hj).isIntegral

/-- Positivity $1 \le D_n$ of the absolute degree when every `α n m` (`n, m ≥ 1`) is algebraic. -/
lemma one_le_diagAbsDeg {α : ℕ → ℕ → ℂ}
    (hα : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsAlgebraic ℚ (α n m)) (n : ℕ) :
    1 ≤ diagAbsDeg α n := by
  have : FiniteDimensional ℚ (diagTower α n) := finiteDimensional_diagTower hα n
  rw [diagAbsDeg_def]
  exact Module.finrank_pos

/-- Positivity $1 \le [\mathbb{K}_i : \mathbb{K}_{i-1}]$ of the relative degree when every `α n m`
(`n, m ≥ 1`) is algebraic. -/
lemma one_le_diagRelDeg {α : ℕ → ℕ → ℂ}
    (hα : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsAlgebraic ℚ (α n m)) {i : ℕ} (hi : 1 ≤ i) :
    1 ≤ diagRelDeg α i := by
  have hpos : 1 ≤ diagAbsDeg α i := one_le_diagAbsDeg hα i
  rw [← Nat.sub_add_cancel hi] at hpos ⊢
  rw [diagAbsDeg_succ] at hpos
  by_contra! hzero
  have hd0 : diagRelDeg α (i - 1 + 1) = 0 := by omega
  rw [hd0, mul_zero] at hpos
  exact absurd hpos (by decide)

lemma diagAbsDeg_mono {α : ℕ → ℕ → ℂ}
    (hα : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsAlgebraic ℚ (α n m)) :
    Monotone (diagAbsDeg α) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [diagAbsDeg_succ]
    exact Nat.le_mul_of_pos_right _ (one_le_diagRelDeg hα (Nat.succ_pos n))

lemma diagRelDeg_le_diagAbsDeg {α : ℕ → ℕ → ℂ}
    (hα : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → IsAlgebraic ℚ (α n m)) {n : ℕ} (hn : 1 ≤ n) :
    diagRelDeg α n ≤ diagAbsDeg α n := by
  rw [← Nat.sub_add_cancel hn, diagAbsDeg_succ]
  exact Nat.le_mul_of_pos_left _ (one_le_diagAbsDeg hα (n - 1))

/-- Membership of the antidiagonal partial product
$\prod_{m=1}^N (1 + \sum_{n=1}^{N-m+1} b_{n,m} / \alpha_{n,m})$ in `diagTower α N` for elements
`b n m ∈ diagTower α N`. -/
lemma prod_one_add_sum_div_mem_diagTower_of_mem {α b : ℕ → ℕ → ℂ} {N : ℕ}
    (hb : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 (N - m + 1), b n m ∈ diagTower α N) :
    (∏ m ∈ Finset.Icc 1 N, (1 + ∑ n ∈ Finset.Icc 1 (N - m + 1), b n m / α n m)) ∈
      diagTower α N :=
  (diagTower α N).prod_mem fun m hm ↦ by
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    refine (diagTower α N).add_mem (diagTower α N).one_mem
      ((diagTower α N).sum_mem fun n hn ↦ ?_)
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    exact (diagTower α N).div_mem (hb m hm n hn) (mem_diagTower hn1 hm1 (by omega))

/-- Membership of the antidiagonal partial product
$\prod_{m=1}^N (1 + \sum_{n=1}^{N-m+1} b_{n,m} / \alpha_{n,m})$ in `diagTower α N` for a
natural-number array `b : ℕ → ℕ → ℕ`. -/
lemma prod_one_add_sum_div_mem_diagTower (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℕ) (N : ℕ) :
    (∏ m ∈ Finset.Icc 1 N, (1 + ∑ n ∈ Finset.Icc 1 (N - m + 1), (b n m : ℂ) / α n m)) ∈
      diagTower α N :=
  prod_one_add_sum_div_mem_diagTower_of_mem fun m _ n _ ↦ (diagTower α N).natCast_mem (b n m)

/-- Membership of the antidiagonal partial product
$\prod_{m=1}^N (1 + \sum_{n=1}^{N-m+1} b_{n,m} / \alpha_{n,m})$ in `diagTower α N` for an integer
array `b : ℕ → ℕ → ℤ`. -/
lemma prod_one_add_sum_intCast_div_mem_diagTower (α : ℕ → ℕ → ℂ) (b : ℕ → ℕ → ℤ) (N : ℕ) :
    (∏ m ∈ Finset.Icc 1 N, (1 + ∑ n ∈ Finset.Icc 1 (N - m + 1), (b n m : ℂ) / α n m)) ∈
      diagTower α N :=
  prod_one_add_sum_div_mem_diagTower_of_mem fun m _ n _ ↦ (diagTower α N).intCast_mem (b n m)

end DiagTower

end Papers.arxiv_2502_03154
