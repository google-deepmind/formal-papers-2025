module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Kulbatov, Jan Lang, Cornelia
   Schneider, Jan Vybíral, "Bases of Lebesgue spaces formed by neural networks",
   arXiv:2511.23179v1, https://arxiv.org/abs/2511.23179v1, DOI:
   https://doi.org/10.1007/s00041-026-10308-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23179.Defs
public import Papers.arxiv_2511_23179.SchauderDefs
public import Papers.arxiv_2511_23179.UnivariateBases
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Tensor Products of Schauder Bases in Lebesgue Spaces

Formalization of tensor-product Schauder bases in $L^q((0, 1)^n)$ under square ordering for
Kulbatov, Lang, Schneider, and Vybíral, *"Bases of Lebesgue spaces formed by neural networks"*,
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `squareOrderEquiv`, `image_range_squareOrderEquiv_mul_self`,
  `image_range_squareOrderEquiv_of_le`, `image_range_squareOrderEquiv_of_gt`,
  `mvSquareOrderEquiv`: explicit square-ordering bijection $\mathbb{N} \simeq \mathbb{N} \times
  \mathbb{N}$, exact L-shell decompositions of initial segments, and $n$-dimensional iterated
  square ordering $\mathbb{N} \simeq (\mathrm{Fin}\,n \to \mathbb{N}^+)$.
- `lpProdMul`, `norm_lpProdMul`, `norm_sum_lpProdMul_apply_le`,
  `dense_lpElemTensorSpan_of_compactSupport`, `lpTensorCLM`, `coordProd`, `schauderBasisProd`:
  elementary tensors in $L^q(\mu_1 \otimes \mu_2)$, the Chevet–Saphar uniform crossnorm bound
  on finite tensor sums, Stone–Weierstrass density of elementary tensors for $1 \le q < \infty$,
  bounded operator/functional tensor extensions, and the square-ordered tensor `SchauderBasis`.
- `lpProdUnitIooEquivMvTwo`, `lpTensorFinTwo`, `tensorSchauderBasisFinTwo`,
  `prop_tensor_schauderBasis_finTwo`, `mvHatSquareSchauderBasis`,
  `cor_mvHat_squareOrder_schauderBasis`: isometric product-to-cube transports, bivariate tensor
  Schauder bases on $L^q((0, 1)^2)$ for $1 \le q < \infty$, and multivariate hat Schauder bases
  $\{S_{\mathbf{k}}\}_{\mathbf{k} \in (\mathbb{N}^+)^n}$ on $L^q((0, 1)^n)$ for all $n \ge 1$ and
  $1 < q < \infty$.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal

namespace Papers.arxiv_2511_23179

/-! ### 1. Square-Ordering Bijection and L-Shell Initial Segments -/

section SquareOrdering

/-- Forward map of the square-ordering bijection $\mathbb{N} \to \mathbb{N} \times \mathbb{N}$,
enumerating each L-shell $\max(i, j) = s$ first down column $s$ ($0 \le i < s$) and then across
row $s$ ($0 \le j \le s$). -/
def squareOrderFun (k : ℕ) : ℕ × ℕ :=
  let s := Nat.sqrt k; let r := k - s * s; if r < s then (r, s) else (s, r - s)

/-- Inverse map of the square-ordering bijection $\mathbb{N} \times \mathbb{N} \to \mathbb{N}$. -/
def squareOrderInv (p : ℕ × ℕ) : ℕ :=
  let s := max p.1 p.2; if p.1 < s then s * s + p.1 else s * s + s + p.2

private lemma squareOrder_left_inv (k : ℕ) : squareOrderInv (squareOrderFun k) = k := by
  dsimp only [squareOrderFun, squareOrderInv]; set s := Nat.sqrt k
  have hle : s * s ≤ k := Nat.sqrt_le k; have hlt : k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt k
  have hexp : (s + 1) * (s + 1) = s * s + s + s + 1 := by ring
  by_cases h1 : k - s * s < s
  · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]; dsimp only
    rw [max_eq_right h1.le, ite_eq_left_iff.mpr fun h ↦ (h h1).elim]; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]; dsimp only
    rw [max_eq_left (by omega : k - s * s - s ≤ s),
      ite_eq_right_iff.mpr fun h ↦ (lt_irrefl s h).elim]; omega

private lemma squareOrder_right_inv (p : ℕ × ℕ) : squareOrderFun (squareOrderInv p) = p := by
  rcases p with ⟨i, j⟩; dsimp only [squareOrderFun, squareOrderInv]
  by_cases hij : i < max i j
  · have hmax : max i j = j := by omega
    have hij' : i < j := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ (h hij).elim, hmax, Nat.sqrt_add_eq j (by omega)]
    have hsub : j * j + i - j * j = i := by omega
    simp [hsub, hij']
  · have hmax : max i j = i := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim, hmax]
    have hsq : Nat.sqrt (i * i + i + j) = i := by
      rw [show i * i + i + j = i * i + (i + j) by omega]; exact Nat.sqrt_add_eq i (by omega)
    have hsub : i * i + i + j - i * i = i + j := by omega
    have hnot : ¬ i + j < i := by omega
    rw [hsq]; simp [hsub, hnot]

/-- Explicit square-ordering bijection $\mathbb{N} \simeq \mathbb{N} \times \mathbb{N}$. -/
def squareOrderEquiv : ℕ ≃ ℕ × ℕ :=
  ⟨squareOrderFun, squareOrderInv, squareOrder_left_inv, squareOrder_right_inv⟩

/-- Definitional formula for `squareOrderEquiv` on `k : ℕ`. -/
theorem squareOrderEquiv_apply (k : ℕ) :
    squareOrderEquiv k =
      let s := Nat.sqrt k; let r := k - s * s; if r < s then (r, s) else (s, r - s) := by rfl

/-- Definitional formula for `squareOrderEquiv.symm` on `p : ℕ × ℕ`. -/
theorem squareOrderEquiv_symm_apply (p : ℕ × ℕ) :
    squareOrderEquiv.symm p =
      let s := max p.1 p.2; if p.1 < s then s * s + p.1 else s * s + s + p.2 := by rfl

/-- Membership in `(Finset.range M).image squareOrderEquiv` via `squareOrderEquiv.symm`. -/
theorem mem_image_range_squareOrderEquiv_iff {M : ℕ} {p : ℕ × ℕ} :
    p ∈ (Finset.range M).image squareOrderEquiv ↔ squareOrderEquiv.symm p < M := by
  simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨k, hk, hkp⟩ ↦ hkp ▸ (squareOrderEquiv.symm_apply_apply k).symm ▸ hk,
    fun hp ↦ ⟨squareOrderEquiv.symm p, hp, squareOrderEquiv.apply_symm_apply p⟩⟩

private lemma squareOrderEquiv_symm_bounds (i j : ℕ) :
    max i j * max i j ≤ squareOrderEquiv.symm (i, j) ∧
      squareOrderEquiv.symm (i, j) < (max i j + 1) * (max i j + 1) := by
  rw [squareOrderEquiv_symm_apply]; dsimp only
  have hi := le_max_left i j; have hj := le_max_right i j
  split_ifs with h <;> constructor <;> nlinarith

/-- At square milestones $M = N^2$, the first $N^2$ pairs under `squareOrderEquiv` form the
exact $N \times N$ square `Finset.range N ×ˢ Finset.range N`. -/
theorem image_range_squareOrderEquiv_mul_self (N : ℕ) :
    (Finset.range (N * N)).image squareOrderEquiv = Finset.range N ×ˢ Finset.range N := by
  ext ⟨i, j⟩; rw [mem_image_range_squareOrderEquiv_iff, Finset.mem_product, Finset.mem_range,
    Finset.mem_range]
  obtain ⟨hlo, hhi⟩ := squareOrderEquiv_symm_bounds i j
  refine ⟨fun hlt ↦ ?_, fun ⟨hi, hj⟩ ↦ ?_⟩
  · have hm : max i j < N := by by_contra hge; have := Nat.le_of_not_lt hge; nlinarith
    exact ⟨lt_of_le_of_lt (le_max_left i j) hm, lt_of_le_of_lt (le_max_right i j) hm⟩
  · have hm1 : max i j + 1 ≤ N := by omega
    exact lt_of_lt_of_le hhi (Nat.mul_le_mul hm1 hm1)

/-- L-shell decomposition of `(Finset.range M).image squareOrderEquiv` when
$M - \lfloor\sqrt{M}\rfloor^2 \le \lfloor\sqrt{M}\rfloor$. -/
theorem image_range_squareOrderEquiv_of_le (M : ℕ)
    (hr : M - Nat.sqrt M * Nat.sqrt M ≤ Nat.sqrt M) :
    let s := Nat.sqrt M; let r := M - s * s
    (Finset.range M).image squareOrderEquiv =
      (Finset.range s ×ˢ Finset.range s) ∪ (Finset.range r ×ˢ {s}) := by
  dsimp only; set s := Nat.sqrt M; set r := M - s * s
  have hs_le : s * s ≤ M := Nat.sqrt_le M
  have hs_lt : M < (s + 1) * (s + 1) := Nat.lt_succ_sqrt M
  ext ⟨i, j⟩; rw [mem_image_range_squareOrderEquiv_iff, Finset.mem_union, Finset.mem_product,
    Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_range,
    Finset.mem_singleton]
  obtain ⟨hlo, hhi⟩ := squareOrderEquiv_symm_bounds i j; refine ⟨fun hlt ↦ ?_, ?_⟩
  · have hm_le : max i j ≤ s := by
      by_contra hgt; have hs1 : s + 1 ≤ max i j := by omega
      have := Nat.mul_le_mul hs1 hs1; omega
    rcases lt_or_eq_of_le hm_le with hm_lt | hm_eq
    · exact Or.inl ⟨lt_of_le_of_lt (le_max_left i j) hm_lt,
        lt_of_le_of_lt (le_max_right i j) hm_lt⟩
    · rw [squareOrderEquiv_symm_apply] at hlt; dsimp only at hlt; rw [hm_eq] at hlt
      split_ifs at hlt with his; · exact Or.inr ⟨by omega, by omega⟩
      · omega
  · rintro (⟨hi, hj⟩ | ⟨hi, rfl⟩)
    · have hm1 : max i j + 1 ≤ s := by omega
      have := Nat.mul_le_mul hm1 hm1; omega
    · rw [squareOrderEquiv_symm_apply]; dsimp only; have his : i < s := lt_of_lt_of_le hi hr
      rw [max_eq_right his.le, ite_eq_left_iff.mpr fun h ↦ (h his).elim]; omega

/-- Disjointness of the square and column pieces in `image_range_squareOrderEquiv_of_le`. -/
theorem disjoint_squareOrder_shell_of_le (s r : ℕ) :
    Disjoint (Finset.range s ×ˢ Finset.range s) (Finset.range r ×ˢ ({s} : Finset ℕ)) := by
  rw [Finset.disjoint_left]; rintro ⟨i, j⟩ h1 h2
  simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at h1 h2; omega

/-- L-shell decomposition of `(Finset.range M).image squareOrderEquiv` when
$\lfloor\sqrt{M}\rfloor < M - \lfloor\sqrt{M}\rfloor^2$. -/
theorem image_range_squareOrderEquiv_of_gt (M : ℕ)
    (hr : Nat.sqrt M < M - Nat.sqrt M * Nat.sqrt M) :
    let s := Nat.sqrt M; let r := M - s * s
    (Finset.range M).image squareOrderEquiv =
      (Finset.range s ×ˢ Finset.range (s + 1)) ∪ ({s} ×ˢ Finset.range (r - s)) := by
  dsimp only; set s := Nat.sqrt M; set r := M - s * s
  have hs_le : s * s ≤ M := Nat.sqrt_le M
  have hs_lt : M < (s + 1) * (s + 1) := Nat.lt_succ_sqrt M
  have hexp : (s + 1) * (s + 1) = s * s + s + s + 1 := by ring
  ext ⟨i, j⟩; rw [mem_image_range_squareOrderEquiv_iff, Finset.mem_union, Finset.mem_product,
    Finset.mem_product, Finset.mem_range, Finset.mem_range, Finset.mem_singleton,
    Finset.mem_range]
  obtain ⟨hlo, hhi⟩ := squareOrderEquiv_symm_bounds i j; refine ⟨fun hlt ↦ ?_, ?_⟩
  · have hm_le : max i j ≤ s := by
      by_contra hgt; have hs1 : s + 1 ≤ max i j := by omega
      have := Nat.mul_le_mul hs1 hs1; omega
    rcases lt_or_eq_of_le hm_le with hm_lt | hm_eq
    · exact Or.inl ⟨lt_of_le_of_lt (le_max_left i j) hm_lt, by omega⟩
    · rw [squareOrderEquiv_symm_apply] at hlt; dsimp only at hlt; rw [hm_eq] at hlt
      split_ifs at hlt with his; · exact Or.inl ⟨his, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  · rintro (⟨hi, hj⟩ | ⟨rfl, hj⟩)
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
      · have hm1 : max i j + 1 ≤ s := by omega
        have := Nat.mul_le_mul hm1 hm1; omega
      · rw [squareOrderEquiv_symm_apply]; dsimp only
        rw [max_eq_right hi.le, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]; omega
    · rw [squareOrderEquiv_symm_apply]; dsimp only
      rw [max_eq_left (by omega : j ≤ s)]; simp only [lt_irrefl, ↓reduceIte]; omega

/-- Disjointness of the rectangle and row pieces in `image_range_squareOrderEquiv_of_gt`. -/
theorem disjoint_squareOrder_shell_of_gt (s r : ℕ) :
    Disjoint (Finset.range s ×ˢ Finset.range (s + 1)) (({s} : Finset ℕ) ×ˢ Finset.range r) := by
  rw [Finset.disjoint_left]; rintro ⟨i, j⟩ h1 h2
  simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at h1 h2; omega

private def natEquivPNat : ℕ ≃ ℕ+ :=
  ⟨Nat.succPNat, PNat.natPred, Nat.natPred_succPNat, PNat.succPNat_natPred⟩

private def finOneFunEquiv (α : Type*) : α ≃ (Fin 1 → α) :=
  ⟨fun a _ ↦ a, fun f ↦ f 0, fun _ ↦ rfl, fun f ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]⟩

private def finSnocProdEquiv (d : ℕ) (α : Type*) : ((Fin d → α) × α) ≃ (Fin (d + 1) → α) :=
  ⟨fun p ↦ Fin.snoc p.1 p.2, fun f ↦ (Fin.init f, f (Fin.last d)),
    fun p ↦ by ext <;> simp, Fin.snoc_init_self⟩

/-- Iterated $n$-dimensional square-ordering bijection
$\mathbb{N} \simeq (\mathrm{Fin}\,n \to \mathbb{N}^+)$ for $n \ge 1$. -/
def mvSquareOrderEquiv : (n : ℕ) → [NeZero n] → (ℕ ≃ (Fin n → ℕ+))
  | 0, hn => (hn.out rfl).elim
  | 1, _ => natEquivPNat.trans (finOneFunEquiv ℕ+)
  | d + 2, _ => squareOrderEquiv.trans ((Equiv.prodCongr (mvSquareOrderEquiv (d + 1))
      natEquivPNat).trans (finSnocProdEquiv (d + 1) ℕ+))

/-- Evaluation of `mvSquareOrderEquiv 1` at `k : ℕ`. -/
@[simp] theorem mvSquareOrderEquiv_one_apply (k : ℕ) (i : Fin 1) :
    mvSquareOrderEquiv 1 k i = k.succPNat := by rfl

/-- Recursive evaluation of `mvSquareOrderEquiv (d + 2)` via `Fin.snoc` and `squareOrderEquiv`. -/
theorem mvSquareOrderEquiv_succ_succ_apply (d k : ℕ) :
    mvSquareOrderEquiv (d + 2) k = Fin.snoc (mvSquareOrderEquiv (d + 1) (squareOrderEquiv k).1)
      (squareOrderEquiv k).2.succPNat := by rfl

end SquareOrdering

/-! ### 2. Elementary $L^q$ Tensor Products, Crossnorm Bound, and Density -/

section ElementaryTensorsAndCrossnorm

section BasicTensor

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₂] {q : ℝ≥0∞}

private lemma ae_prod_of_ae_fst {P : α → Prop} (hP : ∀ᵐ x ∂μ₁, P x) :
    ∀ᵐ z ∂(μ₁.prod μ₂), P z.1 := by
  rw [ae_iff] at hP ⊢
  rw [show {z : α × β | ¬ P z.1} = {x : α | ¬ P x} ×ˢ Set.univ by ext ⟨x, y⟩; simp,
    Measure.prod_prod, hP, zero_mul]

private lemma ae_prod_of_ae_snd {Q : β → Prop} (hQ : ∀ᵐ y ∂μ₂, Q y) :
    ∀ᵐ z ∂(μ₁.prod μ₂), Q z.2 := by
  rw [ae_iff] at hQ ⊢
  rw [show {z : α × β | ¬ Q z.2} = Set.univ ×ˢ {y : β | ¬ Q y} by ext ⟨x, y⟩; simp,
    Measure.prod_prod, hQ, mul_zero]

/-- Product function $(x, y) \mapsto g(x) h(y)$ belongs to `MemLp` on `μ₁.prod μ₂`. -/
theorem memLp_lpProdMul (g : Lp ℝ q μ₁) (h : Lp ℝ q μ₂) :
    MemLp (fun z : α × β ↦ g z.1 * h z.2) q (μ₁.prod μ₂) := by
  rw [memLp_iff, show (fun z : α × β ↦ g z.1 * h z.2) = fun z ↦ g z.1 • h z.2 from rfl,
    TauCeti.eLpNorm_prod_smul (Lp.aestronglyMeasurable g) (Lp.aestronglyMeasurable h)]
  exact ENNReal.mul_lt_top (Lp.eLpNorm_lt_top g) (Lp.eLpNorm_lt_top h)

/-- Elementary tensor product $(g \otimes h)(x, y) = g(x) h(y)$ in $L^q(\mu_1 \otimes \mu_2)$. -/
def lpProdMul (g : Lp ℝ q μ₁) (h : Lp ℝ q μ₂) : Lp ℝ q (μ₁.prod μ₂) :=
  (memLp_lpProdMul g h).toLp fun z ↦ g z.1 * h z.2

/-- Definitional equation for `lpProdMul`. -/
theorem lpProdMul_def (g : Lp ℝ q μ₁) (h : Lp ℝ q μ₂) :
    lpProdMul g h = (memLp_lpProdMul g h).toLp fun z ↦ g z.1 * h z.2 := by rfl

/-- Almost-everywhere representative of `lpProdMul g h`. -/
theorem coeFn_lpProdMul (g : Lp ℝ q μ₁) (h : Lp ℝ q μ₂) :
    ⇑(lpProdMul g h) =ᵐ[μ₁.prod μ₂] fun z : α × β ↦ g z.1 * h z.2 :=
  MemLp.coeFn_toLp (memLp_lpProdMul g h)

/-- Crossnorm property $\|g \otimes h\|_{L^q(\mu_1 \otimes \mu_2)} = \|g\|_{L^q(\mu_1)}
\|h\|_{L^q(\mu_2)}$. -/
@[simp] theorem norm_lpProdMul (g : Lp ℝ q μ₁) (h : Lp ℝ q μ₂) : ‖lpProdMul g h‖ = ‖g‖ * ‖h‖ := by
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_lpProdMul g h),
    show (fun z : α × β ↦ g z.1 * h z.2) = fun z ↦ g z.1 • h z.2 from rfl,
    TauCeti.eLpNorm_prod_smul (Lp.aestronglyMeasurable g) (Lp.aestronglyMeasurable h),
    ENNReal.toReal_mul]

/-- Left zero law for `lpProdMul`. -/
@[simp] theorem lpProdMul_zero_left (h : Lp ℝ q μ₂) : lpProdMul (0 : Lp ℝ q μ₁) h = 0 := by
  refine Lp.ext ?_; filter_upwards [coeFn_lpProdMul (0 : Lp ℝ q μ₁) h,
    ae_prod_of_ae_fst (μ₂ := μ₂) (Lp.coeFn_zero ℝ q μ₁),
    Lp.coeFn_zero ℝ q (μ₁.prod μ₂)] with z hz hg0 h0
  rw [hz, hg0, h0, Pi.zero_apply, Pi.zero_apply, zero_mul]

/-- Right zero law for `lpProdMul`. -/
@[simp] theorem lpProdMul_zero_right (g : Lp ℝ q μ₁) : lpProdMul g (0 : Lp ℝ q μ₂) = 0 := by
  refine Lp.ext ?_; filter_upwards [coeFn_lpProdMul g (0 : Lp ℝ q μ₂),
    ae_prod_of_ae_snd (μ₁ := μ₁) (Lp.coeFn_zero ℝ q μ₂),
    Lp.coeFn_zero ℝ q (μ₁.prod μ₂)] with z hz hh0 h0
  rw [hz, hh0, h0, Pi.zero_apply, Pi.zero_apply, mul_zero]

/-- Left additivity of `lpProdMul`. -/
theorem lpProdMul_add_left (g₁ g₂ : Lp ℝ q μ₁) (h : Lp ℝ q μ₂) :
    lpProdMul (g₁ + g₂) h = lpProdMul g₁ h + lpProdMul g₂ h := by
  refine Lp.ext ?_; filter_upwards [coeFn_lpProdMul (g₁ + g₂) h, coeFn_lpProdMul g₁ h,
    coeFn_lpProdMul g₂ h, Lp.coeFn_add (lpProdMul g₁ h) (lpProdMul g₂ h),
    ae_prod_of_ae_fst (μ₂ := μ₂) (Lp.coeFn_add g₁ g₂)] with z h12 h1 h2 hadd hgadd
  rw [h12, hgadd, Pi.add_apply, add_mul, hadd, Pi.add_apply, h1, h2]

/-- Right additivity of `lpProdMul`. -/
theorem lpProdMul_add_right (g : Lp ℝ q μ₁) (h₁ h₂ : Lp ℝ q μ₂) :
    lpProdMul g (h₁ + h₂) = lpProdMul g h₁ + lpProdMul g h₂ := by
  refine Lp.ext ?_; filter_upwards [coeFn_lpProdMul g (h₁ + h₂), coeFn_lpProdMul g h₁,
    coeFn_lpProdMul g h₂, Lp.coeFn_add (lpProdMul g h₁) (lpProdMul g h₂),
    ae_prod_of_ae_snd (μ₁ := μ₁) (Lp.coeFn_add h₁ h₂)] with z h12 h1 h2 hadd hhadd
  rw [h12, hhadd, Pi.add_apply, mul_add, hadd, Pi.add_apply, h1, h2]

/-- Left scalar linearity of `lpProdMul`. -/
theorem lpProdMul_smul_left (c : ℝ) (g : Lp ℝ q μ₁) (h : Lp ℝ q μ₂) :
    lpProdMul (c • g) h = c • lpProdMul g h := by
  refine Lp.ext ?_; filter_upwards [coeFn_lpProdMul (c • g) h, coeFn_lpProdMul g h,
    Lp.coeFn_smul c (lpProdMul g h),
    ae_prod_of_ae_fst (μ₂ := μ₂) (Lp.coeFn_smul c g)] with z hcg hg hsmul hgsmul
  rw [hcg, hgsmul, Pi.smul_apply, smul_eq_mul, hsmul, Pi.smul_apply, smul_eq_mul, hg, mul_assoc]

/-- Right scalar linearity of `lpProdMul`. -/
theorem lpProdMul_smul_right (c : ℝ) (g : Lp ℝ q μ₁) (h : Lp ℝ q μ₂) :
    lpProdMul g (c • h) = c • lpProdMul g h := by
  refine Lp.ext ?_; filter_upwards [coeFn_lpProdMul g (c • h), coeFn_lpProdMul g h,
    Lp.coeFn_smul c (lpProdMul g h),
    ae_prod_of_ae_snd (μ₁ := μ₁) (Lp.coeFn_smul c h)] with z hch hg hsmul hhsmul
  rw [hch, hhsmul, Pi.smul_apply, smul_eq_mul, hsmul, Pi.smul_apply, smul_eq_mul, hg]; ring

/-- Left subtraction linearity of `lpProdMul`. -/
theorem lpProdMul_sub_left (g₁ g₂ : Lp ℝ q μ₁) (h : Lp ℝ q μ₂) :
    lpProdMul (g₁ - g₂) h = lpProdMul g₁ h - lpProdMul g₂ h := by
  rw [sub_eq_add_neg, lpProdMul_add_left, ← neg_one_smul ℝ g₂, lpProdMul_smul_left,
    neg_one_smul, ← sub_eq_add_neg]

/-- Right subtraction linearity of `lpProdMul`. -/
theorem lpProdMul_sub_right (g : Lp ℝ q μ₁) (h₁ h₂ : Lp ℝ q μ₂) :
    lpProdMul g (h₁ - h₂) = lpProdMul g h₁ - lpProdMul g h₂ := by
  rw [sub_eq_add_neg, lpProdMul_add_right, ← neg_one_smul ℝ h₂, lpProdMul_smul_right,
    neg_one_smul, ← sub_eq_add_neg]

/-- Bilinear map packaging `lpProdMul` as
`Lp ℝ q μ₁ →ₗ[ℝ] Lp ℝ q μ₂ →ₗ[ℝ] Lp ℝ q (μ₁.prod μ₂)`. -/
def lpProdMulLinear : Lp ℝ q μ₁ →ₗ[ℝ] Lp ℝ q μ₂ →ₗ[ℝ] Lp ℝ q (μ₁.prod μ₂) where
  toFun g := ⟨⟨lpProdMul g, lpProdMul_add_right g⟩, fun c h ↦ lpProdMul_smul_right c g h⟩
  map_add' g₁ g₂ := LinearMap.ext fun h ↦ lpProdMul_add_left g₁ g₂ h
  map_smul' c g := LinearMap.ext fun h ↦ lpProdMul_smul_left c g h

/-- Evaluation of `lpProdMulLinear`. -/
@[simp] theorem lpProdMulLinear_apply (g : Lp ℝ q μ₁) (h : Lp ℝ q μ₂) :
    lpProdMulLinear g h = lpProdMul g h := by rfl

private lemma coeFn_sum_lpProdMul {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℝ q μ₁) (h : ι → Lp ℝ q μ₂) :
    ⇑(∑ i ∈ s, lpProdMul (g i) (h i)) =ᵐ[μ₁.prod μ₂] fun z ↦ ∑ i ∈ s, g i z.1 * h i z.2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ q (μ₁.prod μ₂)] with z hz
    rw [Finset.sum_empty, Finset.sum_empty, hz, Pi.zero_apply]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    filter_upwards [Lp.coeFn_add (lpProdMul (g a) (h a)) (∑ i ∈ t, lpProdMul (g i) (h i)),
      coeFn_lpProdMul (g a) (h a), ih] with z hadd ha ht
    rw [hadd, Pi.add_apply, ha, ht, Finset.sum_insert hat]

omit [SFinite μ₂] in
private lemma coeFn_sum_smul_lp {ι : Type*} (s : Finset ι) (c : ι → ℝ) (h : ι → Lp ℝ q μ₂) :
    ⇑(∑ i ∈ s, c i • h i) =ᵐ[μ₂] fun y ↦ ∑ i ∈ s, c i * h i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ q μ₂] with y hy
    rw [Finset.sum_empty, Finset.sum_empty, hy, Pi.zero_apply]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    filter_upwards [Lp.coeFn_add (c a • h a) (∑ i ∈ t, c i • h i),
      Lp.coeFn_smul (c a) (h a), ih] with y hadd ha ht
    rw [hadd, Pi.add_apply, ha, Pi.smul_apply, smul_eq_mul, ht, Finset.sum_insert hat]

private lemma norm_sum_lpProdMul_right_le [Fact (1 ≤ q)] (B : Lp ℝ q μ₂ →L[ℝ] Lp ℝ q μ₂)
    {ι : Type*} (s : Finset ι) (g : ι → Lp ℝ q μ₁) (h : ι → Lp ℝ q μ₂) :
    ‖∑ i ∈ s, lpProdMul (g i) (B (h i))‖ ≤ ‖B‖ * ‖∑ i ∈ s, lpProdMul (g i) (h i)‖ := by
  let f₁ : α × β → ℝ := fun z ↦ ∑ i ∈ s, g i z.1 * B (h i) z.2
  let f₀ : α × β → ℝ := fun z ↦ ∑ i ∈ s, g i z.1 * h i z.2
  have hf₁_meas : AEStronglyMeasurable f₁ (μ₁.prod μ₂) := s.aestronglyMeasurable_fun_sum fun i _ ↦
    (Lp.aestronglyMeasurable (g i)).comp_fst.mul (Lp.aestronglyMeasurable (B (h i))).comp_snd
  have hf₀_meas : AEStronglyMeasurable f₀ (μ₁.prod μ₂) := s.aestronglyMeasurable_fun_sum fun i _ ↦
    (Lp.aestronglyMeasurable (g i)).comp_fst.mul (Lp.aestronglyMeasurable (h i)).comp_snd
  have hF₁_ae := coeFn_sum_lpProdMul s g fun i ↦ B (h i)
  have hF₀_ae := coeFn_sum_lpProdMul s g h
  have hsec : ∀ x : α, eLpNorm (fun y ↦ f₁ (x, y)) q μ₂ ≤
      ENNReal.ofReal ‖B‖ * eLpNorm (fun y ↦ f₀ (x, y)) q μ₂ := fun x ↦ by
    let u : Lp ℝ q μ₂ := ∑ i ∈ s, (g i x) • h i
    have hu_ae : ⇑u =ᵐ[μ₂] fun y ↦ f₀ (x, y) := coeFn_sum_smul_lp s (fun i ↦ g i x) h
    have hBu_ae : ⇑(B u) =ᵐ[μ₂] fun y ↦ f₁ (x, y) := by
      rw [show B u = ∑ i ∈ s, (g i x) • B (h i) by simp [u, map_sum, map_smul]]
      exact coeFn_sum_smul_lp s (fun i ↦ g i x) fun i ↦ B (h i)
    rw [← eLpNorm_congr_ae hBu_ae, ← eLpNorm_congr_ae hu_ae,
      ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (B u)),
      ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u),
      ← Lp.norm_def, ← Lp.norm_def, ← ENNReal.ofReal_mul (norm_nonneg B)]
    exact ENNReal.ofReal_le_ofReal (B.le_opNorm u)
  have heLp : eLpNorm f₁ q (μ₁.prod μ₂) ≤ ENNReal.ofReal ‖B‖ * eLpNorm f₀ q (μ₁.prod μ₂) := by
    rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf₁_meas,
      TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf₀_meas,
      ← eLpNorm_const_mul_ennreal hf₀_meas.eLpNorm_prod_right]
    exact eLpNorm_mono_eNorm hf₁_meas.eLpNorm_prod_right fun x ↦ by
      simpa only [eNorm_eq_self] using hsec x
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hF₁_ae, eLpNorm_congr_ae hF₀_ae]
  have hfin : ENNReal.ofReal ‖B‖ * eLpNorm f₀ q (μ₁.prod μ₂) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((eLpNorm_congr_ae hF₀_ae) ▸ Lp.eLpNorm_ne_top _)
  exact (ENNReal.toReal_mono hfin heLp).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg B)])

end BasicTensor

/-- Linear span of elementary tensors `lpProdMul g h` in `Lp ℝ q (μ₁.prod μ₂)`. -/
def lpElemTensorSpan {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (q : ℝ≥0∞) (μ₁ : Measure α) (μ₂ : Measure β) [SFinite μ₂] :
    Submodule ℝ (Lp ℝ q (μ₁.prod μ₂)) :=
  Submodule.span ℝ {F | ∃ (g : Lp ℝ q μ₁) (h : Lp ℝ q μ₂), lpProdMul g h = F}

/-- Definitional equation for `lpElemTensorSpan`. -/
theorem lpElemTensorSpan_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (q : ℝ≥0∞) (μ₁ : Measure α) (μ₂ : Measure β) [SFinite μ₂] :
    lpElemTensorSpan q μ₁ μ₂ =
      Submodule.span ℝ {F | ∃ (g : Lp ℝ q μ₁) (h : Lp ℝ q μ₂), lpProdMul g h = F} := by rfl

/-- Elementary tensors belong to `lpElemTensorSpan`. -/
theorem lpProdMul_mem_lpElemTensorSpan {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₂] {q : ℝ≥0∞}
    (g : Lp ℝ q μ₁) (h : Lp ℝ q μ₂) : lpProdMul g h ∈ lpElemTensorSpan q μ₁ μ₂ :=
  Submodule.subset_span ⟨g, h, rfl⟩

private def lpProdSwapEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β) [SFinite μ₁] [SFinite μ₂] (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q (μ₂.prod μ₁) ≃ₗᵢ[ℝ] Lp ℝ q (μ₁.prod μ₂) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ ⟨measurable_swap, Measure.prod_swap⟩
    ⟨measurable_swap, Measure.prod_swap⟩ (Eventually.of_forall fun _ ↦ rfl)

private lemma lpProdSwapEquiv_lpProdMul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₁] [SFinite μ₂] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (h : Lp ℝ q μ₂) (g : Lp ℝ q μ₁) :
    lpProdSwapEquiv μ₁ μ₂ q (lpProdMul h g) = lpProdMul g h := by
  refine Lp.ext ?_
  have h1 : ⇑(lpProdSwapEquiv μ₁ μ₂ q (lpProdMul h g)) =ᵐ[μ₁.prod μ₂]
      ⇑(lpProdMul h g) ∘ Prod.swap := by
    dsimp only [lpProdSwapEquiv]; exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ _
  have hmp : MeasurePreserving Prod.swap (μ₁.prod μ₂) (μ₂.prod μ₁) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  filter_upwards [h1, hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_lpProdMul h g),
    coeFn_lpProdMul g h] with z hz1 hz2 hz3
  rw [hz1, hz2, Function.comp_apply, Prod.fst_swap, Prod.snd_swap, hz3, mul_comm]

/-- Uniform crossnorm bound on finite sums of elementary tensors in $L^q(\mu_1 \otimes \mu_2)$:
$\|\sum_{i \in s} (A g_i) \otimes (B h_i)\| \le
  \|A\| \|B\| \|\sum_{i \in s} g_i \otimes h_i\|$. -/
theorem norm_sum_lpProdMul_apply_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₁] [SFinite μ₂] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (A : Lp ℝ q μ₁ →L[ℝ] Lp ℝ q μ₁) (B : Lp ℝ q μ₂ →L[ℝ] Lp ℝ q μ₂)
    {ι : Type*} (s : Finset ι) (g : ι → Lp ℝ q μ₁) (h : ι → Lp ℝ q μ₂) :
    ‖∑ i ∈ s, lpProdMul (A (g i)) (B (h i))‖ ≤
      ‖A‖ * ‖B‖ * ‖∑ i ∈ s, lpProdMul (g i) (h i)‖ := by
  have hleft : ‖∑ i ∈ s, lpProdMul (A (g i)) (B (h i))‖ ≤
      ‖A‖ * ‖∑ i ∈ s, lpProdMul (g i) (B (h i))‖ := by
    have hswap1 : ∑ i ∈ s, lpProdMul (A (g i)) (B (h i)) =
        lpProdSwapEquiv μ₁ μ₂ q (∑ i ∈ s, lpProdMul (B (h i)) (A (g i))) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (lpProdSwapEquiv_lpProdMul (B (h i)) (A (g i))).symm
    have hswap0 : ∑ i ∈ s, lpProdMul (g i) (B (h i)) =
        lpProdSwapEquiv μ₁ μ₂ q (∑ i ∈ s, lpProdMul (B (h i)) (g i)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (lpProdSwapEquiv_lpProdMul (B (h i)) (g i)).symm
    rw [hswap1, hswap0, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    exact norm_sum_lpProdMul_right_le A s (fun i ↦ B (h i)) g
  exact hleft.trans ((mul_le_mul_of_nonneg_left (norm_sum_lpProdMul_right_le B s g h)
    (norm_nonneg A)).trans_eq (mul_assoc _ _ _).symm)

/-- Indexed `Fin m` form of the Chevet–Saphar uniform crossnorm inequality. -/
theorem norm_fin_sum_lpProdMul_apply_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₁] [SFinite μ₂] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (A : Lp ℝ q μ₁ →L[ℝ] Lp ℝ q μ₁) (B : Lp ℝ q μ₂ →L[ℝ] Lp ℝ q μ₂)
    {m : ℕ} (g : Fin m → Lp ℝ q μ₁) (h : Fin m → Lp ℝ q μ₂) :
    ‖∑ i : Fin m, lpProdMul (A (g i)) (B (h i))‖ ≤
      ‖A‖ * ‖B‖ * ‖∑ i : Fin m, lpProdMul (g i) (h i)‖ :=
  norm_sum_lpProdMul_apply_le A B Finset.univ g h

private def bcfDistPoint {α : Type*} [PseudoMetricSpace α] (x₀ : α) : α →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ min 1 (dist x x₀))
    (continuous_const.min (continuous_id.dist continuous_const)) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one dist_nonneg)]; exact min_le_left _ _

private lemma bcfDistPoint_apply {α : Type*} [PseudoMetricSpace α] (x₀ x : α) :
    bcfDistPoint x₀ x = min 1 (dist x x₀) := rfl

private def prodRestrCK {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (K₁ : Set α) (K₂ : Set β) (u : α →ᵇ ℝ) (v : β →ᵇ ℝ) : C(K₁ × K₂, ℝ) :=
  ⟨fun p ↦ u p.1.1 * v p.2.1,
    (u.continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
      (v.continuous.comp (continuous_subtype_val.comp continuous_snd))⟩

private lemma prodRestrCK_apply {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (K₁ : Set α) (K₂ : Set β) (u : α →ᵇ ℝ) (v : β →ᵇ ℝ) (p : K₁ × K₂) :
    prodRestrCK K₁ K₂ u v p = u p.1.1 * v p.2.1 := rfl

private lemma prodRestrCK_mul {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (K₁ : Set α) (K₂ : Set β) (u₁ u₂ : α →ᵇ ℝ) (v₁ v₂ : β →ᵇ ℝ) :
    prodRestrCK K₁ K₂ (u₁ * u₂) (v₁ * v₂) =
      prodRestrCK K₁ K₂ u₁ v₁ * prodRestrCK K₁ K₂ u₂ v₂ := by
  ext p; change (u₁ * u₂) p.1.1 * (v₁ * v₂) p.2.1 = (u₁ p.1.1 * v₁ p.2.1) * (u₂ p.1.1 * v₂ p.2.1)
  rw [FunLike.coe_mul, FunLike.coe_mul, Pi.mul_apply, Pi.mul_apply]; ring

private lemma lp_norm_le_of_ae_bound_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {q : ℝ≥0∞} (u : Lp ℝ q μ) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ M) : ‖u‖ ≤ M := by
  have hb := Lp.norm_le_of_ae_bound hM hu
  have h1 : (measureUnivNNReal μ : ℝ) = 1 := by simp [measureUnivNNReal]
  rwa [h1, Real.one_rpow, one_mul] at hb

/-- Density of elementary tensors in $L^q(\mu_1 \otimes \mu_2)$ for $1 \le q < \infty$ whenever
$\mu_1$ and $\mu_2$ are Borel probability measures concentrated on compact subsets of separable
metric spaces. -/
theorem dense_lpElemTensorSpan_of_compactSupport {α β : Type*}
    [MetricSpace α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
    [MetricSpace β] [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    {μ₁ : Measure α} {μ₂ : Measure β} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hK₁ : ∃ K₁ : Set α, IsCompact K₁ ∧ μ₁ K₁ᶜ = 0)
    (hK₂ : ∃ K₂ : Set β, IsCompact K₂ ∧ μ₂ K₂ᶜ = 0)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ∞) :
    (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤ := by
  classical
  obtain ⟨K₁, hK₁_comp, hK₁_null⟩ := hK₁; obtain ⟨K₂, hK₂_comp, hK₂_null⟩ := hK₂
  have : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁_comp
  have : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂_comp
  let W₀ : Submodule ℝ C(K₁ × K₂, ℝ) :=
    Submodule.span ℝ {φ | ∃ (u : α →ᵇ ℝ) (v : β →ᵇ ℝ), prodRestrCK K₁ K₂ u v = φ}
  have hone_W₀ : (1 : C(K₁ × K₂, ℝ)) ∈ W₀ := Submodule.subset_span
    ⟨BoundedContinuousFunction.const α 1, BoundedContinuousFunction.const β 1,
      by ext p; simp [prodRestrCK_apply]⟩
  have hmul_W₀ : ∀ {φ ψ : C(K₁ × K₂, ℝ)}, φ ∈ W₀ → ψ ∈ W₀ → φ * ψ ∈ W₀ := fun hφ hψ ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [add_mul]; exact W₀.add_mem ha hb)
      (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact W₀.smul_mem c ha) hφ
    rintro _ ⟨u₁, v₁, rfl⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact W₀.add_mem ha hb)
      (fun c a _ ha ↦ by rw [mul_smul_comm]; exact W₀.smul_mem c ha) hψ
    rintro _ ⟨u₂, v₂, rfl⟩
    exact Submodule.subset_span ⟨u₁ * u₂, v₁ * v₂, prodRestrCK_mul K₁ K₂ u₁ u₂ v₁ v₂⟩
  let A : Subalgebra ℝ C(K₁ × K₂, ℝ) :=
    { W₀ with
      one_mem' := hone_W₀
      mul_mem' := hmul_W₀
      algebraMap_mem' := fun r ↦ Algebra.algebraMap_eq_smul_one (A := C(K₁ × K₂, ℝ)) r ▸
        W₀.smul_mem r hone_W₀ }
  have hsep : A.SeparatesPoints := fun p₁ p₂ hp ↦ by
    have hp_or : p₁.1.1 ≠ p₂.1.1 ∨ p₁.2.1 ≠ p₂.2.1 := by
      by_contra hnot; push Not at hnot
      exact hp (Prod.ext (Subtype.ext hnot.1) (Subtype.ext hnot.2))
    rcases hp_or with h1 | h2
    · let φ := prodRestrCK K₁ K₂ (bcfDistPoint p₁.1.1) (BoundedContinuousFunction.const β 1)
      refine ⟨⇑φ, ⟨φ, Submodule.subset_span ⟨_, _, rfl⟩, rfl⟩, ?_⟩
      simp only [φ, prodRestrCK_apply, bcfDistPoint_apply, BoundedContinuousFunction.const_apply,
        dist_self, min_eq_right zero_le_one, mul_one]
      exact (lt_min zero_lt_one (dist_pos.mpr h1.symm)).ne
    · let φ := prodRestrCK K₁ K₂ (BoundedContinuousFunction.const α 1) (bcfDistPoint p₁.2.1)
      refine ⟨⇑φ, ⟨φ, Submodule.subset_span ⟨_, _, rfl⟩, rfl⟩, ?_⟩
      simp only [φ, prodRestrCK_apply, bcfDistPoint_apply, BoundedContinuousFunction.const_apply,
        dist_self, min_eq_right zero_le_one, one_mul]
      exact (lt_min zero_lt_one (dist_pos.mpr h2.symm)).ne
  have hSW := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hae_K : ∀ᵐ z ∂(μ₁.prod μ₂), z.1 ∈ K₁ ∧ z.2 ∈ K₂ :=
    (ae_prod_of_ae_fst (μ₂ := μ₂) (ae_iff.mpr hK₁_null)).and
      (ae_prod_of_ae_snd (μ₁ := μ₁) (ae_iff.mpr hK₂_null))
  have hlift : ∀ φ ∈ W₀, ∃ W ∈ lpElemTensorSpan q μ₁ μ₂, ∀ᵐ z ∂(μ₁.prod μ₂),
      ∀ (hz₁ : z.1 ∈ K₁) (hz₂ : z.2 ∈ K₂), W z = φ (⟨z.1, hz₁⟩, ⟨z.2, hz₂⟩) := fun φ hφ ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨u, v, rfl⟩
      let g := BoundedContinuousFunction.toLp q μ₁ ℝ u
      let h := BoundedContinuousFunction.toLp q μ₂ ℝ v
      refine ⟨lpProdMul g h, lpProdMul_mem_lpElemTensorSpan g h, ?_⟩
      filter_upwards [coeFn_lpProdMul g h,
        ae_prod_of_ae_fst (μ₂ := μ₂) (BoundedContinuousFunction.coeFn_toLp q μ₁ ℝ u),
        ae_prod_of_ae_snd (μ₁ := μ₁) (BoundedContinuousFunction.coeFn_toLp q μ₂ ℝ v)]
        with z hz hzu hzv hz₁ hz₂
      rw [hz, hzu, hzv, prodRestrCK_apply]
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      filter_upwards [Lp.coeFn_zero ℝ q (μ₁.prod μ₂)] with z hz _ _
      rw [hz, Pi.zero_apply, ContinuousMap.zero_apply]
    · rintro φ₁ φ₂ _ _ ⟨W₁, hW₁, hae₁⟩ ⟨W₂, hW₂, hae₂⟩
      refine ⟨W₁ + W₂, Submodule.add_mem _ hW₁ hW₂, ?_⟩
      filter_upwards [Lp.coeFn_add W₁ W₂, hae₁, hae₂] with z hadd h1 h2 hz₁ hz₂
      rw [hadd, Pi.add_apply, h1 hz₁ hz₂, h2 hz₁ hz₂, ContinuousMap.add_apply]
    · rintro c φ₁ _ ⟨W₁, hW₁, hae₁⟩
      refine ⟨c • W₁, Submodule.smul_mem _ c hW₁, ?_⟩
      filter_upwards [Lp.coeFn_smul c W₁, hae₁] with z hsmul h1 hz₁ hz₂
      rw [hsmul, Pi.smul_apply, h1 hz₁ hz₂, ContinuousMap.smul_apply]
  rw [eq_top_iff]; intro F _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨G, hG⟩ := Metric.denseRange_iff.mp (BoundedContinuousFunction.toLp_denseRange
    (α := α × β) (E := ℝ) (p := q) (μ := μ₁.prod μ₂) (𝕜 := ℝ) hq_top) F (ε / 2) (half_pos hε)
  let G_K : C(K₁ × K₂, ℝ) := ⟨fun p ↦ G (p.1.1, p.2.1),
    G.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))⟩
  have hGK_mem : G_K ∈ (A.topologicalClosure : Set C(K₁ × K₂, ℝ)) := by rw [hSW]; trivial
  rw [Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hGK_mem
  obtain ⟨H, hH_mem, hH_dist⟩ := hGK_mem (ε / 2) (half_pos hε)
  obtain ⟨W, hW_mem, hW_ae⟩ := hlift H hH_mem; refine ⟨W, hW_mem, ?_⟩
  let GLp := BoundedContinuousFunction.toLp q (μ₁.prod μ₂) ℝ G
  have hWG_le : ‖W - GLp‖ ≤ dist G_K H := by
    refine lp_norm_le_of_ae_bound_prob _ dist_nonneg ?_
    filter_upwards [Lp.coeFn_sub W GLp, BoundedContinuousFunction.coeFn_toLp q (μ₁.prod μ₂) ℝ G,
      hae_K, hW_ae] with z hsub hGz ⟨hz₁, hz₂⟩ hWz
    rw [hsub, Pi.sub_apply, hWz hz₁ hz₂, hGz, Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist (f := G_K) (g := H)
      ((⟨z.1, hz₁⟩, ⟨z.2, hz₂⟩) : K₁ × K₂)
  rw [dist_eq_norm]
  calc ‖F - W‖ = ‖(F - GLp) + (GLp - W)‖ := by congr 1; abel
    _ ≤ ‖F - GLp‖ + ‖GLp - W‖ := norm_add_le _ _
    _ = dist F GLp + ‖W - GLp‖ := by rw [dist_eq_norm, norm_sub_rev W]
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hG (hWG_le.trans hH_dist.le)
    _ = ε := add_halves ε

/-- Density of elementary tensors in $L^q((0, 1) \times (0, 1))$ for $1 \le q < \infty$. -/
theorem dense_lpElemTensorSpan_unitIoo_unitIoo {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ∞) :
    (lpElemTensorSpan q unitIooMeasure unitIooMeasure).topologicalClosure = ⊤ := by
  have hK : ∃ K : Set ℝ, IsCompact K ∧ unitIooMeasure Kᶜ = 0 := ⟨Set.Icc (0 : ℝ) 1, isCompact_Icc,
    by rw [unitIooMeasure_eq_Icc, Measure.restrict_apply measurableSet_Icc.compl]; simp⟩
  exact dense_lpElemTensorSpan_of_compactSupport hK hK hq_top

/-- Density of elementary tensors in $L^q((0, 1)^d \times (0, 1))$ for $1 \le q < \infty$. -/
theorem dense_lpElemTensorSpan_mvMeasure_unitIoo (d : ℕ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq_top : q ≠ ∞) :
    (lpElemTensorSpan q (mvMeasure d) unitIooMeasure).topologicalClosure = ⊤ :=
  dense_lpElemTensorSpan_of_compactSupport
    ⟨MeasureTheory.unitCubeIcc d, MeasureTheory.isCompact_unitCubeIcc d, by
      rw [mvMeasure_eq_restrict_unitCube d,
        Measure.restrict_apply (MeasureTheory.measurableSet_unitCubeIcc d).compl]; simp⟩
    ⟨Set.Icc (0 : ℝ) 1, isCompact_Icc, by
      rw [unitIooMeasure_eq_Icc, Measure.restrict_apply measurableSet_Icc.compl]; simp⟩ hq_top

end ElementaryTensorsAndCrossnorm

/-! ### 3. Bounded Tensor Extensions and Square-Ordered Tensor Schauder Basis -/

section TensorOperatorsAndBasis

private lemma mem_closure_of_topologicalClosure_eq_top {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {W : Submodule ℝ X} (hW : W.topologicalClosure = ⊤) (x : X) :
    x ∈ closure (W : Set X) := by
  have hx : x ∈ (W.topologicalClosure : Set X) := by rw [hW]; trivial
  rwa [Submodule.topologicalClosure_coe] at hx

/-- Continuous linear maps out of $L^q(\mu_1 \otimes \mu_2)$ are uniquely determined by their
values on elementary tensors whenever `lpElemTensorSpan` is dense. -/
theorem ext_of_lpProdMul {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₂] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    {T₁ T₂ : Lp ℝ q (μ₁.prod μ₂) →L[ℝ] E}
    (h : ∀ (g : Lp ℝ q μ₁) (h' : Lp ℝ q μ₂), T₁ (lpProdMul g h') = T₂ (lpProdMul g h')) :
    T₁ = T₂ := by
  ext F
  have hsub : (lpElemTensorSpan q μ₁ μ₂ : Set (Lp ℝ q (μ₁.prod μ₂))) ⊆
      {u : Lp ℝ q (μ₁.prod μ₂) | T₁ u = T₂ u} := fun u hu ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun u₁ u₂ _ _ h₁ h₂ ↦ by
        change T₁ u₁ = T₂ u₁ at h₁; change T₁ u₂ = T₂ u₂ at h₂
        change T₁ (u₁ + u₂) = T₂ (u₁ + u₂); rw [map_add, map_add, h₁, h₂])
      (fun c u₁ _ h₁ ↦ by
        change T₁ u₁ = T₂ u₁ at h₁; change T₁ (c • u₁) = T₂ (c • u₁)
        rw [map_smul, map_smul, h₁]) hu
    rintro _ ⟨g, h', rfl⟩; exact h g h'
  exact closure_minimal hsub (isClosed_eq T₁.continuous T₂.continuous)
    (mem_closure_of_topologicalClosure_eq_top hD F)

section LiftHelper

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₂] {q : ℝ≥0∞} [Fact (1 ≤ q)]

omit [CompleteSpace E] [Fact (1 ≤ q)] in
private def HasTensorBound (Φ : Lp ℝ q μ₁ →ₗ[ℝ] Lp ℝ q μ₂ →ₗ[ℝ] E) (C : ℝ) : Prop :=
  ∀ (m : ℕ) (g : Fin m → Lp ℝ q μ₁) (h : Fin m → Lp ℝ q μ₂),
    ‖∑ i : Fin m, Φ (g i) (h i)‖ ≤ C * ‖∑ i : Fin m, lpProdMul (g i) (h i)‖

omit [CompleteSpace E] [Fact (1 ≤ q)] in
private lemma norm_finsupp_act_le (Φ : Lp ℝ q μ₁ →ₗ[ℝ] Lp ℝ q μ₂ →ₗ[ℝ] E) (C : ℝ)
    (hbound : HasTensorBound Φ C) (c : (Lp ℝ q μ₁ × Lp ℝ q μ₂) →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ (fun p : Lp ℝ q μ₁ × Lp ℝ q μ₂ ↦ Φ p.1 p.2) c‖ ≤
      C * ‖Finsupp.linearCombination ℝ
        (fun p : Lp ℝ q μ₁ × Lp ℝ q μ₂ ↦ lpProdMul p.1 p.2) c‖ := by
  classical
  let e : ↥c.support ≃ Fin c.support.card := c.support.equivFin
  have heval : Finsupp.linearCombination ℝ (fun p : Lp ℝ q μ₁ × Lp ℝ q μ₂ ↦ lpProdMul p.1 p.2) c =
      ∑ i : Fin c.support.card, lpProdMul (c (e.symm i).1 • (e.symm i).1.1) (e.symm i).1.2 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← c.support.sum_attach,
      ← Finset.univ_eq_attach, ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ (lpProdMul_smul_left _ _ _).symm
  have hact : Finsupp.linearCombination ℝ (fun p : Lp ℝ q μ₁ × Lp ℝ q μ₂ ↦ Φ p.1 p.2) c =
      ∑ i : Fin c.support.card, Φ (c (e.symm i).1 • (e.symm i).1.1) (e.symm i).1.2 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, ← c.support.sum_attach,
      ← Finset.univ_eq_attach, ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, LinearMap.smul_apply]
  rw [heval, hact]
  exact hbound c.support.card (fun i ↦ c (e.symm i).1 • (e.symm i).1.1) (fun i ↦ (e.symm i).1.2)

omit [CompleteSpace E] [Fact (1 ≤ q)] in
private lemma finsupp_act_eq_of_eval_eq (Φ : Lp ℝ q μ₁ →ₗ[ℝ] Lp ℝ q μ₂ →ₗ[ℝ] E) (C : ℝ)
    (hbound : HasTensorBound Φ C) {c₁ c₂ : (Lp ℝ q μ₁ × Lp ℝ q μ₂) →₀ ℝ}
    (heq : Finsupp.linearCombination ℝ (fun p : Lp ℝ q μ₁ × Lp ℝ q μ₂ ↦ lpProdMul p.1 p.2) c₁ =
      Finsupp.linearCombination ℝ (fun p : Lp ℝ q μ₁ × Lp ℝ q μ₂ ↦ lpProdMul p.1 p.2) c₂) :
    Finsupp.linearCombination ℝ (fun p : Lp ℝ q μ₁ × Lp ℝ q μ₂ ↦ Φ p.1 p.2) c₁ =
      Finsupp.linearCombination ℝ (fun p : Lp ℝ q μ₁ × Lp ℝ q μ₂ ↦ Φ p.1 p.2) c₂ := by
  have hnb := norm_finsupp_act_le Φ C hbound (c₁ - c₂)
  rw [map_sub, map_sub, heq, sub_self, Lp.norm_zero, mul_zero] at hnb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnb)

private def liftElemTensorCLM
    (Φ : Lp ℝ q μ₁ →ₗ[ℝ] Lp ℝ q μ₂ →ₗ[ℝ] E) (C : ℝ) (hbound : HasTensorBound Φ C) :
    Lp ℝ q (μ₁.prod μ₂) →L[ℝ] E := by
  classical
  let evalFS := Finsupp.linearCombination ℝ fun p : Lp ℝ q μ₁ × Lp ℝ q μ₂ ↦ lpProdMul p.1 p.2
  let actFS := Finsupp.linearCombination ℝ fun p : Lp ℝ q μ₁ × Lp ℝ q μ₂ ↦ Φ p.1 p.2
  have hact_eq : ∀ {c₁ c₂}, evalFS c₁ = evalFS c₂ → actFS c₁ = actFS c₂ :=
    fun h ↦ finsupp_act_eq_of_eval_eq Φ C hbound h
  have hact_le : ∀ c, ‖actFS c‖ ≤ C * ‖evalFS c‖ := norm_finsupp_act_le Φ C hbound
  let R := LinearMap.range evalFS
  let σ : R → ((Lp ℝ q μ₁ × Lp ℝ q μ₂) →₀ ℝ) := Function.surjInv evalFS.surjective_rangeRestrict
  have hσ : ∀ u : R, evalFS (σ u) = (u : Lp ℝ q (μ₁.prod μ₂)) :=
    fun u ↦ congrArg Subtype.val (Function.surjInv_eq evalFS.surjective_rangeRestrict u)
  let onRangeLM : R →ₗ[ℝ] E :=
    { toFun := fun u ↦ actFS (σ u)
      map_add' := fun u₁ u₂ ↦ by
        rw [hact_eq (c₂ := σ u₁ + σ u₂) (by rw [hσ, Submodule.coe_add, map_add, hσ, hσ]), map_add]
      map_smul' := fun r u ↦ by
        dsimp only [RingHom.id_apply]
        rw [hact_eq (c₂ := r • σ u) (by rw [hσ, Submodule.coe_smul, map_smul, hσ]), map_smul] }
  exact (onRangeLM.mkContinuous C fun u ↦ (hact_le (σ u)).trans_eq (by rw [hσ u]; rfl)).extend
    R.subtypeL

private lemma liftElemTensorCLM_lpProdMul (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (Φ : Lp ℝ q μ₁ →ₗ[ℝ] Lp ℝ q μ₂ →ₗ[ℝ] E) (C : ℝ) (hbound : HasTensorBound Φ C)
    (g : Lp ℝ q μ₁) (h : Lp ℝ q μ₂) :
    liftElemTensorCLM Φ C hbound (lpProdMul g h) = Φ g h := by
  classical
  dsimp only [liftElemTensorCLM]
  let evalFS := Finsupp.linearCombination ℝ fun p : Lp ℝ q μ₁ × Lp ℝ q μ₂ ↦ lpProdMul p.1 p.2
  let R := LinearMap.range evalFS
  have hR_eq : R = lpElemTensorSpan q μ₁ μ₂ := by
    dsimp only [R, evalFS]; rw [Finsupp.range_linearCombination, lpElemTensorSpan_def]
    congr 1; ext F; simp [Prod.exists]
  have he_dense : DenseRange R.subtypeL := fun F ↦ by
    simpa [Submodule.coe_subtypeL, Subtype.range_coe_subtype] using
      mem_closure_of_topologicalClosure_eq_top (hR_eq.symm ▸ hD) F
  let c₀ : (Lp ℝ q μ₁ × Lp ℝ q μ₂) →₀ ℝ := Finsupp.single (g, h) 1
  let u₀ : R := evalFS.rangeRestrict c₀
  have hu₀_coe : R.subtypeL u₀ = lpProdMul g h := by simp [u₀, evalFS, c₀]
  rw [← hu₀_coe, ContinuousLinearMap.extend_eq _ he_dense isometry_subtype_coe.isUniformInducing]
  let σ : R → ((Lp ℝ q μ₁ × Lp ℝ q μ₂) →₀ ℝ) := Function.surjInv evalFS.surjective_rangeRestrict
  have hσ_u₀ : evalFS (σ u₀) = evalFS c₀ :=
    congrArg Subtype.val (Function.surjInv_eq evalFS.surjective_rangeRestrict u₀)
  change Finsupp.linearCombination ℝ (fun p ↦ Φ p.1 p.2) (σ u₀) = Φ g h
  rw [finsupp_act_eq_of_eval_eq Φ C hbound hσ_u₀]; simp [c₀]

private lemma norm_liftElemTensorCLM_le (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (Φ : Lp ℝ q μ₁ →ₗ[ℝ] Lp ℝ q μ₂ →ₗ[ℝ] E) (C : ℝ) (hC : 0 ≤ C) (hbound : HasTensorBound Φ C) :
    ‖liftElemTensorCLM Φ C hbound‖ ≤ C := by
  classical
  let L := liftElemTensorCLM Φ C hbound; refine L.opNorm_le_bound hC fun F ↦ ?_
  have hsub : (lpElemTensorSpan q μ₁ μ₂ : Set (Lp ℝ q (μ₁.prod μ₂))) ⊆
      {u : Lp ℝ q (μ₁.prod μ₂) | ‖L u‖ ≤ C * ‖u‖} := fun u hu ↦ by
    rw [lpElemTensorSpan_def, SetLike.mem_coe, Submodule.mem_span_iff_exists_finset_subset] at hu
    obtain ⟨c, t, htsub, _, rfl⟩ := hu; choose g₀ h₀ hgh using fun x (hx : x ∈ t) ↦ htsub hx
    let e : ↥t ≃ Fin t.card := t.equivFin
    let g : Fin t.card → Lp ℝ q μ₁ := fun i ↦ c (e.symm i).1 • g₀ (e.symm i).1 (e.symm i).2
    let h : Fin t.card → Lp ℝ q μ₂ := fun i ↦ h₀ (e.symm i).1 (e.symm i).2
    have hsum_u : (∑ x ∈ t, c x • x) = ∑ i : Fin t.card, lpProdMul (g i) (h i) := by
      rw [← t.sum_attach, ← Finset.univ_eq_attach, ← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [g, h]; rw [lpProdMul_smul_left, hgh (e.symm i).1 (e.symm i).2]
    have hL_sum : L (∑ i : Fin t.card, lpProdMul (g i) (h i)) = ∑ i, Φ (g i) (h i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ liftElemTensorCLM_lpProdMul hD Φ C hbound (g i) (h i)
    change ‖L (∑ x ∈ t, c x • x)‖ ≤ C * ‖∑ x ∈ t, c x • x‖
    rw [hsum_u, hL_sum]; exact hbound t.card g h
  exact closure_minimal hsub
    (isClosed_le L.continuous.norm (continuous_const.mul continuous_norm))
    (mem_closure_of_topologicalClosure_eq_top hD F)

end LiftHelper

section OperatorsAndBasisImpl

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ₁ : Measure α} {μ₂ : Measure β} [SFinite μ₁] [SFinite μ₂] {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- Continuous linear tensor product $A \otimes B$ on $L^q(\mu_1 \otimes \mu_2)$ (extending
elementary tensors from the closure of `lpElemTensorSpan` and vanishing outside it). -/
def lpTensorCLM
    (A : Lp ℝ q μ₁ →L[ℝ] Lp ℝ q μ₁) (B : Lp ℝ q μ₂ →L[ℝ] Lp ℝ q μ₂) :
    Lp ℝ q (μ₁.prod μ₂) →L[ℝ] Lp ℝ q (μ₁.prod μ₂) :=
  liftElemTensorCLM
    { toFun := fun g ↦ ⟨⟨fun h ↦ lpProdMul (A g) (B h),
          fun h₁ h₂ ↦ by rw [map_add, lpProdMul_add_right]⟩,
        fun c h ↦ by dsimp; rw [map_smul, lpProdMul_smul_right]⟩
      map_add' := fun g₁ g₂ ↦ LinearMap.ext fun h ↦ by dsimp; rw [map_add, lpProdMul_add_left]
      map_smul' := fun c g ↦ LinearMap.ext fun h ↦ by dsimp; rw [map_smul, lpProdMul_smul_left] }
    (‖A‖ * ‖B‖) (fun _ g h ↦ norm_fin_sum_lpProdMul_apply_le A B g h)

/-- Action of `lpTensorCLM A B` on an elementary tensor `lpProdMul g h`. -/
theorem lpTensorCLM_lpProdMul (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (A : Lp ℝ q μ₁ →L[ℝ] Lp ℝ q μ₁) (B : Lp ℝ q μ₂ →L[ℝ] Lp ℝ q μ₂)
    (g : Lp ℝ q μ₁) (h : Lp ℝ q μ₂) :
    lpTensorCLM A B (lpProdMul g h) = lpProdMul (A g) (B h) :=
  liftElemTensorCLM_lpProdMul hD _ (‖A‖ * ‖B‖) _ g h

/-- Operator norm bound $\|A \otimes B\| \le \|A\| \|B\|$. -/
theorem norm_lpTensorCLM_le (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (A : Lp ℝ q μ₁ →L[ℝ] Lp ℝ q μ₁) (B : Lp ℝ q μ₂ →L[ℝ] Lp ℝ q μ₂) :
    ‖lpTensorCLM A B‖ ≤ ‖A‖ * ‖B‖ :=
  norm_liftElemTensorCLM_le hD _ (‖A‖ * ‖B‖) (mul_nonneg (norm_nonneg A) (norm_nonneg B)) _

/-- Left additivity of `lpTensorCLM`. -/
theorem lpTensorCLM_add_left (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (A₁ A₂ : Lp ℝ q μ₁ →L[ℝ] Lp ℝ q μ₁) (B : Lp ℝ q μ₂ →L[ℝ] Lp ℝ q μ₂) :
    lpTensorCLM (A₁ + A₂) B = lpTensorCLM A₁ B + lpTensorCLM A₂ B :=
  ext_of_lpProdMul hD fun g h ↦ by
    simp only [FunLike.coe_add, Pi.add_apply, lpTensorCLM_lpProdMul hD, lpProdMul_add_left]

/-- Right additivity of `lpTensorCLM`. -/
theorem lpTensorCLM_add_right (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (A : Lp ℝ q μ₁ →L[ℝ] Lp ℝ q μ₁) (B₁ B₂ : Lp ℝ q μ₂ →L[ℝ] Lp ℝ q μ₂) :
    lpTensorCLM A (B₁ + B₂) = lpTensorCLM A B₁ + lpTensorCLM A B₂ :=
  ext_of_lpProdMul hD fun g h ↦ by
    simp only [FunLike.coe_add, Pi.add_apply, lpTensorCLM_lpProdMul hD, lpProdMul_add_right]

/-- Left zero law for `lpTensorCLM`. -/
theorem lpTensorCLM_zero_left (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (B : Lp ℝ q μ₂ →L[ℝ] Lp ℝ q μ₂) :
    lpTensorCLM (0 : Lp ℝ q μ₁ →L[ℝ] Lp ℝ q μ₁) B = 0 :=
  ext_of_lpProdMul hD fun g h ↦ by simp [lpTensorCLM_lpProdMul hD]

/-- Right zero law for `lpTensorCLM`. -/
theorem lpTensorCLM_zero_right (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (A : Lp ℝ q μ₁ →L[ℝ] Lp ℝ q μ₁) :
    lpTensorCLM A (0 : Lp ℝ q μ₂ →L[ℝ] Lp ℝ q μ₂) = 0 :=
  ext_of_lpProdMul hD fun g h ↦ by simp [lpTensorCLM_lpProdMul hD]

private lemma lpTensorCLM_sum_left (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    {ι : Type*} (s : Finset ι) (A : ι → Lp ℝ q μ₁ →L[ℝ] Lp ℝ q μ₁)
    (B : Lp ℝ q μ₂ →L[ℝ] Lp ℝ q μ₂) :
    lpTensorCLM (∑ i ∈ s, A i) B = ∑ i ∈ s, lpTensorCLM (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lpTensorCLM_zero_left hD]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, lpTensorCLM_add_left hD, ih, Finset.sum_insert hat]

private lemma lpTensorCLM_sum_right (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (A : Lp ℝ q μ₁ →L[ℝ] Lp ℝ q μ₁)
    {ι : Type*} (s : Finset ι) (B : ι → Lp ℝ q μ₂ →L[ℝ] Lp ℝ q μ₂) :
    lpTensorCLM A (∑ i ∈ s, B i) = ∑ i ∈ s, lpTensorCLM A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lpTensorCLM_zero_right hD]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, lpTensorCLM_add_right hD, ih, Finset.sum_insert hat]

private lemma schauderBasis_proj_succ_sub_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (b : SchauderBasis ℝ X) (j : ℕ) (x : X) :
    (b.proj (j + 1) - b.proj j) x = b.coord j x • b j := by
  rw [FunLike.coe_sub, Pi.sub_apply, SchauderBasis.proj_apply, SchauderBasis.proj_apply,
    Finset.sum_range_succ, add_sub_cancel_left]

private lemma sum_range_proj_succ_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : SchauderBasis ℝ X) (n : ℕ) :
    ∑ j ∈ Finset.range n, (b.proj (j + 1) - b.proj j) = b.proj n := by
  rw [Finset.sum_range_sub (fun j ↦ b.proj j) n, b.proj_zero, sub_zero]

/-- Product coordinate functional $\mathrm{coord}_j(b_1) \otimes \mathrm{coord}_l(b_2)$ on
$L^q(\mu_1 \otimes \mu_2)$. -/
def coordProd
    (b₁ : SchauderBasis ℝ (Lp ℝ q μ₁)) (b₂ : SchauderBasis ℝ (Lp ℝ q μ₂)) (j l : ℕ) :
    StrongDual ℝ (Lp ℝ q (μ₁.prod μ₂)) :=
  let δ₁ := b₁.proj (j + 1) - b₁.proj j; let δ₂ := b₂.proj (l + 1) - b₂.proj l
  liftElemTensorCLM
    { toFun := fun g ↦ (b₁.coord j g) • (b₂.coord l).toLinearMap
      map_add' := fun g₁ g₂ ↦ by ext h; simp [add_mul]
      map_smul' := fun c g ↦ by ext h; simp [mul_assoc] }
    (‖δ₁‖ * ‖δ₂‖ / (‖b₁ j‖ * ‖b₂ l‖)) fun m g h ↦ by
      have hprod_pos : 0 < ‖b₁ j‖ * ‖b₂ l‖ :=
        mul_pos (norm_pos_iff.mpr ((SchauderBasis.isSchauderSeq b₁).ne_zero j))
          (norm_pos_iff.mpr ((SchauderBasis.isSchauderSeq b₂).ne_zero l))
      have hvec : (∑ i : Fin m, b₁.coord j (g i) * b₂.coord l (h i)) • lpProdMul (b₁ j) (b₂ l) =
          ∑ i : Fin m, lpProdMul (δ₁ (g i)) (δ₂ (h i)) := by
        rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [schauderBasis_proj_succ_sub_apply b₁ j (g i),
          schauderBasis_proj_succ_sub_apply b₂ l (h i),
          lpProdMul_smul_left, lpProdMul_smul_right, smul_smul]
      have hcross := norm_fin_sum_lpProdMul_apply_le δ₁ δ₂ g h
      rw [← hvec, norm_smul, norm_lpProdMul] at hcross
      change ‖∑ i : Fin m, b₁.coord j (g i) * b₂.coord l (h i)‖ ≤ _
      rwa [div_mul_eq_mul_div, le_div_iff₀ hprod_pos]

/-- Evaluation of `coordProd` on an elementary tensor `lpProdMul g h`. -/
theorem coordProd_lpProdMul (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (b₁ : SchauderBasis ℝ (Lp ℝ q μ₁)) (b₂ : SchauderBasis ℝ (Lp ℝ q μ₂)) (j l : ℕ)
    (g : Lp ℝ q μ₁) (h : Lp ℝ q μ₂) :
    coordProd b₁ b₂ j l (lpProdMul g h) = b₁.coord j g * b₂.coord l h := by
  dsimp only [coordProd]; exact liftElemTensorCLM_lpProdMul hD _ _ _ g h

private lemma sum_product_coordProd_smulRight
    (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (b₁ : SchauderBasis ℝ (Lp ℝ q μ₁)) (b₂ : SchauderBasis ℝ (Lp ℝ q μ₂)) (A B : Finset ℕ) :
    (∑ p ∈ A ×ˢ B, (coordProd b₁ b₂ p.1 p.2).smulRight (lpProdMul (b₁ p.1) (b₂ p.2))) =
      lpTensorCLM (∑ j ∈ A, (b₁.proj (j + 1) - b₁.proj j))
        (∑ l ∈ B, (b₂.proj (l + 1) - b₂.proj l)) := by
  rw [Finset.sum_product, lpTensorCLM_sum_left hD]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lpTensorCLM_sum_right hD]
  refine Finset.sum_congr rfl fun l _ ↦ ext_of_lpProdMul hD fun g h ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, coordProd_lpProdMul hD, lpTensorCLM_lpProdMul hD,
    schauderBasis_proj_succ_sub_apply, schauderBasis_proj_succ_sub_apply,
    lpProdMul_smul_left, lpProdMul_smul_right, smul_smul]

private lemma equicontinuous_tendsto_id {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℕ → X →L[ℝ] X} {B : ℝ} (hB : 0 ≤ B) (hnorm : ∀ n, ‖T n‖ ≤ B)
    {V : Submodule ℝ X} (hV : V.topologicalClosure = ⊤)
    (hlim : ∀ v ∈ V, Tendsto (fun n ↦ T n v) atTop (𝓝 v)) (x : X) :
    Tendsto (fun n ↦ T n x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]; intro ε hε; have hB1 : 0 < B + 1 := by linarith
  obtain ⟨v, hv, hxv⟩ := Metric.mem_closure_iff.mp
    (mem_closure_of_topologicalClosure_eq_top hV x)
    (ε / (2 * (B + 1))) (div_pos hε (by positivity))
  rw [dist_eq_norm] at hxv
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hlim v hv) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  calc ‖T n x - x‖ = ‖T n (x - v) + (T n v - v) + (v - x)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖T n (x - v)‖ + ‖T n v - v‖ + ‖v - x‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ B * ‖x - v‖ + ‖T n v - v‖ + ‖x - v‖ := by
          rw [norm_sub_rev v x]; gcongr
          exact (T n).le_opNorm (x - v) |>.trans
            (mul_le_mul_of_nonneg_right (hnorm n) (norm_nonneg _))
    _ = (B + 1) * ‖x - v‖ + dist (T n v) v := by rw [dist_eq_norm]; ring
    _ < (B + 1) * (ε / (2 * (B + 1))) + ε / 2 :=
          add_lt_add (mul_lt_mul_of_pos_left hxv hB1) (hN₀ n hn)
    _ = ε := by have hne : B + 1 ≠ 0 := hB1.ne'; field_simp [hne]; ring

/-- Convergence of the square tensor projections $(P_N \otimes Q_N)(F) \to F$ in
$L^q(\mu_1 \otimes \mu_2)$ as $N \to \infty$. -/
theorem tendsto_lpTensorCLM_proj (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (b₁ : SchauderBasis ℝ (Lp ℝ q μ₁)) (b₂ : SchauderBasis ℝ (Lp ℝ q μ₂))
    (F : Lp ℝ q (μ₁.prod μ₂)) :
    Tendsto (fun N : ℕ ↦ lpTensorCLM (b₁.proj N) (b₂.proj N) F) atTop (𝓝 F) := by
  let C₁ : ℝ := b₁.nnNormProjBound; let C₂ : ℝ := b₂.nnNormProjBound
  have hC₁ : 0 ≤ C₁ := NNReal.coe_nonneg _; have hC₂ : 0 ≤ C₂ := NNReal.coe_nonneg _
  have hnorm : ∀ N : ℕ, ‖lpTensorCLM (b₁.proj N) (b₂.proj N)‖ ≤ C₁ * C₂ := fun N ↦
    (norm_lpTensorCLM_le hD (b₁.proj N) (b₂.proj N)).trans
      (mul_le_mul (b₁.norm_proj_le_nnNormProjBound N) (b₂.norm_proj_le_nnNormProjBound N)
        (norm_nonneg _) hC₁)
  refine equicontinuous_tendsto_id (mul_nonneg hC₁ hC₂) hnorm hD (fun v hv ↦ ?_) F
  refine Submodule.span_induction ?_ (by simp)
    (fun u₁ u₂ _ _ h₁ h₂ ↦ by simpa only [map_add] using h₁.add h₂)
    (fun c u₁ _ h₁ ↦ by simpa only [map_smul] using h₁.const_smul c) hv
  rintro _ ⟨g, h, rfl⟩
  have hdiff : ∀ N : ℕ, lpTensorCLM (b₁.proj N) (b₂.proj N) (lpProdMul g h) - lpProdMul g h =
      lpProdMul (b₁.proj N g - g) (b₂.proj N h) + lpProdMul g (b₂.proj N h - h) := fun N ↦ by
    rw [lpTensorCLM_lpProdMul hD, lpProdMul_sub_left, lpProdMul_sub_right]; abel
  have hlim1 : Tendsto (fun N : ℕ ↦ ‖b₁.proj N g - g‖ * (C₂ * ‖h‖)) atTop (𝓝 0) := by
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp (b₁.tendsto_proj g)).mul_const (C₂ * ‖h‖)
    rwa [zero_mul] at h0
  have hlim2 : Tendsto (fun N : ℕ ↦ ‖g‖ * ‖b₂.proj N h - h‖) atTop (𝓝 0) := by
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp (b₂.tendsto_proj h)).const_mul ‖g‖
    rwa [mul_zero] at h0
  have hlim12 : Tendsto (fun N : ℕ ↦ ‖b₁.proj N g - g‖ * (C₂ * ‖h‖) + ‖g‖ * ‖b₂.proj N h - h‖)
      atTop (𝓝 0) := by have h0 := hlim1.add hlim2; rwa [add_zero] at h0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hlim12
  rw [hdiff N]; refine (norm_add_le _ _).trans ?_; rw [norm_lpProdMul, norm_lpProdMul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) le_rfl
  exact (b₂.proj N).le_opNorm h |>.trans
    (mul_le_mul_of_nonneg_right (b₂.norm_proj_le_nnNormProjBound N) (norm_nonneg h))

/-- Square-ordered tensor product of two `SchauderBasis` structures on $L^q(\mu_1 \otimes \mu_2)$
whenever `lpElemTensorSpan` is dense. -/
def schauderBasisProd (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (b₁ : SchauderBasis ℝ (Lp ℝ q μ₁)) (b₂ : SchauderBasis ℝ (Lp ℝ q μ₂)) :
    SchauderBasis ℝ (Lp ℝ q (μ₁.prod μ₂)) where
  basis k := lpProdMul (b₁ (squareOrderEquiv k).1) (b₂ (squareOrderEquiv k).2)
  coord k := coordProd b₁ b₂ (squareOrderEquiv k).1 (squareOrderEquiv k).2
  ortho i k := by
    rw [coordProd_lpProdMul hD, b₁.ortho, b₂.ortho]
    by_cases hik : i = k
    · subst hik; simp
    · by_cases h1 : (squareOrderEquiv i).1 = (squareOrderEquiv k).1
      · simp [Pi.single_apply, hik, show (squareOrderEquiv i).2 ≠ (squareOrderEquiv k).2 from
          fun h2 ↦ hik (squareOrderEquiv.injective (Prod.ext h1 h2))]
      · simp [Pi.single_apply, hik, h1]
  expansion F := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    let e : ℕ → Lp ℝ q (μ₁.prod μ₂) :=
      fun k ↦ lpProdMul (b₁ (squareOrderEquiv k).1) (b₂ (squareOrderEquiv k).2)
    let φ : ℕ → StrongDual ℝ (Lp ℝ q (μ₁.prod μ₂)) :=
      fun k ↦ coordProd b₁ b₂ (squareOrderEquiv k).1 (squareOrderEquiv k).2
    let projSeq : ℕ → Lp ℝ q (μ₁.prod μ₂) →L[ℝ] Lp ℝ q (μ₁.prod μ₂) :=
      fun M ↦ ∑ k ∈ Finset.range M, (φ k).smulRight (e k)
    suffices hlim : Tendsto (fun M : ℕ ↦ projSeq M F) atTop (𝓝 F) from
      hlim.congr fun M ↦ by simp [projSeq, φ, e]
    let C₁ : ℝ := b₁.nnNormProjBound; let C₂ : ℝ := b₂.nnNormProjBound
    have hC₁ : 0 ≤ C₁ := NNReal.coe_nonneg _; have hC₂ : 0 ≤ C₂ := NNReal.coe_nonneg _
    have hproj_norm : ∀ M : ℕ, ‖projSeq M‖ ≤ 3 * C₁ * C₂ := fun M ↦ by
      have himg : projSeq M = ∑ p ∈ (Finset.range M).image squareOrderEquiv,
          (coordProd b₁ b₂ p.1 p.2).smulRight (lpProdMul (b₁ p.1) (b₂ p.2)) := by
        dsimp only [projSeq, φ, e]
        exact (Finset.sum_image (f := fun p : ℕ × ℕ ↦
          (coordProd b₁ b₂ p.1 p.2).smulRight (lpProdMul (b₁ p.1) (b₂ p.2)))
          fun _ _ _ _ h ↦ squareOrderEquiv.injective h).symm
      set s := Nat.sqrt M; set r := M - s * s
      have hδ₁_le : ‖b₁.proj (s + 1) - b₁.proj s‖ ≤ 2 * C₁ :=
        (norm_sub_le _ _).trans ((add_le_add (b₁.norm_proj_le_nnNormProjBound (s + 1))
          (b₁.norm_proj_le_nnNormProjBound s)).trans_eq (by ring))
      have hδ₂_le : ‖b₂.proj (s + 1) - b₂.proj s‖ ≤ 2 * C₂ :=
        (norm_sub_le _ _).trans ((add_le_add (b₂.norm_proj_le_nnNormProjBound (s + 1))
          (b₂.norm_proj_le_nnNormProjBound s)).trans_eq (by ring))
      by_cases hrs : r ≤ s
      · rw [himg, image_range_squareOrderEquiv_of_le M hrs,
          Finset.sum_union (disjoint_squareOrder_shell_of_le s r),
          sum_product_coordProd_smulRight hD, sum_product_coordProd_smulRight hD,
          sum_range_proj_succ_sub, sum_range_proj_succ_sub, sum_range_proj_succ_sub,
          Finset.sum_singleton]
        exact (norm_add_le _ _).trans ((add_le_add (norm_lpTensorCLM_le hD _ _)
          (norm_lpTensorCLM_le hD _ _)).trans ((add_le_add
            (mul_le_mul (b₁.norm_proj_le_nnNormProjBound s) (b₂.norm_proj_le_nnNormProjBound s)
              (norm_nonneg _) hC₁)
            (mul_le_mul (b₁.norm_proj_le_nnNormProjBound r) hδ₂_le (norm_nonneg _) hC₁)).trans_eq
            (by ring)))
      · rw [himg, image_range_squareOrderEquiv_of_gt M (Nat.lt_of_not_le hrs),
          Finset.sum_union (disjoint_squareOrder_shell_of_gt s (r - s)),
          sum_product_coordProd_smulRight hD, sum_product_coordProd_smulRight hD,
          sum_range_proj_succ_sub, sum_range_proj_succ_sub, sum_range_proj_succ_sub,
          Finset.sum_singleton]
        exact (norm_add_le _ _).trans ((add_le_add (norm_lpTensorCLM_le hD _ _)
          (norm_lpTensorCLM_le hD _ _)).trans ((add_le_add
            (mul_le_mul (b₁.norm_proj_le_nnNormProjBound s)
              (b₂.norm_proj_le_nnNormProjBound (s + 1)) (norm_nonneg _) hC₁)
            (mul_le_mul hδ₁_le (b₂.norm_proj_le_nnNormProjBound (r - s))
              (norm_nonneg _) (by positivity))).trans_eq (by ring)))
    let V : Submodule ℝ (Lp ℝ q (μ₁.prod μ₂)) := Submodule.span ℝ (Set.range e)
    have hV_dense : V.topologicalClosure = ⊤ := by
      have hsub_D : lpElemTensorSpan q μ₁ μ₂ ≤ V.topologicalClosure := by
        rw [lpElemTensorSpan_def, Submodule.span_le]; rintro _ ⟨g, h, rfl⟩
        have hSN_mem : ∀ N : ℕ, lpTensorCLM (b₁.proj N) (b₂.proj N) (lpProdMul g h) ∈
            (V : Set (Lp ℝ q (μ₁.prod μ₂))) := fun N ↦ by
          rw [SetLike.mem_coe, lpTensorCLM_lpProdMul hD, SchauderBasis.proj_apply,
            SchauderBasis.proj_apply]
          have hexp : lpProdMul (∑ i ∈ Finset.range N, b₁.coord i g • b₁ i)
              (∑ l ∈ Finset.range N, b₂.coord l h • b₂ l) =
              ∑ i ∈ Finset.range N, ∑ l ∈ Finset.range N,
                (b₁.coord i g * b₂.coord l h) • lpProdMul (b₁ i) (b₂ l) := by
            rw [← lpProdMulLinear_apply, map_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, lpProdMulLinear_apply, lpProdMul_smul_left, smul_smul, mul_comm]
          rw [hexp]
          refine Submodule.sum_mem V fun i _ ↦ Submodule.sum_mem V fun l _ ↦
            Submodule.smul_mem V _ (Submodule.subset_span ⟨squareOrderEquiv.symm (i, l), ?_⟩)
          simp [e]
        rw [Submodule.topologicalClosure_coe]
        exact mem_closure_of_tendsto (tendsto_lpTensorCLM_proj hD b₁ b₂ (lpProdMul g h))
          (Eventually.of_forall hSN_mem)
      have hsub_set : (lpElemTensorSpan q μ₁ μ₂ : Set (Lp ℝ q (μ₁.prod μ₂))) ⊆
          closure (V : Set (Lp ℝ q (μ₁.prod μ₂))) := by
        simpa only [Submodule.topologicalClosure_coe] using SetLike.coe_subset_coe.mpr hsub_D
      rw [eq_top_iff]; intro u _; rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      exact closure_minimal hsub_set isClosed_closure
        (mem_closure_of_topologicalClosure_eq_top hD u)
    refine equicontinuous_tendsto_id (by positivity) hproj_norm hV_dense (fun v hv ↦ ?_) F
    refine Submodule.span_induction ?_ (by simp)
      (fun u₁ u₂ _ _ h₁ h₂ ↦ by simpa only [map_add] using h₁.add h₂)
      (fun c u₁ _ h₁ ↦ by simpa only [map_smul] using h₁.const_smul c) hv
    rintro _ ⟨k, rfl⟩
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun M hM ↦ ?_
    simp only [projSeq, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    rw [Finset.sum_eq_single k]
    · simp [φ, e, coordProd_lpProdMul hD, b₁.ortho, b₂.ortho]
    · intro m _ hmk
      have hmk0 : φ m (e k) = 0 := by
        simp only [φ, e, coordProd_lpProdMul hD, b₁.ortho, b₂.ortho]
        by_cases h1 : (squareOrderEquiv m).1 = (squareOrderEquiv k).1
        · simp [Pi.single_apply, show (squareOrderEquiv m).2 ≠ (squareOrderEquiv k).2 from
            fun h2 ↦ hmk (squareOrderEquiv.injective (Prod.ext h1 h2))]
        · simp [Pi.single_apply, h1]
      rw [hmk0, zero_smul]
    · intro hk_not; exact (hk_not (Finset.mem_range.mpr hM)).elim

/-- Basis vectors of `schauderBasisProd`. -/
@[simp] theorem schauderBasisProd_apply (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (b₁ : SchauderBasis ℝ (Lp ℝ q μ₁)) (b₂ : SchauderBasis ℝ (Lp ℝ q μ₂)) (k : ℕ) :
    schauderBasisProd hD b₁ b₂ k =
      lpProdMul (b₁ (squareOrderEquiv k).1) (b₂ (squareOrderEquiv k).2) := by rfl

/-- Coordinate functionals of `schauderBasisProd`. -/
@[simp] theorem schauderBasisProd_coord (hD : (lpElemTensorSpan q μ₁ μ₂).topologicalClosure = ⊤)
    (b₁ : SchauderBasis ℝ (Lp ℝ q μ₁)) (b₂ : SchauderBasis ℝ (Lp ℝ q μ₂)) (k : ℕ) :
    (schauderBasisProd hD b₁ b₂).coord k =
      coordProd b₁ b₂ (squareOrderEquiv k).1 (squareOrderEquiv k).2 := by rfl

end OperatorsAndBasisImpl

end TensorOperatorsAndBasis

/-! ### 4. Product-to-Cube Isometric Transports and Multivariate Tensor Bases -/

section MultivariateTensorBases

private def mvOneMeasurableEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_mvOneMeasurableEquiv :
    MeasurePreserving mvOneMeasurableEquiv (mvMeasure 1) unitIooMeasure :=
  (MeasureTheory.measurePreserving_funUnique unitIooMeasure (Fin 1)).comp
    (SpectralBarron.measurePreserving_ofLp_unitOpenCube 1)

/-- Linear isometric equivalence $L^q(0, 1) \simeq_{l_i} L^q((0, 1)^1)$. -/
def lpUnitIooEquivMvOne (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q unitIooMeasure ≃ₗᵢ[ℝ] Lp ℝ q (mvMeasure 1) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ measurePreserving_mvOneMeasurableEquiv
    (measurePreserving_mvOneMeasurableEquiv.symm mvOneMeasurableEquiv)
    (Eventually.of_forall fun _ ↦ mvOneMeasurableEquiv.apply_symm_apply _)

/-- Almost-everywhere representative of `lpUnitIooEquivMvOne q g`. -/
theorem coeFn_lpUnitIooEquivMvOne {q : ℝ≥0∞} [Fact (1 ≤ q)] (g : Lp ℝ q unitIooMeasure) :
    ⇑(lpUnitIooEquivMvOne q g) =ᵐ[mvMeasure 1] fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ g

private lemma lpUnitIooEquivMvOne_hatDilateLp (q : ℝ≥0∞) [Fact (1 ≤ q)] (j : ℕ+) :
    lpUnitIooEquivMvOne q (hatDilateLp q j) = mvHatLp q (fun _ : Fin 1 ↦ j) := by
  refine Lp.ext ?_; filter_upwards [coeFn_lpUnitIooEquivMvOne (hatDilateLp q j),
    measurePreserving_mvOneMeasurableEquiv.quasiMeasurePreserving.ae_eq_comp
      (coeFn_hatDilateLp q j), coeFn_mvHatLp q (fun _ : Fin 1 ↦ j)] with x hx1 hx2 hx3
  change hatDilateLp q j (x 0) = hatDilate j (x 0) at hx2
  rw [hx1, hx2, hx3, mvHatFun_apply, Fin.prod_univ_one, hatDilate_apply]

private def mvTwoMeasurableEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma measurePreserving_mvTwoMeasurableEquiv :
    MeasurePreserving mvTwoMeasurableEquiv (mvMeasure 2) (unitIooMeasure.prod unitIooMeasure) :=
  (MeasureTheory.measurePreserving_finTwoArrow unitIooMeasure).comp
    (SpectralBarron.measurePreserving_ofLp_unitOpenCube 2)

/-- Linear isometric equivalence $L^q((0, 1) \times (0, 1)) \simeq_{l_i} L^q((0, 1)^2)$. -/
def lpProdUnitIooEquivMvTwo (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q (unitIooMeasure.prod unitIooMeasure) ≃ₗᵢ[ℝ] Lp ℝ q (mvMeasure 2) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ measurePreserving_mvTwoMeasurableEquiv
    (measurePreserving_mvTwoMeasurableEquiv.symm mvTwoMeasurableEquiv)
    (Eventually.of_forall fun _ ↦ mvTwoMeasurableEquiv.apply_symm_apply _)

/-- Almost-everywhere representative of `lpProdUnitIooEquivMvTwo q F`. -/
theorem coeFn_lpProdUnitIooEquivMvTwo {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (F : Lp ℝ q (unitIooMeasure.prod unitIooMeasure)) :
    ⇑(lpProdUnitIooEquivMvTwo q F) =ᵐ[mvMeasure 2]
      fun x : EuclideanSpace ℝ (Fin 2) ↦ F (x 0, x 1) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ F

/-- Elementary tensor $(g \otimes h)(x_1, x_2) = g(x_1) h(x_2)$ in $L^q((0, 1)^2)$. -/
def lpTensorFinTwo {q : ℝ≥0∞} [Fact (1 ≤ q)] (g h : Lp ℝ q unitIooMeasure) :
    Lp ℝ q (mvMeasure 2) :=
  lpProdUnitIooEquivMvTwo q (lpProdMul g h)

/-- Definitional equation for `lpTensorFinTwo`. -/
theorem lpTensorFinTwo_def {q : ℝ≥0∞} [Fact (1 ≤ q)] (g h : Lp ℝ q unitIooMeasure) :
    lpTensorFinTwo g h = lpProdUnitIooEquivMvTwo q (lpProdMul g h) := by rfl

/-- Almost-everywhere representative of `lpTensorFinTwo g h` on $(0, 1)^2$. -/
theorem coeFn_lpTensorFinTwo {q : ℝ≥0∞} [Fact (1 ≤ q)] (g h : Lp ℝ q unitIooMeasure) :
    ⇑(lpTensorFinTwo g h) =ᵐ[mvMeasure 2] fun x : EuclideanSpace ℝ (Fin 2) ↦ g (x 0) * h (x 1) :=
  (coeFn_lpProdUnitIooEquivMvTwo (lpProdMul g h)).trans
    (measurePreserving_mvTwoMeasurableEquiv.quasiMeasurePreserving.ae_eq_comp
      (coeFn_lpProdMul g h))

/-- Norm identity $\|g \otimes h\|_{L^q((0, 1)^2)} = \|g\|_{L^q(0, 1)} \|h\|_{L^q(0, 1)}$. -/
@[simp] theorem norm_lpTensorFinTwo {q : ℝ≥0∞} [Fact (1 ≤ q)] (g h : Lp ℝ q unitIooMeasure) :
    ‖lpTensorFinTwo g h‖ = ‖g‖ * ‖h‖ := by
  rw [lpTensorFinTwo_def, LinearIsometryEquiv.norm_map, norm_lpProdMul]

/-- Square-ordered tensor product `SchauderBasis` on $L^q((0, 1)^2)$ built from any two
`SchauderBasis` structures on $L^q(0, 1)$ for $1 \le q < \infty$. -/
def tensorSchauderBasisFinTwo {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ∞)
    (b₁ b₂ : SchauderBasis ℝ (Lp ℝ q unitIooMeasure)) : SchauderBasis ℝ (Lp ℝ q (mvMeasure 2)) :=
  schauderBasisMapCLE (schauderBasisProd (dense_lpElemTensorSpan_unitIoo_unitIoo hq_top) b₁ b₂)
    (lpProdUnitIooEquivMvTwo q).toContinuousLinearEquiv

/-- Basis vectors of `tensorSchauderBasisFinTwo`. -/
@[simp] theorem tensorSchauderBasisFinTwo_apply {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ∞)
    (b₁ b₂ : SchauderBasis ℝ (Lp ℝ q unitIooMeasure)) (k : ℕ) :
    tensorSchauderBasisFinTwo hq_top b₁ b₂ k =
      lpTensorFinTwo (b₁ (squareOrderEquiv k).1) (b₂ (squareOrderEquiv k).2) := by
  simp [tensorSchauderBasisFinTwo, lpTensorFinTwo_def]

/-- Pointwise almost-everywhere formula for the $k$-th basis vector of
`tensorSchauderBasisFinTwo`. -/
theorem coeFn_tensorSchauderBasisFinTwo_apply {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ∞)
    (b₁ b₂ : SchauderBasis ℝ (Lp ℝ q unitIooMeasure)) (k : ℕ) :
    ⇑(tensorSchauderBasisFinTwo hq_top b₁ b₂ k) =ᵐ[mvMeasure 2] fun x : EuclideanSpace ℝ (Fin 2) ↦
      b₁ (squareOrderEquiv k).1 (x 0) * b₂ (squareOrderEquiv k).2 (x 1) := by
  rw [tensorSchauderBasisFinTwo_apply]; exact coeFn_lpTensorFinTwo _ _

/-- For $1 \le q < \infty$ and any two Schauder sequences $\varphi, \eta$ of $L^q(0, 1)$, their
elementary tensor products enumerated by `squareOrderEquiv` form a Schauder sequence of
$L^q((0, 1)^2)$. -/
theorem prop_tensor_schauderBasis_finTwo {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ∞)
    {φ η : ℕ → Lp ℝ q unitIooMeasure}
    (hφ : IsSchauderSeq ℝ φ) (hη : IsSchauderSeq ℝ η) :
    IsSchauderSeq ℝ
      (fun k : ℕ ↦ lpTensorFinTwo (φ (squareOrderEquiv k).1) (η (squareOrderEquiv k).2)) := by
  obtain ⟨b₁, rfl⟩ := isSchauderSeq_iff_exists_schauderBasis.mp hφ
  obtain ⟨b₂, rfl⟩ := isSchauderSeq_iff_exists_schauderBasis.mp hη
  exact funext (tensorSchauderBasisFinTwo_apply hq_top b₁ b₂) ▸
    SchauderBasis.isSchauderSeq (tensorSchauderBasisFinTwo hq_top b₁ b₂)

/-- $1$-based indexing version of `prop_tensor_schauderBasis_finTwo` on $\mathbb{N}^+$. -/
theorem prop_tensor_schauderBasisPNat_finTwo {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq_top : q ≠ ∞)
    {φ η : ℕ+ → Lp ℝ q unitIooMeasure}
    (hφ : IsSchauderSeqPNat ℝ φ) (hη : IsSchauderSeqPNat ℝ η) :
    IsSchauderSeqPNat ℝ (fun k : ℕ+ ↦
      lpTensorFinTwo (φ (squareOrderEquiv k.natPred).1.succPNat)
        (η (squareOrderEquiv k.natPred).2.succPNat)) := by
  rw [isSchauderSeqPNat_iff] at hφ hη ⊢
  have hcomp : ((fun k : ℕ+ ↦ lpTensorFinTwo (φ (squareOrderEquiv k.natPred).1.succPNat)
      (η (squareOrderEquiv k.natPred).2.succPNat)) ∘ Nat.succPNat) =
      fun k : ℕ ↦ lpTensorFinTwo ((φ ∘ Nat.succPNat) (squareOrderEquiv k).1)
        ((η ∘ Nat.succPNat) (squareOrderEquiv k).2) := by
    ext k; simp [Function.comp_apply, Nat.natPred_succPNat]
  rw [hcomp]; exact prop_tensor_schauderBasis_finTwo hq_top hφ hη

private def mvSuccMeasurableEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ EuclideanSpace ℝ (Fin d) × ℝ :=
  (((MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d))).trans
    MeasurableEquiv.prodComm).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)) (MeasurableEquiv.refl ℝ))

private lemma mvSuccMeasurableEquiv_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    mvSuccMeasurableEquiv d x =
      (WithLp.toLp 2 (fun i : Fin d ↦ x (Fin.castSucc i)), x (Fin.last d)) := by
  ext i; · change x ((Fin.last d).succAbove i) = x (Fin.castSucc i); rw [Fin.succAbove_last]
  · rfl

private lemma measurePreserving_mvSuccMeasurableEquiv (d : ℕ) :
    MeasurePreserving (mvSuccMeasurableEquiv d) (mvMeasure (d + 1))
      ((mvMeasure d).prod unitIooMeasure) := by
  have h1 := SpectralBarron.measurePreserving_ofLp_unitOpenCube (d + 1)
  have h2 := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) ↦ unitIooMeasure) (Fin.last d)
  have h3 : MeasurePreserving MeasurableEquiv.prodComm
      (unitIooMeasure.prod (Measure.pi fun _ : Fin d ↦ unitIooMeasure))
      ((Measure.pi fun _ : Fin d ↦ unitIooMeasure).prod unitIooMeasure) :=
    ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩
  have h4 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (Fin d → ℝ)) (MeasurableEquiv.refl ℝ))
      ((Measure.pi fun _ : Fin d ↦ unitIooMeasure).prod unitIooMeasure)
      ((mvMeasure d).prod unitIooMeasure) :=
    ((SpectralBarron.measurePreserving_ofLp_unitOpenCube d).symm
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm).prod (MeasurePreserving.id unitIooMeasure)
  exact h4.comp (h3.comp (h2.comp h1))

/-- Linear isometric equivalence $L^q((0, 1)^d \times (0, 1)) \simeq_{l_i} L^q((0, 1)^{d+1})$. -/
def lpProdMvSuccEquiv (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ q ((mvMeasure d).prod unitIooMeasure) ≃ₗᵢ[ℝ] Lp ℝ q (mvMeasure (d + 1)) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (measurePreserving_mvSuccMeasurableEquiv d)
    ((measurePreserving_mvSuccMeasurableEquiv d).symm (mvSuccMeasurableEquiv d))
    (Eventually.of_forall fun _ ↦ (mvSuccMeasurableEquiv d).apply_symm_apply _)

/-- Almost-everywhere representative of `lpProdMvSuccEquiv d q F`. -/
theorem coeFn_lpProdMvSuccEquiv (d : ℕ) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (F : Lp ℝ q ((mvMeasure d).prod unitIooMeasure)) :
    ⇑(lpProdMvSuccEquiv d q F) =ᵐ[mvMeasure (d + 1)] fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
      F (WithLp.toLp 2 (fun i : Fin d ↦ x (Fin.castSucc i)), x (Fin.last d)) := by
  have h1 : ⇑(lpProdMvSuccEquiv d q F) =ᵐ[mvMeasure (d + 1)] ⇑F ∘ mvSuccMeasurableEquiv d := by
    dsimp only [lpProdMvSuccEquiv]; exact Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ F
  filter_upwards [h1] with x hx; rw [hx, Function.comp_apply, mvSuccMeasurableEquiv_apply]

private lemma lpProdMvSuccEquiv_mvHatLp (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (m : Fin d → ℕ+) (j : ℕ+) :
    lpProdMvSuccEquiv d q (lpProdMul (mvHatLp q m) (hatDilateLp q j)) =
      mvHatLp q (Fin.snoc m j) := by
  refine Lp.ext ?_
  have hprod_ae :
      ⇑(lpProdMul (mvHatLp q m) (hatDilateLp q j)) =ᵐ[(mvMeasure d).prod unitIooMeasure]
        fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ mvHatFun m z.1 * hatDilate j z.2 := by
    filter_upwards [coeFn_lpProdMul (mvHatLp q m) (hatDilateLp q j),
      ae_prod_of_ae_fst (μ₂ := unitIooMeasure) (coeFn_mvHatLp q m),
      ae_prod_of_ae_snd (μ₁ := mvMeasure d) (coeFn_hatDilateLp q j)] with z hz hm hj
    rw [hz, hm, hj]
  filter_upwards [coeFn_lpProdMvSuccEquiv d (lpProdMul (mvHatLp q m) (hatDilateLp q j)),
    (measurePreserving_mvSuccMeasurableEquiv d).quasiMeasurePreserving.ae_eq_comp hprod_ae,
    coeFn_mvHatLp q (Fin.snoc m j)] with x hx1 hx2 hx3
  change lpProdMul (mvHatLp q m) (hatDilateLp q j) (mvSuccMeasurableEquiv d x) =
    mvHatFun m (mvSuccMeasurableEquiv d x).1 * hatDilate j (mvSuccMeasurableEquiv d x).2 at hx2
  rw [mvSuccMeasurableEquiv_apply] at hx2
  rw [hx1, hx2, hx3, mvHatFun_apply, mvHatFun_apply, Fin.prod_univ_castSucc, Fin.snoc_last,
    hatDilate_apply]
  exact congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ by rw [Fin.snoc_castSucc])

/-- Iterated square-ordered `SchauderBasis` $\{S_{\mathbf{k}}\}_{\mathbf{k} \in (\mathbb{N}^+)^n}$
of $L^q((0, 1)^n)$ for all $n \ge 1$ and $1 < q < \infty$. -/
def mvHatSquareSchauderBasis :
    (n : ℕ) → [NeZero n] → {q : ℝ≥0∞} → [Fact (1 ≤ q)] →
      (hq : 1 < q) → (hq_top : q ≠ ∞) → SchauderBasis ℝ (Lp ℝ q (mvMeasure n))
  | 0, hn, _, _, _, _ => (hn.out rfl).elim
  | 1, _, q, _, hq, hq_top =>
    schauderBasisMapCLE (hatSchauderBasis q hq hq_top)
      (lpUnitIooEquivMvOne q).toContinuousLinearEquiv
  | d + 2, _, q, _, hq, hq_top =>
    schauderBasisMapCLE
      (schauderBasisProd (dense_lpElemTensorSpan_mvMeasure_unitIoo (d + 1) hq_top)
        (mvHatSquareSchauderBasis (d + 1) hq hq_top) (hatSchauderBasis q hq hq_top))
      (lpProdMvSuccEquiv (d + 1) q).toContinuousLinearEquiv

/-- Base-case identification of `mvHatSquareSchauderBasis 1` via `hatSchauderBasis`. -/
theorem mvHatSquareSchauderBasis_one {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hq_top : q ≠ ∞) :
    mvHatSquareSchauderBasis 1 hq hq_top =
      schauderBasisMapCLE (hatSchauderBasis q hq hq_top)
        (lpUnitIooEquivMvOne q).toContinuousLinearEquiv := by rfl

/-- Basis vectors of `mvHatSquareSchauderBasis n` match `mvHatLp q (mvSquareOrderEquiv n k)`. -/
@[simp] theorem mvHatSquareSchauderBasis_apply :
    (n : ℕ) → [NeZero n] → {q : ℝ≥0∞} → [Fact (1 ≤ q)] →
      (hq : 1 < q) → (hq_top : q ≠ ∞) → (k : ℕ) →
      mvHatSquareSchauderBasis n hq hq_top k = mvHatLp q (mvSquareOrderEquiv n k)
  | 0, hn, _, _, _, _, _ => (hn.out rfl).elim
  | 1, _, q, _, hq, hq_top, k => by
    change schauderBasisMapCLE (hatSchauderBasis q hq hq_top)
        (lpUnitIooEquivMvOne q).toContinuousLinearEquiv k = _
    rw [schauderBasisMapCLE_apply, hatSchauderBasis_apply]
    exact lpUnitIooEquivMvOne_hatDilateLp q k.succPNat
  | d + 2, _, q, _, hq, hq_top, k => by
    change schauderBasisMapCLE
        (schauderBasisProd (dense_lpElemTensorSpan_mvMeasure_unitIoo (d + 1) hq_top)
          (mvHatSquareSchauderBasis (d + 1) hq hq_top) (hatSchauderBasis q hq hq_top))
        (lpProdMvSuccEquiv (d + 1) q).toContinuousLinearEquiv k = _
    rw [schauderBasisMapCLE_apply, schauderBasisProd_apply,
      mvHatSquareSchauderBasis_apply (d + 1) hq hq_top (squareOrderEquiv k).1,
      hatSchauderBasis_apply, mvSquareOrderEquiv_succ_succ_apply]
    exact lpProdMvSuccEquiv_mvHatLp (d + 1) q
      (mvSquareOrderEquiv (d + 1) (squareOrderEquiv k).1) (squareOrderEquiv k).2.succPNat

/-- Schauder-sequence property of `{S_{k}}_{k ∈ (ℕ+)^n}` under `mvSquareOrderEquiv n` in
$L^q((0, 1)^n)$ for $n \ge 1$ and $1 < q < \infty$. -/
theorem isSchauderSeq_mvHatLp_mvSquareOrderEquiv (n : ℕ) [NeZero n] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) (hq_top : q ≠ ∞) :
    IsSchauderSeq ℝ (fun k : ℕ ↦ mvHatLp q (mvSquareOrderEquiv n k)) :=
  funext (mvHatSquareSchauderBasis_apply n hq hq_top) ▸
    SchauderBasis.isSchauderSeq (mvHatSquareSchauderBasis n hq hq_top)

/-- For every dimension $n \ge 1$ and exponent $1 < q < \infty$, the multivariate hat system
$\{S_{\mathbf{k}}\}_{\mathbf{k} \in (\mathbb{N}^+)^n}$ ordered by `mvSquareOrderEquiv` forms a
Schauder basis of $L^q((0, 1)^n)$. -/
theorem cor_mvHat_squareOrder_schauderBasis {n : ℕ} (hn : 1 ≤ n) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : 1 < q) (hq_top : q ≠ ∞) :
    IsSchauderSeq ℝ (fun k : ℕ ↦ mvHatLp q (@mvSquareOrderEquiv n ⟨Nat.ne_of_gt hn⟩ k)) ∧
      ∃ b : SchauderBasis ℝ (Lp ℝ q (mvMeasure n)),
        ⇑b = fun k : ℕ ↦ mvHatLp q (@mvSquareOrderEquiv n ⟨Nat.ne_of_gt hn⟩ k) := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact ⟨isSchauderSeq_mvHatLp_mvSquareOrderEquiv n hq hq_top,
    mvHatSquareSchauderBasis n hq hq_top,
    funext (mvHatSquareSchauderBasis_apply n hq hq_top)⟩

end MultivariateTensorBases

end Papers.arxiv_2511_23179
