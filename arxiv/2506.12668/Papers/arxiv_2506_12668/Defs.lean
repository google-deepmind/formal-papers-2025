module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sibo Zhang, Bruno Clerckx, David Vargas,
"SIC-Free Rate-Splitting Multiple Access: Constellation-Constrained Optimization and Application
to Large-Scale Systems", arXiv:2506.12668 (v2), https://arxiv.org/abs/2506.12668v2.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for SIC-Free Rate-Splitting Multiple Access (`arXiv:2506.12668v2`)

Core mathematical carriers, precoder structures, product constellations, common-rate allocation
feasibility predicates, and optimization objectives for Sibo Zhang, Bruno Clerckx, and David
Vargas, *SIC-Free Rate-Splitting Multiple Access: Constellation-Constrained Optimization and
Application to Large-Scale Systems* (`arXiv:2506.12668v2`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2506_12668.misoInner`, `Papers.arxiv_2506_12668.vecNormSq`: complex MISO
  conjugate-transpose inner product $\mathbf{h}^H \mathbf{p}$ and squared Euclidean norm.
- `Papers.arxiv_2506_12668.RSMAPrecoder`: single-layer downlink RSMA precoding matrix
  $\mathbf{P} = [\mathbf{p}_{\mathrm{c}}, \mathbf{p}_1, \dots, \mathbf{p}_K]$, together with its
  canonical Frobenius-isometric embedding `RSMAPrecoder.toEuclidean` into
  `EuclideanSpace ℂ (Fin nT × Option (Fin K))`, Frobenius norm squared `RSMAPrecoder.frobNormSq`,
  SDMA specialization `RSMAPrecoder.isSDMA`, and transmitted/received signal maps.
- `Papers.arxiv_2506_12668.log2`, `Papers.arxiv_2506_12668.symDiff`,
  `Papers.arxiv_2506_12668.piConstellation`, `Papers.arxiv_2506_12668.privateEffSignal`,
  `Papers.arxiv_2506_12668.jointEffSignal`: base-2 logarithm, pairwise symbol differences,
  multi-user product constellations, and noiseless effective received signals.
- `Papers.arxiv_2506_12668.IsFeasibleCommonAlloc`,
  `Papers.arxiv_2506_12668.IsSubFeasibleCommonAlloc`,
  `Papers.arxiv_2506_12668.singleUserCommonAlloc`, `Papers.arxiv_2506_12668.userRate`,
  `Papers.arxiv_2506_12668.wsrObj`, `Papers.arxiv_2506_12668.reducedWSRObj`,
  `Papers.arxiv_2506_12668.mmfObj`: common-stream rate allocation feasibility and WSR/MMF
  objectives.
- `Papers.arxiv_2506_12668.UserGrouping`, `Papers.arxiv_2506_12668.memberSet`,
  `Papers.arxiv_2506_12668.GroupedRSMAPrecoder`,
  `Papers.arxiv_2506_12668.HasPrivateInterGroupNulling`,
  `Papers.arxiv_2506_12668.HasCommonInterGroupNulling`,
  `Papers.arxiv_2506_12668.TransmissionMode`: large-scale user grouping, grouped RSMA precoders,
  inter-group nulling constraints, and adaptive modulation transmission modes.
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2506_12668

/-! ### Complex MISO Vector Operations and RSMA Precoder -/

section CorePrecoder

variable {nT K : ℕ}

/-- Complex MISO conjugate-transpose inner product $\mathbf{h}^H \mathbf{p} = \sum_i h_i^* p_i$
for vectors in $\mathbb{C}^{n_{\mathrm{T}}}$. -/
def misoInner (h p : Fin nT → ℂ) : ℂ := ∑ i : Fin nT, star (h i) * p i

/-- Definitional unfolding of `misoInner`. -/
theorem misoInner_def (h p : Fin nT → ℂ) :
    misoInner h p = ∑ i : Fin nT, star (h i) * p i := by rfl

@[simp, grind =]
theorem misoInner_zero_right (h : Fin nT → ℂ) : misoInner h 0 = 0 := by simp [misoInner]

@[simp, grind =]
theorem misoInner_zero_left (p : Fin nT → ℂ) : misoInner 0 p = 0 := by simp [misoInner]

/-- Linearity of `misoInner` in its right argument under addition. -/
theorem misoInner_add_right (h p q : Fin nT → ℂ) :
    misoInner h (p + q) = misoInner h p + misoInner h q := by
  simp only [misoInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar-multiplication linearity of `misoInner` in its right argument. -/
theorem misoInner_smul_right (h p : Fin nT → ℂ) (c : ℂ) :
    misoInner h (fun i ↦ p i * c) = misoInner h p * c := by
  simp only [misoInner, Finset.sum_mul, mul_assoc]

/-- Left scalar-multiplication linearity of `misoInner` in its right argument. -/
theorem misoInner_const_mul_right (h p : Fin nT → ℂ) (c : ℂ) :
    misoInner h (fun i ↦ c * p i) = c * misoInner h p := by
  simp only [misoInner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Squared Euclidean norm $\|\mathbf{p}\|^2 = \sum_i |p_i|^2$ of a complex precoding or channel
vector in $\mathbb{C}^{n_{\mathrm{T}}}$. -/
def vecNormSq (p : Fin nT → ℂ) : ℝ := ∑ i : Fin nT, Complex.normSq (p i)

/-- Definitional unfolding of `vecNormSq`. -/
theorem vecNormSq_def (p : Fin nT → ℂ) :
    vecNormSq p = ∑ i : Fin nT, Complex.normSq (p i) := by rfl

@[simp, grind =]
theorem vecNormSq_zero : vecNormSq (0 : Fin nT → ℂ) = 0 := by simp [vecNormSq]

/-- The squared Euclidean norm of any complex vector is non-negative. -/
@[simp]
theorem vecNormSq_nonneg (p : Fin nT → ℂ) : 0 ≤ vecNormSq p :=
  Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (p i)

/-- The squared Euclidean norm of a complex vector vanishes if and only if the vector is zero. -/
@[simp, grind =]
theorem vecNormSq_eq_zero_iff {p : Fin nT → ℂ} : vecNormSq p = 0 ↔ p = 0 := by
  rw [vecNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Complex.normSq_nonneg (p i))]
  simp [funext_iff]

/-- Single-layer downlink RSMA precoding matrix $\mathbf{P} = [\mathbf{p}_{\mathrm{c}},
\mathbf{p}_1, \dots, \mathbf{p}_K]$ for an $n_{\mathrm{T}}$-antenna base station serving $K$
single-antenna users. -/
@[ext]
structure RSMAPrecoder (nT K : ℕ) where
  /-- Common stream precoding vector $\mathbf{p}_{\mathrm{c}} \in \mathbb{C}^{n_{\mathrm{T}}}$. -/
  pc : Fin nT → ℂ
  /-- Private stream precoding vectors $\mathbf{p}_k \in \mathbb{C}^{n_{\mathrm{T}}}$ for each user
  $k \in \{1, \dots, K\}$. -/
  p : Fin K → Fin nT → ℂ

/-- Squared Frobenius norm $\|\mathbf{P}\|_{\mathrm{F}}^2 = \|\mathbf{p}_{\mathrm{c}}\|^2 +
\sum_{k=1}^K \|\mathbf{p}_k\|^2$ of an RSMA precoder. -/
def RSMAPrecoder.frobNormSq (P : RSMAPrecoder nT K) : ℝ :=
  vecNormSq P.pc + ∑ k : Fin K, vecNormSq (P.p k)

/-- Definitional unfolding of `RSMAPrecoder.frobNormSq`. -/
theorem RSMAPrecoder.frobNormSq_def (P : RSMAPrecoder nT K) :
    P.frobNormSq = vecNormSq P.pc + ∑ k : Fin K, vecNormSq (P.p k) := by rfl

/-- The squared Frobenius norm of any RSMA precoder is non-negative. -/
@[simp]
theorem RSMAPrecoder.frobNormSq_nonneg (P : RSMAPrecoder nT K) : 0 ≤ P.frobNormSq :=
  add_nonneg (vecNormSq_nonneg P.pc) (Finset.sum_nonneg fun k _ ↦ vecNormSq_nonneg (P.p k))

/-- Canonical embedding of an `RSMAPrecoder nT K` into the Frobenius Euclidean space
`EuclideanSpace ℂ (Fin nT × Option (Fin K))`, indexing the common stream by `none` and private
stream $k$ by `some k`. -/
noncomputable def RSMAPrecoder.toEuclidean (P : RSMAPrecoder nT K) :
    EuclideanSpace ℂ (Fin nT × Option (Fin K)) :=
  (EuclideanSpace.equiv (Fin nT × Option (Fin K)) ℂ).symm fun idx ↦
    match idx.2 with
    | none => P.pc idx.1
    | some k => P.p k idx.1

/-- Inverse of `RSMAPrecoder.toEuclidean`, recovering an `RSMAPrecoder nT K` from an element of
`EuclideanSpace ℂ (Fin nT × Option (Fin K))`. -/
def RSMAPrecoder.ofEuclidean (x : EuclideanSpace ℂ (Fin nT × Option (Fin K))) :
    RSMAPrecoder nT K where
  pc i := x (i, none)
  p k i := x (i, some k)

@[simp, grind =]
theorem RSMAPrecoder.toEuclidean_apply_none (P : RSMAPrecoder nT K) (i : Fin nT) :
    P.toEuclidean (i, none) = P.pc i := by rfl

@[simp, grind =]
theorem RSMAPrecoder.toEuclidean_apply_some (P : RSMAPrecoder nT K) (i : Fin nT) (k : Fin K) :
    P.toEuclidean (i, some k) = P.p k i := by rfl

@[simp, grind =]
theorem RSMAPrecoder.ofEuclidean_pc (x : EuclideanSpace ℂ (Fin nT × Option (Fin K))) (i : Fin nT) :
    (RSMAPrecoder.ofEuclidean x).pc i = x (i, none) := by rfl

@[simp, grind =]
theorem RSMAPrecoder.ofEuclidean_p (x : EuclideanSpace ℂ (Fin nT × Option (Fin K)))
    (k : Fin K) (i : Fin nT) :
    (RSMAPrecoder.ofEuclidean x).p k i = x (i, some k) := by rfl

@[simp]
theorem RSMAPrecoder.ofEuclidean_toEuclidean (P : RSMAPrecoder nT K) :
    RSMAPrecoder.ofEuclidean P.toEuclidean = P := by
  ext <;> rfl

@[simp]
theorem RSMAPrecoder.toEuclidean_ofEuclidean (x : EuclideanSpace ℂ (Fin nT × Option (Fin K))) :
    (RSMAPrecoder.ofEuclidean x).toEuclidean = x := by
  ext ⟨i, o⟩
  cases o <;> rfl

/-- The squared Euclidean norm of `P.toEuclidean` equals `P.frobNormSq`. -/
theorem RSMAPrecoder.norm_toEuclidean_sq (P : RSMAPrecoder nT K) :
    ‖P.toEuclidean‖ ^ 2 = P.frobNormSq := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [← Complex.normSq_eq_norm_sq]
  rw [Fintype.sum_prod_type, RSMAPrecoder.frobNormSq_def, vecNormSq_def]
  simp_rw [Fintype.sum_option, RSMAPrecoder.toEuclidean_apply_none,
    RSMAPrecoder.toEuclidean_apply_some, Finset.sum_add_distrib, vecNormSq_def]
  congr 1
  exact Finset.sum_comm

/-- The squared Frobenius norm of `ofEuclidean x` equals `‖x‖ ^ 2`. -/
@[simp]
theorem RSMAPrecoder.frobNormSq_ofEuclidean (x : EuclideanSpace ℂ (Fin nT × Option (Fin K))) :
    (RSMAPrecoder.ofEuclidean x).frobNormSq = ‖x‖ ^ 2 := by
  rw [← RSMAPrecoder.norm_toEuclidean_sq, RSMAPrecoder.toEuclidean_ofEuclidean]

/-- Spatial Division Multiple Access (SDMA) specialization predicate: an RSMA precoder reduces to
SDMA when no power is allocated to the common stream ($\|\mathbf{p}_{\mathrm{c}}\|^2 = 0$). -/
def RSMAPrecoder.isSDMA (P : RSMAPrecoder nT K) : Prop := vecNormSq P.pc = 0

/-- Definitional unfolding of `RSMAPrecoder.isSDMA`. -/
theorem RSMAPrecoder.isSDMA_def (P : RSMAPrecoder nT K) :
    P.isSDMA = (vecNormSq P.pc = 0) := by rfl

/-- An RSMA precoder is an SDMA precoder if and only if its common stream precoding vector is
identically zero. -/
@[simp, grind =]
theorem RSMAPrecoder.isSDMA_iff {P : RSMAPrecoder nT K} : P.isSDMA ↔ P.pc = 0 := by
  rw [RSMAPrecoder.isSDMA_def, vecNormSq_eq_zero_iff]

/-- Transmitted baseband signal vector $\mathbf{x} = \mathbf{P}\mathbf{s} =
\mathbf{p}_{\mathrm{c}} s_{\mathrm{c}} + \sum_{a=1}^K \mathbf{p}_a s_a \in
\mathbb{C}^{n_{\mathrm{T}}}$. -/
def RSMAPrecoder.txSignal (P : RSMAPrecoder nT K) (sc : ℂ) (s : Fin K → ℂ) : Fin nT → ℂ :=
  fun i ↦ P.pc i * sc + ∑ a : Fin K, P.p a i * s a

/-- Definitional unfolding of `RSMAPrecoder.txSignal`. -/
theorem RSMAPrecoder.txSignal_def (P : RSMAPrecoder nT K) (sc : ℂ) (s : Fin K → ℂ) :
    P.txSignal sc s = fun i ↦ P.pc i * sc + ∑ a : Fin K, P.p a i * s a := by rfl

@[simp, grind =]
theorem RSMAPrecoder.txSignal_apply (P : RSMAPrecoder nT K) (sc : ℂ) (s : Fin K → ℂ) (i : Fin nT) :
    P.txSignal sc s i = P.pc i * sc + ∑ a : Fin K, P.p a i * s a := by rfl

/-- Received scalar baseband signal $y_k = \mathbf{h}_k^H \mathbf{x} + n_k$ at user $k$. -/
def RSMAPrecoder.rxSignal (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) (sc : ℂ)
    (s : Fin K → ℂ) (n : Fin K → ℂ) (k : Fin K) : ℂ :=
  misoInner (h k) (P.txSignal sc s) + n k

/-- Definitional unfolding of `RSMAPrecoder.rxSignal`. -/
theorem RSMAPrecoder.rxSignal_def (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) (sc : ℂ)
    (s : Fin K → ℂ) (n : Fin K → ℂ) (k : Fin K) :
    P.rxSignal h sc s n k = misoInner (h k) (P.txSignal sc s) + n k := by rfl

/-- Post-SIC received signal $y_k - \mathbf{h}_k^H \mathbf{p}_{\mathrm{c}} s_{\mathrm{c}}$ at user
$k$ after perfect decoding, re-encoding, and cancellation $\hat{s}_{\mathrm{c}} = s_{\mathrm{c}}$
of the common stream. -/
def RSMAPrecoder.rxSignalAfterSIC (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) (sc : ℂ)
    (s : Fin K → ℂ) (n : Fin K → ℂ) (k : Fin K) : ℂ :=
  P.rxSignal h sc s n k - misoInner (h k) P.pc * sc

/-- Definitional unfolding of `RSMAPrecoder.rxSignalAfterSIC`. -/
theorem RSMAPrecoder.rxSignalAfterSIC_def (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (sc : ℂ) (s : Fin K → ℂ) (n : Fin K → ℂ) (k : Fin K) :
    P.rxSignalAfterSIC h sc s n k = P.rxSignal h sc s n k - misoInner (h k) P.pc * sc := by rfl

end CorePrecoder

/-! ### Logarithm, Symbol Differences, and Product Constellations -/

section Constellations

/-- Base-2 real logarithm $\log_2 x = \frac{\ln x}{\ln 2}$. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

/-- Definitional unfolding of `log2`. -/
theorem log2_def (x : ℝ) : log2 x = Real.log x / Real.log 2 := by rfl

/-- Bridge expressing `log2` as `Real.logb 2`. -/
theorem log2_eq_logb (x : ℝ) : log2 x = Real.logb 2 x := by rw [log2_def, Real.logb]

@[simp, grind =]
theorem log2_one : log2 1 = 0 := by simp [log2]

@[simp, grind =]
theorem log2_zero : log2 0 = 0 := by simp [log2]

/-- Base-2 logarithm of a product of non-zero reals. -/
theorem log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : log2 (x * y) = log2 x + log2 y := by
  rw [log2_def, log2_def, log2_def, Real.log_mul hx hy, add_div]

/-- Base-2 logarithm of a quotient of non-zero reals. -/
theorem log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : log2 (x / y) = log2 x - log2 y := by
  rw [log2_def, log2_def, log2_def, Real.log_div hx hy, sub_div]

/-- Monotonicity of `log2` on positive reals. -/
theorem log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  rw [log2_def, log2_def]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_nonneg (by norm_num))

/-- Strict monotonicity of `log2` on positive reals. -/
theorem log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y := by
  rw [log2_def, log2_def]
  exact div_lt_div_of_pos_right (Real.log_lt_log hx hxy) (Real.log_pos (by norm_num))

/-- Non-negativity of `log2 x` for $x \ge 1$. -/
theorem log2_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ log2 x := by
  rw [← log2_one]; exact log2_le_log2 zero_lt_one hx

/-- Pairwise constellation symbol difference $\mathbf{d}_{m,l}(\mathcal{X}) = \mathbf{s}_m -
\mathbf{s}_l$. -/
def symDiff {α : Type*} [Sub α] (sm sl : α) : α := sm - sl

/-- Definitional unfolding of `symDiff`. -/
theorem symDiff_def {α : Type*} [Sub α] (sm sl : α) : symDiff sm sl = sm - sl := by rfl

@[simp, grind =]
theorem symDiff_apply {α : Type*} [Sub α] (sm sl : α) : symDiff sm sl = sm - sl := by rfl

/-- The symbol difference of any constellation point with itself vanishes. -/
theorem symDiff_self {α : Type*} [AddGroup α] (s : α) : symDiff s s = 0 := sub_self s

variable {nT K : ℕ}

/-- Product constellation $\mathcal{X}_{\mathcal{M}} = \prod_{a \in \mathcal{M}} \mathcal{X}_{a}$
over a subset of users `M : Finset (Fin K)`, represented canonically as functions `Fin K → ℂ`
supported on `M` (taking value `0` outside `M`). -/
def piConstellation (M : Finset (Fin K)) (Xp : Fin K → Finset ℂ) : Finset (Fin K → ℂ) :=
  Fintype.piFinset (fun a ↦ if a ∈ M then Xp a else {0})

/-- Definitional unfolding of `piConstellation`. -/
theorem piConstellation_def (M : Finset (Fin K)) (Xp : Fin K → Finset ℂ) :
    piConstellation M Xp = Fintype.piFinset (fun a ↦ if a ∈ M then Xp a else {0}) := by rfl

@[simp, grind =]
theorem mem_piConstellation {M : Finset (Fin K)} {Xp : Fin K → Finset ℂ} {s : Fin K → ℂ} :
    s ∈ piConstellation M Xp ↔ ∀ a : Fin K, if a ∈ M then s a ∈ Xp a else s a = 0 := by
  rw [piConstellation_def, Fintype.mem_piFinset]
  refine forall_congr' fun a ↦ ?_; split_ifs <;> simp

/-- Cardinality of the private product constellation $\mathcal{X}_{\mathcal{M}}$ equals
$\prod_{a \in \mathcal{M}} |\mathcal{X}_a|$. -/
@[simp, grind =]
theorem card_piConstellation (M : Finset (Fin K)) (Xp : Fin K → Finset ℂ) :
    (piConstellation M Xp).card = ∏ a ∈ M, (Xp a).card := by
  rw [piConstellation_def, Fintype.card_piFinset]
  calc (∏ a : Fin K, (if a ∈ M then Xp a else {0}).card)
      = ∏ a : Fin K, (if a ∈ M then (Xp a).card else 1) :=
        Finset.prod_congr rfl fun a _ ↦ by split_ifs <;> simp
    _ = ∏ a ∈ M, (Xp a).card := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a ↦ a ∈ M)]
        have h1 : Finset.univ.filter (fun a ↦ a ∈ M) = M := by ext a; simp
        have h2 : (∏ x ∈ Finset.univ.filter (fun a ↦ ¬a ∈ M),
            if x ∈ M then (Xp x).card else 1) = 1 :=
          Finset.prod_eq_one fun x hx ↦ by rw [Finset.mem_filter] at hx; simp [hx.2]
        rw [h2, mul_one, h1]; exact Finset.prod_congr rfl fun x hx ↦ by simp [hx]

/-- If each private constellation `Xp a` is non-empty for $a \in M$, then `piConstellation M Xp`
is non-empty. -/
theorem piConstellation_nonempty (M : Finset (Fin K)) {Xp : Fin K → Finset ℂ}
    (hXp : ∀ a ∈ M, (Xp a).Nonempty) : (piConstellation M Xp).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hcard := congrArg Finset.card hemp
  rw [card_piConstellation, Finset.card_empty, Finset.prod_eq_zero_iff] at hcard
  rcases hcard with ⟨a, haM, hzero⟩
  exact (hXp a haM).card_ne_zero hzero

/-- Effective noiseless private-stream sum signal $\sum_{a \in \mathcal{M}} \mathbf{h}_k^H
\mathbf{p}_a s_a$ observed at user $k$ from subset `M`. -/
def privateEffSignal (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) (M : Finset (Fin K))
    (k : Fin K) (s : Fin K → ℂ) : ℂ := ∑ a ∈ M, misoInner (h k) (P.p a) * s a

/-- Definitional unfolding of `privateEffSignal`. -/
theorem privateEffSignal_def (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (M : Finset (Fin K)) (k : Fin K) (s : Fin K → ℂ) :
    privateEffSignal P h M k s = ∑ a ∈ M, misoInner (h k) (P.p a) * s a := by rfl

@[simp, grind =]
theorem privateEffSignal_apply (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (M : Finset (Fin K)) (k : Fin K) (s : Fin K → ℂ) :
    privateEffSignal P h M k s = ∑ a ∈ M, misoInner (h k) (P.p a) * s a := by rfl

/-- Effective noiseless joint common-and-private signal $\mathbf{h}_k^H \mathbf{p}_{\mathrm{c}}
s_{\mathrm{c}} + \sum_{a \in \mathcal{M}} \mathbf{h}_k^H \mathbf{p}_a s_a$ observed at user $k$. -/
def jointEffSignal (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ) (M : Finset (Fin K))
    (k : Fin K) (x : ℂ × (Fin K → ℂ)) : ℂ :=
  misoInner (h k) P.pc * x.1 + privateEffSignal P h M k x.2

/-- Definitional unfolding of `jointEffSignal`. -/
theorem jointEffSignal_def (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (M : Finset (Fin K)) (k : Fin K) (x : ℂ × (Fin K → ℂ)) :
    jointEffSignal P h M k x = misoInner (h k) P.pc * x.1 + privateEffSignal P h M k x.2 := by rfl

@[simp, grind =]
theorem jointEffSignal_apply (P : RSMAPrecoder nT K) (h : Fin K → Fin nT → ℂ)
    (M : Finset (Fin K)) (k : Fin K) (x : ℂ × (Fin K → ℂ)) :
    jointEffSignal P h M k x = misoInner (h k) P.pc * x.1 + privateEffSignal P h M k x.2 := by rfl

end Constellations

/-! ### Common Stream Rate Allocation and WSR / MMF Objectives -/

section RateAllocation

variable {K : ℕ}

/-- Total achievable rate $R_k = C_k + R_{\mathrm{p}, k}$ experienced by user $k$, combining its
allocated share $C_k$ of the common stream rate and its private stream rate $R_{\mathrm{p}, k}$. -/
def userRate (c : Fin K → ℝ) (Rp : Fin K → ℝ) (k : Fin K) : ℝ := c k + Rp k

/-- Definitional unfolding of `userRate`. -/
theorem userRate_def (c : Fin K → ℝ) (Rp : Fin K → ℝ) (k : Fin K) :
    userRate c Rp k = c k + Rp k := by rfl

@[simp, grind =]
theorem userRate_apply (c : Fin K → ℝ) (Rp : Fin K → ℝ) (k : Fin K) :
    userRate c Rp k = c k + Rp k := by rfl

/-- A common stream rate allocation vector `c : Fin K → ℝ` is feasible for achievable common rate
`Rc` if every user's allocated common rate is non-negative (`c k ≥ 0`) and the allocations sum to
`Rc` (`∑ k, c k = Rc`). -/
def IsFeasibleCommonAlloc (Rc : ℝ) (c : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ c k) ∧ ∑ k : Fin K, c k = Rc

theorem isFeasibleCommonAlloc_def (Rc : ℝ) (c : Fin K → ℝ) :
    IsFeasibleCommonAlloc Rc c = ((∀ k : Fin K, 0 ≤ c k) ∧ ∑ k : Fin K, c k = Rc) := by rfl

@[simp, grind =]
theorem isFeasibleCommonAlloc_iff {Rc : ℝ} {c : Fin K → ℝ} :
    IsFeasibleCommonAlloc Rc c ↔ (∀ k : Fin K, 0 ≤ c k) ∧ ∑ k : Fin K, c k = Rc := by rfl

/-- Every component of a feasible common rate allocation is non-negative. -/
theorem IsFeasibleCommonAlloc.nonneg {Rc : ℝ} {c : Fin K → ℝ}
    (hc : IsFeasibleCommonAlloc Rc c) (k : Fin K) : 0 ≤ c k := hc.1 k

/-- The components of a feasible common rate allocation sum to `Rc`. -/
theorem IsFeasibleCommonAlloc.sum_eq {Rc : ℝ} {c : Fin K → ℝ}
    (hc : IsFeasibleCommonAlloc Rc c) : ∑ k : Fin K, c k = Rc := hc.2

/-- If a feasible common rate allocation exists for `Rc`, then `0 ≤ Rc`. -/
theorem IsFeasibleCommonAlloc.rate_nonneg {Rc : ℝ} {c : Fin K → ℝ}
    (hc : IsFeasibleCommonAlloc Rc c) : 0 ≤ Rc := by
  rw [← hc.2]
  exact Finset.sum_nonneg fun k _ ↦ hc.1 k

/-- Every component of a feasible common rate allocation is bounded above by `Rc`. -/
theorem IsFeasibleCommonAlloc.le_rate {Rc : ℝ} {c : Fin K → ℝ}
    (hc : IsFeasibleCommonAlloc Rc c) (k : Fin K) : c k ≤ Rc := by
  rw [← hc.2]
  exact Finset.single_le_sum (fun j _ ↦ hc.1 j) (Finset.mem_univ k)

/-- A common stream rate allocation vector `c : Fin K → ℝ` is sub-feasible for achievable common
rate `Rc` if every component is non-negative (`c k ≥ 0`) and the sum of components does not exceed
`Rc` (`∑ k, c k ≤ Rc`). -/
def IsSubFeasibleCommonAlloc (Rc : ℝ) (c : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, 0 ≤ c k) ∧ ∑ k : Fin K, c k ≤ Rc

theorem isSubFeasibleCommonAlloc_def (Rc : ℝ) (c : Fin K → ℝ) :
    IsSubFeasibleCommonAlloc Rc c = ((∀ k : Fin K, 0 ≤ c k) ∧ ∑ k : Fin K, c k ≤ Rc) := by rfl

@[simp, grind =]
theorem isSubFeasibleCommonAlloc_iff {Rc : ℝ} {c : Fin K → ℝ} :
    IsSubFeasibleCommonAlloc Rc c ↔ (∀ k : Fin K, 0 ≤ c k) ∧ ∑ k : Fin K, c k ≤ Rc := by rfl

/-- Every feasible common rate allocation is sub-feasible. -/
theorem IsFeasibleCommonAlloc.isSubFeasibleCommonAlloc {Rc : ℝ} {c : Fin K → ℝ}
    (hc : IsFeasibleCommonAlloc Rc c) : IsSubFeasibleCommonAlloc Rc c :=
  ⟨hc.1, le_of_eq hc.2⟩

/-- Point-mass (single-user) common stream rate allocation assigning the entire common rate `Rc`
to user `i` and `0` to all other users `k ≠ i`. -/
def singleUserCommonAlloc (Rc : ℝ) (i : Fin K) : Fin K → ℝ :=
  fun k ↦ if k = i then Rc else 0

theorem singleUserCommonAlloc_def (Rc : ℝ) (i : Fin K) :
    singleUserCommonAlloc Rc i = fun k ↦ if k = i then Rc else 0 := by rfl

@[grind =]
theorem singleUserCommonAlloc_apply (Rc : ℝ) (i k : Fin K) :
    singleUserCommonAlloc Rc i k = if k = i then Rc else 0 := by rfl

@[simp, grind =]
theorem singleUserCommonAlloc_apply_self (Rc : ℝ) (i : Fin K) :
    singleUserCommonAlloc Rc i i = Rc := by simp [singleUserCommonAlloc]

@[simp, grind =]
theorem singleUserCommonAlloc_apply_ne (Rc : ℝ) {i k : Fin K} (h : k ≠ i) :
    singleUserCommonAlloc Rc i k = 0 := by simp [singleUserCommonAlloc, h]

@[simp]
theorem sum_singleUserCommonAlloc (Rc : ℝ) (i : Fin K) :
    ∑ k : Fin K, singleUserCommonAlloc Rc i k = Rc := by simp [singleUserCommonAlloc]

/-- Every component of `singleUserCommonAlloc Rc i` is non-negative when `0 ≤ Rc`. -/
theorem singleUserCommonAlloc_nonneg {Rc : ℝ} (hRc : 0 ≤ Rc) (i k : Fin K) :
    0 ≤ singleUserCommonAlloc Rc i k := by
  rw [singleUserCommonAlloc_apply]
  split_ifs
  · exact hRc
  · exact le_rfl

/-- Allocating the entire common stream rate `Rc` to a single user `i` is feasible whenever
`0 ≤ Rc`. -/
theorem isFeasibleCommonAlloc_singleUserCommonAlloc {Rc : ℝ} (hRc : 0 ≤ Rc) (i : Fin K) :
    IsFeasibleCommonAlloc Rc (singleUserCommonAlloc Rc i) :=
  ⟨singleUserCommonAlloc_nonneg hRc i, sum_singleUserCommonAlloc Rc i⟩

/-- Allocating the entire common stream rate `Rc` to a single user `i` is sub-feasible whenever
`0 ≤ Rc`. -/
theorem isSubFeasibleCommonAlloc_singleUserCommonAlloc {Rc : ℝ} (hRc : 0 ≤ Rc) (i : Fin K) :
    IsSubFeasibleCommonAlloc Rc (singleUserCommonAlloc Rc i) :=
  (isFeasibleCommonAlloc_singleUserCommonAlloc hRc i).isSubFeasibleCommonAlloc

/-- Weighted sum-rate (WSR) objective $\sum_{k=1}^K u_k (C_k + R_{\mathrm{p}, k})$ with user weights
`u`, private rates `Rp`, and common stream rate allocation `c`. -/
def wsrObj (u Rp c : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, u k * (c k + Rp k)

theorem wsrObj_def (u Rp c : Fin K → ℝ) :
    wsrObj u Rp c = ∑ k : Fin K, u k * (c k + Rp k) := by rfl

/-- Decomposition of the weighted sum-rate into the weighted common rate sum plus the weighted
private rate sum. -/
theorem wsrObj_eq_add (u Rp c : Fin K → ℝ) :
    wsrObj u Rp c = (∑ k : Fin K, u k * c k) + ∑ k : Fin K, u k * Rp k := by
  simp_rw [wsrObj, mul_add, Finset.sum_add_distrib]

@[simp]
theorem sum_mul_singleUserCommonAlloc (u : Fin K → ℝ) (Rc : ℝ) (i : Fin K) :
    ∑ k : Fin K, u k * singleUserCommonAlloc Rc i k = u i * Rc := by
  simp [singleUserCommonAlloc]

/-- Reduced weighted sum-rate objective $u_i R_{\mathrm{c}} + \sum_{k=1}^K u_k R_{\mathrm{p}, k}$
obtained after assigning the entire common stream rate `Rc` to a maximum-weight user `i`. -/
def reducedWSRObj (u : Fin K → ℝ) (i : Fin K) (Rc : ℝ) (Rp : Fin K → ℝ) : ℝ :=
  u i * Rc + ∑ k : Fin K, u k * Rp k

theorem reducedWSRObj_def (u : Fin K → ℝ) (i : Fin K) (Rc : ℝ) (Rp : Fin K → ℝ) :
    reducedWSRObj u i Rc Rp = u i * Rc + ∑ k : Fin K, u k * Rp k := by rfl

@[simp, grind =]
theorem wsrObj_singleUserCommonAlloc (u Rp : Fin K → ℝ) (Rc : ℝ) (i : Fin K) :
    wsrObj u Rp (singleUserCommonAlloc Rc i) = reducedWSRObj u i Rc Rp := by
  rw [wsrObj_eq_add, sum_mul_singleUserCommonAlloc, reducedWSRObj]

/-- Max-Min Fairness (MMF) objective $\min_{k \in \mathcal{K}} (C_k + R_{\mathrm{p}, k})$ for a
nonempty set of users `[NeZero K]`. -/
def mmfObj [NeZero K] (Rp c : Fin K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun k ↦ c k + Rp k)

theorem mmfObj_def [NeZero K] (Rp c : Fin K → ℝ) :
    mmfObj Rp c = Finset.univ.inf' Finset.univ_nonempty (fun k ↦ c k + Rp k) := by rfl

/-- The MMF objective is at most every user's total rate `c k + Rp k`. -/
theorem mmfObj_le [NeZero K] (Rp c : Fin K → ℝ) (k : Fin K) :
    mmfObj Rp c ≤ c k + Rp k :=
  Finset.inf'_le (fun j ↦ c j + Rp j) (Finset.mem_univ k)

@[simp, grind =]
theorem le_mmfObj_iff [NeZero K] {Rp c : Fin K → ℝ} {η : ℝ} :
    η ≤ mmfObj Rp c ↔ ∀ k : Fin K, η ≤ c k + Rp k := by
  simp [mmfObj]

@[simp, grind =]
theorem mmfObj_lt_iff [NeZero K] {Rp c : Fin K → ℝ} {η : ℝ} :
    mmfObj Rp c < η ↔ ∃ k : Fin K, c k + Rp k < η := by
  simp [mmfObj]

/-- There exists a bottleneck user `k` whose total rate `c k + Rp k` equals `mmfObj Rp c`. -/
theorem exists_eq_mmfObj [NeZero K] (Rp c : Fin K → ℝ) :
    ∃ k : Fin K, c k + Rp k = mmfObj Rp c := by
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k : Fin K ↦ c k + Rp k) with
    ⟨k, _, hk⟩
  exact ⟨k, hk.symm⟩

end RateAllocation

/-! ### Large-Scale Grouping and Adaptive Modulation Structures -/

section LargeScaleDefs

/-- A user grouping $\mathcal{G} = \{\mathcal{K}_1, \dots, \mathcal{K}_G\}$ partitioning `K`
co-scheduled users into `G` disjoint groups via their group index assignment. -/
@[ext]
structure UserGrouping (K G : ℕ) where
  /-- Group assignment mapping each user $k \in \mathcal{K}$ to its group index $g$. -/
  groupOf : Fin K → Fin G

/-- The finite set $\mathcal{K}_g = \{k \in \mathcal{K} \mid \mathrm{grp}(k) = g\}$ of users
assigned to group $g$. -/
def memberSet {K G : ℕ} (grp : Fin K → Fin G) (g : Fin G) : Finset (Fin K) :=
  Finset.univ.filter (fun k ↦ grp k = g)

/-- Definitional expansion of `memberSet`. -/
theorem memberSet_def {K G : ℕ} (grp : Fin K → Fin G) (g : Fin G) :
    memberSet grp g = Finset.univ.filter (fun k ↦ grp k = g) := by rfl

@[simp, grind =]
theorem mem_memberSet {K G : ℕ} (grp : Fin K → Fin G) (g : Fin G) (k : Fin K) :
    k ∈ memberSet grp g ↔ grp k = g := by simp [memberSet]

/-- Distinct user groups $\mathcal{K}_{g_1}$ and $\mathcal{K}_{g_2}$ are disjoint. -/
theorem disjoint_memberSet {K G : ℕ} {grp : Fin K → Fin G} {g₁ g₂ : Fin G} (h : g₁ ≠ g₂) :
    Disjoint (memberSet grp g₁) (memberSet grp g₂) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  rw [mem_memberSet] at hk₁ hk₂
  exact h (hk₁.symm.trans hk₂)

/-- The union of all user groups $\mathcal{K}_g$ covers the entire user set $\mathcal{K}$. -/
@[simp]
theorem biUnion_memberSet {K G : ℕ} (grp : Fin K → Fin G) :
    Finset.univ.biUnion (memberSet grp) = Finset.univ := by
  ext k; simp

/-- Summing a function over all users decomposes into summing over groups and intra-group
members. -/
theorem sum_biUnion_memberSet {K G : ℕ} {β : Type*} [AddCommMonoid β]
    (grp : Fin K → Fin G) (f : Fin K → β) :
    (∑ g : Fin G, ∑ k ∈ memberSet grp g, f k) = ∑ k : Fin K, f k := by
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin G)) : Set (Fin G)) (memberSet grp) := by
    intro g₁ _ g₂ _ hne
    exact disjoint_memberSet hne
  rw [← Finset.sum_biUnion hdisj, biUnion_memberSet]

/-- Precoding matrix $\mathbf{P} = [\mathbf{p}_{\mathcal{K}_1}, \dots, \mathbf{p}_{\mathcal{K}_G},
\mathbf{p}_1, \dots, \mathbf{p}_K]$ for grouped RSMA with $G$ group-common streams and $K$ private
streams on an $n_{\mathrm{T}}$-antenna transmitter. -/
@[ext]
structure GroupedRSMAPrecoder (nT K G : ℕ) where
  /-- Common stream precoder $\mathbf{p}_{\mathcal{K}_g} \in \mathbb{C}^{n_{\mathrm{T}}}$ for group
  $g$. -/
  pGroup : Fin G → Fin nT → ℂ
  /-- Private stream precoder $\mathbf{p}_k \in \mathbb{C}^{n_{\mathrm{T}}}$ for user $k$. -/
  pPriv : Fin K → Fin nT → ℂ

/-- Squared Frobenius norm $\|\mathbf{P}\|_{\mathrm{F}}^2 =
\sum_{g=1}^G \|\mathbf{p}_{\mathcal{K}_g}\|^2 + \sum_{k=1}^K \|\mathbf{p}_k\|^2$ of a grouped RSMA
precoder. -/
def GroupedRSMAPrecoder.frobNormSq {nT K G : ℕ} (P : GroupedRSMAPrecoder nT K G) : ℝ :=
  (∑ g : Fin G, vecNormSq (P.pGroup g)) + ∑ k : Fin K, vecNormSq (P.pPriv k)

/-- Definitional expansion of `GroupedRSMAPrecoder.frobNormSq`. -/
theorem GroupedRSMAPrecoder.frobNormSq_def {nT K G : ℕ} (P : GroupedRSMAPrecoder nT K G) :
    P.frobNormSq = (∑ g : Fin G, vecNormSq (P.pGroup g)) + ∑ k : Fin K, vecNormSq (P.pPriv k) := by
  rfl

/-- The squared Frobenius norm of a grouped RSMA precoder is nonnegative. -/
theorem GroupedRSMAPrecoder.frobNormSq_nonneg {nT K G : ℕ} (P : GroupedRSMAPrecoder nT K G) :
    0 ≤ P.frobNormSq :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ vecNormSq_nonneg _)

/-- Private-stream inter-group interference nulling constraint: for any users $m$ and $k$ belonging
to distinct groups ($\mathrm{grp}(m) \neq \mathrm{grp}(k)$), $\mathbf{h}_m^H \mathbf{p}_k = 0$. -/
def HasPrivateInterGroupNulling {nT K G : ℕ} (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (P : GroupedRSMAPrecoder nT K G) : Prop :=
  ∀ m k : Fin K, grp m ≠ grp k → misoInner (h m) (P.pPriv k) = 0

/-- Definitional expansion of `HasPrivateInterGroupNulling`. -/
theorem hasPrivateInterGroupNulling_def {nT K G : ℕ} (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (P : GroupedRSMAPrecoder nT K G) :
    HasPrivateInterGroupNulling grp h P ↔
      ∀ m k : Fin K, grp m ≠ grp k → misoInner (h m) (P.pPriv k) = 0 :=
  Iff.rfl

/-- Equivalence between complex inner-product nulling $\mathbf{h}_m^H \mathbf{p}_k = 0$ and
squared-magnitude nulling $|\mathbf{h}_m^H \mathbf{p}_k|^2 = 0$ for out-of-group private streams. -/
theorem hasPrivateInterGroupNulling_iff_normSq_eq_zero {nT K G : ℕ} (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (P : GroupedRSMAPrecoder nT K G) :
    HasPrivateInterGroupNulling grp h P ↔
      ∀ m k : Fin K, grp m ≠ grp k → Complex.normSq (misoInner (h m) (P.pPriv k)) = 0 := by
  simp [HasPrivateInterGroupNulling]

/-- Common-stream inter-group interference nulling constraint: for any user $m$ outside group $g$
($\mathrm{grp}(m) \neq g$), $\mathbf{h}_m^H \mathbf{p}_{\mathcal{K}_g} = 0$. -/
def HasCommonInterGroupNulling {nT K G : ℕ} (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (P : GroupedRSMAPrecoder nT K G) : Prop :=
  ∀ (m : Fin K) (g : Fin G), grp m ≠ g → misoInner (h m) (P.pGroup g) = 0

/-- Definitional expansion of `HasCommonInterGroupNulling`. -/
theorem hasCommonInterGroupNulling_def {nT K G : ℕ} (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (P : GroupedRSMAPrecoder nT K G) :
    HasCommonInterGroupNulling grp h P ↔
      ∀ (m : Fin K) (g : Fin G), grp m ≠ g → misoInner (h m) (P.pGroup g) = 0 :=
  Iff.rfl

/-- Equivalence between complex inner-product nulling
$\mathbf{h}_m^H \mathbf{p}_{\mathcal{K}_g} = 0$ and squared-magnitude nulling
$|\mathbf{h}_m^H \mathbf{p}_{\mathcal{K}_g}|^2 = 0$ for out-of-group common streams. -/
theorem hasCommonInterGroupNulling_iff_normSq_eq_zero {nT K G : ℕ} (grp : Fin K → Fin G)
    (h : Fin K → Fin nT → ℂ) (P : GroupedRSMAPrecoder nT K G) :
    HasCommonInterGroupNulling grp h P ↔
      ∀ (m : Fin K) (g : Fin G), grp m ≠ g → Complex.normSq (misoInner (h m) (P.pGroup g)) = 0 := by
  simp [HasCommonInterGroupNulling]

/-- A transmission mode specifying the bits per symbol (constellation order $\log_2 |\mathcal{X}|$)
of the common stream (`0` when the common stream is disabled, i.e., SDMA) and of each user's
private stream (`0` when private streams are disabled). -/
@[ext]
structure TransmissionMode where
  /-- Bits per symbol $\log_2 |\mathcal{X}_{\mathrm{c}}|$ of the common stream (`0` for `-`). -/
  commonBits : ℕ
  /-- Bits per symbol $\log_2 |\mathcal{X}_{\mathrm{p}, k}|$ of each private stream
  (`0` for `-`). -/
  privateBits : ℕ
  deriving DecidableEq, Repr

/-- Maximum achievable sum rate $R_{\max} = \log_2 |\mathcal{X}_{\mathrm{c}}| +
K \log_2 |\mathcal{X}_{\mathrm{p}}|$ (in bits per channel use) of a transmission mode serving `K`
users. -/
def TransmissionMode.maxRate (K : ℕ) (m : TransmissionMode) : ℕ :=
  m.commonBits + K * m.privateBits

/-- Definitional expansion of `TransmissionMode.maxRate`. -/
@[simp, grind =]
theorem TransmissionMode.maxRate_def (K : ℕ) (m : TransmissionMode) :
    m.maxRate K = m.commonBits + K * m.privateBits := by rfl

/-- A transmission mode corresponds to Spatial Division Multiple Access (SDMA) when its common
stream carries zero bits (`commonBits = 0`). -/
def TransmissionMode.isSDMA (m : TransmissionMode) : Prop :=
  m.commonBits = 0

/-- Definitional expansion of `TransmissionMode.isSDMA`. -/
@[simp, grind =]
theorem TransmissionMode.isSDMA_iff (m : TransmissionMode) :
    m.isSDMA ↔ m.commonBits = 0 :=
  Iff.rfl

end LargeScaleDefs

end Papers.arxiv_2506_12668

end
