module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pio Ong, Haejoon Lee, Tamas G. Molnar,
   Dimitra Panagou, Aaron D. Ames, "Combinatorial Control Barrier Functions: Nested Boolean and
   p-choose-r Compositions of Safety Constraints", arXiv:2509.10716 (v2),
   https://arxiv.org/abs/2509.10716, DOI: https://doi.org/10.1109/LCSYS.2025.3640191. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.OrderStatisticSubdiff
public import Papers.arxiv_2509_10716.BackgroundAndMCBF
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Section III (Part 1): $p$-choose-$r$ Sorting Operators, Safe Sets, and Combinatorial CBFs

Formalizes the sorting operators, safe-set characterizations, Example 1, and Definition 4 of
Section III of Ong, Lee, Molnar, Panagou, and Ames (`arXiv:2509.10716v2`):

1. **Order-statistic sorting operators $\max^r$ and $\min^{p-r+1}$ (Eq. (11))**:
   - `maxR r h x` ($\max^{r+1} \{h_k(\mathbf{x})\}_{k=1}^p$ in 0-indexed `r : Fin p`) defined via
     `TauCeti.decSort` and bridged to `VariationalAnalysis.kthLargest`.
   - `minR s h x` ($\min^{s+1} \{h_k(\mathbf{x})\}_{k=1}^p$ in 0-indexed `s : Fin p`) defined via
     `TauCeti.orderStatistic` and bridged to `TauCeti.incSort`.
   - Exact descending/ascending rank duality `maxR_eq_minR_rev` (Eq. (11)):
     $\max^r \{h_k(\mathbf{x})\}_{k=1}^p = \min^{p-r+1} \{h_k(\mathbf{x})\}_{k=1}^p$.
   - Counting equivalence `le_maxR_iff_card_ge` and `mem_safeSet_maxR_iff`:
     $\max^r \{h_k(\mathbf{x})\}_{k=1}^p \ge 0 \iff
     |\{k \in [p] \mid h_k(\mathbf{x}) \ge 0\}| \ge r$.
   - Special cases $p$-choose-$p$ (AND, Eq. (5)) and $p$-choose-$1$ (OR, Eq. (6)).
   - Active index set $\mathcal{K}_j(\mathbf{x}) = \{k \in [p] \mid h_k(\mathbf{x}) =
     \max^j \{h_\ell(\mathbf{x})\}_{\ell=1}^p\}$ (`activeCBFIndices`) and continuity of `maxR`.
2. **Example 1 ($p$-choose-$r$ Constraints in $\mathbb{R}^2$, Eqs. (12)–(14), Fig. 2(a)–(c))**:
   - $2$-choose-$1$ corner (`maxR_fin2_zero_eq_max`, `mem_safeSet_planarCorner_iff`, Eq. (12)).
   - $4$-choose-$4$ rectangle (`planarBoxBarriers`, `mem_safeSet_planarRectangle_iff`, Eq. (13)).
   - $4$-choose-$3$ cross-shaped region (`mem_safeSet_planarCross_iff`,
     `mem_safeSet_planarCross_iff_abs_le`, Eq. (14)) and strict inclusion hierarchy
     $\mathcal{C}_{\rm rect} \subsetneq \mathcal{C}_{\rm cross} \subsetneq \mathbb{R}^2$.
3. **Definition 4 (Combinatorial CBF, Eq. (15)) and Pivot Algebra**:
   - Pivot argument $h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})|$ (`pivotShift`), active
     exactness for the $r$ largest constraints ($j \le r$), strict relaxation for inactive
     constraints ($h_k(\mathbf{x}) < h(\mathbf{x})$), and exact recovery of conjunctive AND CBFs
     when $r = p$.
   - Definition 4 (`IsCombinatorialCBFWithPivot`, `IsCombinatorialCBF`, Eq. (15)), closed-loop
     barrier condition (`SatisfiesCombinatorialBarrierCondOn`, Eq. (16)), and $p$-choose-$r$
     CBF-QP feasible set (`combinatorialQPFeasibleSet`, Eq. (18)).
-/

public section

namespace Papers.arxiv_2509_10716

noncomputable section

open Filter Finset Function Metric Set Topology
open scoped InnerProductSpace

/-! ## 1. $p$-choose-$r$ Sorting Operators $\max^r$ and $\min^{p-r+1}$ (Eq. (11)) -/

section SortingOperators

variable {n m p : ℕ}

/-- The $(r+1)$-th largest value $\max^{r+1} \{h_k(\mathbf{x})\}_{k=1}^p$ (0-indexed by
`r : Fin p`, so `r = 0` is $\max^1 = \max$ and `r = p - 1` is $\max^p = \min$, Eq. (11)), defined
via `TauCeti.decSort`. -/
def maxR (r : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.decSort (fun k ↦ h k x) r

theorem maxR_def (r : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maxR r h x = TauCeti.decSort (fun k ↦ h k x) r := by rfl

/-- Bridge from `maxR` to `VariationalAnalysis.kthLargest` on `EuclideanSpace ℝ (Fin p)`. -/
theorem maxR_eq_kthLargest (r : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maxR r h x = VariationalAnalysis.kthLargest r (WithLp.toLp 2 (fun k ↦ h k x)) := by
  rw [maxR_def, VariationalAnalysis.kthLargest_def]

/-- The $(s+1)$-th smallest value $\min^{s+1} \{h_k(\mathbf{x})\}_{k=1}^p$ (0-indexed by
`s : Fin p`, so `s = 0` is $\min^1 = \min$ and `s = p - 1` is $\min^p = \max$, Eq. (11)), defined
via `TauCeti.orderStatistic`. -/
def minR (s : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.orderStatistic s (fun k ↦ h k x)

theorem minR_def (s : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    minR s h x = TauCeti.orderStatistic s (fun k ↦ h k x) := by rfl

/-- Bridge from `minR` to `TauCeti.incSort`. -/
theorem minR_eq_incSort (s : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    minR s h x = TauCeti.incSort (fun k ↦ h k x) s := by
  rw [minR_def, TauCeti.orderStatistic_def, TauCeti.incSort_def, Function.comp_apply]

/-- **Descending/ascending order-statistic duality (Eq. (11))**:
The $(r+1)$-th largest constraint value $\max^{r+1} \{h_k(\mathbf{x})\}_{k=1}^p$ coincides with the
$(p - r)$-th smallest constraint value $\min^{p-r} \{h_k(\mathbf{x})\}_{k=1}^p$ (indexed by
`r.rev`, where `r.rev.val + 1 = p - (r.val + 1) + 1`). -/
theorem maxR_eq_minR_rev (r : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maxR r h x = minR r.rev h x := by
  rw [maxR_def, TauCeti.decSort_def, Function.comp_apply, ← minR_eq_incSort]

/-- Converse ascending/descending duality: $\min^{s+1} \{h_k(\mathbf{x})\}_{k=1}^p =
\max^{p-s} \{h_k(\mathbf{x})\}_{k=1}^p$. -/
theorem minR_eq_maxR_rev (s : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    minR s h x = maxR s.rev h x := by
  rw [maxR_eq_minR_rev, Fin.rev_rev]

/-- `maxR` is antitone (nonincreasing) in the rank index `r`:
if $j_1 \le j_2$, then $\max^{j_2} \{h_k(\mathbf{x})\}_{k=1}^p \le
\max^{j_1} \{h_k(\mathbf{x})\}_{k=1}^p$. -/
theorem maxR_antitone (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Antitone (fun r : Fin p ↦ maxR r h x) :=
  TauCeti.decSort_antitone (fun k ↦ h k x)

/-- Pointwise monotonicity of `maxR` in the primitive functions $\{h_k\}_{k=1}^p$. -/
theorem maxR_mono (r : Fin p) {h₁ h₂ : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hle : ∀ k, h₁ k x ≤ h₂ k x) :
    maxR r h₁ x ≤ maxR r h₂ x :=
  TauCeti.decSort_mono hle r

/-- **Counting characterization of $\max^r$**:
$t \le \max^{r+1} \{h_k(\mathbf{x})\}_{k=1}^p$ if and only if at least $r + 1$ of the $p$ functions
satisfy $h_k(\mathbf{x}) \ge t$. -/
theorem le_maxR_iff_card_ge (r : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    t ≤ maxR r h x ↔
      r.val + 1 ≤ (Finset.univ.filter fun k : Fin p ↦ t ≤ h k x).card := by
  have heq : (Finset.univ.filter fun k : Fin p ↦ t ≤ h k x).card =
      (Finset.univ.filter fun j : Fin p ↦ t ≤ TauCeti.decSort (fun k ↦ h k x) j).card :=
    (Finset.card_equiv (Tuple.sortDesc (fun k ↦ h k x)) fun j ↦ by
      simp [TauCeti.decSort_eq_comp_sortDesc]).symm
  rw [maxR_def, heq, Nat.add_one_le_iff]
  exact (Tuple.lt_card_ge_iff_apply_ge_of_antitone (TauCeti.decSort_antitone (fun k ↦ h k x))).symm

/-- **Exact $p$-choose-$r$ safe-set characterization (Section III, p. 2)**:
A state $\mathbf{x}$ lies in the safe set $\mathcal{C} = \{\mathbf{x} \mid
\max^{r+1} \{h_k(\mathbf{x})\}_{k=1}^p \ge 0\}$ if and only if at least $r + 1$ out of the $p$
primitive constraints $h_k(\mathbf{x}) \ge 0$ are satisfied at $\mathbf{x}$. -/
theorem mem_safeSet_maxR_iff (r : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ODE.superlevelSafeSet (maxR r h) ↔
      r.val + 1 ≤ (Finset.univ.filter fun k : Fin p ↦ 0 ≤ h k x).card := by
  rw [ODE.mem_superlevelSafeSet_iff, le_maxR_iff_card_ge]

/-- **Special case $p$-choose-$1$ (OR combination, Eq. (6) & p. 2)**:
$\max^1 \{h_k(\mathbf{x})\}_{k=1}^p = \max_{k \in [p]} h_k(\mathbf{x})$, and its safe set is the
union $\bigcup_{k=1}^p \mathcal{C}_k$. -/
theorem maxR_zero_eq_sup' [NeZero p] (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maxR ⟨0, NeZero.pos p⟩ h x = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ h k x) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ : ∃ k : Fin p, maxR ⟨0, NeZero.pos p⟩ h x = h k x :=
      ⟨Tuple.sortDesc (fun k ↦ h k x) ⟨0, NeZero.pos p⟩,
        by rw [maxR_def, TauCeti.decSort_eq_comp_sortDesc]; rfl⟩
    rw [hk]
    exact Finset.le_sup' (fun k ↦ h k x) (Finset.mem_univ k)
  · exact Finset.sup'_le Finset.univ_nonempty (fun k ↦ h k x) fun k _ ↦
      TauCeti.le_decSort_zero (fun j ↦ h j x) (NeZero.pos p) k

theorem safeSet_maxR_zero_eq_iUnion [NeZero p]
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) :
    ODE.superlevelSafeSet (maxR ⟨0, NeZero.pos p⟩ h) =
      ⋃ k : Fin p, ODE.superlevelSafeSet (h k) := by
  ext x
  rw [iUnion_safeSet_eq_safeSet_sup', ODE.mem_superlevelSafeSet_iff,
    ODE.mem_superlevelSafeSet_iff, maxR_zero_eq_sup']

/-- **Special case $p$-choose-$p$ (AND combination, Eq. (5) & p. 2)**:
$\max^p \{h_k(\mathbf{x})\}_{k=1}^p = \min_{k \in [p]} h_k(\mathbf{x})$, and its safe set is the
intersection $\bigcap_{k=1}^p \mathcal{C}_k$. -/
theorem maxR_last_eq_inf' [NeZero p] (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maxR ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ h x =
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ h k x) := by
  have hrev : (⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ : Fin p).rev = 0 := by
    ext; simp; omega
  rw [maxR_eq_minR_rev, hrev, minR_def, TauCeti.orderStatistic_zero]

theorem safeSet_maxR_last_eq_iInter [NeZero p]
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) :
    ODE.superlevelSafeSet (maxR ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ h) =
      ⋂ k : Fin p, ODE.superlevelSafeSet (h k) := by
  ext x
  rw [iInter_safeSet_eq_safeSet_inf', ODE.mem_superlevelSafeSet_iff,
    ODE.mem_superlevelSafeSet_iff, maxR_last_eq_inf']

/-- Active index set $\mathcal{K}_j(\mathbf{x}) = \{k \in [p] \mid h_k(\mathbf{x}) =
\max^j \{h_\ell(\mathbf{x})\}_{\ell=1}^p\}$ (proof of Theorem 1, p. 3), defined directly via
`VariationalAnalysis.activeEqIdx`. -/
def activeCBFIndices (j : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin p) :=
  VariationalAnalysis.activeEqIdx j (WithLp.toLp 2 (fun k ↦ h k x))

theorem activeCBFIndices_def (j : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    activeCBFIndices j h x = VariationalAnalysis.activeEqIdx j (WithLp.toLp 2 (fun k ↦ h k x)) := by
  rfl

@[simp, grind =]
theorem mem_activeCBFIndices_iff {j : Fin p} {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {k : Fin p} :
    k ∈ activeCBFIndices j h x ↔ h k x = maxR j h x := by
  simp [activeCBFIndices_def, VariationalAnalysis.mem_activeEqIdx_iff, maxR_eq_kthLargest]

/-- At every state $\mathbf{x}$, the active index set $\mathcal{K}_j(\mathbf{x})$ is nonempty. -/
theorem activeCBFIndices_nonempty (j : Fin p) (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (activeCBFIndices j h x).Nonempty :=
  VariationalAnalysis.activeEqIdx_nonempty j (WithLp.toLp 2 (fun k ↦ h k x))

/-- If each primitive function $h_k$ is continuous, then $\max^r \{h_k\}_{k=1}^p$ is continuous. -/
theorem continuous_maxR (r : Fin p) {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ∀ k, Continuous (h k)) :
    Continuous (maxR r h) := by
  have hcomp : maxR r h =
      VariationalAnalysis.kthLargest r ∘ fun x ↦ WithLp.toLp 2 (fun k ↦ h k x) := by
    ext x; exact maxR_eq_kthLargest r h x
  rw [hcomp]
  exact (VariationalAnalysis.lipschitzWith_one_kthLargest r).continuous.comp
    ((PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp (continuous_pi hh))

/-- If each primitive function $h_k$ is continuous on $D$, then $\max^r \{h_k\}_{k=1}^p$ is
continuous on $D$. -/
theorem continuousOn_maxR (r : Fin p) {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} (hh : ∀ k, ContinuousOn (h k) D) :
    ContinuousOn (maxR r h) D := by
  have hcomp : maxR r h =
      VariationalAnalysis.kthLargest r ∘ fun x ↦ WithLp.toLp 2 (fun k ↦ h k x) := by
    ext x; exact maxR_eq_kthLargest r h x
  rw [hcomp]
  exact (VariationalAnalysis.lipschitzWith_one_kthLargest r).continuous.comp_continuousOn
    ((PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr hh))

end SortingOperators

/-! ## 2. Example 1: $p$-choose-$r$ Constraints in $\mathbb{R}^2$ (Eqs. (12)–(14), Fig. 2(a)–(c)) -/

section Example1CornerRectCross

/-- **Example 1(a) ($2$-choose-$1$ corner constraint, Eq. (12), Fig. 2(a))**:
For $p = 2$ and $r = 1$ (0-indexed `0 : Fin 2`), $\max^1 \{h_1(\mathbf{x}), h_2(\mathbf{x})\} =
\max\{h_1(\mathbf{x}), h_2(\mathbf{x})\}$, and the safe set is the union of the two half-spaces
$\mathcal{C}_1 \cup \mathcal{C}_2$. -/
theorem maxR_fin2_zero_eq_max {n : ℕ} (h : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maxR (0 : Fin 2) h x = max (h 0 x) (h 1 x) := by
  have h2 : (fun k : Fin 2 ↦ h k x) = ![h 0 x, h 1 x] := by
    ext k; fin_cases k <;> rfl
  rw [maxR_def, h2, TauCeti.decSort_fin2]
  rfl

/-- For $p = 2$ and $r = 2$ (0-indexed `1 : Fin 2`), $\max^2 \{h_1(\mathbf{x}), h_2(\mathbf{x})\} =
\min\{h_1(\mathbf{x}), h_2(\mathbf{x})\}$. -/
theorem maxR_fin2_one_eq_min {n : ℕ} (h : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    maxR (1 : Fin 2) h x = min (h 0 x) (h 1 x) := by
  have h2 : (fun k : Fin 2 ↦ h k x) = ![h 0 x, h 1 x] := by
    ext k; fin_cases k <;> rfl
  rw [maxR_def, h2, TauCeti.decSort_fin2]
  rfl

/-- Concrete planar corner barriers in $\mathbb{R}^2$ (Fig. 2(a)):
$h_1(x_1, x_2) = -x_1$ and $h_2(x_1, x_2) = -x_2$, whose $2$-choose-$1$ safe set is the union of
the two half-planes $\{x_1 \le 0\} \cup \{x_2 \le 0\}$ (complement of the open first quadrant). -/
def planarCornerBarriers : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ -x.ofLp 0, fun x ↦ -x.ofLp 1]

theorem planarCornerBarriers_def :
    planarCornerBarriers = ![fun x : EuclideanSpace ℝ (Fin 2) ↦ -x.ofLp 0,
      fun x : EuclideanSpace ℝ (Fin 2) ↦ -x.ofLp 1] := by rfl

theorem mem_safeSet_planarCorner_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ ODE.superlevelSafeSet (maxR (0 : Fin 2) planarCornerBarriers) ↔
      x.ofLp 0 ≤ 0 ∨ x.ofLp 1 ≤ 0 := by
  rw [ODE.mem_superlevelSafeSet_iff, maxR_fin2_zero_eq_max, le_max_iff]
  simp [planarCornerBarriers_def]

/-- Concrete planar four-wall box barriers in $\mathbb{R}^2$ (Fig. 2(b)–(c)):
$h_1(x) = 1 - x_1$, $h_2(x) = 1 - x_2$, $h_3(x) = x_1 + 1$, $h_4(x) = x_2 + 1$. -/
def planarBoxBarriers : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ :=
  ![fun x ↦ 1 - x.ofLp 0, fun x ↦ 1 - x.ofLp 1,
    fun x ↦ x.ofLp 0 + 1, fun x ↦ x.ofLp 1 + 1]

theorem planarBoxBarriers_def :
    planarBoxBarriers =
      ![fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - x.ofLp 0,
        fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - x.ofLp 1,
        fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 + 1,
        fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1 + 1] := by rfl

/-- **Example 1(b) ($4$-choose-$4$ rectangle constraint, Eq. (13), Fig. 2(b))**:
$\max^4 \{h_k(\mathbf{x})\}_{k=1}^4$ characterizes the closed rectangle $[-1, 1]^2$. -/
theorem mem_safeSet_planarRectangle_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ ODE.superlevelSafeSet (maxR (3 : Fin 4) planarBoxBarriers) ↔
      |x.ofLp 0| ≤ 1 ∧ |x.ofLp 1| ≤ 1 := by
  have hlast : (3 : Fin 4) = ⟨4 - 1, Nat.sub_lt (NeZero.pos 4) Nat.one_pos⟩ := rfl
  rw [hlast, safeSet_maxR_last_eq_iInter, mem_iInter]
  simp only [Fin.forall_fin_succ, Fin.isValue, ODE.mem_superlevelSafeSet_iff,
    planarBoxBarriers_def, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
    IsEmpty.forall_iff, and_true, abs_le]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- **Example 1(c) ($4$-choose-$3$ cross-shaped constraint — counting form, Eq. (14), Fig. 2(c))**:
$\max^3 \{h_k(\mathbf{x})\}_{k=1}^4 \ge 0$ holds if and only if at least three of the four wall
constraints hold. -/
theorem mem_safeSet_planarCross_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ ODE.superlevelSafeSet (maxR (2 : Fin 4) planarBoxBarriers) ↔
      3 ≤ (Finset.univ.filter fun k : Fin 4 ↦ 0 ≤ planarBoxBarriers k x).card :=
  mem_safeSet_maxR_iff (2 : Fin 4) planarBoxBarriers x

/-- **Example 1(c) ($4$-choose-$3$ cross-shaped constraint — geometric characterization, Eq. (14),
Fig. 2(c))**:
At least three of the four box wall constraints $1 - x_1 \ge 0$, $1 - x_2 \ge 0$, $x_1 + 1 \ge 0$,
$x_2 + 1 \ge 0$ hold if and only if $|x_1| \le 1 \lor |x_2| \le 1$, i.e., $\mathbf{x}$ lies in the
cross-shaped union $([-1, 1] \times \mathbb{R}) \cup (\mathbb{R} \times [-1, 1])$. -/
theorem mem_safeSet_planarCross_iff_abs_le (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ ODE.superlevelSafeSet (maxR (2 : Fin 4) planarBoxBarriers) ↔
      |x.ofLp 0| ≤ 1 ∨ |x.ofLp 1| ≤ 1 := by
  rw [mem_safeSet_planarCross_iff]
  set S := Finset.univ.filter (fun k : Fin 4 ↦ 0 ≤ planarBoxBarriers k x)
  have hS_split : S.card = (S ∩ {0, 2}).card + (S ∩ {1, 3}).card := by
    have hunion : (S ∩ {0, 2}) ∪ (S ∩ {1, 3}) = S := by
      ext k; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases k <;> tauto
    have hdisj : Disjoint (S ∩ {0, 2}) (S ∩ {1, 3}) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
      fin_cases k <;> simp at hk1 hk2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hpair : ∀ (a : ℝ) (i j : Fin 4) (hij : i ≠ j),
      (i ∈ S ↔ 0 ≤ 1 - a) → (j ∈ S ↔ 0 ≤ a + 1) →
      ((S ∩ {i, j}).card ≤ 2) ∧ ((S ∩ {i, j}).card = 2 ↔ |a| ≤ 1) ∧
      (1 ≤ (S ∩ {i, j}).card) := by
    intro a i j hij hi hj
    have hle2 : (S ∩ {i, j}).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans
        (by rw [Finset.card_pair hij])
    have heq2 : (S ∩ {i, j}).card = 2 ↔ |a| ≤ 1 := by
      constructor
      · intro hcard
        have heq_set : S ∩ {i, j} = {i, j} :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [hcard, Finset.card_pair hij])
        have hiS : i ∈ S := (Finset.mem_inter.mp (heq_set ▸ Finset.mem_insert_self i {j})).1
        have hjS : j ∈ S := (Finset.mem_inter.mp
          (heq_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j))).1
        rw [abs_le]
        exact ⟨by linarith [hj.mp hjS], by linarith [hi.mp hiS]⟩
      · intro habs
        rw [abs_le] at habs
        have hsub : {i, j} ⊆ S ∩ {i, j} := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with hki | hkj
          · subst hki
            exact Finset.mem_inter.mpr ⟨hi.mpr (by linarith), Finset.mem_insert_self k {j}⟩
          · subst hkj
            exact Finset.mem_inter.mpr ⟨hj.mpr (by linarith),
              Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩
        exact le_antisymm hle2 ((by rw [Finset.card_pair hij] : 2 ≤ ({i, j} : Finset _).card).trans
          (Finset.card_le_card hsub))
    have hge1 : 1 ≤ (S ∩ {i, j}).card := by
      by_cases ha : a ≤ 1
      · exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr
          ⟨hi.mpr (by linarith), Finset.mem_insert_self i {j}⟩⟩
      · exact Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr
          ⟨hj.mpr (by linarith), Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩⟩
    exact ⟨hle2, heq2, hge1⟩
  have hx0 := hpair (x.ofLp 0) 0 2 (by decide)
    (by simp [S, planarBoxBarriers_def]) (by simp [S, planarBoxBarriers_def])
  have hx1 := hpair (x.ofLp 1) 1 3 (by decide)
    (by simp [S, planarBoxBarriers_def]) (by simp [S, planarBoxBarriers_def])
  rw [hS_split, ← hx0.2.1, ← hx1.2.1]
  omega

/-- Non-degeneracy and strict inclusion hierarchy for Example 1 (Fig. 2(b)–(c)):
the rectangle safe set ($4$-choose-$4$) is strictly contained in the cross-shaped safe set
($4$-choose-$3$), which is strictly contained in $\mathbb{R}^2$. -/
theorem planarBox_rectangle_strictSubset_cross :
    ODE.superlevelSafeSet (maxR (3 : Fin 4) planarBoxBarriers) ⊆
      ODE.superlevelSafeSet (maxR (2 : Fin 4) planarBoxBarriers) ∧
    WithLp.toLp 2 ![0, 0] ∈ ODE.superlevelSafeSet (maxR (3 : Fin 4) planarBoxBarriers) ∧
    (WithLp.toLp 2 ![2, 0] ∈ ODE.superlevelSafeSet (maxR (2 : Fin 4) planarBoxBarriers) ∧
      WithLp.toLp 2 ![2, 0] ∉ ODE.superlevelSafeSet (maxR (3 : Fin 4) planarBoxBarriers)) ∧
    WithLp.toLp 2 ![2, 2] ∉ ODE.superlevelSafeSet (maxR (2 : Fin 4) planarBoxBarriers) := by
  refine ⟨fun x hx ↦ ODE.mem_superlevelSafeSet_iff.mpr <|
    (ODE.mem_superlevelSafeSet_iff.mp hx).trans (maxR_antitone planarBoxBarriers x (by decide)),
    ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_safeSet_planarRectangle_iff]; simp
  · rw [mem_safeSet_planarCross_iff_abs_le]; norm_num
  · rw [mem_safeSet_planarRectangle_iff]; norm_num
  · rw [mem_safeSet_planarCross_iff_abs_le]; norm_num

end Example1CornerRectCross

/-! ## 3. Definition 4 (Combinatorial CBF, Eq. (15)) and Pivot Algebra -/

section CombinatorialCBFDefs

variable {n m p : ℕ}

/-- Pivot argument $h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})|$ appearing inside $\alpha$ in
the combinatorial CBF condition (Eqs. (15), (16), and (18)) for a given pivot function
$h_{\rm piv} : \mathbb{R}^n \to \mathbb{R}$. -/
def pivotShift (h_piv h_k : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  h_piv x + |h_k x - h_piv x|

theorem pivotShift_def (h_piv h_k : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pivotShift h_piv h_k x = h_piv x + |h_k x - h_piv x| := by rfl

/-- The pivot argument satisfies $h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})| \ge
h(\mathbf{x})$ and $h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})| \ge h_k(\mathbf{x})$ at every
state $\mathbf{x}$. -/
theorem le_pivotShift_left (h_piv h_k : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    h_piv x ≤ pivotShift h_piv h_k x := by
  simp only [pivotShift_def, le_add_iff_nonneg_right, abs_nonneg]

theorem le_pivotShift_right (h_piv h_k : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    h_k x ≤ pivotShift h_piv h_k x := by
  have := le_abs_self (h_k x - h_piv x)
  rw [pivotShift_def]; linarith

/-- **Active / top-$r$ pivot exactness**:
Whenever $h_k(\mathbf{x}) \ge h(\mathbf{x})$, the pivot argument simplifies identically to
$h_k(\mathbf{x})$: $h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})| = h_k(\mathbf{x})$. -/
theorem pivotShift_of_ge {h_piv h_k : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hge : h_piv x ≤ h_k x) :
    pivotShift h_piv h_k x = h_k x := by
  rw [pivotShift_def, abs_of_nonneg (sub_nonneg.mpr hge)]
  ring

/-- In particular, whenever $h_k(\mathbf{x}) = h(\mathbf{x})$,
$h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})| = h(\mathbf{x}) = h_k(\mathbf{x})$. -/
theorem pivotShift_of_eq {h_piv h_k : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (heq : h_k x = h_piv x) :
    pivotShift h_piv h_k x = h_piv x := by
  rw [pivotShift_def, heq, sub_self, abs_zero, add_zero]

/-- **Inactive pivot relaxation**:
Whenever $h_k(\mathbf{x}) < h(\mathbf{x})$,
$h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})| = 2 h(\mathbf{x}) - h_k(\mathbf{x}) >
h(\mathbf{x}) > h_k(\mathbf{x})$, so for any $\alpha \in \mathcal{K}^{\rm e}$,
$-\alpha(h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})|) < -\alpha(h_k(\mathbf{x}))$. -/
theorem pivotShift_of_lt {h_piv h_k : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hlt : h_k x < h_piv x) :
    pivotShift h_piv h_k x = 2 * h_piv x - h_k x ∧
    h_piv x < pivotShift h_piv h_k x ∧
    h_k x < pivotShift h_piv h_k x := by
  have heq : pivotShift h_piv h_k x = 2 * h_piv x - h_k x := by
    rw [pivotShift_def, abs_of_neg (sub_neg.mpr hlt)]; ring
  exact ⟨heq, by linarith, by linarith⟩

theorem neg_alpha_pivotShift_lt_of_lt {h_piv h_k : EuclideanSpace ℝ (Fin n) → ℝ}
    {α : ℝ → ℝ} (hα : ODE.IsExtendedClassK α)
    {x : EuclideanSpace ℝ (Fin n)} (hlt : h_k x < h_piv x) :
    -α (pivotShift h_piv h_k x) < -α (h_k x) :=
  neg_lt_neg (hα.strictMono (pivotShift_of_lt hlt).2.2)

/-- For the $p$-choose-$r$ pivot $h(\mathbf{x}) = \max^{r+1} \{h_k(\mathbf{x})\}_{k=1}^p$ and any
rank $j \le r$ (the $r + 1$ largest order statistics $\max^1, \dots, \max^{r+1}$) and active index
$k \in \mathcal{K}_j(\mathbf{x})$, we have $h_k(\mathbf{x}) \ge h(\mathbf{x})$ and therefore
$h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})| = h_k(\mathbf{x}) =
\max^{j+1} \{h_\ell(\mathbf{x})\}$. -/
theorem pivotShift_maxR_of_mem_activeCBFIndices {j r : Fin p} (hjr : j ≤ r)
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    {k : Fin p} (hk : k ∈ activeCBFIndices j h x) :
    pivotShift (maxR r h) (h k) x = h k x ∧ h k x = maxR j h x := by
  have hkeq : h k x = maxR j h x := mem_activeCBFIndices_iff.mp hk
  have hge : maxR r h x ≤ h k x := by
    rw [hkeq]; exact maxR_antitone h x hjr
  exact ⟨pivotShift_of_ge hge, hkeq⟩

/-- **Recovery of standard AND CBF in the $p$-choose-$p$ case (Section III, p. 3)**:
When $r = p$ ($h(\mathbf{x}) = \max^p \{h_k(\mathbf{x})\}_{k=1}^p = \min_k h_k(\mathbf{x})$),
$h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})| = h_k(\mathbf{x})$ holds for ALL $k \in [p]$. -/
theorem pivotShift_maxR_last_eq [NeZero p]
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (k : Fin p)
    (x : EuclideanSpace ℝ (Fin n)) :
    pivotShift (maxR ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ h) (h k) x = h k x := by
  apply pivotShift_of_ge
  rw [maxR_last_eq_inf']
  exact Finset.inf'_le (fun j ↦ h j x) (Finset.mem_univ k)

/-- **Definition 4 (Combinatorial Control Barrier Function, Eq. (15))**:
A function $h : \mathbb{R}^n \to \mathbb{R}$ constructed from primitive $C^1$ functions
$\{h_k\}_{k=1}^p$ (either via one-level $p$-choose-$r$ sorting (11) or multi-level nested sorting
(21)) is a *combinatorial control barrier function* for system (1) with respect to $\{h_k\}_{k=1}^p$
if there exists $\alpha \in \mathcal{K}^{\rm e}$ such that for each $\mathbf{x} \in \mathcal{C} =
\{h \ge 0\}$, there exists $\mathbf{u} \in \mathbb{R}^m$ satisfying
$\dot{h}_k(\mathbf{x}, \mathbf{u}) > -\alpha(h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})|)$
for all $k \in [p]$. -/
def IsCombinatorialCBFWithPivot
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_piv : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) : Prop :=
  (∀ k, ContDiff ℝ 1 (h k)) ∧ ODE.IsExtendedClassK α ∧
    ∀ x ∈ ODE.superlevelSafeSet h_piv, ∃ u : EuclideanSpace ℝ (Fin m),
      ∀ k : Fin p, -α (pivotShift h_piv (h k) x) < barrierDeriv f g (h k) x u

theorem isCombinatorialCBFWithPivot_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_piv : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) :
    IsCombinatorialCBFWithPivot f g h h_piv α =
      ((∀ k, ContDiff ℝ 1 (h k)) ∧ ODE.IsExtendedClassK α ∧
        ∀ x ∈ ODE.superlevelSafeSet h_piv, ∃ u : EuclideanSpace ℝ (Fin m),
          ∀ k : Fin p, -α (pivotShift h_piv (h k) x) < barrierDeriv f g (h k) x u) := by
  rfl

/-- One-level $p$-choose-$r$ Combinatorial CBF predicate (Definition 4 with
$h = \max^r \{h_k\}_{k=1}^p$, Eqs. (11) and (15)). -/
def IsCombinatorialCBF (r : Fin p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) : Prop :=
  IsCombinatorialCBFWithPivot f g h (maxR r h) α

theorem isCombinatorialCBF_def (r : Fin p)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) :
    IsCombinatorialCBF r f g h α =
      IsCombinatorialCBFWithPivot f g h (maxR r h) α := by rfl

/-- Closed-loop combinatorial barrier condition on a state set $\mathcal{D}$ (Eq. (16)):
$\dot{h}_k(\mathbf{x}, \mathbf{k}(\mathbf{x})) \ge -\alpha(h(\mathbf{x}) +
|h_k(\mathbf{x}) - h(\mathbf{x})|)$ for all $k \in [p]$ and $\mathbf{x} \in \mathcal{D}$. -/
def SatisfiesCombinatorialBarrierCondOn
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_piv : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (k_ctrl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ D, ∀ k : Fin p,
    -α (pivotShift h_piv (h k) x) ≤ barrierDeriv f g (h k) x (k_ctrl x)

theorem satisfiesCombinatorialBarrierCondOn_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_piv : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (k_ctrl : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (D : Set (EuclideanSpace ℝ (Fin n))) :
    SatisfiesCombinatorialBarrierCondOn f g h h_piv α k_ctrl D =
      (∀ x ∈ D, ∀ k : Fin p,
        -α (pivotShift h_piv (h k) x) ≤ barrierDeriv f g (h k) x (k_ctrl x)) := by
  rfl

/-- Feasible control input set at state $\mathbf{x}$ for the combinatorial CBF-QP (Eq. (18)):
$\{\mathbf{u} \in \mathbb{R}^m \mid \forall k \in [p], \dot{h}_k(\mathbf{x}, \mathbf{u}) \ge
-\alpha(h(\mathbf{x}) + |h_k(\mathbf{x}) - h(\mathbf{x})|)\}$. -/
def combinatorialQPFeasibleSet
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_piv : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | ∀ k : Fin p, -α (pivotShift h_piv (h k) x) ≤ barrierDeriv f g (h k) x u}

theorem combinatorialQPFeasibleSet_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (h_piv : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    combinatorialQPFeasibleSet f g h h_piv α x =
      {u | ∀ k : Fin p, -α (pivotShift h_piv (h k) x) ≤ barrierDeriv f g (h k) x u} := by
  rfl

@[simp, grind =]
theorem mem_combinatorialQPFeasibleSet_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {h_piv : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ combinatorialQPFeasibleSet f g h h_piv α x ↔
      ∀ k : Fin p, -α (pivotShift h_piv (h k) x) ≤ barrierDeriv f g (h k) x u := by rfl

/-- In the $p$-choose-$p$ (AND) case, `combinatorialQPFeasibleSet` coincides identically with the
standard conjunctive `cbfQPFeasibleSet` (Eq. (4)). -/
theorem combinatorialQPFeasibleSet_last_eq [NeZero p]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin p → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    combinatorialQPFeasibleSet f g h (maxR ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ h) α x =
      cbfQPFeasibleSet f g h α x := by
  ext u
  simp only [mem_combinatorialQPFeasibleSet_iff, mem_cbfQPFeasibleSet_iff,
    pivotShift_maxR_last_eq]

end CombinatorialCBFDefs

end

end Papers.arxiv_2509_10716
