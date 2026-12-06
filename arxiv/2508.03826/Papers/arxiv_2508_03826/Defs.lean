module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smayan Agarwal, Shobhit Singh, Aalok
   Thakkar, "Identity Testing for Stochastic Languages", arXiv:2508.03826v1,
   https://arxiv.org/abs/2508.03826v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Data.Finset.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Probability.Divergence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Preliminaries for Identity Testing of Stochastic Languages

Core definitions and examples from Section 3 (`sec:notation`) and Appendix A of
Smayan Agarwal, Shobhit Singh, and Aalok Thakkar, *Identity Testing for Stochastic Languages*
(`arXiv:2508.03826`):

## Main definitions

* `NonemptyWord`: non-empty strings `Σ⁺` over an alphabet `A`.
* `FormalSeries`, `cauchyProd`, `cauchyPowSucc`: formal power series over `Σ⁺` and their Cauchy
  product (`main.tex:182-187`).
* `IsStochasticLanguage`, `StochasticLanguage`, `FiniteWeightSeries`, `normalize`:
  stochastic languages `𝒮(Σ)`, finite-weight non-negative series `ℳ(Σ)`, and normalization
  (`def:stochastic-language`, `main.tex:189-200`).
* `diracDist`: Dirac distribution `δ_w` over `Σ⁺` (`main.tex:221-230`).
* `l1Dist`, `linftyDist`, `tailMass`, `IsSubexponentialDist`, `klDivergence`: `ℓ₁` and `ℓ_∞`
  distances, tail probability, sub-exponential distributions (`def:subexp`, `main.tex:761-767`),
  and Kullback–Leibler divergence (`main.tex:771-783`, backed by `InformationTheory.klDiv`).
* `zetaSeries`, `zetaDist`, `poissonSeries`, `poissonDist`: worked examples
  (`ex:zeta-example`, `ex:poisson-power-series`, `main.tex:201-217`, `main.tex:769`).
-/

public section

namespace Papers.arxiv_2508_03826

open scoped BigOperators NNReal ENNReal

section Words

/-- A non-empty string over an alphabet `A`, representing an element of `A⁺`. -/
@[ext]
structure NonemptyWord (A : Type*) where
  /-- The underlying list of symbols. -/
  toList : List A
  /-- Proof that the word is non-empty. -/
  nonempty : toList ≠ []
deriving DecidableEq

namespace NonemptyWord

variable {A : Type*}

/-- The length `|w| ≥ 1` of a non-empty word. -/
@[expose] def length (w : NonemptyWord A) : ℕ := w.toList.length

/-- Every non-empty word has positive length. -/
theorem length_pos (w : NonemptyWord A) : 0 < w.length :=
  List.length_pos_iff.mpr w.nonempty

/-- Every non-empty word has length at least `1`. -/
theorem one_le_length (w : NonemptyWord A) : 1 ≤ w.length :=
  w.length_pos

/-- The single-symbol word `[a] ∈ A⁺`. -/
@[expose] def singleton (a : A) : NonemptyWord A :=
  ⟨[a], List.cons_ne_nil a []⟩

@[simp]
theorem toList_singleton (a : A) : (singleton a).toList = [a] := rfl

@[simp]
theorem length_singleton (a : A) : (singleton a).length = 1 := rfl

/-- Concatenation of two non-empty words. -/
@[expose] def append (u v : NonemptyWord A) : NonemptyWord A :=
  ⟨u.toList ++ v.toList, List.append_ne_nil_of_left_ne_nil u.nonempty v.toList⟩

@[simp]
theorem toList_append (u v : NonemptyWord A) : (u.append v).toList = u.toList ++ v.toList := rfl

@[simp]
theorem length_append (u v : NonemptyWord A) : (u.append v).length = u.length + v.length :=
  List.length_append

/-- Associativity of non-empty word concatenation. -/
theorem append_assoc (u v w : NonemptyWord A) :
    (u.append v).append w = u.append (v.append w) := by
  ext
  simp [List.append_assoc]

/-- `powSucc w n` is the `(n + 1)`-fold concatenation `w^(n + 1) ∈ A⁺`. -/
@[expose] def powSucc (w : NonemptyWord A) : ℕ → NonemptyWord A
  | 0 => w
  | n + 1 => w.append (w.powSucc n)

@[simp]
theorem powSucc_zero (w : NonemptyWord A) : w.powSucc 0 = w := rfl

@[simp]
theorem powSucc_succ (w : NonemptyWord A) (n : ℕ) :
    w.powSucc (n + 1) = w.append (w.powSucc n) := rfl

@[simp]
theorem length_powSucc (w : NonemptyWord A) (n : ℕ) :
    (w.powSucc n).length = (n + 1) * w.length := by
  induction n with
  | zero => simp [powSucc_zero w]
  | succ n ih =>
    simp only [powSucc_succ, length_append, ih]
    ring

/-- The map `n ↦ w^(n + 1)` is injective for every non-empty word `w`. -/
theorem powSucc_injective (w : NonemptyWord A) : Function.Injective w.powSucc := by
  intro m n h
  have hlen : (m + 1) * w.length = (n + 1) * w.length := by
    simpa [length_powSucc] using congrArg length h
  have hm : m + 1 = n + 1 := Nat.eq_of_mul_eq_mul_right w.length_pos hlen
  omega

/-- Construct a non-empty word of length `n + 1` from a function `Fin (n + 1) → A`. -/
@[expose] def ofFn {n : ℕ} (f : Fin (n + 1) → A) : NonemptyWord A :=
  ⟨List.ofFn f, by
    intro h
    have := congrArg List.length h
    simp at this⟩

@[simp]
theorem toList_ofFn {n : ℕ} (f : Fin (n + 1) → A) : (ofFn f).toList = List.ofFn f := rfl

@[simp]
theorem length_ofFn {n : ℕ} (f : Fin (n + 1) → A) : (ofFn f).length = n + 1 := by
  simp [length]

/-- Equivalence between `A⁺` and the sigma type `Σ n : ℕ, (Fin (n + 1) → A)` indexing words
by length `n + 1`. -/
def equivSigma : NonemptyWord A ≃ Σ n : ℕ, Fin (n + 1) → A where
  toFun w := ⟨w.length - 1, fun i ↦ w.toList.get ⟨i.1, by
    have hpos : 0 < w.toList.length := w.length_pos
    have hi : i.1 < w.toList.length - 1 + 1 := i.2
    omega⟩⟩
  invFun p := ofFn p.2
  left_inv w := by
    ext : 1
    simp only [toList_ofFn]
    refine List.ext_get ?_ ?_
    · simp only [List.length_ofFn]
      have hpos : 0 < w.toList.length := w.length_pos
      simp only [length]
      omega
    · intro i h1 h2
      rw [List.get_eq_getElem, List.getElem_ofFn]
  right_inv p := by
    rcases p with ⟨n, f⟩
    refine Sigma.ext (by simp [length_ofFn]) ?_
    have hlen : (ofFn f).length - 1 + 1 = n + 1 := by simp [length_ofFn]
    refine Function.hfunext (by rw [hlen]) fun i j hij ↦ ?_
    have hi : i.1 = j.1 := (Fin.heq_ext_iff hlen).mp hij
    simp only [toList_ofFn, List.get_eq_getElem, List.getElem_ofFn, hi, Fin.eta]
    exact HEq.rfl

instance [Countable A] : Countable (NonemptyWord A) :=
  equivSigma.countable_iff.mpr inferInstance

instance : MeasurableSpace (NonemptyWord A) := ⊤

instance : DiscreteMeasurableSpace (NonemptyWord A) := ⟨fun _ ↦ trivial⟩

/-- Finite list of all non-empty splits `(u, v)` with `u.append v = w`. -/
def splits (w : NonemptyWord A) : List (NonemptyWord A × NonemptyWord A) :=
  (List.range (w.length - 1)).pmap
    (fun k hk ↦
      let u : NonemptyWord A := ⟨w.toList.take (k + 1), by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_take, List.length_nil] at hlen
        have hklt : k + 1 < w.toList.length := by
          simp only [List.mem_range, length] at hk
          omega
        omega⟩
      let v : NonemptyWord A := ⟨w.toList.drop (k + 1), by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_drop, List.length_nil] at hlen
        have hklt : k + 1 < w.toList.length := by
          simp only [List.mem_range, length] at hk
          omega
        omega⟩
      (u, v))
    (fun _ h ↦ h)

/-- Every pair in `w.splits` concatenates to `w`. -/
theorem append_eq_of_mem_splits {w u v : NonemptyWord A} (h : (u, v) ∈ w.splits) :
    u.append v = w := by
  simp only [splits, List.mem_pmap, List.mem_range] at h
  rcases h with ⟨k, _, hpair⟩
  have hu : u.toList = w.toList.take (k + 1) := congrArg (fun p ↦ p.1.toList) hpair.symm
  have hv : v.toList = w.toList.drop (k + 1) := congrArg (fun p ↦ p.2.toList) hpair.symm
  ext
  simp [hu, hv]

/-- A pair `(u, v)` lies in `w.splits` if and only if `u.append v = w`. -/
theorem mem_splits_iff {w u v : NonemptyWord A} :
    (u, v) ∈ w.splits ↔ u.append v = w := by
  constructor
  · exact append_eq_of_mem_splits
  · intro huv
    simp only [splits, List.mem_pmap, List.mem_range]
    have hu : 1 ≤ u.length := u.one_le_length
    have hv : 1 ≤ v.length := v.one_le_length
    have hlen : u.length + v.length = w.length := by
      rw [← length_append, huv]
    refine ⟨u.length - 1, by omega, ?_⟩
    have hwl : w.toList = u.toList ++ v.toList := by rw [← huv, toList_append]
    have hidx : u.length - 1 + 1 = u.toList.length := by
      simp only [length] at hu ⊢; omega
    refine Prod.ext (NonemptyWord.ext ?_) (NonemptyWord.ext ?_)
    · simp [hwl, hidx]
    · simp [hwl, hidx]

/-- `w.splits` has no duplicate pairs. -/
theorem nodup_splits (w : NonemptyWord A) : w.splits.Nodup := by
  rw [splits]
  refine List.Nodup.pmap ?_ List.nodup_range
  intro a ha b hb hab
  have h1 := congrArg (fun p ↦ p.1.toList.length) hab
  simp only [List.length_take] at h1
  simp only [List.mem_range, length] at ha hb
  omega

/-- `splits` on a single-letter word is empty. -/
@[simp]
theorem splits_singleton (a : A) : (singleton a).splits = [] := by
  simp [splits]

/-- The finite set of all non-empty words of length at most `θ`. -/
abbrev BoundedWord (A : Type*) (θ : ℕ) := { w : NonemptyWord A // w.length ≤ θ }

/-- Equivalence between words of length at most `θ` and `Σ n : Fin θ, Fin (n.1 + 1) → A`. -/
def boundedWordEquivSigma (θ : ℕ) :
    BoundedWord A θ ≃ Σ n : Fin θ, Fin (n.1 + 1) → A where
  toFun w := ⟨⟨w.1.length - 1, by have := w.1.length_pos; have := w.2; omega⟩,
    fun i ↦ w.1.toList.get ⟨i.1, by
      have hpos : 0 < w.1.toList.length := w.1.length_pos
      have hi : i.1 < w.1.toList.length - 1 + 1 := i.2
      omega⟩⟩
  invFun p := ⟨ofFn p.2, by simp only [length_ofFn]; omega⟩
  left_inv w := by
    ext : 2
    simp only [toList_ofFn]
    refine List.ext_get ?_ ?_
    · simp only [List.length_ofFn]
      have hpos : 0 < w.1.toList.length := w.1.length_pos
      simp only [length]
      omega
    · intro i h1 h2
      rw [List.get_eq_getElem, List.getElem_ofFn]
  right_inv p := by
    rcases p with ⟨⟨n, hn⟩, f⟩
    refine Sigma.ext (by ext; simp [length_ofFn]) ?_
    have hlen : (ofFn f).length - 1 + 1 = n + 1 := by simp [length_ofFn]
    refine Function.hfunext (by rw [hlen]) fun i j hij ↦ ?_
    have hi : i.1 = j.1 := (Fin.heq_ext_iff hlen).mp hij
    simp only [toList_ofFn, List.get_eq_getElem, List.getElem_ofFn, hi, Fin.eta]
    exact HEq.rfl

instance [Fintype A] (θ : ℕ) : Fintype (BoundedWord A θ) :=
  Fintype.ofEquiv _ (boundedWordEquivSigma θ).symm

/-- Exact cardinality of `A^{≤ θ} \ {ε}`: `∑_{j=0}^{θ-1} |A|^(j+1)`. -/
theorem card_boundedWord [Fintype A] (θ : ℕ) :
    Fintype.card (BoundedWord A θ) = ∑ j : Fin θ, Fintype.card A ^ (j.1 + 1) := by
  rw [Fintype.card_congr (boundedWordEquivSigma θ), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_fun, Fintype.card_fin]

/-- For `|A| ≥ 2`, `|A^{≤ θ} \ {ε}| + 1 ≤ |A|^{θ + 1}`. -/
theorem card_boundedWord_add_one_le [Fintype A] (hA : 2 ≤ Fintype.card A) (θ : ℕ) :
    Fintype.card (BoundedWord A θ) + 1 ≤ Fintype.card A ^ (θ + 1) := by
  rw [card_boundedWord]
  induction θ with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, pow_one]
    omega
  | succ θ ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpow : Fintype.card A ^ (θ + 1) + Fintype.card A ^ (θ + 1) ≤
        Fintype.card A ^ (θ + 1 + 1) := by
      calc Fintype.card A ^ (θ + 1) + Fintype.card A ^ (θ + 1)
          = 2 * Fintype.card A ^ (θ + 1) := by ring
        _ ≤ Fintype.card A * Fintype.card A ^ (θ + 1) := Nat.mul_le_mul_right _ hA
        _ = Fintype.card A ^ (θ + 1 + 1) := by ring
    omega

end NonemptyWord

end Words

section FormalPowerSeries

variable {A K : Type*}

/-- A formal power series over `A⁺` with coefficients in a semiring `K` (`main.tex:182-185`). -/
abbrev FormalSeries (A K : Type*) := NonemptyWord A → K

/-- The support `{ w ∈ A⁺ | r w ≠ 0 }` of a formal power series (`main.tex:184`). -/
def seriesSupport [Zero K] (r : FormalSeries A K) : Set (NonemptyWord A) :=
  { w | r w ≠ 0 }

/-- Membership characterization for `seriesSupport`. -/
theorem mem_seriesSupport_iff [Zero K] {r : FormalSeries A K} {w : NonemptyWord A} :
    w ∈ seriesSupport r ↔ r w ≠ 0 := Iff.rfl

/-- Cauchy product `(r · r')(w) = ∑_{u v = w} r(u) * r'(v)` over `A⁺` (`main.tex:187`). -/
def cauchyProd [Semiring K] (r₁ r₂ : FormalSeries A K) : FormalSeries A K :=
  fun w ↦ (w.splits.map fun uv ↦ r₁ uv.1 * r₂ uv.2).sum

/-- Unfolding identity for `cauchyProd`. -/
theorem cauchyProd_eq [Semiring K] (r₁ r₂ : FormalSeries A K) (w : NonemptyWord A) :
    cauchyProd r₁ r₂ w = (w.splits.map fun uv ↦ r₁ uv.1 * r₂ uv.2).sum := by rfl

/-- `cauchyProd` expressed as a finite sum over split positions `t : Fin (w.length - 1)`. -/
theorem cauchyProd_eq_sum_fin [Semiring K] (r₁ r₂ : FormalSeries A K) (w : NonemptyWord A) :
    cauchyProd r₁ r₂ w =
      ∑ t : Fin (w.length - 1),
        r₁ ⟨w.toList.take (t.1 + 1), by
          intro h; have := congrArg List.length h
          simp only [List.length_take, List.length_nil] at this
          have := t.2; have : w.toList.length = w.length := rfl; omega⟩ *
        r₂ ⟨w.toList.drop (t.1 + 1), by
          intro h; have := congrArg List.length h
          simp only [List.length_drop, List.length_nil] at this
          have := t.2; have : w.toList.length = w.length := rfl; omega⟩ := by
  rw [cauchyProd_eq, NonemptyWord.splits, List.map_pmap]
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp

/-- `cauchyProd` on a single-letter word vanishes since every word in `A⁺` has length `≥ 1`. -/
@[simp]
theorem cauchyProd_singleton [Semiring K] (r₁ r₂ : FormalSeries A K) (a : A) :
    cauchyProd r₁ r₂ (NonemptyWord.singleton a) = 0 := by
  simp [cauchyProd]

/-- `cauchyProd` preserves non-negativity for real-valued formal series. -/
theorem cauchyProd_nonneg {r₁ r₂ : FormalSeries A ℝ}
    (h₁ : ∀ w, 0 ≤ r₁ w) (h₂ : ∀ w, 0 ≤ r₂ w) (w : NonemptyWord A) :
    0 ≤ cauchyProd r₁ r₂ w := by
  unfold cauchyProd
  exact List.sum_nonneg (by
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨uv, _, rfl⟩
    exact mul_nonneg (h₁ uv.1) (h₂ uv.2))

/-- Iterated Cauchy power `cauchyPowSucc r n` equals `r^(n + 1)` over `A⁺`. -/
def cauchyPowSucc [Semiring K] (r : FormalSeries A K) : ℕ → FormalSeries A K
  | 0 => r
  | n + 1 => cauchyProd r (cauchyPowSucc r n)

@[simp]
theorem cauchyPowSucc_zero [Semiring K] (r : FormalSeries A K) :
    cauchyPowSucc r 0 = r := by
  rfl

@[simp]
theorem cauchyPowSucc_succ [Semiring K] (r : FormalSeries A K) (n : ℕ) :
    cauchyPowSucc r (n + 1) = cauchyProd r (cauchyPowSucc r n) := by
  rfl

/-- `cauchyPowSucc r n` vanishes on words shorter than `n + 1`. -/
theorem cauchyPowSucc_eq_zero_of_length_lt [Semiring K] (r : FormalSeries A K) :
    ∀ (n : ℕ) (w : NonemptyWord A), w.length < n + 1 → cauchyPowSucc r n w = 0
  | 0, w, hw => absurd w.one_le_length (by omega)
  | n + 1, w, hw => by
    simp only [cauchyPowSucc_succ, cauchyProd]
    refine List.sum_eq_zero ?_
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨⟨u, v⟩, huv, rfl⟩
    have happ := NonemptyWord.append_eq_of_mem_splits huv
    have hlen : u.length + v.length = w.length := by rw [← NonemptyWord.length_append, happ]
    have hvlt : v.length < n + 1 := by have := u.one_le_length; omega
    rw [cauchyPowSucc_eq_zero_of_length_lt r n v hvlt, mul_zero]

/-- `cauchyPowSucc` preserves non-negativity for real-valued formal series. -/
theorem cauchyPowSucc_nonneg {r : FormalSeries A ℝ} (hr : ∀ w, 0 ≤ r w) :
    ∀ n w, 0 ≤ cauchyPowSucc r n w
  | 0, w => hr w
  | n + 1, w => cauchyProd_nonneg hr (cauchyPowSucc_nonneg hr n) w

/-- `HasSum` of the Cauchy product of two non-negative summable real formal series equals
the product of their total sums. -/
theorem hasSum_cauchyProd {r₁ r₂ : FormalSeries A ℝ} {s₁ s₂ : ℝ}
    (h₁ : ∀ w, 0 ≤ r₁ w) (h₂ : ∀ w, 0 ≤ r₂ w)
    (hs₁ : HasSum r₁ s₁) (hs₂ : HasSum r₂ s₂) :
    HasSum (cauchyProd r₁ r₂) (s₁ * s₂) := by
  classical
  have hprod : HasSum (fun p : NonemptyWord A × NonemptyWord A ↦ r₁ p.1 * r₂ p.2) (s₁ * s₂) :=
    hs₁.mul hs₂ (Summable.mul_of_nonneg hs₁.summable hs₂.summable h₁ h₂)
  let eFib := Equiv.sigmaFiberEquiv (fun p : NonemptyWord A × NonemptyWord A ↦ p.1.append p.2)
  have hsigma : HasSum
      (fun x : Σ w : NonemptyWord A,
        { p : NonemptyWord A × NonemptyWord A // p.1.append p.2 = w } ↦
        r₁ x.2.1.1 * r₂ x.2.1.2) (s₁ * s₂) :=
    eFib.hasSum_iff.mpr hprod
  have hfiber : ∀ w : NonemptyWord A,
      HasSum (fun p : { p : NonemptyWord A × NonemptyWord A // p.1.append p.2 = w } ↦
        r₁ p.1.1 * r₂ p.1.2) (cauchyProd r₁ r₂ w) := by
    intro w
    let e : { p : NonemptyWord A × NonemptyWord A // p.1.append p.2 = w } ≃
        { p : NonemptyWord A × NonemptyWord A // p ∈ w.splits.toFinset } :=
      Equiv.subtypeEquivRight fun p ↦ by
        rw [List.mem_toFinset]
        exact NonemptyWord.mem_splits_iff.symm
    have hf : HasSum (fun p : { p : NonemptyWord A × NonemptyWord A // p ∈ w.splits.toFinset } ↦
        r₁ p.1.1 * r₂ p.1.2) (cauchyProd r₁ r₂ w) := by
      convert hasSum_fintype (fun p : w.splits.toFinset ↦ r₁ p.1.1 * r₂ p.1.2) using 1
      rw [Finset.sum_coe_sort w.splits.toFinset (fun p ↦ r₁ p.1 * r₂ p.2),
        List.sum_toFinset _ w.nodup_splits, cauchyProd]
    exact e.hasSum_iff.mpr hf
  exact hsigma.sigma hfiber

/-- Iterated Cauchy powers of a non-negative series with sum `s` have sum `s^(n + 1)`. -/
theorem hasSum_cauchyPowSucc {r : FormalSeries A ℝ} {s : ℝ}
    (hr : ∀ w, 0 ≤ r w) (hs : HasSum r s) :
    ∀ n, HasSum (cauchyPowSucc r n) (s ^ (n + 1))
  | 0 => by simpa using hs
  | n + 1 => by
    rw [pow_succ']
    exact hasSum_cauchyProd hr (cauchyPowSucc_nonneg hr n) hs (hasSum_cauchyPowSucc hr hs n)

end FormalPowerSeries

section StochasticLanguages

variable {A : Type*}

/-- Predicate characterizing stochastic languages over `A⁺` (`def:stochastic-language`,
`main.tex:189-193`): non-negative coefficients summing to `1`. -/
def IsStochasticLanguage (r : FormalSeries A ℝ) : Prop :=
  (∀ w, 0 ≤ r w) ∧ HasSum r 1

/-- Characterization of `IsStochasticLanguage`. -/
theorem isStochasticLanguage_iff {r : FormalSeries A ℝ} :
    IsStochasticLanguage r ↔ (∀ w, 0 ≤ r w) ∧ HasSum r 1 := Iff.rfl

/-- A stochastic language over `A⁺` (`def:stochastic-language`, `main.tex:189-193`). -/
@[ext]
structure StochasticLanguage (A : Type*) where
  /-- Probability mass assigned to each non-empty word. -/
  prob : NonemptyWord A → ℝ
  /-- Every probability weight is non-negative. -/
  nonneg : ∀ w, 0 ≤ prob w
  /-- The weights over `A⁺` sum to `1`. -/
  hasSum_one : HasSum prob 1

instance : FunLike (StochasticLanguage A) (NonemptyWord A) ℝ where
  coe p := p.prob
  coe_injective _ _ h := StochasticLanguage.ext h

/-- Coercion to function agrees with `prob`. -/
theorem StochasticLanguage.apply_eq_prob (p : StochasticLanguage A) (w : NonemptyWord A) :
    p w = p.prob w := rfl

/-- Non-negativity of a stochastic language evaluated via function coercion. -/
theorem StochasticLanguage.apply_nonneg (p : StochasticLanguage A) (w : NonemptyWord A) :
    0 ≤ p w := p.nonneg w

/-- Coercion of a `StochasticLanguage` satisfies `IsStochasticLanguage`. -/
theorem StochasticLanguage.isStochastic (p : StochasticLanguage A) :
    IsStochasticLanguage p :=
  ⟨p.nonneg, p.hasSum_one⟩

/-- Every weight of a stochastic language is bounded above by `1`. -/
theorem StochasticLanguage.le_one (p : StochasticLanguage A) (w : NonemptyWord A) :
    p w ≤ 1 :=
  le_hasSum p.hasSum_one w (fun u _ ↦ p.nonneg u)

/-- Every stochastic language is summable. -/
theorem StochasticLanguage.summable (p : StochasticLanguage A) : Summable p :=
  p.hasSum_one.summable

/-- The `tsum` of a stochastic language is `1`. -/
@[simp]
theorem StochasticLanguage.tsum_eq_one (p : StochasticLanguage A) : ∑' w, p w = 1 :=
  p.hasSum_one.tsum_eq

/-- Convert a stochastic language into a `PMF (NonemptyWord A)`. -/
noncomputable def StochasticLanguage.toPMF (p : StochasticLanguage A) : PMF (NonemptyWord A) :=
  ⟨fun w ↦ ENNReal.ofReal (p w), by
    have hnn : HasSum (fun w ↦ (⟨p w, p.apply_nonneg w⟩ : ℝ≥0)) 1 := by
      refine NNReal.hasSum_coe.mp ?_
      change HasSum (fun w ↦ p.prob w) (1 : ℝ)
      exact p.hasSum_one
    have henn : HasSum (fun w ↦ ENNReal.ofNNReal ⟨p w, p.apply_nonneg w⟩) 1 := by
      have h := ENNReal.hasSum_coe.mpr hnn
      exact h
    convert henn using 1
    ext w
    exact ENNReal.ofReal_eq_coe_nnreal (p.apply_nonneg w)⟩

@[simp]
theorem StochasticLanguage.toPMF_apply (p : StochasticLanguage A) (w : NonemptyWord A) :
    p.toPMF w = ENNReal.ofReal (p w) := by rfl

theorem StochasticLanguage.toReal_toPMF_apply (p : StochasticLanguage A) (w : NonemptyWord A) :
    (p.toPMF w).toReal = p w := by
  rw [toPMF_apply, ENNReal.toReal_ofReal (p.apply_nonneg w)]

/-- Convert a `PMF (NonemptyWord A)` into a `StochasticLanguage A`. -/
noncomputable def StochasticLanguage.ofPMF (μ : PMF (NonemptyWord A)) : StochasticLanguage A where
  prob w := (μ w).toReal
  nonneg _ := ENNReal.toReal_nonneg
  hasSum_one := by
    have htsum : ∑' w, μ w = 1 := μ.tsum_coe
    have hne : ∑' w, μ w ≠ ⊤ := by rw [htsum]; exact ENNReal.one_ne_top
    have hsum := ENNReal.hasSum_toReal hne
    have hval : ∑' w, (μ w).toReal = 1 := by
      rw [← ENNReal.tsum_toReal_eq (fun w ↦ μ.apply_ne_top w), htsum, ENNReal.toReal_one]
    rwa [hval] at hsum

@[simp]
theorem StochasticLanguage.ofPMF_apply (μ : PMF (NonemptyWord A)) (w : NonemptyWord A) :
    ofPMF μ w = (μ w).toReal := by rfl

/-- Canonical bijection between `StochasticLanguage A` and `PMF (NonemptyWord A)`. -/
noncomputable def StochasticLanguage.equivPMF :
    StochasticLanguage A ≃ PMF (NonemptyWord A) where
  toFun := toPMF
  invFun := ofPMF
  left_inv p := by
    ext w
    change (p.toPMF w).toReal = p w
    exact p.toReal_toPMF_apply w
  right_inv μ := by
    ext w
    rw [toPMF_apply, ofPMF_apply, ENNReal.ofReal_toReal (μ.apply_ne_top w)]

/-- The class `ℳ(A)` of non-negative formal series over `A⁺` with finite total mass
(`main.tex:195-200`). -/
@[ext]
structure FiniteWeightSeries (A : Type*) where
  /-- Underlying non-negative formal power series. -/
  weight : NonemptyWord A → ℝ
  /-- Every coefficient is non-negative. -/
  nonneg : ∀ w, 0 ≤ weight w
  /-- The series has finite total mass. -/
  summable : Summable weight

instance : FunLike (FiniteWeightSeries A) (NonemptyWord A) ℝ where
  coe μ := μ.weight
  coe_injective _ _ h := FiniteWeightSeries.ext h

/-- Total weight `∑_{w ∈ A⁺} μ(w)` of a finite-weight series. -/
noncomputable def FiniteWeightSeries.totalWeight (μ : FiniteWeightSeries A) : ℝ :=
  ∑' w, μ w

/-- The total weight of a finite-weight series is non-negative. -/
theorem FiniteWeightSeries.totalWeight_nonneg (μ : FiniteWeightSeries A) :
    0 ≤ μ.totalWeight :=
  tsum_nonneg μ.nonneg

/-- A non-zero finite-weight series has strictly positive total weight. -/
theorem FiniteWeightSeries.totalWeight_pos {μ : FiniteWeightSeries A}
    (h : ∃ w, 0 < μ w) : 0 < μ.totalWeight := by
  rcases h with ⟨w, hw⟩
  exact lt_of_lt_of_le hw (le_hasSum μ.summable.hasSum w fun u _ ↦ μ.nonneg u)

/-- Normalization `μ̄ = μ / μ(A⁺)` of a non-zero finite-weight series (`main.tex:200`). -/
noncomputable def FiniteWeightSeries.normalize (μ : FiniteWeightSeries A)
    (hpos : 0 < μ.totalWeight) : StochasticLanguage A where
  prob w := μ w / μ.totalWeight
  nonneg w := div_nonneg (μ.nonneg w) hpos.le
  hasSum_one := by
    have h := μ.summable.hasSum.div_const μ.totalWeight
    change HasSum (fun w ↦ μ w / μ.totalWeight) (μ.totalWeight / μ.totalWeight) at h
    rwa [div_self hpos.ne'] at h

@[simp]
theorem FiniteWeightSeries.normalize_apply (μ : FiniteWeightSeries A)
    (hpos : 0 < μ.totalWeight) (w : NonemptyWord A) :
    μ.normalize hpos w = μ w / μ.totalWeight := by rfl

/-- Dirac distribution `δ_w` concentrated at a single word `w ∈ A⁺` (`main.tex:221-230`). -/
noncomputable def diracDist (w : NonemptyWord A) : StochasticLanguage A where
  prob u := by classical exact if u = w then 1 else 0
  nonneg u := by classical split_ifs <;> norm_num
  hasSum_one := by
    classical
    simpa [eq_comm] using hasSum_ite_eq w (1 : ℝ)

/-- Evaluation of the Dirac distribution `δ_w` at `u`. -/
theorem diracDist_apply (w u : NonemptyWord A) [Decidable (u = w)] :
    diracDist w u = if u = w then 1 else 0 := by
  rw [StochasticLanguage.apply_eq_prob, diracDist]
  dsimp only
  split_ifs <;> rfl

@[simp]
theorem diracDist_self (w : NonemptyWord A) : diracDist w w = 1 := by
  classical
  simp [diracDist_apply w w]

theorem diracDist_of_ne {w u : NonemptyWord A} (h : u ≠ w) : diracDist w u = 0 := by
  classical
  simp [diracDist_apply, h]

/-- Every finite-support stochastic language is a convex combination of Dirac distributions
(`main.tex:232`). -/
theorem finiteSupport_eq_convexCombination_dirac (p : StochasticLanguage A)
    (S : Finset (NonemptyWord A)) (hS : ∀ w, w ∉ S → p w = 0) :
    (∀ w ∈ S, 0 ≤ p w) ∧ ∑ w ∈ S, p w = 1 ∧
      ∀ u, p u = ∑ w ∈ S, p w * diracDist w u := by
  refine ⟨fun w _ ↦ p.nonneg w, ?_, ?_⟩
  · have hs : HasSum p (∑ w ∈ S, p w) := hasSum_sum_of_ne_finset_zero hS
    exact hs.unique p.hasSum_one
  · intro u
    classical
    by_cases hu : u ∈ S
    · rw [Finset.sum_eq_single u]
      · simp
      · intro w _ hwu
        rw [diracDist_of_ne (Ne.symm hwu), mul_zero]
      · intro hu'
        exact absurd hu hu'
    · rw [hS u hu, Finset.sum_eq_zero]
      intro w hw
      have hne : u ≠ w := fun h ↦ hu (h ▸ hw)
      rw [diracDist_of_ne hne, mul_zero]

/-- Convex combination `α p + (1 - α) q` of two stochastic languages for `α ∈ [0, 1]`. -/
def convexComb (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (p q : StochasticLanguage A) : StochasticLanguage A where
  prob w := α * p w + (1 - α) * q w
  nonneg w := add_nonneg (mul_nonneg h0 (p.nonneg w)) (mul_nonneg (by linarith) (q.nonneg w))
  hasSum_one := by
    have h := (p.hasSum_one.mul_left α).add (q.hasSum_one.mul_left (1 - α))
    convert h using 1
    ring

@[simp]
theorem convexComb_apply (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (p q : StochasticLanguage A) (w : NonemptyWord A) :
    convexComb α h0 h1 p q w = α * p w + (1 - α) * q w := by rfl

/-- Cauchy product `p · q` of two stochastic languages is a stochastic language. -/
def cauchyProdDist (p q : StochasticLanguage A) : StochasticLanguage A where
  prob := cauchyProd p q
  nonneg := cauchyProd_nonneg p.apply_nonneg q.apply_nonneg
  hasSum_one := by
    have h := hasSum_cauchyProd p.apply_nonneg q.apply_nonneg p.hasSum_one q.hasSum_one
    simpa using h

@[simp]
theorem cauchyProdDist_apply (p q : StochasticLanguage A) (w : NonemptyWord A) :
    cauchyProdDist p q w = cauchyProd p q w := by rfl

end StochasticLanguages

section MetricsAndDivergences

variable {A : Type*}

/-- Pointwise absolute differences between two stochastic languages are summable. -/
theorem summable_abs_sub (p q : StochasticLanguage A) :
    Summable (fun w ↦ |p w - q w|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun w ↦ ?_)
    (p.summable.add q.summable)
  calc |p w - q w| ≤ |p w| + |q w| := abs_sub (p w) (q w)
    _ = p w + q w := by rw [abs_of_nonneg (p.apply_nonneg w), abs_of_nonneg (q.apply_nonneg w)]

/-- The `ℓ₁` distance `‖p - q‖₁ = ∑_{w ∈ A⁺} |p(w) - q(w)|` between stochastic languages. -/
noncomputable def l1Dist (p q : StochasticLanguage A) : ℝ :=
  ∑' w, |p w - q w|

/-- Unfolding identity for `l1Dist`. -/
theorem l1Dist_eq (p q : StochasticLanguage A) :
    l1Dist p q = ∑' w, |p w - q w| := by
  rfl

/-- The `ℓ₁` distance is non-negative. -/
theorem l1Dist_nonneg (p q : StochasticLanguage A) : 0 ≤ l1Dist p q :=
  tsum_nonneg fun _ ↦ abs_nonneg _

/-- `‖p - p‖₁ = 0`. -/
@[simp]
theorem l1Dist_self (p : StochasticLanguage A) : l1Dist p p = 0 := by
  rw [l1Dist_eq p p]
  simp

/-- Symmetry of `ℓ₁` distance. -/
theorem l1Dist_comm (p q : StochasticLanguage A) : l1Dist p q = l1Dist q p := by
  simp only [l1Dist, abs_sub_comm]

/-- Triangle inequality for `ℓ₁` distance. -/
theorem l1Dist_triangle (p q r : StochasticLanguage A) :
    l1Dist p r ≤ l1Dist p q + l1Dist q r := by
  unfold l1Dist
  rw [← (summable_abs_sub p q).tsum_add (summable_abs_sub q r)]
  exact (summable_abs_sub p r).tsum_le_tsum (fun w ↦ abs_sub_le (p w) (q w) (r w))
    ((summable_abs_sub p q).add (summable_abs_sub q r))

/-- Pointwise bound `|p w - q w| ≤ ‖p - q‖₁`. -/
theorem abs_sub_le_l1Dist (p q : StochasticLanguage A) (w : NonemptyWord A) :
    |p w - q w| ≤ l1Dist p q :=
  le_hasSum (summable_abs_sub p q).hasSum w fun _ _ ↦ abs_nonneg _

/-- `‖p - q‖₁ ≤ 2` for all stochastic languages `p, q`. -/
theorem l1Dist_le_two (p q : StochasticLanguage A) : l1Dist p q ≤ 2 := by
  unfold l1Dist
  have hle : ∑' w, |p w - q w| ≤ ∑' w, (p w + q w) :=
    (summable_abs_sub p q).tsum_le_tsum (fun w ↦ by
      calc |p w - q w| ≤ |p w| + |q w| := abs_sub _ _
        _ = p w + q w := by
          rw [abs_of_nonneg (p.apply_nonneg w), abs_of_nonneg (q.apply_nonneg w)])
      (p.summable.add q.summable)
  calc ∑' w, |p w - q w| ≤ ∑' w, (p w + q w) := hle
    _ = (∑' w, p w) + (∑' w, q w) := p.summable.tsum_add q.summable
    _ = 2 := by norm_num

/-- `‖p - q‖₁ = 0` if and only if `p = q`. -/
theorem l1Dist_eq_zero_iff (p q : StochasticLanguage A) : l1Dist p q = 0 ↔ p = q := by
  constructor
  · intro h
    ext w
    have hle := abs_sub_le_l1Dist p q w
    have habs : |p w - q w| = 0 := le_antisymm (h ▸ hle) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  · rintro rfl
    exact l1Dist_self p

/-- The `ℓ_∞` (supremum) distance `sup_w |p(w) - q(w)|` between stochastic languages. -/
noncomputable def linftyDist (p q : StochasticLanguage A) : ℝ :=
  ⨆ w, |p w - q w|

/-- Unfolding identity for `linftyDist`. -/
theorem linftyDist_eq (p q : StochasticLanguage A) :
    linftyDist p q = ⨆ w, |p w - q w| := by
  rfl

/-- The pointwise distances `|p w - q w|` are bounded above by `l1Dist p q`. -/
theorem bddAbove_abs_sub (p q : StochasticLanguage A) :
    BddAbove (Set.range fun w ↦ |p w - q w|) :=
  ⟨l1Dist p q, by rintro _ ⟨w, rfl⟩; exact abs_sub_le_l1Dist p q w⟩

/-- `‖p - q‖_∞ ≤ ‖p - q‖₁`. -/
theorem linftyDist_le_l1Dist (p q : StochasticLanguage A) :
    linftyDist p q ≤ l1Dist p q := by
  unfold linftyDist
  by_cases hne : Nonempty (NonemptyWord A)
  · exact ciSup_le fun w ↦ abs_sub_le_l1Dist p q w
  · have : IsEmpty (NonemptyWord A) := not_nonempty_iff.mp hne
    rw [Real.iSup_of_isEmpty]
    exact l1Dist_nonneg p q

/-- Pointwise bound `|p w - q w| ≤ ‖p - q‖_∞`. -/
theorem abs_sub_le_linftyDist (p q : StochasticLanguage A) (w : NonemptyWord A) :
    |p w - q w| ≤ linftyDist p q :=
  le_ciSup (bddAbove_abs_sub p q) w

/-- Tail mass `P(|w| > θ) = ∑_{|w| > θ} P(w)`. -/
noncomputable def tailMass (p : StochasticLanguage A) (θ : ℕ) : ℝ :=
  ∑' w, if θ < w.length then p w else 0

/-- Unfolding identity for `tailMass`. -/
theorem tailMass_eq (p : StochasticLanguage A) (θ : ℕ) :
    tailMass p θ = ∑' w, if θ < w.length then p w else 0 := by rfl

/-- Tail mass `P(|w| ≥ t) = ∑_{|w| ≥ t} P(w)` for real threshold `t` (`def:subexp`). -/
noncomputable def tailMassGe (p : StochasticLanguage A) (t : ℝ) : ℝ :=
  ∑' w, if t ≤ (w.length : ℝ) then p w else 0

/-- Unfolding identity for `tailMassGe`. -/
theorem tailMassGe_eq (p : StochasticLanguage A) (t : ℝ) :
    tailMassGe p t = ∑' w, if t ≤ (w.length : ℝ) then p w else 0 := by rfl

/-- The tail terms `if θ < w.length then p w else 0` are summable. -/
theorem summable_tailMass (p : StochasticLanguage A) (θ : ℕ) :
    Summable (fun w ↦ if θ < w.length then p w else 0) :=
  Summable.of_nonneg_of_le (fun w ↦ by split_ifs <;> [exact p.nonneg w; exact le_rfl])
    (fun w ↦ by split_ifs <;> [exact le_rfl; exact p.nonneg w]) p.summable

/-- The `tailMassGe` terms are summable. -/
theorem summable_tailMassGe (p : StochasticLanguage A) (t : ℝ) :
    Summable (fun w ↦ if t ≤ (w.length : ℝ) then p w else 0) :=
  Summable.of_nonneg_of_le (fun w ↦ by split_ifs <;> [exact p.nonneg w; exact le_rfl])
    (fun w ↦ by split_ifs <;> [exact le_rfl; exact p.nonneg w]) p.summable

/-- `tailMass` is non-negative. -/
theorem tailMass_nonneg (p : StochasticLanguage A) (θ : ℕ) : 0 ≤ tailMass p θ :=
  tsum_nonneg fun w ↦ by split_ifs <;> [exact p.nonneg w; exact le_rfl]

/-- `tailMass` is antitone in the threshold `θ`. -/
theorem tailMass_anti (p : StochasticLanguage A) {θ₁ θ₂ : ℕ} (h : θ₁ ≤ θ₂) :
    tailMass p θ₂ ≤ tailMass p θ₁ := by
  refine (summable_tailMass p θ₂).tsum_le_tsum (fun w ↦ ?_) (summable_tailMass p θ₁)
  split_ifs with h2 h1
  · exact le_rfl
  · omega
  · exact p.nonneg w
  · exact le_rfl

/-- `tailMassGe` at natural threshold `θ + 1` equals `tailMass p θ`. -/
theorem tailMassGe_nat_succ (p : StochasticLanguage A) (θ : ℕ) :
    tailMassGe p (θ + 1 : ℕ) = tailMass p θ := by
  rw [tailMassGe_eq p, tailMass_eq p]
  congr 1
  ext w
  have hiff : ((θ + 1 : ℕ) : ℝ) ≤ (w.length : ℝ) ↔ θ < w.length := by
    rw [Nat.cast_le]
    omega
  rw [if_congr hiff rfl rfl]

/-- A stochastic language `P` is *sub-exponential* (`def:subexp`, `main.tex:761-767`) if there
exist constants `c > 0` and `K > 0` such that `P(|w| ≥ t) ≤ c * exp(-t / K)` for all `t ≥ 0`. -/
def IsSubexponentialDist (p : StochasticLanguage A) : Prop :=
  ∃ c > 0, ∃ K > 0, ∀ t : ℝ, 0 ≤ t → tailMassGe p t ≤ c * Real.exp (-t / K)

/-- Characterization of `IsSubexponentialDist`. -/
theorem isSubexponentialDist_iff {p : StochasticLanguage A} :
    IsSubexponentialDist p ↔
      ∃ c > 0, ∃ K > 0, ∀ t : ℝ, 0 ≤ t → tailMassGe p t ≤ c * Real.exp (-t / K) := Iff.rfl

/-- Kullback–Leibler divergence `D_KL(P ‖ Q)` (`main.tex:771-783`), defined via Mathlib's
canonical `InformationTheory.klDiv` on the induced probability measures. -/
noncomputable def klDivergence (p q : StochasticLanguage A) : ℝ≥0∞ :=
  InformationTheory.klDiv p.toPMF.toMeasure q.toPMF.toMeasure

/-- Self KL divergence vanishes. -/
@[simp]
theorem klDivergence_self (p : StochasticLanguage A) : klDivergence p p = 0 :=
  InformationTheory.klDiv_self p.toPMF.toMeasure

/-- If `P(w) > 0` and `Q(w) = 0` for some word `w`, then `D_KL(P ‖ Q) = ∞` (`main.tex:782`). -/
theorem klDivergence_eq_top_of_pos_of_zero [Countable A] {p q : StochasticLanguage A}
    {w : NonemptyWord A} (hp : 0 < p w) (hq : q w = 0) :
    klDivergence p q = ⊤ := by
  unfold klDivergence
  apply InformationTheory.klDiv_of_not_ac
  rw [Cslib.Probability.PMF.toMeasure_absolutelyContinuous_iff]
  intro hsub
  have hmem : w ∈ p.toPMF.support := by
    rw [PMF.mem_support_iff, StochasticLanguage.toPMF_apply]
    exact (ENNReal.ofReal_pos.mpr hp).ne'
  have hmemq : w ∈ q.toPMF.support := hsub hmem
  rw [PMF.mem_support_iff, StochasticLanguage.toPMF_apply, hq, ENNReal.ofReal_zero] at hmemq
  exact hmemq rfl

end MetricsAndDivergences

section Examples

/-- Grouping a `HasSum` over `NonemptyWord A` by word length `n + 1`. -/
theorem hasSum_nonemptyWord_iff_sigma {A : Type*} [Fintype A]
    {f : NonemptyWord A → ℝ} (hf : ∀ w, 0 ≤ f w) {s : ℝ} :
    HasSum f s ↔ HasSum (fun n : ℕ ↦ ∑ v : Fin (n + 1) → A, f (NonemptyWord.ofFn v)) s := by
  rw [← NonemptyWord.equivSigma.symm.hasSum_iff]
  constructor
  · intro h
    exact h.sigma (fun n ↦ hasSum_fintype fun v : Fin (n + 1) → A ↦ f (NonemptyWord.ofFn v))
  · intro h
    have hsum : Summable (fun p : Σ n : ℕ, Fin (n + 1) → A ↦ f (NonemptyWord.ofFn p.2)) := by
      rw [summable_sigma_of_nonneg (fun p ↦ hf _)]
      refine ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
      simpa [tsum_fintype] using h.summable
    exact h.sigma_of_hasSum
      (fun n ↦ hasSum_fintype fun v : Fin (n + 1) → A ↦ f (NonemptyWord.ofFn v)) hsum

/-- Example 1 (`ex:zeta-example`, `main.tex:201-207`): the formal power series
`μ(w) = 1 / |w|²` over the singleton alphabet `Unit`. -/
noncomputable def zetaSeries : FiniteWeightSeries Unit where
  weight w := 1 / (w.length : ℝ) ^ 2
  nonneg w := by positivity
  summable := by
    have h : HasSum (fun w : NonemptyWord Unit ↦ (1 : ℝ) / (w.length : ℝ) ^ 2)
        (Real.pi ^ 2 / 6) := by
      rw [hasSum_nonemptyWord_iff_sigma (fun _ ↦ by positivity)]
      simp only [NonemptyWord.length_ofFn, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_unit, one_pow, one_smul]
      have hz := hasSum_zeta_two
      rw [← hasSum_nat_add_iff' 1] at hz
      simpa [Nat.cast_add, Nat.cast_one] using hz
    exact h.summable

/-- Total weight of `zetaSeries` is `π² / 6` (`ex:zeta-example`, `main.tex:204`). -/
theorem zetaSeries_totalWeight : zetaSeries.totalWeight = Real.pi ^ 2 / 6 := by
  have h : HasSum (fun w : NonemptyWord Unit ↦ (1 : ℝ) / (w.length : ℝ) ^ 2)
      (Real.pi ^ 2 / 6) := by
    rw [hasSum_nonemptyWord_iff_sigma (fun _ ↦ by positivity)]
    simp only [NonemptyWord.length_ofFn, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_unit, one_pow, one_smul]
    have hz := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at hz
    simpa [Nat.cast_add, Nat.cast_one] using hz
  exact h.tsum_eq

/-- Normalized zeta stochastic language `w ↦ (6 / π²) / |w|²` (`ex:zeta-example`,
`main.tex:206`). -/
noncomputable def zetaDist : StochasticLanguage Unit :=
  zetaSeries.normalize (by rw [zetaSeries_totalWeight]; positivity)

/-- Pointwise formula for `zetaDist`. -/
theorem zetaDist_apply (w : NonemptyWord Unit) :
    zetaDist w = (6 / Real.pi ^ 2) * (1 / (w.length : ℝ) ^ 2) := by
  simp only [zetaDist, FiniteWeightSeries.normalize_apply, zetaSeries_totalWeight]
  change (1 / (w.length : ℝ) ^ 2) / (Real.pi ^ 2 / 6) = _
  field_simp

/-- The zeta distribution does not have a finite first moment (`main.tex:769`). -/
theorem zetaDist_not_summable_length :
    ¬ Summable (fun w : NonemptyWord Unit ↦ (w.length : ℝ) * zetaDist w) := by
  intro hsum
  have hsigma : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
      ((6 / Real.pi ^ 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2))) := by
    have hnonneg : ∀ w : NonemptyWord Unit, 0 ≤ (w.length : ℝ) * zetaDist w :=
      fun w ↦ mul_nonneg (Nat.cast_nonneg _) (zetaDist.nonneg w)
    have h := (hasSum_nonemptyWord_iff_sigma hnonneg).mp hsum.hasSum
    simpa [NonemptyWord.length_ofFn, zetaDist_apply] using h.summable
  have hharm : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) := by
    have h' := hsigma.mul_left (Real.pi ^ 2 / 6)
    refine h'.congr fun n ↦ ?_
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  have hharm0 : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hharm)
  exact Real.not_summable_natCast_inv hharm0

/-- The zeta distribution is not sub-exponential (`main.tex:769`). -/
theorem zetaDist_not_subexponential : ¬ IsSubexponentialDist zetaDist := by
  rintro ⟨c, hc, K, hK, hbound⟩
  have hmono : ∀ n : ℕ, (6 / Real.pi ^ 2) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤
      c * Real.exp (-((n + 1 : ℕ) : ℝ) / K) := by
    intro n
    let w : NonemptyWord Unit := NonemptyWord.ofFn (fun _ : Fin (n + 1) ↦ ())
    have hle1 : zetaDist w ≤ tailMassGe zetaDist ((n + 1 : ℕ) : ℝ) := by
      unfold tailMassGe
      have h := le_hasSum (summable_tailMassGe zetaDist ((n + 1 : ℕ) : ℝ)).hasSum w
        (fun u _ ↦ by split_ifs <;> [exact zetaDist.nonneg u; exact le_rfl])
      simpa [w, NonemptyWord.length_ofFn] using h
    have hle2 := hbound ((n + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
    have hw : zetaDist w = (6 / Real.pi ^ 2) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [zetaDist_apply]
      simp [w, NonemptyWord.length_ofFn, div_eq_mul_inv]
    linarith
  have hsum_bound : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
      zetaDist (NonemptyWord.ofFn (fun _ : Fin (n + 1) ↦ ()))) := by
    have h1 : Summable (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) * (c * Real.exp (-((n + 1 : ℕ) : ℝ) / K))) := by
      have hr : Real.exp (-(1 : ℝ) / K) < 1 := by
        rw [Real.exp_lt_one_iff]
        exact div_neg_of_neg_of_pos (by norm_num) hK
      have hmul : Summable (fun n : ℕ ↦ (n : ℝ) * (Real.exp (-(1 : ℝ) / K)) ^ n) :=
        (hasSum_coe_mul_geometric_of_norm_lt_one (by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hr)).summable
      have hcomb := (hmul.add (summable_geometric_of_lt_one (Real.exp_nonneg _) hr)).mul_left
        (c * Real.exp (-(1 : ℝ) / K))
      refine hcomb.congr fun n ↦ ?_
      rw [← Real.exp_nat_mul]
      have hexp : Real.exp (-(1 : ℝ) / K) * Real.exp ((n : ℝ) * (-(1 : ℝ) / K)) =
          Real.exp (-((n + 1 : ℕ) : ℝ) / K) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      calc c * Real.exp (-(1 : ℝ) / K) *
            ((n : ℝ) * Real.exp ((n : ℝ) * (-(1 : ℝ) / K)) +
              Real.exp ((n : ℝ) * (-(1 : ℝ) / K)))
          = ((n : ℝ) + 1) * (c * (Real.exp (-(1 : ℝ) / K) *
              Real.exp ((n : ℝ) * (-(1 : ℝ) / K)))) := by ring
        _ = ((n + 1 : ℕ) : ℝ) * (c * Real.exp (-((n + 1 : ℕ) : ℝ) / K)) := by
            rw [hexp]; push_cast; ring
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (zetaDist.nonneg _))
      (fun n ↦ ?_) h1
    rw [zetaDist_apply, NonemptyWord.length_ofFn]
    have h := hmono n
    rw [div_eq_mul_inv] at h
    exact mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv] using h) (Nat.cast_nonneg _)
  apply zetaDist_not_summable_length
  have hnonneg : ∀ w : NonemptyWord Unit, 0 ≤ (w.length : ℝ) * zetaDist w :=
    fun w ↦ mul_nonneg (Nat.cast_nonneg _) (zetaDist.nonneg w)
  have htotal : HasSum (fun w : NonemptyWord Unit ↦ (w.length : ℝ) * zetaDist w)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) *
        zetaDist (NonemptyWord.ofFn (fun _ : Fin (n + 1) ↦ ()))) := by
    rw [hasSum_nonemptyWord_iff_sigma hnonneg]
    convert hsum_bound.hasSum using 1
    ext n
    simp [NonemptyWord.length_ofFn]
  exact htotal.summable

/-- Example 2 (`ex:poisson-power-series`, `main.tex:209-217`): the formal power series
`μ(w) = λ^|w| / (|w|! · 3^|w|)` over a 3-letter alphabet `Fin 3` for `λ > 0`. -/
noncomputable def poissonSeries (lam : ℝ) (h0 : 0 < lam) : FiniteWeightSeries (Fin 3) where
  weight w := lam ^ w.length / ((w.length.factorial : ℝ) * 3 ^ w.length)
  nonneg w := by positivity
  summable := by
    have h : HasSum (fun w : NonemptyWord (Fin 3) ↦
        lam ^ w.length / ((w.length.factorial : ℝ) * 3 ^ w.length)) (Real.exp lam - 1) := by
      rw [hasSum_nonemptyWord_iff_sigma (fun _ ↦ by positivity)]
      have hexp : HasSum (fun n : ℕ ↦ lam ^ n / (n.factorial : ℝ)) (Real.exp lam) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp lam
      rw [← hasSum_nat_add_iff' 1] at hexp
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hexp
      convert hexp using 1
      ext n
      simp only [NonemptyWord.length_ofFn, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have h3 : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp
    exact h.summable

/-- Total weight of `poissonSeries` is `e^λ - 1` (`ex:poisson-power-series`, `main.tex:213`). -/
theorem poissonSeries_totalWeight (lam : ℝ) (h0 : 0 < lam) :
    (poissonSeries lam h0).totalWeight = Real.exp lam - 1 := by
  have h : HasSum (fun w : NonemptyWord (Fin 3) ↦
      lam ^ w.length / ((w.length.factorial : ℝ) * 3 ^ w.length)) (Real.exp lam - 1) := by
    rw [hasSum_nonemptyWord_iff_sigma (fun _ ↦ by positivity)]
    have hexp : HasSum (fun n : ℕ ↦ lam ^ n / (n.factorial : ℝ)) (Real.exp lam) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp lam
    rw [← hasSum_nat_add_iff' 1] at hexp
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hexp
    convert hexp using 1
    ext n
    simp only [NonemptyWord.length_ofFn, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h3 : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    field_simp
  exact h.tsum_eq

/-- Normalized Poisson stochastic language (`ex:poisson-power-series`, `main.tex:216`). -/
noncomputable def poissonDist (lam : ℝ) (h0 : 0 < lam) : StochasticLanguage (Fin 3) :=
  (poissonSeries lam h0).normalize (by
    rw [poissonSeries_totalWeight]
    linarith [Real.one_lt_exp_iff.mpr h0])

/-- The Poisson stochastic language is sub-exponential (`main.tex:769`). -/
theorem poissonDist_isSubexponential (lam : ℝ) (h0 : 0 < lam) :
    IsSubexponentialDist (poissonDist lam h0) := by
  refine ⟨Real.exp (lam * Real.exp 1) / (Real.exp lam - 1), ?_, 1, zero_lt_one, ?_⟩
  · have hpos : 0 < Real.exp lam - 1 := by linarith [Real.one_lt_exp_iff.mpr h0]
    positivity
  · intro t _
    have hdenom : 0 < Real.exp lam - 1 := by linarith [Real.one_lt_exp_iff.mpr h0]
    have hmarkov : ∀ w : NonemptyWord (Fin 3),
        (if t ≤ (w.length : ℝ) then poissonDist lam h0 w else 0) ≤
          Real.exp (-t) * (Real.exp (w.length : ℝ) * poissonDist lam h0 w) := by
      intro w
      split_ifs with ht
      · have hle : 1 ≤ Real.exp (-t) * Real.exp (w.length : ℝ) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          linarith
        calc poissonDist lam h0 w = 1 * poissonDist lam h0 w := (one_mul _).symm
          _ ≤ (Real.exp (-t) * Real.exp (w.length : ℝ)) * poissonDist lam h0 w :=
              mul_le_mul_of_nonneg_right hle ((poissonDist lam h0).nonneg w)
          _ = Real.exp (-t) * (Real.exp (w.length : ℝ) * poissonDist lam h0 w) := mul_assoc _ _ _
      · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _)
          ((poissonDist lam h0).nonneg w))
    have hmgf : HasSum (fun w : NonemptyWord (Fin 3) ↦
        Real.exp (w.length : ℝ) * poissonDist lam h0 w)
        ((Real.exp (lam * Real.exp 1) - 1) / (Real.exp lam - 1)) := by
      rw [hasSum_nonemptyWord_iff_sigma (fun w ↦ mul_nonneg (Real.exp_nonneg _)
        ((poissonDist lam h0).apply_nonneg w))]
      have hexp : HasSum (fun n : ℕ ↦ (lam * Real.exp 1) ^ n / (n.factorial : ℝ))
          (Real.exp (lam * Real.exp 1)) := by
        have h := NormedSpace.expSeries_div_hasSum_exp (lam * Real.exp 1)
        rwa [← Real.exp_eq_exp_ℝ] at h
      rw [← hasSum_nat_add_iff' 1] at hexp
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hexp
      have hdiv := hexp.div_const (Real.exp lam - 1)
      convert hdiv using 1
      ext n
      have hterm : ∀ x : Fin (n + 1) → Fin 3,
          Real.exp ((NonemptyWord.ofFn x).length : ℝ) * poissonDist lam h0 (NonemptyWord.ofFn x) =
            Real.exp ((n + 1 : ℕ) : ℝ) *
              (lam ^ (n + 1) / (((n + 1).factorial : ℝ) * 3 ^ (n + 1)) / (Real.exp lam - 1)) := by
        intro x
        rw [NonemptyWord.length_ofFn, poissonDist, FiniteWeightSeries.normalize_apply,
          poissonSeries_totalWeight]
        change Real.exp ((n + 1 : ℕ) : ℝ) *
            (lam ^ (NonemptyWord.ofFn x).length /
              (((NonemptyWord.ofFn x).length.factorial : ℝ) * 3 ^ (NonemptyWord.ofFn x).length) /
              (Real.exp lam - 1)) = _
        rw [NonemptyWord.length_ofFn]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul]
      have hexpn : Real.exp ((n + 1 : ℕ) : ℝ) = (Real.exp 1) ^ (n + 1) := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [hexpn, mul_pow]
      push_cast
      have h3 : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      field_simp
    have htsum : tailMassGe (poissonDist lam h0) t ≤
        Real.exp (-t) * ((Real.exp (lam * Real.exp 1) - 1) / (Real.exp lam - 1)) := by
      unfold tailMassGe
      have hmul := hmgf.mul_left (Real.exp (-t))
      exact (summable_tailMassGe _ _).tsum_le_tsum hmarkov hmul.summable |>.trans_eq hmul.tsum_eq
    have hnum : (Real.exp (lam * Real.exp 1) - 1) / (Real.exp lam - 1) ≤
        Real.exp (lam * Real.exp 1) / (Real.exp lam - 1) :=
      div_le_div_of_nonneg_right (by linarith) hdenom.le
    calc tailMassGe (poissonDist lam h0) t
        ≤ Real.exp (-t) * ((Real.exp (lam * Real.exp 1) - 1) / (Real.exp lam - 1)) := htsum
      _ ≤ Real.exp (-t) * (Real.exp (lam * Real.exp 1) / (Real.exp lam - 1)) :=
          mul_le_mul_of_nonneg_left hnum (Real.exp_nonneg _)
      _ = Real.exp (lam * Real.exp 1) / (Real.exp lam - 1) * Real.exp (-t / 1) := by
          rw [div_one, mul_comm]

end Examples

end Papers.arxiv_2508_03826
