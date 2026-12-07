/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Chernov, "On the generators of
   coordinate algebras of affine ind-varieties", arXiv:2507.22408 (v3),
   https://arxiv.org/abs/2507.22408. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Basic.Countable.Small
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Constructions

/-!
# Projective Systems of Algebras and $\mathbb{K}^{\infty}$

This file develops the inverse-limit and countable-product infrastructure needed for the
coordinate algebras of affine ind-varieties (`arXiv:2507.22408v3`):

- Sequential projective systems `ProjSystem K` of commutative `K`-algebras indexed by `ℕ`, their
  inverse limits `ProjLimit S` equipped with the inverse-limit topology from the discrete
  topologies on the stages, and continuity of induced morphisms.
- Surjectivity of $\varprojlim$ along `ℕ` for a levelwise surjective morphism whose kernel system
  has surjective transition maps (Mittag-Leffler along `ℕ`).
- Non-Noetherianity and absence of a countable generating set over `K` for the countable product
  algebra $\mathbb{K}^{\infty} = \prod_{i \in \mathbb{N}} \mathbb{K}$, together with the
  isomorphism $\varprojlim_n \mathbb{K}^n \simeqₐ[\mathbb{K}] \mathbb{K}^{\infty}$.

## Main declarations

- `Papers.arxiv_2507_22408.ProjSystem`: projective system of `K`-algebras indexed by `ℕ`.
- `Papers.arxiv_2507_22408.ProjLimit`: inverse limit of a sequential projective system.
- `Papers.arxiv_2507_22408.ProjSystemHom.surjective_limit_of_ker_surjective`: exactness of
  $\varprojlim$ along `ℕ` under surjective kernel transition maps.
- `Papers.arxiv_2507_22408.not_isNoetherianRing_kInfty`: $\mathbb{K}^{\infty}$ is not
  Noetherian.
- `Papers.arxiv_2507_22408.not_countable_algebra_generators_kInfty`: $\mathbb{K}^{\infty}$ has
  no countable set of `K`-algebra generators.
- `Papers.arxiv_2507_22408.finProdLimitAlgEquiv`: $\varprojlim_n (\mathrm{Fin}\,n \to K)
  \simeqₐ[K] (\mathbb{N} \to K)$.

## Source correspondence

- Standing notation $\mathbb{K}^{\infty}$ (`main.tex`, line 119).
- Exactness of $\varprojlim$ (`main.tex`, line 205, citing
  Atiyah-Macdonald Proposition 10.2 and Weibel Proposition 3.5.7).
- Non-Noetherianity and uncountable generation of $\mathbb{K}^{\infty}$
  (`main.tex`, lines 216, 227).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_22408

open scoped Papers.arxiv_2507_22408

universe u v w

/-- A sequential projective system of commutative `K`-algebras indexed by `ℕ`. -/
structure ProjSystem (K : Type u) [CommRing K] where
  /-- The algebra at stage `n`. -/
  obj : ℕ → Type v
  /-- Commutative ring structure at stage `n`. -/
  [commRing : ∀ n, CommRing (obj n)]
  /-- `K`-algebra structure at stage `n`. -/
  [algebra : ∀ n, Algebra K (obj n)]
  /-- Transition homomorphism from stage `n + 1` to stage `n`. -/
  map : ∀ n, obj (n + 1) →ₐ[K] obj n

attribute [scoped instance] ProjSystem.commRing ProjSystem.algebra

namespace ProjSystem

variable {K : Type u} [CommRing K]

/-- Iterated transition homomorphism from stage `m` to stage `n` for `n ≤ m`. -/
def transition (S : ProjSystem.{u, v} K) : ∀ {n m : ℕ}, n ≤ m → S.obj m →ₐ[K] S.obj n
  | _, 0, h => by
    obtain rfl : _ = 0 := Nat.eq_zero_of_le_zero h
    exact AlgHom.id K (S.obj 0)
  | n, m + 1, h =>
    if hnm : n = m + 1 then
      hnm ▸ AlgHom.id K (S.obj (m + 1))
    else
      (transition S (Nat.lt_succ_iff.mp (lt_of_le_of_ne h hnm))).comp (S.map m)

@[simp]
lemma transition_self (S : ProjSystem.{u, v} K) (n : ℕ) :
    S.transition (le_refl n) = AlgHom.id K (S.obj n) := by
  cases n <;> simp [transition]

lemma transition_succ_right (S : ProjSystem.{u, v} K) {n m : ℕ} (h : n ≤ m) :
    S.transition (Nat.le_succ_of_le h) = (S.transition h).comp (S.map m) := by
  have hne : n ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp [transition, hne]

lemma transition_comp (S : ProjSystem.{u, v} K) {k n m : ℕ} (hkn : k ≤ n) (hnm : n ≤ m) :
    (S.transition hkn).comp (S.transition hnm) = S.transition (le_trans hkn hnm) := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hnm
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · simp
    · have hnm' : n ≤ m := Nat.lt_succ_iff.mp hlt
      rw [S.transition_succ_right hnm', ← AlgHom.comp_assoc, ih hnm',
        S.transition_succ_right (le_trans hkn hnm')]

end ProjSystem

/-- The inverse limit $\varprojlim_{n \in \mathbb{N}} S_n$ of a sequential projective system of
commutative `K`-algebras. -/
@[ext]
structure ProjLimit {K : Type u} [CommRing K] (S : ProjSystem.{u, v} K) : Type v where
  /-- The component at stage `n`. -/
  val : ∀ n, S.obj n
  /-- Compatibility along transition maps. -/
  compatible : ∀ n, S.map n (val (n + 1)) = val n

namespace ProjLimit

variable {K : Type u} [CommRing K] {S : ProjSystem.{u, v} K}

lemma val_transition (x : ProjLimit S) {n m : ℕ} (h : n ≤ m) :
    S.transition h (x.val m) = x.val n := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hnm : n ≤ m := Nat.lt_succ_iff.mp hlt
      rw [S.transition_succ_right hnm, AlgHom.comp_apply, x.compatible m, ih hnm]

instance : Zero (ProjLimit S) where
  zero := ⟨0, fun n ↦ by simp⟩

instance : One (ProjLimit S) where
  one := ⟨1, fun n ↦ by simp⟩

instance : Add (ProjLimit S) where
  add x y := ⟨x.val + y.val, fun n ↦ by simp [x.compatible n, y.compatible n]⟩

instance : Neg (ProjLimit S) where
  neg x := ⟨-x.val, fun n ↦ by simp [x.compatible n]⟩

instance : Sub (ProjLimit S) where
  sub x y := ⟨x.val - y.val, fun n ↦ by simp [x.compatible n, y.compatible n]⟩

instance : Mul (ProjLimit S) where
  mul x y := ⟨x.val * y.val, fun n ↦ by simp [x.compatible n, y.compatible n]⟩

instance : SMul ℕ (ProjLimit S) where
  smul c x := ⟨c • x.val, fun n ↦ by simp [x.compatible n]⟩

instance : SMul ℤ (ProjLimit S) where
  smul c x := ⟨c • x.val, fun n ↦ by simp [x.compatible n]⟩

instance : Pow (ProjLimit S) ℕ where
  pow x k := ⟨x.val ^ k, fun n ↦ by simp [x.compatible n]⟩

instance : NatCast (ProjLimit S) where
  natCast c := ⟨Nat.cast c, fun n ↦ by simp⟩

instance : IntCast (ProjLimit S) where
  intCast c := ⟨Int.cast c, fun n ↦ by simp⟩

instance : CommRing (ProjLimit S) :=
  Function.Injective.commRing ProjLimit.val (fun _ _ h ↦ ProjLimit.ext h)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp] lemma val_zero (n : ℕ) : (0 : ProjLimit S).val n = 0 := rfl
@[simp] lemma val_one (n : ℕ) : (1 : ProjLimit S).val n = 1 := rfl
@[simp] lemma val_add (x y : ProjLimit S) (n : ℕ) : (x + y).val n = x.val n + y.val n := rfl
@[simp] lemma val_mul (x y : ProjLimit S) (n : ℕ) : (x * y).val n = x.val n * y.val n := rfl

instance : SMul K (ProjLimit S) where
  smul c x := ⟨c • x.val, fun n ↦ by simp [x.compatible n]⟩

instance : Algebra K (ProjLimit S) where
  algebraMap :=
    { toFun := fun c ↦ ⟨fun n ↦ algebraMap K (S.obj n) c, fun n ↦ by simp⟩
      map_one' := by ext n; simp
      map_mul' := fun a b ↦ by ext n; simp
      map_zero' := by ext n; simp
      map_add' := fun a b ↦ by ext n; simp }
  commutes' := fun c x ↦ by ext n; exact Algebra.commutes c (x.val n)
  smul_def' := fun c x ↦ by ext n; exact Algebra.smul_def c (x.val n)

@[simp]
lemma val_algebraMap (c : K) (n : ℕ) :
    (algebraMap K (ProjLimit S) c).val n = algebraMap K (S.obj n) c := rfl

/-- The canonical `K`-algebra projection $\varprojlim S_n \to S_k$. -/
def proj (S : ProjSystem.{u, v} K) (k : ℕ) : ProjLimit S →ₐ[K] S.obj k where
  toFun x := x.val k
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp]
lemma proj_apply (x : ProjLimit S) (k : ℕ) : proj S k x = x.val k := rfl

/-- If every transition homomorphism `S.map n : S.obj (n + 1) →ₐ[K] S.obj n` is surjective, then
each canonical projection `ProjLimit.proj S k : ProjLimit S →ₐ[K] S.obj k` is surjective. -/
theorem proj_surjective (hsurj : ∀ n, Function.Surjective (S.map n)) (k : ℕ) :
    Function.Surjective (proj S k) := by
  intro a
  let up : ∀ d : ℕ, S.obj (k + d) :=
    Nat.rec a (fun d prev ↦ Classical.choose (hsurj (k + d) prev))
  have hup : ∀ d : ℕ, S.map (k + d) (up (d + 1)) = up d := fun d ↦
    Classical.choose_spec (hsurj (k + d) (up d))
  let x : ∀ n : ℕ, S.obj n := fun n ↦
    if h : n ≤ k then S.transition h a
    else (Nat.add_sub_of_le (Nat.le_of_not_le h)) ▸ up (n - k)
  have hcast : ∀ {p q : ℕ} (hpq : p = q) (he : k + p = k + q), he ▸ up p = up q := by
    rintro p _ rfl he
    rfl
  have hx_add : ∀ d : ℕ, x (k + d) = up d := by
    intro d
    cases d with
    | zero =>
      simp only [x, Nat.add_zero, le_refl, ↓reduceDIte, ProjSystem.transition_self, AlgHom.id_apply]
      rfl
    | succ d =>
      have hnot : ¬ k + (d + 1) ≤ k := by omega
      simp only [x, hnot, ↓reduceDIte]
      exact hcast (Nat.add_sub_cancel_left k (d + 1)) _
  refine ⟨⟨x, fun n ↦ ?_⟩, ?_⟩
  · by_cases h : n + 1 ≤ k
    · have h' : n ≤ k := Nat.le_of_succ_le h
      simp only [x, h, h', ↓reduceDIte]
      have hmap : S.transition (Nat.le_succ n) = S.map n := by
        rw [S.transition_succ_right (le_refl n), S.transition_self, AlgHom.id_comp]
      rw [← hmap, ← AlgHom.comp_apply, S.transition_comp (Nat.le_succ n) h]
    · have hkn : k ≤ n := by omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
      have hx1 : x (k + d + 1) = up (d + 1) := hx_add (d + 1)
      rw [hx1, hup d, hx_add d]
  · exact hx_add 0

/-- The inverse-limit topology on `ProjLimit S`, induced from the product of discrete topologies
on the stages `S.obj n`. -/
instance instTopologicalSpace : TopologicalSpace (ProjLimit S) :=
  let _ : ∀ n, TopologicalSpace (S.obj n) := fun _ ↦ ⊥
  TopologicalSpace.induced (fun x : ProjLimit S ↦ x.val) Pi.topologicalSpace

lemma continuous_proj (k : ℕ) :
    let _ : TopologicalSpace (S.obj k) := ⊥
    Continuous (proj S k) := by
  let _ : ∀ n, TopologicalSpace (S.obj n) := fun _ ↦ ⊥
  exact (continuous_pi_iff.mp continuous_induced_dom) k

instance instIsTopologicalRing : IsTopologicalRing (ProjLimit S) := by
  let _ : ∀ n, TopologicalSpace (S.obj n) := fun _ ↦ ⊥
  refine
    { continuous_add := continuous_induced_rng.mpr (continuous_pi fun n ↦ ?_)
      continuous_mul := continuous_induced_rng.mpr (continuous_pi fun n ↦ ?_)
      continuous_neg := continuous_induced_rng.mpr (continuous_pi fun n ↦ ?_) }
  · have _ : DiscreteTopology (S.obj n) := ⟨rfl⟩
    have h : Continuous (fun p : ProjLimit S × ProjLimit S ↦ (p.1.val n, p.2.val n)) :=
      (continuous_proj (S := S) n).fst'.prodMk (continuous_proj (S := S) n).snd'
    exact (continuous_of_discreteTopology (f := fun q : S.obj n × S.obj n ↦ q.1 + q.2)).comp h
  · have _ : DiscreteTopology (S.obj n) := ⟨rfl⟩
    have h : Continuous (fun p : ProjLimit S × ProjLimit S ↦ (p.1.val n, p.2.val n)) :=
      (continuous_proj (S := S) n).fst'.prodMk (continuous_proj (S := S) n).snd'
    exact (continuous_of_discreteTopology (f := fun q : S.obj n × S.obj n ↦ q.1 * q.2)).comp h
  · have _ : DiscreteTopology (S.obj n) := ⟨rfl⟩
    exact (continuous_of_discreteTopology (f := fun q : S.obj n ↦ -q)).comp
      (continuous_proj (S := S) n)

instance instContinuousConstSMul : ContinuousConstSMul K (ProjLimit S) where
  continuous_const_smul c := by
    let _ : ∀ n, TopologicalSpace (S.obj n) := fun _ ↦ ⊥
    rw [continuous_induced_rng]
    refine continuous_pi fun n ↦ ?_
    have _ : DiscreteTopology (S.obj n) := ⟨rfl⟩
    exact continuous_of_discreteTopology.comp (continuous_proj n)

/-- Neighborhood basis characterization for the inverse-limit topology on `ProjLimit S`:
a set `U` is a neighborhood of `f` if and only if it contains `{g | g.val N = f.val N}` for
some `N : ℕ`. -/
lemma mem_nhds_iff {f : ProjLimit S} {U : Set (ProjLimit S)} :
    U ∈ nhds f ↔ ∃ N : ℕ, {g : ProjLimit S | g.val N = f.val N} ⊆ U := by
  let _ : ∀ n, TopologicalSpace (S.obj n) := fun _ ↦ ⊥
  rw [nhds_induced, Filter.mem_comap, nhds_pi]
  constructor
  · rintro ⟨t, ht, hsub⟩
    rw [Filter.mem_pi] at ht
    obtain ⟨I, hIfin, s, hs, hpi⟩ := ht
    obtain ⟨N, hN⟩ := hIfin.bddAbove
    refine ⟨N, fun g hg ↦ hsub (hpi ?_)⟩
    intro i hi
    have hiN : i ≤ N := hN hi
    have hval : g.val i = f.val i := by
      rw [← g.val_transition hiN, ← f.val_transition hiN, hg]
    have hmem : f.val i ∈ s i := mem_of_mem_nhds (hs i)
    dsimp only
    rwa [hval]
  · rintro ⟨N, hsub⟩
    refine ⟨Set.pi {N} (fun i ↦ if hi : i = N then hi ▸ {f.val N} else Set.univ),
      Filter.mem_pi.mpr ?_, fun y hy ↦ hsub ?_⟩
    · refine ⟨{N}, Set.finite_singleton N,
        fun i ↦ if hi : i = N then hi ▸ {f.val N} else Set.univ, fun i ↦ ?_, Set.Subset.rfl⟩
      by_cases hi : i = N
      · subst hi
        have _ : DiscreteTopology (S.obj i) := ⟨rfl⟩
        simp [nhds_discrete]
      · simp [hi]
    · have hN := hy N (Set.mem_singleton N)
      simpa using hN

end ProjLimit

/-- A morphism of sequential projective systems of `K`-algebras. -/
structure ProjSystemHom {K : Type u} [CommRing K]
    (S : ProjSystem.{u, v} K) (T : ProjSystem.{u, w} K) where
  /-- Component algebra homomorphism at stage `n`. -/
  app : ∀ n, S.obj n →ₐ[K] T.obj n
  /-- Compatibility with transition maps. -/
  comm : ∀ n (x : S.obj (n + 1)), T.map n (app (n + 1) x) = app n (S.map n x)

namespace ProjSystemHom

variable {K : Type u} [CommRing K] {S : ProjSystem.{u, v} K} {T : ProjSystem.{u, w} K}

/-- The induced `K`-algebra homomorphism on inverse limits. -/
def limit (φ : ProjSystemHom S T) : ProjLimit S →ₐ[K] ProjLimit T where
  toFun x := ⟨fun n ↦ φ.app n (x.val n), fun n ↦ by rw [φ.comm, x.compatible]⟩
  map_one' := by ext n; simp
  map_mul' x y := by ext n; simp
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp
  commutes' c := by ext n; simp

@[simp]
lemma limit_val (φ : ProjSystemHom S T) (x : ProjLimit S) (n : ℕ) :
    (φ.limit x).val n = φ.app n (x.val n) := rfl

/-- The induced map on inverse limits is continuous for the inverse-limit topologies. -/
lemma continuous_limit (φ : ProjSystemHom S T) : Continuous φ.limit := by
  let _ : ∀ n, TopologicalSpace (T.obj n) := fun _ ↦ ⊥
  rw [continuous_induced_rng]
  refine continuous_pi fun n ↦ ?_
  let _ : TopologicalSpace (S.obj n) := ⊥
  have _ : DiscreteTopology (S.obj n) := ⟨rfl⟩
  have h1 : Continuous (ProjLimit.proj S n) := ProjLimit.continuous_proj n
  have h2 : Continuous (φ.app n) := continuous_of_discreteTopology
  exact h2.comp h1

/-- Exactness of $\varprojlim$ along `ℕ`: if each `φ.app n` is surjective and the kernel system
has surjective transition maps, then `φ.limit : ProjLimit S →ₐ[K] ProjLimit T` is surjective. -/
theorem surjective_limit_of_ker_surjective (φ : ProjSystemHom S T)
    (hsurj : ∀ n, Function.Surjective (φ.app n))
    (hker : ∀ n (a : S.obj n), φ.app n a = 0 →
      ∃ b : S.obj (n + 1), φ.app (n + 1) b = 0 ∧ S.map n b = a) :
    Function.Surjective φ.limit := by
  intro y
  have step : ∀ (n : ℕ) (a : S.obj n), φ.app n a = y.val n →
      ∃ a' : S.obj (n + 1), φ.app (n + 1) a' = y.val (n + 1) ∧ S.map n a' = a := by
    intro n a ha
    obtain ⟨c, hc⟩ := hsurj (n + 1) (y.val (n + 1))
    have hdiff : φ.app n (S.map n c - a) = 0 := by
      rw [map_sub, ← φ.comm, hc, ha, y.compatible, sub_self]
    obtain ⟨b, hb0, hbm⟩ := hker n (S.map n c - a) hdiff
    refine ⟨c - b, ?_, ?_⟩
    · rw [map_sub, hc, hb0, sub_zero]
    · rw [map_sub, hbm, sub_sub_cancel]
  choose lift hlift_app hlift_map using step
  obtain ⟨a₀, ha₀⟩ := hsurj 0 (y.val 0)
  let seq : ∀ n, {a : S.obj n // φ.app n a = y.val n} :=
    Nat.rec ⟨a₀, ha₀⟩ (fun n prev ↦ ⟨lift n prev.1 prev.2, hlift_app n prev.1 prev.2⟩)
  refine ⟨⟨fun n ↦ (seq n).1, fun n ↦ hlift_map n (seq n).1 (seq n).2⟩, ?_⟩
  ext n
  exact (seq n).2

end ProjSystemHom

/-! ### Properties of $\mathbb{K}^{\infty} = \prod_{i \in \mathbb{N}} \mathbb{K}$ -/

section KInfty

variable {K : Type u} [Field K]

/-- The ideal of finitely supported sequences in $\mathbb{K}^{\infty} = \mathbb{N} \to K$ is not
finitely generated, so $\mathbb{K}^{\infty}$ is not a Noetherian ring. -/
theorem not_isNoetherianRing_kInfty : ¬ IsNoetherianRing (ℕ → K) := by
  intro hnoeth
  let I : Ideal (ℕ → K) :=
    { carrier := {f : ℕ → K | Set.Finite {n : ℕ | f n ≠ 0}}
      add_mem' := fun {f g} hf hg ↦ by
        refine (hf.union hg).subset fun n hn ↦ ?_
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at hn
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hn (by simp [h.1, h.2])
      zero_mem' := by simp
      smul_mem' := fun c {f} hf ↦ by
        refine hf.subset fun n hn ↦ ?_
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Pi.mul_apply, mul_ne_zero_iff] at hn ⊢
        exact hn.2 }
  obtain ⟨S, hS⟩ := (isNoetherianRing_iff_ideal_fg (ℕ → K)).mp hnoeth I
  have hS_sub : (S : Set (ℕ → K)) ⊆ I := by
    rw [← hS]
    exact Ideal.subset_span
  have hunion_fin : (⋃ f ∈ S, {n : ℕ | f n ≠ 0}).Finite :=
    S.finite_toSet.biUnion fun f hf ↦ hS_sub hf
  obtain ⟨N, hN⟩ := hunion_fin.bddAbove
  let e : ℕ → K := fun n ↦ if n = N + 1 then 1 else 0
  have heI : e ∈ I := by
    change Set.Finite {n : ℕ | e n ≠ 0}
    refine (Set.finite_singleton (N + 1)).subset fun n hn ↦ ?_
    simp only [e, Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hn
    exact hn
  rw [← hS] at heI
  have hvanish : ∀ g ∈ Ideal.span (S : Set (ℕ → K)), g (N + 1) = 0 := by
    intro g hg
    refine Submodule.span_induction ?_ rfl (fun a b _ _ ha hb ↦ by simp [ha, hb])
      (fun r a _ ha ↦ by simp [ha]) hg
    intro f hf
    by_contra hne
    have hle : N + 1 ≤ N := hN (Set.mem_biUnion hf hne)
    omega
  have he1 : e (N + 1) = 0 := hvanish e heI
  simp [e] at he1

/-- Disjoint block coordinate indices `k * (k + 1) / 2 + i` for `i : Fin (k + 1)` are injective. -/
private lemma blockIndex_injective {k₁ k₂ : ℕ} {i₁ : Fin (k₁ + 1)} {i₂ : Fin (k₂ + 1)}
    (h : k₁ * (k₁ + 1) / 2 + i₁.1 = k₂ * (k₂ + 1) / 2 + i₂.1) :
    k₁ = k₂ ∧ i₁.1 = i₂.1 := by
  have hk12 : k₁ ≤ k₂ := by
    by_contra hlt
    push Not at hlt
    have hle : k₂ + 1 ≤ k₁ := hlt
    have hmul : (k₂ + 1) * (k₂ + 2) ≤ k₁ * (k₁ + 1) := Nat.mul_le_mul hle (Nat.succ_le_succ hle)
    have hi₂ : i₂.1 ≤ k₂ := Nat.lt_succ_iff.mp i₂.2
    have hquad : k₂ * (k₂ + 1) + 2 * i₂.1 + 2 ≤ (k₂ + 1) * (k₂ + 2) := by linarith
    omega
  have hk21 : k₂ ≤ k₁ := by
    by_contra hlt
    push Not at hlt
    have hle : k₁ + 1 ≤ k₂ := hlt
    have hmul : (k₁ + 1) * (k₁ + 2) ≤ k₂ * (k₂ + 1) := Nat.mul_le_mul hle (Nat.succ_le_succ hle)
    have hi₁ : i₁.1 ≤ k₁ := Nat.lt_succ_iff.mp i₁.2
    have hquad : k₁ * (k₁ + 1) + 2 * i₁.1 + 2 ≤ (k₁ + 1) * (k₁ + 2) := by linarith
    omega
  obtain rfl : k₁ = k₂ := le_antisymm hk12 hk21
  exact ⟨rfl, by omega⟩

/-- Every sequence of vectors in `ℕ → K` fails to span `ℕ → K` over `K`. -/
private lemma exists_avoiding_seq (v : ℕ → (ℕ → K)) :
    ∃ w : ℕ → K, ∀ k : ℕ, w ∉ Submodule.span K (Set.range fun i : Fin k ↦ v i) := by
  let V : ℕ → Submodule K (ℕ → K) := fun k ↦ Submodule.span K (Set.range fun i : Fin k ↦ v i)
  let blockProj : ∀ k : ℕ, (ℕ → K) →ₗ[K] (Fin (k + 1) → K) := fun k ↦
    { toFun := fun f i ↦ f (k * (k + 1) / 2 + i.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hex_z : ∀ k : ℕ, ∃ z : Fin (k + 1) → K,
      z ∉ LinearMap.range ((blockProj k).domRestrict (V k)) := by
    intro k
    have _ : Module.Finite K (V k) :=
      FiniteDimensional.span_of_finite K (Set.finite_range _)
    have hV_eq : V k = LinearMap.range (Fintype.linearCombination K (fun i : Fin k ↦ v i)) :=
      (Fintype.range_linearCombination K (fun i : Fin k ↦ v i)).symm
    have hrankV : Module.finrank K (V k) ≤ k := by
      rw [hV_eq]
      exact (LinearMap.finrank_range_le _).trans (by simp)
    have hrankR : Module.finrank K (LinearMap.range ((blockProj k).domRestrict (V k))) ≤ k :=
      le_trans (LinearMap.finrank_range_le _) hrankV
    have hlt : LinearMap.range ((blockProj k).domRestrict (V k)) < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      have htop_rank :
          Module.finrank K (LinearMap.range ((blockProj k).domRestrict (V k))) = k + 1 := by
        rw [htop, finrank_top, Module.finrank_pi]
        simp
      omega
    exact IsConcreteLE.exists_of_lt hlt |>.imp fun z hz ↦ hz.2
  choose z hz using hex_z
  let P : ℕ → Prop := fun n ↦ ∃ (k : ℕ) (i : Fin (k + 1)), k * (k + 1) / 2 + i.1 = n
  classical
  let w : ℕ → K := fun n ↦
    if h : P n then z (Classical.choose h) (Classical.choose (Classical.choose_spec h)) else 0
  have hw_block : ∀ (k : ℕ) (i : Fin (k + 1)), w (k * (k + 1) / 2 + i.1) = z k i := by
    intro k i
    have hP : P (k * (k + 1) / 2 + i.1) := ⟨k, i, rfl⟩
    dsimp only [w]
    split_ifs
    have hspec : (Classical.choose hP) * (Classical.choose hP + 1) / 2 +
        (Classical.choose (Classical.choose_spec hP)).1 = k * (k + 1) / 2 + i.1 :=
      Classical.choose_spec (Classical.choose_spec hP)
    obtain ⟨hk_eq, hi_eq⟩ := blockIndex_injective hspec
    have hdep : ∀ (k₁ k₂ : ℕ) (i₁ : Fin (k₁ + 1)) (i₂ : Fin (k₂ + 1)),
        k₁ = k₂ → i₁.1 = i₂.1 → z k₁ i₁ = z k₂ i₂ := by
      rintro k₁ _ i₁ i₂ rfl hi
      obtain rfl := Fin.ext hi
      rfl
    exact hdep _ _ _ _ hk_eq hi_eq
  refine ⟨w, fun k hwV ↦ hz k ⟨⟨w, hwV⟩, ?_⟩⟩
  ext i
  exact hw_block k i

/-- No countable subset of `ℕ → K` spans `ℕ → K` as a `K`-vector space. -/
theorem not_countable_span_kInfty {S : Set (ℕ → K)} (hS : S.Countable) :
    Submodule.span K S ≠ ⊤ := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Submodule.span_empty, ne_eq]
    intro htop
    have h1 : (1 : ℕ → K) ∈ (⊥ : Submodule K (ℕ → K)) := htop ▸ trivial
    rw [Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · obtain ⟨v, rfl⟩ := hS.exists_eq_range hne
    obtain ⟨w, hw⟩ := exists_avoiding_seq v
    intro htop
    have hw_mem : w ∈ Submodule.span K (Set.range v) := htop ▸ trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hw_mem
    obtain ⟨c, hc⟩ := hw_mem
    let N : ℕ := if hsup : c.support.Nonempty then c.support.max' hsup else 0
    apply hw (N + 1)
    rw [← hc]
    refine Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hn_le : n ≤ N := by
      have hsup : c.support.Nonempty := ⟨n, hn⟩
      simpa [N, hsup] using c.support.le_max' n hn
    exact ⟨⟨n, Nat.lt_succ_of_le hn_le⟩, rfl⟩

/-- $\mathbb{K}^{\infty} = \mathbb{N} \to K$ does not have a countable set of `K`-algebra
generators. -/
theorem not_countable_algebra_generators_kInfty {S : Set (ℕ → K)} (hS : S.Countable) :
    Algebra.adjoin K S ≠ ⊤ := by
  classical
  have _ : Countable S := hS.to_subtype
  let prodOf : (S →₀ ℕ) → (ℕ → K) := fun m ↦ m.prod fun s e ↦ (s : ℕ → K) ^ e
  let M : Set (ℕ → K) := Set.range prodOf
  have hM_count : M.Countable := Set.countable_range _
  have hprod_zero : prodOf 0 = 1 := by simp [prodOf]
  have hprod_add : ∀ m₁ m₂ : S →₀ ℕ, prodOf (m₁ + m₂) = prodOf m₁ * prodOf m₂ := by
    intro m₁ m₂
    simp only [prodOf]
    exact Finsupp.prod_add_index (fun _ _ ↦ pow_zero _) (fun _ _ _ _ ↦ pow_add _ _ _)
  have hsub : ∀ x ∈ Algebra.adjoin K S, x ∈ Submodule.span K M := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun a b _ _ ha hb ↦ ?_) hx
    · intro s hs
      refine Submodule.subset_span ⟨Finsupp.single ⟨s, hs⟩ 1, ?_⟩
      simp [prodOf]
    · intro r
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, hprod_zero⟩)
    · refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
        (fun r u _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu) ha
      rintro _ ⟨m₁, rfl⟩
      refine Submodule.span_induction ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
        (fun r u _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu) hb
      rintro _ ⟨m₂, rfl⟩
      exact Submodule.subset_span ⟨m₁ + m₂, hprod_add m₁ m₂⟩
  intro htop
  have hspan_top : Submodule.span K M = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ hsub x (htop ▸ trivial)
  exact not_countable_span_kInfty hM_count hspan_top

end KInfty

/-- The sequential projective system of finite products `Fin n → K` with coordinate truncation. -/
def finProdProjSystem (K : Type u) [CommRing K] : ProjSystem.{u, u} K where
  obj n := Fin n → K
  map _ :=
    { toFun := fun v i ↦ v i.castSucc
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }

private lemma finProdProjSystem_transition_apply (K : Type u) [CommRing K]
    {n m : ℕ} (h : n ≤ m) (v : Fin m → K) (i : Fin n) :
    (finProdProjSystem K).transition h v i = v ⟨i.1, lt_of_lt_of_le i.2 h⟩ := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    exact Fin.elim0 i
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [ProjSystem.transition_self]
      rfl
    · have hnm : n ≤ m := Nat.lt_succ_iff.mp hlt
      rw [(finProdProjSystem K).transition_succ_right hnm]
      exact ih hnm (fun j : Fin m ↦ v j.castSucc)

/-- Canonical `K`-algebra isomorphism $\varprojlim_n (\mathrm{Fin}\,n \to K) \simeqₐ[K]
(\mathbb{N} \to K)$. -/
def finProdLimitAlgEquiv (K : Type u) [CommRing K] :
    ProjLimit (finProdProjSystem K) ≃ₐ[K] (ℕ → K) where
  toFun x n := x.val (n + 1) ⟨n, Nat.lt_succ_self n⟩
  invFun f :=
    { val := fun _ i ↦ f i.1
      compatible := fun _ ↦ rfl }
  left_inv x := by
    ext n
    funext i
    have hi : i.1 + 1 ≤ n := Nat.succ_le_of_lt i.2
    have htr := x.val_transition hi
    have happ := congr_fun htr ⟨i.1, Nat.lt_succ_self i.1⟩
    rw [finProdProjSystem_transition_apply K hi (x.val n) ⟨i.1, Nat.lt_succ_self i.1⟩] at happ
    exact happ.symm
  right_inv _ := rfl
  map_mul' := fun _ _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  commutes' := fun _ ↦ rfl

end Papers.arxiv_2507_22408
