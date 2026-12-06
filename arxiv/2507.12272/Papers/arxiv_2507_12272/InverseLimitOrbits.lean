module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeison Amorocho, Javier Camargo, Sergio
   Macías, "Orbit sets, transitivity, and sensitivity with upper semicontinuous maps",
   arXiv:2507.12272, https://arxiv.org/abs/2507.12272. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2507_12272.Defs
public import Papers.arxiv_2507_12272.Semicontinuity
public import Papers.arxiv_2507_12272.OrbitSets
public import PaperLib.Topology.Connected.Decomposability

/-!
# Orbit Sets and Sequential Inverse Limits

This module formalizes Theorems 4.10 (`\label{theo8uhu7yh7}`), 4.11 (`\label{theoh5h5h5h}`), and
Corollary 4.12 in Section 4 (`\label{MoreOrbits}`) of `arXiv:2507.12272` under standard Lean
axioms:
- Characterization of the union of all orbit sets $\bigcup_{x \in X} \mathcal{O}_F(x)$ for
  $F(x) = \bigcup_{i=1}^k f_i^{-1}(x)$ as the union of sequential inverse limits
  $\bigcup_{p \in \{1, \ldots, k\}^{\mathbb{N}}} \varprojlim \{X, f_{p_n}\}_{n \in \mathbb{N}}$.
- Connectedness of $\bigcup_{x \in X} \mathcal{O}_F(x)$ when the surjections $f_1, \ldots, f_k$
  share a common fiber point $y \in \bigcap_{i=1}^k f_i^{-1}(x_0)$ for some $x_0 \in X$.
- Application to two continuous onto maps on an arc-like continuum via the coincidence property.

## Main declarations

- Sequential inverse limits & preimage correspondence: `seqInverseLimit`, `seqInverseLimit_def`,
  `mem_seqInverseLimit_iff`, `preimageUnionMap`, `coe_preimageUnionMap`,
  `upperHemicontinuous_preimageUnionMap`.
- Inverse-limit union & continuum results: `iUnion_orbitSet_preimageUnionMap_eq`,
  `isContinuum_seqInverseLimit`, `nonempty_seqInverseLimit_inter_of_eq_ne`,
  `isContinuum_iUnion_orbitSet_preimageUnionMap`, `exists_eq_of_isArcLike`,
  `isContinuum_iUnion_orbitSet_two_preimages`.

## Source correspondence

- `arXiv:2507.12272`, Section 4 (`\label{MoreOrbits}`): Theorem 4.10 (`\label{theo8uhu7yh7}`),
  Theorem 4.11 (`\label{theoh5h5h5h}`), and Corollary 4.12.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_12272

open Set Filter Topology

section InverseLimits

/-- The sequential inverse limit $\varprojlim \{X, f_{p_n}\}_{n \in \mathbb{N}} =
\{(x_n)_{n \in \mathbb{N}} \in X^{\mathbb{N}} : x_n = f_{p_n}(x_{n+1}) \text{ for all }
n \in \mathbb{N}\}$. -/
def seqInverseLimit {X : Type*} {k : ℕ} (f : Fin k → X → X) (p : ℕ → Fin k) : Set (ℕ → X) :=
  {x : ℕ → X | ∀ n : ℕ, x n = f (p n) (x (n + 1))}

lemma seqInverseLimit_def {X : Type*} {k : ℕ} (f : Fin k → X → X) (p : ℕ → Fin k) :
    seqInverseLimit f p = {x : ℕ → X | ∀ n : ℕ, x n = f (p n) (x (n + 1))} := by rfl

@[simp, grind =]
lemma mem_seqInverseLimit_iff {X : Type*} {k : ℕ} {f : Fin k → X → X} {p : ℕ → Fin k}
    {x : ℕ → X} :
    x ∈ seqInverseLimit f p ↔ ∀ n : ℕ, x n = f (p n) (x (n + 1)) := by exact Iff.rfl

/-- The set-valued map $F(x) = \bigcup_{i=1}^k f_i^{-1}(x)$ associated to $k \ge 1$ continuous
surjective self-maps of a compact Hausdorff space `X`. -/
def preimageUnionMap {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {k : ℕ} [NeZero k] (f : Fin k → X → X)
    (hf_cont : ∀ i : Fin k, Continuous (f i))
    (hf_surj : ∀ i : Fin k, Function.Surjective (f i)) (x : X) :
    TopologicalSpace.NonemptyCompacts X :=
  have hcomp : IsCompact (⋃ i : Fin k, (f i) ⁻¹' {x}) :=
    (isClosed_iUnion_of_finite fun i : Fin k ↦ isClosed_singleton.preimage (hf_cont i)).isCompact
  have hne : (⋃ i : Fin k, (f i) ⁻¹' {x}).Nonempty := by
    obtain ⟨y, hy⟩ := hf_surj ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩ x
    exact ⟨y, mem_iUnion.mpr ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩, hy⟩⟩
  ⟨⟨⋃ i : Fin k, (f i) ⁻¹' {x}, hcomp⟩, hne⟩

@[simp, grind =]
lemma coe_preimageUnionMap {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {k : ℕ} [NeZero k] (f : Fin k → X → X)
    (hf_cont : ∀ i : Fin k, Continuous (f i))
    (hf_surj : ∀ i : Fin k, Function.Surjective (f i)) (x : X) :
    (preimageUnionMap f hf_cont hf_surj x : Set X) = ⋃ i : Fin k, (f i) ⁻¹' {x} := by rfl

/-- The map $F(x) = \bigcup_{i=1}^k f_i^{-1}(x)$ is upper semicontinuous on a compact Hausdorff
space `X`. -/
theorem upperHemicontinuous_preimageUnionMap {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {k : ℕ} [NeZero k] (f : Fin k → X → X)
    (hf_cont : ∀ i : Fin k, Continuous (f i))
    (hf_surj : ∀ i : Fin k, Function.Surjective (f i)) :
    UpperHemicontinuous (fun x : X ↦ (preimageUnionMap f hf_cont hf_surj x : Set X)) := by
  intro x U hU
  rw [mem_nhdsSet_iff_exists] at hU
  obtain ⟨O, hO_open, hFxO, hOU⟩ := hU
  rw [Filter.eventually_iff_exists_mem]
  let V : Set X := ⋂ i : Fin k, (f i '' Oᶜ)ᶜ
  have hV_open : IsOpen V := isOpen_iInter_of_finite fun i ↦
    ((hO_open.isClosed_compl.isCompact.image (hf_cont i)).isClosed).isOpen_compl
  have hxV : x ∈ V := by
    rw [mem_iInter]
    intro i ⟨y, hyOc, hyx⟩
    exact hyOc (hFxO (mem_iUnion.mpr ⟨i, hyx⟩))
  refine ⟨V, hV_open.mem_nhds hxV, fun y hyV ↦ ?_⟩
  refine Filter.mem_of_superset (hO_open.mem_nhdsSet.mpr fun z hzF ↦ ?_) hOU
  obtain ⟨i, hzi⟩ := mem_iUnion.mp hzF
  by_contra hzOc
  exact (mem_iInter.mp hyV i) ⟨z, hzOc, hzi⟩

/-- Theorem 4.10 (`\label{theo8uhu7yh7}`): For continuous surjections $f_1, \ldots, f_k : X \to X$
and $F(x) = \bigcup_{i=1}^k f_i^{-1}(x)$,
$\bigcup_{x \in X} \mathcal{O}_F(x) = \bigcup_{p \in \{1, \ldots, k\}^{\mathbb{N}}}
\varprojlim \{X, f_{p_n}\}_{n \in \mathbb{N}}$. -/
theorem iUnion_orbitSet_preimageUnionMap_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {k : ℕ} [NeZero k] (f : Fin k → X → X)
    (hf_cont : ∀ i : Fin k, Continuous (f i))
    (hf_surj : ∀ i : Fin k, Function.Surjective (f i)) :
    (⋃ x : X, orbitSet (fun y : X ↦ (preimageUnionMap f hf_cont hf_surj y : Set X)) x) =
      ⋃ p : ℕ → Fin k, seqInverseLimit f p := by
  ext z
  simp only [mem_iUnion, mem_orbitSet_iff, coe_preimageUnionMap, mem_preimage, mem_singleton_iff,
    mem_seqInverseLimit_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, -, hstep⟩
    choose q hq using hstep
    exact ⟨q, fun n ↦ (hq n).symm⟩
  · rintro ⟨p, hp⟩
    exact ⟨z 0, rfl, fun n ↦ ⟨p n, (hp n).symm⟩⟩

private def inverseLimitPrefix {X : Type*} {k : ℕ} (f : Fin k → X → X) (p : ℕ → Fin k) :
    ℕ → (ℕ → X) → (ℕ → X)
  | 0, s => s
  | N + 1, s => inverseLimitPrefix f p N (fun m ↦ Nat.casesOn m (f (p N) (s 0)) s)

private lemma continuous_inverseLimitPrefix {X : Type*} [TopologicalSpace X] {k : ℕ}
    (f : Fin k → X → X) (hf_cont : ∀ i : Fin k, Continuous (f i)) (p : ℕ → Fin k) (N : ℕ) :
    Continuous (inverseLimitPrefix f p N) := by
  induction N with
  | zero => exact continuous_id
  | succ N ih =>
    refine ih.comp (continuous_pi fun m ↦ ?_)
    cases m with
    | zero => exact (hf_cont (p N)).comp (continuous_apply 0)
    | succ m => exact continuous_apply m

private lemma inverseLimitPrefix_shift {X : Type*} {k : ℕ} (f : Fin k → X → X) (p : ℕ → Fin k)
    (N : ℕ) (s : ℕ → X) (m : ℕ) :
    inverseLimitPrefix f p N s (N + m) = s m := by
  induction N generalizing s m with
  | zero => simp [inverseLimitPrefix]
  | succ N ih =>
    dsimp [inverseLimitPrefix]
    have hidx : N + 1 + m = N + (m + 1) := by omega
    rw [hidx, ih]

private lemma inverseLimitPrefix_rel {X : Type*} {k : ℕ} (f : Fin k → X → X) (p : ℕ → Fin k)
    (N : ℕ) (s : ℕ → X) {n : ℕ} (hn : n < N) :
    inverseLimitPrefix f p N s n = f (p n) (inverseLimitPrefix f p N s (n + 1)) := by
  induction N generalizing s n with
  | zero => omega
  | succ N ih =>
    dsimp [inverseLimitPrefix]
    by_cases hlt : n < N
    · exact ih _ hlt
    · have hne : n = N := by omega
      subst hne
      have h1 := inverseLimitPrefix_shift f p n (fun m ↦ Nat.casesOn m (f (p n) (s 0)) s) 0
      have h2 := inverseLimitPrefix_shift f p n (fun m ↦ Nat.casesOn m (f (p n) (s 0)) s) 1
      simpa using h1.trans (congrArg (f (p n)) h2.symm)

/-- Each sequential inverse limit $X_p = \varprojlim \{X, f_{p_n}\}_{n \in \mathbb{N}}$ of a
Hausdorff continuum `X` under continuous surjections is a continuum. -/
theorem isContinuum_seqInverseLimit {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] {k : ℕ} (f : Fin k → X → X)
    (hf_cont : ∀ i : Fin k, Continuous (f i)) (p : ℕ → Fin k) :
    TopologicalSpace.IsContinuum (seqInverseLimit f p) := by
  let Y : ℕ → Set (ℕ → X) := fun N ↦ {x : ℕ → X | ∀ n : ℕ, n < N → x n = f (p n) (x (n + 1))}
  have hY_eq : seqInverseLimit f p = ⋂ N : ℕ, Y N := by
    ext x
    simp only [mem_seqInverseLimit_iff, mem_iInter, Y, mem_ofPred_eq]
    exact ⟨fun h N n _ ↦ h n, fun h n ↦ h (n + 1) n (Nat.lt_succ_self n)⟩
  have hY_anti : Antitone Y := fun m n hmn x hx i hi ↦ hx i (lt_of_lt_of_le hi hmn)
  have hY_closed : ∀ N : ℕ, IsClosed (Y N) := fun N ↦ by
    have : Y N = ⋂ n ∈ Finset.range N, {x : ℕ → X | x n = f (p n) (x (n + 1))} := by
      ext x; simp [Y]
    rw [this]
    exact isClosed_biInter fun n (_ : n ∈ Finset.range N) ↦
      isClosed_eq (continuous_apply n) ((hf_cont (p n)).comp (continuous_apply (n + 1)))
  have hY_cont : ∀ N : ℕ, TopologicalSpace.IsContinuum (Y N) := by
    intro N
    let x₀ : X := Classical.arbitrary X
    have hmem : inverseLimitPrefix f p N (fun _ ↦ x₀) ∈ Y N := fun n hn ↦
      inverseLimitPrefix_rel f p N _ hn
    have hrange : Set.range (inverseLimitPrefix f p N) = Y N := by
      ext x; simp only [mem_range, Y, mem_ofPred_eq]
      refine ⟨?_, fun hx ↦ ⟨fun m ↦ x (N + m), funext fun n ↦ ?_⟩⟩
      · rintro ⟨s, rfl⟩ n hn
        exact inverseLimitPrefix_rel f p N s hn
      · by_cases hn : n < N
        · obtain ⟨d, hd⟩ : ∃ d : ℕ, N = n + d := ⟨N - n, by omega⟩
          induction d generalizing n with
          | zero => omega
          | succ d ih =>
            have hrel := inverseLimitPrefix_rel f p N (fun m ↦ x (N + m)) hn
            have hnext : inverseLimitPrefix f p N (fun m ↦ x (N + m)) (n + 1) = x (n + 1) := by
              by_cases hd0 : d = 0
              · subst hd0; subst hd
                exact inverseLimitPrefix_shift f p (n + 1) (fun m ↦ x (n + 1 + m)) 0
              · exact ih (n := n + 1) (by omega) (by omega)
            rw [hrel, hnext, ← hx n hn]
        · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = N + m := ⟨n - N, by omega⟩
          exact inverseLimitPrefix_shift f p N _ m
    refine ⟨⟨_, hmem⟩, (hY_closed N).isCompact, ?_⟩
    rw [← hrange]
    exact isConnected_range (continuous_inverseLimitPrefix f hf_cont p N)
  rw [hY_eq]
  exact TopologicalSpace.isContinuum_iInter_of_directed hY_cont hY_anti.directed_ge

private noncomputable def extendForward {X : Type*} {k : ℕ} (f : Fin k → X → X)
    (hf_surj : ∀ i : Fin k, Function.Surjective (f i)) (p : ℕ → Fin k)
    (m : ℕ) (y : X) (d : ℕ) : X :=
  Nat.rec y (fun j prev ↦ Function.surjInv (hf_surj (p (m + j))) prev) d

private lemma extendForward_succ {X : Type*} {k : ℕ} (f : Fin k → X → X)
    (hf_surj : ∀ i : Fin k, Function.Surjective (f i)) (p : ℕ → Fin k)
    (m : ℕ) (y : X) (d : ℕ) :
    f (p (m + d)) (extendForward f hf_surj p m y (d + 1)) =
      extendForward f hf_surj p m y d :=
  Function.surjInv_eq (hf_surj (p (m + d))) (extendForward f hf_surj p m y d)

private noncomputable def buildInverseLimitFrom {X : Type*} {k : ℕ} (f : Fin k → X → X)
    (hf_surj : ∀ i : Fin k, Function.Surjective (f i)) (p : ℕ → Fin k)
    (m : ℕ) (y : X) : ℕ → X :=
  fun n ↦
    if n ≤ m then Nat.rec y (fun d prev ↦ f (p (m - (d + 1))) prev) (m - n)
    else extendForward f hf_surj p m y (n - m)

private lemma buildInverseLimitFrom_mem {X : Type*} {k : ℕ} (f : Fin k → X → X)
    (hf_surj : ∀ i : Fin k, Function.Surjective (f i)) (p : ℕ → Fin k)
    (m : ℕ) (y : X) :
    buildInverseLimitFrom f hf_surj p m y ∈ seqInverseLimit f p := by
  intro n
  dsimp [buildInverseLimitFrom]
  split_ifs with h0 h1 h1
  · have hsub : m - n = (m - (n + 1)) + 1 := by omega
    rw [hsub]; dsimp
    have hidx : m - (m - (n + 1) + 1) = n := by omega
    rw [hidx]
  · have hnm : n = m := by omega
    subst hnm
    have hsub : n + 1 - n = 1 := by omega
    rw [Nat.sub_self, hsub]; dsimp [extendForward]
    exact (Function.surjInv_eq (hf_surj (p n)) y).symm
  · omega
  · have hsub : n + 1 - m = (n - m) + 1 := by omega
    rw [hsub]
    have hp_eq : p (m + (n - m)) = p n := congrArg p (by omega)
    exact (extendForward_succ f hf_surj p m y (n - m)).symm.trans
      (congrArg (fun i ↦ f i _) hp_eq)

/-- Claim in Theorem 4.11 (`\label{theoh5h5h5h}`): If $\bigcap_{i=1}^k f_i^{-1}(x_0) \ne \emptyset$
and $p, q \in \{1, \ldots, k\}^{\mathbb{N}}$ differ in at most one coordinate $m$, then
$X_p \cap X_q \ne \emptyset$. -/
theorem nonempty_seqInverseLimit_inter_of_eq_ne {X : Type*} {k : ℕ} (f : Fin k → X → X)
    (hf_surj : ∀ i : Fin k, Function.Surjective (f i))
    {x₀ : X} (hx₀ : (⋂ i : Fin k, (f i) ⁻¹' {x₀}).Nonempty)
    {p q : ℕ → Fin k} {m : ℕ} (hpq : ∀ i : ℕ, i ≠ m → p i = q i) :
    (seqInverseLimit f p ∩ seqInverseLimit f q).Nonempty := by
  obtain ⟨y, hy⟩ := hx₀
  rw [mem_iInter] at hy
  let x : ℕ → X := buildInverseLimitFrom f hf_surj p (m + 1) y
  refine ⟨x, buildInverseLimitFrom_mem f hf_surj p (m + 1) y, fun n ↦ ?_⟩
  have hxp := buildInverseLimitFrom_mem f hf_surj p (m + 1) y n
  by_cases hnm : n = m
  · subst hnm
    have hx_at : x (n + 1) = y := by simp [x, buildInverseLimitFrom]
    calc x n = f (p n) (x (n + 1)) := hxp
      _ = f (p n) y := by rw [hx_at]
      _ = x₀ := hy (p n)
      _ = f (q n) y := (hy (q n)).symm
      _ = f (q n) (x (n + 1)) := by rw [hx_at]
  · rw [← hpq n hnm]; exact hxp

/-- Theorem 4.11 (`\label{theoh5h5h5h}`): Let $X$ be a metric continuum and let
$f_1, \ldots, f_k : X \to X$ be continuous onto maps such that there exists $x_0 \in X$ with
$\bigcap_{i=1}^k f_i^{-1}(x_0) \ne \emptyset$. If $F(x) = \bigcup_{i=1}^k f_i^{-1}(x)$, then
$\bigcup_{x \in X} \mathcal{O}_F(x)$ is a continuum. -/
theorem isContinuum_iUnion_orbitSet_preimageUnionMap {X : Type*} [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] {k : ℕ} [NeZero k] (f : Fin k → X → X)
    (hf_cont : ∀ i : Fin k, Continuous (f i))
    (hf_surj : ∀ i : Fin k, Function.Surjective (f i))
    {x₀ : X} (hx₀ : (⋂ i : Fin k, (f i) ⁻¹' {x₀}).Nonempty) :
    TopologicalSpace.IsContinuum
      (⋃ x : X, orbitSet (fun y : X ↦ (preimageUnionMap f hf_cont hf_surj y : Set X)) x) := by
  let F := preimageUnionMap f hf_cont hf_surj
  have hcomp : IsCompact (⋃ x : X, orbitSet (fun y : X ↦ (F y : Set X)) x) :=
    isCompact_iUnion_orbitSet F (upperHemicontinuous_preimageUnionMap f hf_cont hf_surj)
  have hne : (⋃ x : X, orbitSet (fun y : X ↦ (F y : Set X)) x).Nonempty := by
    obtain ⟨z, hz⟩ := nonempty_orbitSet F x₀; exact ⟨z, mem_iUnion.mpr ⟨x₀, hz⟩⟩
  refine ⟨hne, hcomp, ?_⟩
  rw [iUnion_orbitSet_preimageUnionMap_eq] at hne ⊢
  obtain ⟨z₀, hz₀⟩ := hne
  have hpair : ∀ w ∈ ⋃ l : ℕ → Fin k, seqInverseLimit f l,
      ∃ C : Set (ℕ → X), C ⊆ (⋃ l : ℕ → Fin k, seqInverseLimit f l) ∧
        IsPreconnected C ∧ z₀ ∈ C ∧ w ∈ C := by
    intro w hw
    obtain ⟨p, hp⟩ := mem_iUnion.mp hz₀
    obtain ⟨q, hq⟩ := mem_iUnion.mp hw
    let qp : ℕ → ℕ → Fin k := fun m i ↦ if i < m then q i else p i
    have hqp0 : qp 0 = p := by ext i; simp [qp]
    have hqp_step : ∀ m : ℕ, (seqInverseLimit f (qp m) ∩ seqInverseLimit f (qp (m + 1))).Nonempty :=
      fun m ↦ nonempty_seqInverseLimit_inter_of_eq_ne f hf_surj hx₀ fun i hi ↦ by
        dsimp [qp]; rcases lt_trichotomy i m with _ | rfl | _
        · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
        · exact absurd rfl hi
        · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    let S : Set (ℕ → X) := ⋃ m : ℕ, seqInverseLimit f (qp m)
    have hS_sub : S ⊆ ⋃ l : ℕ → Fin k, seqInverseLimit f l :=
      iUnion_subset fun m ↦ subset_iUnion (fun l ↦ seqInverseLimit f l) (qp m)
    have hzS : z₀ ∈ S := mem_iUnion.mpr ⟨0, hqp0 ▸ hp⟩
    have hS_pre : IsPreconnected S := by
      let T : ℕ → Set (ℕ → X) := fun N ↦ ⋃ m ≤ N, seqInverseLimit f (qp m)
      have hT_conn : ∀ N : ℕ, IsConnected (T N) := by
        intro N; induction N with
        | zero =>
          have hT0 : T 0 = seqInverseLimit f p := by ext u; simp [T, hqp0]
          rw [hT0]; exact (isContinuum_seqInverseLimit f hf_cont p).isConnected
        | succ N ih =>
          have hT_eq : T (N + 1) = T N ∪ seqInverseLimit f (qp (N + 1)) := by
            ext u; simp only [T, mem_iUnion, exists_prop, mem_union]
            refine ⟨?_, ?_⟩
            · rintro ⟨m, hm, hu⟩
              rcases Nat.of_le_succ hm with hle | rfl
              · exact Or.inl ⟨m, hle, hu⟩
              · exact Or.inr hu
            · rintro (⟨m, hm, hu⟩ | hu)
              · exact ⟨m, Nat.le_succ_of_le hm, hu⟩
              · exact ⟨N + 1, le_rfl, hu⟩
          rw [hT_eq]
          obtain ⟨u, huN, huN1⟩ := hqp_step N
          exact ih.union ⟨u, mem_iUnion₂.mpr ⟨N, le_rfl, huN⟩, huN1⟩
            (isContinuum_seqInverseLimit f hf_cont (qp (N + 1))).isConnected
      have hS_eq : S = ⋃ N : ℕ, T N := by
        ext u; simp only [S, T, mem_iUnion, exists_prop]
        exact ⟨fun ⟨m, hu⟩ ↦ ⟨m, m, le_rfl, hu⟩, fun ⟨_, m, _, hu⟩ ↦ ⟨m, hu⟩⟩
      rw [hS_eq]
      exact isPreconnected_iUnion
        ⟨z₀, mem_iInter.mpr fun N ↦ mem_iUnion₂.mpr ⟨0, Nat.zero_le N, hqp0 ▸ hp⟩⟩
        fun N ↦ (hT_conn N).isPreconnected
    have hw_clos : w ∈ closure S := by
      rw [mem_closure_iff_nhds]
      intro U hU
      rw [nhds_pi, Filter.mem_pi] at hU
      obtain ⟨I, hI_fin, t, ht_nhds, ht_sub⟩ := hU
      let M : ℕ := hI_fin.toFinset.sup id + 1
      let u : ℕ → X := fun n ↦ if n ≤ M then w n else extendForward f hf_surj (qp M) M (w M) (n - M)
      have hu_le : ∀ n : ℕ, n ≤ M → u n = w n := fun n hn ↦ ite_eq_left_iff.mpr (by omega)
      have hu_mem : u ∈ seqInverseLimit f (qp M) := by
        intro n
        by_cases h1 : n + 1 ≤ M
        · rw [hu_le n (Nat.le_of_succ_le h1), hu_le (n + 1) h1]
          have hqp_eq : qp M n = q n := ite_eq_left_iff.mpr (by omega)
          rw [hqp_eq]; exact hq n
        · by_cases h0 : n ≤ M
          · have hnm : n = M := by omega
            subst hnm
            rw [hu_le M le_rfl]; dsimp [u]
            rw [ite_eq_right_iff.mpr (by omega)]
            have hsub : M + 1 - M = 1 := by omega
            rw [hsub]; dsimp [extendForward]
            exact (Function.surjInv_eq (hf_surj (qp M M)) (w M)).symm
          · dsimp [u]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
            have hsub : n + 1 - M = (n - M) + 1 := by omega
            rw [hsub]
            have hp_eq : qp M (M + (n - M)) = qp M n := congrArg (qp M) (by omega)
            exact (extendForward_succ f hf_surj (qp M) M (w M) (n - M)).symm.trans
              (congrArg (fun i ↦ f i _) hp_eq)
      refine ⟨u, ht_sub fun i hi ↦ ?_, mem_iUnion.mpr ⟨M, hu_mem⟩⟩
      have hsup : i ≤ hI_fin.toFinset.sup id := Finset.le_sup (f := id) (hI_fin.mem_toFinset.mpr hi)
      rw [hu_le i (by omega)]
      exact mem_of_mem_nhds (ht_nhds i)
    exact ⟨S ∪ {w}, union_subset hS_sub (singleton_subset_iff.mpr hw),
      hS_pre.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.mpr hw_clos)),
      Or.inl hzS, Or.inr (mem_singleton w)⟩
  choose C hC_sub hC_pre hz₀C hwC using hpair
  have hunion_eq : (⋃ l : ℕ → Fin k, seqInverseLimit f l) =
      ⋃₀ (Set.range fun w : ↥(⋃ l : ℕ → Fin k, seqInverseLimit f l) ↦ C w.1 w.2) := by
    ext u; simp only [mem_sUnion, mem_range, Subtype.exists]
    exact ⟨fun hu ↦ ⟨C u hu, ⟨u, hu, rfl⟩, hwC u hu⟩,
      fun ⟨_, ⟨w, hw, rfl⟩, huC⟩ ↦ hC_sub w hw huC⟩
  rw [hunion_eq]
  refine ⟨⟨z₀, C z₀ hz₀, ⟨⟨z₀, hz₀⟩, rfl⟩, hz₀C z₀ hz₀⟩,
    isPreconnected_sUnion z₀ _ ?_ ?_⟩
  · rintro _ ⟨⟨w, hw⟩, rfl⟩; exact hz₀C w hw
  · rintro _ ⟨⟨w, hw⟩, rfl⟩; exact hC_pre w hw

/-- Coincidence property on arc-like continua (`\cite[Corollary 2.6.10]{MT}`): any continuous
surjection $f : X \to X$ and continuous map $g : X \to X$ on an arc-like continuum agree at
some point $x \in X$. -/
theorem exists_eq_of_isArcLike {X : Type*} [MetricSpace X] (harc : Metric.IsArcLike X)
    {f g : X → X} (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hg_cont : Continuous g) :
    ∃ x : X, f x = g x := by
  have : CompactSpace X := harc.compactSpace
  have : ConnectedSpace X := harc.connectedSpace
  by_contra hne; push Not at hne
  let d : X → ℝ := fun x ↦ dist (f x) (g x)
  obtain ⟨x₀, -, hx₀_min⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty (hf_cont.dist hg_cont).continuousOn
  obtain ⟨φ, hφ_eps⟩ :=
    (Metric.isArcLike_iff.mp harc).2.2.2 (d x₀) (dist_pos.mpr (hne x₀))
  obtain ⟨_, hφ_cont, hφ_surj, hφ_diam⟩ := Metric.isEpsilonMap_iff.mp hφ_eps
  obtain ⟨y₀, hy₀⟩ := hφ_surj 0; obtain ⟨a, ha⟩ := hf_surj y₀
  obtain ⟨y₁, hy₁⟩ := hφ_surj 1; obtain ⟨b, hb⟩ := hf_surj y₁
  let h : X → ℝ := fun x ↦ (φ (f x) : ℝ) - (φ (g x) : ℝ)
  have hh_cont : Continuous h :=
    (continuous_subtype_val.comp (hφ_cont.comp hf_cont)).sub
      (continuous_subtype_val.comp (hφ_cont.comp hg_cont))
  have hha : h a ≤ 0 := by
    dsimp [h]; rw [ha, hy₀]; change (0 : ℝ) - (φ (g a) : ℝ) ≤ 0
    have hnonneg : (0 : ℝ) ≤ (φ (g a) : ℝ) := (φ (g a)).2.1
    linarith
  have hhb : 0 ≤ h b := by
    dsimp [h]; rw [hb, hy₁]; change 0 ≤ (1 : ℝ) - (φ (g b) : ℝ)
    have hle : (φ (g b) : ℝ) ≤ 1 := (φ (g b)).2.2
    linarith
  obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge hh_cont ⟨a, hha⟩ ⟨b, hhb⟩
  have hφ_eq : φ (f c) = φ (g c) := Subtype.ext (sub_eq_zero.mp hc)
  have hle_diam : d c ≤ Metric.diam (φ ⁻¹' {φ (f c)}) :=
    Metric.dist_le_diam_of_mem
      (isClosed_singleton.preimage hφ_cont).isCompact.isBounded rfl hφ_eq.symm
  have hmin_le : d x₀ ≤ d c := hx₀_min (mem_univ c)
  linarith [(hφ_diam (φ (f c))).2]

/-- Corollary 4.12: Let $X$ be an arc-like metric continuum and let $f, g : X \to X$ be continuous
onto maps. If $F(x) = f^{-1}(x) \cup g^{-1}(x)$, then $\bigcup_{x \in X} \mathcal{O}_F(x)$ is a
continuum. -/
theorem isContinuum_iUnion_orbitSet_two_preimages {X : Type*} [MetricSpace X]
    (harc : Metric.IsArcLike X) {f g : X → X}
    (hf_cont : Continuous f) (hf_surj : Function.Surjective f)
    (hg_cont : Continuous g) (hg_surj : Function.Surjective g) :
    TopologicalSpace.IsContinuum
      (⋃ x : X, orbitSet (fun y : X ↦ (f ⁻¹' {y} ∪ g ⁻¹' {y})) x) := by
  have : CompactSpace X := harc.compactSpace
  have : ConnectedSpace X := harc.connectedSpace
  obtain ⟨y, hy⟩ := exists_eq_of_isArcLike harc hf_cont hf_surj hg_cont
  let fs : Fin 2 → X → X := ![f, g]
  have hfs_cont : ∀ i : Fin 2, Continuous (fs i) := fun i ↦ by fin_cases i <;> assumption
  have hfs_surj : ∀ i : Fin 2, Function.Surjective (fs i) := fun i ↦ by fin_cases i <;> assumption
  have hx₀ : (⋂ i : Fin 2, (fs i) ⁻¹' {f y}).Nonempty := by
    refine ⟨y, mem_iInter.mpr fun i ↦ ?_⟩; fin_cases i; exacts [rfl, hy.symm]
  have heq : (⋃ x : X, orbitSet (fun y : X ↦ (f ⁻¹' {y} ∪ g ⁻¹' {y})) x) =
      ⋃ x : X, orbitSet (fun y : X ↦ (preimageUnionMap fs hfs_cont hfs_surj y : Set X)) x := by
    refine iUnion_congr fun x ↦ ?_
    congr 1; funext z; rw [coe_preimageUnionMap]; ext w; simp [fs, Fin.exists_fin_two]
  rw [heq]
  exact isContinuum_iUnion_orbitSet_preimageUnionMap fs hfs_cont hfs_surj hx₀

end InverseLimits

end Papers.arxiv_2507_12272
