module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Carlo
   Fischione, "A Generalized Hierarchical Federated Learning Framework with Theoretical
   Guarantees", arXiv:2505.08145 (v2), https://arxiv.org/abs/2505.08145v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Multi-Layer Network Hierarchy and Subtree Combinatorics

This module formalizes the `N`-layer hierarchical network architecture, parent-child and ancestor
navigation, disjoint device subtrees, recursive device-count conservation, and peer-group
double-counting identities for `arXiv:2505.08145v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08145.Hierarchy`: `N`-layer hierarchical federated learning network with
  device layer `0`, intermediate edge-server layers, and a unique cloud server at `Fin.last N`,
  equipped with surjective parent assignments between adjacent layers.
* `Papers.arxiv_2505_08145.Hierarchy.totalDevices`, `layerCard`, `children`, `ancestor`,
  `subtreeDevices`, `deviceCount`: structural tree navigation, subtree device partitions, and
  recursive child-sum identities.
* `Papers.arxiv_2505_08145.Hierarchy.peerGroup`, `peerServers`,
  `sum_div_deviceCount_ancestor`, `sum_inv_deviceCount_ancestor_eq_layerCard`,
  `sum_inv_deviceCount_sum_subtreeDevices`: peer-group double-counting identities across layers.

## Source correspondence

* Section II.A (`Multi-Layer Setup`, Table I): `Hierarchy`, `Hierarchy.totalDevices`,
  `Hierarchy.layerCard`, `Hierarchy.children`, `Hierarchy.ancestor`, `Hierarchy.subtreeDevices`,
  `Hierarchy.deviceCount`, `Hierarchy.deviceCount_succ_eq_sum_children`.
* Appendix (`QMLHFL_Revised2.tex:922–1069`, peer-group double counting):
  `Hierarchy.peerGroup`, `Hierarchy.peerServers`, `Hierarchy.sum_div_deviceCount_ancestor`,
  `Hierarchy.sum_inv_deviceCount_ancestor_eq_layerCard`,
  `Hierarchy.sum_inv_deviceCount_sum_subtreeDevices`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_08145

/-! ### Multi-Layer Network Hierarchy -/

/-- An `N`-layer hierarchical federated learning network with devices at layer `0`, intermediate
edge servers at layers `1, …, N - 1`, and a unique cloud server at layer `Fin.last N`. Every node
below the cloud connects to a unique parent in the next layer, and every server above layer `0`
has at least one connected child node. -/
structure Hierarchy (N : ℕ) where
  /-- Carrier type of nodes at hierarchy layer `n` (`0` for devices, `Fin.last N` for cloud). -/
  Node : Fin (N + 1) → Type*
  /-- Finite enumeration of nodes at each layer `n`. -/
  instFintype : ∀ n, Fintype (Node n)
  /-- Decidable equality on nodes at each layer `n`. -/
  instDecidableEq : ∀ n, DecidableEq (Node n)
  /-- At least one device participates at layer `0`. -/
  nonempty_devices : Nonempty (Node 0)
  /-- Layer `Fin.last N` consists of a single cloud server. -/
  uniqueCloud : Unique (Node (Fin.last N))
  /-- Parent server assignment sending each node at layer `n` to its server at layer `n + 1`. -/
  parent : ∀ n : Fin N, Node n.castSucc → Node n.succ
  /-- Every server at layer `n + 1` has at least one connected child node at layer `n`. -/
  parent_surjective : ∀ n : Fin N, Function.Surjective (parent n)

namespace Hierarchy

section Combinatorics

variable {N : ℕ} (H : Hierarchy N)

/-- Finite-type instance on the node set at layer `n`. -/
instance instFintypeNode (n : Fin (N + 1)) : Fintype (H.Node n) :=
  H.instFintype n

/-- Decidable-equality instance on the node set at layer `n`. -/
instance instDecidableEqNode (n : Fin (N + 1)) : DecidableEq (H.Node n) :=
  H.instDecidableEq n

/-- Uniqueness instance on the top-layer cloud server type. -/
instance instUniqueCloud : Unique (H.Node (Fin.last N)) :=
  H.uniqueCloud

/-- Every layer in a hierarchy is nonempty by upward propagation from the device layer. -/
instance instNonemptyNode (n : Fin (N + 1)) : Nonempty (H.Node n) :=
  Fin.induction H.nonempty_devices (fun k ⟨v⟩ ↦ ⟨H.parent k v⟩) n

/-- The unique cloud server at top layer `Fin.last N`. -/
@[expose] def cloud : H.Node (Fin.last N) :=
  default

/-- Every node at top layer `Fin.last N` coincides with `H.cloud`. -/
theorem eq_cloud (u : H.Node (Fin.last N)) : u = H.cloud :=
  Unique.eq_default u

/-- The cloud layer has cardinality `1`. -/
theorem card_cloud : Fintype.card (H.Node (Fin.last N)) = 1 :=
  Fintype.card_unique

/-- Total number of devices $N_{\mathrm{tot}}$ at layer `0`. -/
@[expose] def totalDevices : ℕ :=
  Fintype.card (H.Node 0)

theorem totalDevices_def : H.totalDevices = Fintype.card (H.Node 0) :=
  rfl

/-- A hierarchy contains at least one device ($N_{\mathrm{tot}} > 0$). -/
theorem totalDevices_pos : 0 < H.totalDevices :=
  Fintype.card_pos

/-- Positivity of $N_{\mathrm{tot}}$ cast to `ℝ`. -/
theorem cast_totalDevices_pos : (0 : ℝ) < (H.totalDevices : ℝ) :=
  Nat.cast_pos.mpr H.totalDevices_pos

/-- Nonvanishing of $N_{\mathrm{tot}}$. -/
theorem totalDevices_ne_zero : H.totalDevices ≠ 0 :=
  H.totalDevices_pos.ne'

/-- Nonvanishing of $N_{\mathrm{tot}}$ cast to `ℝ`. -/
theorem cast_totalDevices_ne_zero : (H.totalDevices : ℝ) ≠ 0 :=
  H.cast_totalDevices_pos.ne'

/-- Cardinality $C_n = |\mathcal{C}_n|$ of nodes at layer `n`. -/
@[expose] def layerCard (n : Fin (N + 1)) : ℕ :=
  Fintype.card (H.Node n)

theorem layerCard_def (n : Fin (N + 1)) : H.layerCard n = Fintype.card (H.Node n) :=
  rfl

@[simp, grind =]
theorem layerCard_zero : H.layerCard 0 = H.totalDevices :=
  rfl

@[simp, grind =]
theorem layerCard_last : H.layerCard (Fin.last N) = 1 :=
  H.card_cloud

/-- Every layer `n` contains at least one node ($C_n > 0$). -/
theorem layerCard_pos (n : Fin (N + 1)) : 0 < H.layerCard n :=
  Fintype.card_pos

/-- Set of child nodes $\mathcal{C}_{n+1}^u$ at layer `n` connected to server `u` at layer
`n + 1`. -/
@[expose] def children (n : Fin N) (u : H.Node n.succ) : Finset (H.Node n.castSucc) :=
  Finset.univ.filter (fun v ↦ H.parent n v = u)

theorem children_def (n : Fin N) (u : H.Node n.succ) :
    H.children n u = Finset.univ.filter (fun v ↦ H.parent n v = u) :=
  rfl

@[simp, grind =]
theorem mem_children_iff {n : Fin N} {u : H.Node n.succ} {v : H.Node n.castSucc} :
    v ∈ H.children n u ↔ H.parent n v = u := by
  simp [children]

/-- Every server `u` at layer `n + 1` has at least one child node at layer `n`. -/
theorem children_nonempty (n : Fin N) (u : H.Node n.succ) : (H.children n u).Nonempty := by
  obtain ⟨v, hv⟩ := H.parent_surjective n u
  exact ⟨v, H.mem_children_iff.mpr hv⟩

/-- Distinct servers at layer `n + 1` have disjoint child sets at layer `n`. -/
theorem disjoint_children (n : Fin N) {u₁ u₂ : H.Node n.succ} (hne : u₁ ≠ u₂) :
    Disjoint (H.children n u₁) (H.children n u₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  exact hne ((H.mem_children_iff.mp hv₁).symm.trans (H.mem_children_iff.mp hv₂))

/-- The child sets across all servers at layer `n + 1` partition layer `n`. -/
@[simp, grind =]
theorem biUnion_children_eq_univ (n : Fin N) :
    Finset.univ.biUnion (H.children n) = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_children_iff, true_and, iff_true]
  exact ⟨H.parent n v, rfl⟩

/-- Auxiliary recursion stepping upward from layer `m` to layer `⟨kv, hk⟩`. -/
@[expose] def ancestorAux (m : Fin (N + 1)) :
    (kv : ℕ) → (hk : kv < N + 1) → m.val ≤ kv → H.Node m → H.Node ⟨kv, hk⟩
  | 0, hk, h, v =>
    have hm : m = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp h)
    hm ▸ v
  | kv + 1, hk, h, v =>
    if hmk : m.val = kv + 1 then
      have hm : m = ⟨kv + 1, hk⟩ := Fin.ext hmk
      hm ▸ v
    else
      have hle : m.val ≤ kv := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmk)
      let n : Fin N := ⟨kv, Nat.lt_of_succ_lt_succ hk⟩
      H.parent n (ancestorAux m kv (Nat.lt_of_succ_lt hk) hle v)

/-- Iterated parent map sending a node at layer `m` to its ancestor at layer `k` (`m ≤ k`). -/
@[expose] def ancestor {m k : Fin (N + 1)} (h : m ≤ k) (v : H.Node m) : H.Node k :=
  H.ancestorAux m k.val k.isLt h v

@[simp, grind =]
theorem ancestor_rfl (m : Fin (N + 1)) (v : H.Node m) :
    H.ancestor (le_rfl : m ≤ m) v = v := by
  rcases m with ⟨_ | kv, hk⟩
  · rfl
  · simp [ancestor, ancestorAux]

/-- Reflexive simplification of `H.ancestor` for any proof `h : m ≤ m`. -/
theorem ancestor_eq_self {m : Fin (N + 1)} (h : m ≤ m) (v : H.Node m) :
    H.ancestor h v = v :=
  H.ancestor_rfl m v

/-- Stepping `H.ancestor` one layer further applies `H.parent`. -/
theorem ancestor_step {m : Fin (N + 1)} {n : Fin N} (h : m ≤ n.castSucc) (v : H.Node m) :
    H.ancestor (h.trans n.castSucc_le_succ) v = H.parent n (H.ancestor h v) := by
  have hne : m.val ≠ n.val + 1 := by
    have hm : m.val ≤ n.val := h
    omega
  simp [ancestor, ancestorAux, hne]

@[simp, grind =]
theorem ancestor_castSucc_succ (n : Fin N) (v : H.Node n.castSucc) :
    H.ancestor n.castSucc_le_succ v = H.parent n v :=
  (H.ancestor_step le_rfl v).trans (by rw [H.ancestor_rfl])

/-- Functoriality of `H.ancestor` across three ordered layers `m ≤ k ≤ l`. -/
theorem ancestor_trans {m k l : Fin (N + 1)} (hmk : m ≤ k) (hkl : k ≤ l) (v : H.Node m) :
    H.ancestor hkl (H.ancestor hmk v) = H.ancestor (hmk.trans hkl) v := by
  rcases l with ⟨lv, hlv⟩
  induction lv generalizing k with
  | zero =>
    have hk0 : k = ⟨0, hlv⟩ := Fin.ext (Nat.le_zero.mp hkl)
    subst hk0
    rw [H.ancestor_eq_self hkl]
  | succ lv ih =>
    by_cases hkeq : k.val = lv + 1
    · have hkl_eq : k = ⟨lv + 1, hlv⟩ := Fin.ext hkeq
      subst hkl_eq
      rw [H.ancestor_eq_self hkl]
    · let n : Fin N := ⟨lv, Nat.lt_of_succ_lt_succ hlv⟩
      have hkn : k ≤ n.castSucc := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hkl hkeq)
      change H.ancestor (hkn.trans n.castSucc_le_succ) (H.ancestor hmk v) =
        H.ancestor ((hmk.trans hkn).trans n.castSucc_le_succ) v
      rw [H.ancestor_step hkn, H.ancestor_step (hmk.trans hkn)]
      exact congrArg (H.parent n) (ih hmk (Nat.lt_of_succ_lt hlv) hkn)

/-- Surjectivity of `H.ancestor` between any two layers `m ≤ k`. -/
theorem ancestor_surjective {m k : Fin (N + 1)} (h : m ≤ k) :
    Function.Surjective (H.ancestor h) := by
  rcases k with ⟨kv, hkv⟩
  induction kv with
  | zero =>
    have hm0 : m = ⟨0, hkv⟩ := Fin.ext (Nat.le_zero.mp h)
    subst hm0
    intro u
    exact ⟨u, H.ancestor_eq_self h u⟩
  | succ kv ih =>
    by_cases hmeq : m.val = kv + 1
    · have hmk_eq : m = ⟨kv + 1, hkv⟩ := Fin.ext hmeq
      subst hmk_eq
      intro u
      exact ⟨u, H.ancestor_eq_self h u⟩
    · let n : Fin N := ⟨kv, Nat.lt_of_succ_lt_succ hkv⟩
      have hmn : m ≤ n.castSucc := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmeq)
      intro u
      obtain ⟨w, hw⟩ := H.parent_surjective n u
      obtain ⟨v, hv⟩ := ih (Nat.lt_of_succ_lt hkv) hmn w
      refine ⟨v, ?_⟩
      change H.ancestor (hmn.trans n.castSucc_le_succ) v = u
      rw [H.ancestor_step hmn, hv, hw]

/-- Layer cardinalities decrease monotonically up the hierarchy ($m \le k \implies C_k \le C_m$). -/
theorem layerCard_antitone {m k : Fin (N + 1)} (h : m ≤ k) :
    H.layerCard k ≤ H.layerCard m :=
  Fintype.card_le_of_surjective (H.ancestor h) (H.ancestor_surjective h)

/-- Every layer cardinality is bounded above by the total number of devices $N_{\mathrm{tot}}$. -/
theorem layerCard_le_totalDevices (n : Fin (N + 1)) :
    H.layerCard n ≤ H.totalDevices :=
  H.layerCard_antitone (Fin.zero_le n)

/-- The ancestor of any node at top layer `Fin.last N` is `H.cloud`. -/
@[simp, grind =]
theorem ancestor_last_eq_cloud {m : Fin (N + 1)} (h : m ≤ Fin.last N) (v : H.Node m) :
    H.ancestor h v = H.cloud :=
  H.eq_cloud _

/-- Set of devices at layer `0` hierarchically connected under node `u` at layer `n`. -/
@[expose] def subtreeDevices {n : Fin (N + 1)} (u : H.Node n) : Finset (H.Node 0) :=
  Finset.univ.filter (fun i ↦ H.ancestor (Fin.zero_le n) i = u)

theorem subtreeDevices_def {n : Fin (N + 1)} (u : H.Node n) :
    H.subtreeDevices u = Finset.univ.filter (fun i ↦ H.ancestor (Fin.zero_le n) i = u) :=
  rfl

@[simp, grind =]
theorem mem_subtreeDevices_iff {n : Fin (N + 1)} {u : H.Node n} {i : H.Node 0} :
    i ∈ H.subtreeDevices u ↔ H.ancestor (Fin.zero_le n) i = u := by
  simp [subtreeDevices]

/-- Number of devices $|\mathcal{C}_n^u|$ hierarchically connected under node `u` at layer `n`. -/
@[expose] def deviceCount {n : Fin (N + 1)} (u : H.Node n) : ℕ :=
  (H.subtreeDevices u).card

theorem deviceCount_def {n : Fin (N + 1)} (u : H.Node n) :
    H.deviceCount u = (H.subtreeDevices u).card :=
  rfl

@[simp, grind =]
theorem subtreeDevices_zero (i : H.Node 0) :
    H.subtreeDevices i = {i} := by
  ext j
  simp

@[simp, grind =]
theorem deviceCount_zero (i : H.Node 0) :
    H.deviceCount i = 1 := by
  simp [deviceCount]

/-- At layer `1` (for `0 < N`), the device subtree under server `u` coincides directly with its
connected child set `H.children ⟨0, hN⟩ u`. -/
theorem subtreeDevices_one_eq_children (hN : 0 < N)
    (u : H.Node (⟨0, hN⟩ : Fin N).succ) :
    H.subtreeDevices u = H.children ⟨0, hN⟩ u := by
  ext i
  let i' : H.Node (⟨0, hN⟩ : Fin N).castSucc := i
  have h1 : i ∈ H.subtreeDevices u ↔ H.ancestor (Fin.zero_le _) i = u := H.mem_subtreeDevices_iff
  have h2 : i' ∈ H.children ⟨0, hN⟩ u ↔ H.parent ⟨0, hN⟩ i' = u := H.mem_children_iff
  have h3 : H.ancestor (⟨0, hN⟩ : Fin N).castSucc_le_succ i' = H.parent ⟨0, hN⟩ i' :=
    H.ancestor_castSucc_succ ⟨0, hN⟩ i'
  exact h1.trans ((congrArg (· = u) h3).to_iff.trans h2.symm)

/-- At layer `1` (for `0 < N`), `H.deviceCount u` equals the cardinality of
`H.children ⟨0, hN⟩ u`. -/
theorem deviceCount_one_eq_card_children (hN : 0 < N)
    (u : H.Node (⟨0, hN⟩ : Fin N).succ) :
    H.deviceCount u = (H.children ⟨0, hN⟩ u).card := by
  rw [deviceCount_def, H.subtreeDevices_one_eq_children hN]
  rfl

/-- Distinct nodes at the same layer `n` govern disjoint device subtrees. -/
theorem disjoint_subtreeDevices {n : Fin (N + 1)} {u₁ u₂ : H.Node n} (hne : u₁ ≠ u₂) :
    Disjoint (H.subtreeDevices u₁) (H.subtreeDevices u₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  exact hne ((H.mem_subtreeDevices_iff.mp hi₁).symm.trans (H.mem_subtreeDevices_iff.mp hi₂))

/-- The device subtree of a layer-`(n + 1)` server `u` is the disjoint union of the device subtrees
of its layer-`n` children. -/
theorem subtreeDevices_succ_eq_biUnion (n : Fin N) (u : H.Node n.succ) :
    H.subtreeDevices u = (H.children n u).biUnion H.subtreeDevices := by
  ext i
  simp only [mem_subtreeDevices_iff, Finset.mem_biUnion, mem_children_iff]
  constructor
  · intro hu
    refine ⟨H.ancestor (Fin.zero_le n.castSucc) i, ?_, rfl⟩
    have hstep := H.ancestor_step (Fin.zero_le n.castSucc) i
    exact hstep.symm.trans hu
  · rintro ⟨v, hv, hi⟩
    have hstep := H.ancestor_step (Fin.zero_le n.castSucc) i
    exact hstep.trans (by rw [hi, hv])

/-- Recursive device-count identity: the number of devices under server `u` at layer `n + 1` equals
the sum of device counts of its connected children at layer `n`. -/
theorem deviceCount_succ_eq_sum_children (n : Fin N) (u : H.Node n.succ) :
    H.deviceCount u = ∑ v ∈ H.children n u, H.deviceCount v := by
  rw [deviceCount_def, H.subtreeDevices_succ_eq_biUnion n u, Finset.card_biUnion]
  · rfl
  · intro v₁ _ v₂ _ hne
    exact H.disjoint_subtreeDevices hne

/-- Every node `u` at any layer `n` governs at least one device. -/
theorem subtreeDevices_nonempty {n : Fin (N + 1)} (u : H.Node n) :
    (H.subtreeDevices u).Nonempty := by
  obtain ⟨i, hi⟩ := H.ancestor_surjective (Fin.zero_le n) u
  exact ⟨i, H.mem_subtreeDevices_iff.mpr hi⟩

/-- Strict positivity of `H.deviceCount u` ($|\mathcal{C}_n^u| > 0$) for every node `u`. -/
theorem deviceCount_pos {n : Fin (N + 1)} (u : H.Node n) :
    0 < H.deviceCount u :=
  (H.subtreeDevices_nonempty u).card_pos

/-- Strict positivity of `H.deviceCount u` cast to `ℝ`. -/
theorem cast_deviceCount_pos {n : Fin (N + 1)} (u : H.Node n) :
    (0 : ℝ) < (H.deviceCount u : ℝ) :=
  Nat.cast_pos.mpr (H.deviceCount_pos u)

/-- Nonvanishing of `H.deviceCount u`. -/
theorem deviceCount_ne_zero {n : Fin (N + 1)} (u : H.Node n) :
    H.deviceCount u ≠ 0 :=
  (H.deviceCount_pos u).ne'

/-- Nonvanishing of `H.deviceCount u` cast to `ℝ`. -/
theorem cast_deviceCount_ne_zero {n : Fin (N + 1)} (u : H.Node n) :
    (H.deviceCount u : ℝ) ≠ 0 :=
  (H.cast_deviceCount_pos u).ne'

/-- Every device count is bounded above by $N_{\mathrm{tot}}$. -/
theorem deviceCount_le_totalDevices {n : Fin (N + 1)} (u : H.Node n) :
    H.deviceCount u ≤ H.totalDevices :=
  Finset.card_le_univ (H.subtreeDevices u)

@[simp, grind =]
theorem subtreeDevices_cloud : H.subtreeDevices H.cloud = Finset.univ := by
  ext i
  simp

@[simp, grind =]
theorem deviceCount_cloud : H.deviceCount H.cloud = H.totalDevices := by
  simp [deviceCount, totalDevices]

/-- At any layer `n`, the device subtrees `H.subtreeDevices u` partition all devices. -/
@[simp, grind =]
theorem biUnion_subtreeDevices_eq_univ (n : Fin (N + 1)) :
    Finset.univ.biUnion (fun u : H.Node n ↦ H.subtreeDevices u) = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_subtreeDevices_iff, true_and, iff_true]
  exact ⟨H.ancestor (Fin.zero_le n) i, rfl⟩

/-- Partitioning any sum over all devices `H.Node 0` across the device subtrees at layer `n`. -/
theorem sum_devices_eq_sum_subtreeDevices {M : Type*} [AddCommMonoid M]
    (n : Fin (N + 1)) (f : H.Node 0 → M) :
    (∑ i : H.Node 0, f i) = ∑ u : H.Node n, ∑ i ∈ H.subtreeDevices u, f i := by
  conv_lhs => rw [← H.biUnion_subtreeDevices_eq_univ n]
  rw [Finset.sum_biUnion]
  intro u₁ _ u₂ _ hne
  exact H.disjoint_subtreeDevices hne

/-- Conservation of devices across every layer `n`: summing `H.deviceCount u` over all nodes `u`
at layer `n` yields $N_{\mathrm{tot}}$. -/
theorem sum_deviceCount_eq_totalDevices (n : Fin (N + 1)) :
    (∑ u : H.Node n, H.deviceCount u) = H.totalDevices := by
  have h := H.sum_devices_eq_sum_subtreeDevices n (fun _ ↦ (1 : ℕ))
  simpa [deviceCount, totalDevices] using h.symm

/-- Ancestor server at layer `n + 1` shared by device `i` and its peer group at layer `n`. -/
@[expose] def peerGroup (n : Fin N) (i : H.Node 0) : H.Node n.succ :=
  H.ancestor (Fin.zero_le n.succ) i

@[simp, grind =]
theorem peerGroup_apply (n : Fin N) (i : H.Node 0) :
    H.peerGroup n i = H.ancestor (Fin.zero_le n.succ) i :=
  rfl

/-- Sibling server set $\mathcal{C}_{n+1, i}$ of servers at layer `n` connected to the same
layer-`(n + 1)` server as device `i`. -/
@[expose] def peerServers (n : Fin N) (i : H.Node 0) : Finset (H.Node n.castSucc) :=
  H.children n (H.peerGroup n i)

theorem peerServers_def (n : Fin N) (i : H.Node 0) :
    H.peerServers n i = H.children n (H.peerGroup n i) :=
  rfl

/-- Device `i`'s own ancestor at layer `n` belongs to its peer server set `H.peerServers n i`. -/
theorem ancestor_mem_peerServers (n : Fin N) (i : H.Node 0) :
    H.ancestor (Fin.zero_le n.castSucc) i ∈ H.peerServers n i := by
  rw [peerServers_def, mem_children_iff, peerGroup_apply]
  exact (H.ancestor_step (Fin.zero_le n.castSucc) i).symm

/-- Total number of devices $|\mathcal{C}_{n+1, i}|$ connected to `H.peerServers n i` equals the
device count of `H.peerGroup n i`. -/
theorem sum_deviceCount_peerServers (n : Fin N) (i : H.Node 0) :
    (∑ v ∈ H.peerServers n i, H.deviceCount v) = H.deviceCount (H.peerGroup n i) :=
  (H.deviceCount_succ_eq_sum_children n (H.peerGroup n i)).symm

/-- Weighted double-counting identity: summing `g (ancestor i) / deviceCount (ancestor i)` over all
devices `i` yields `∑ u : H.Node n, g u`. -/
theorem sum_div_deviceCount_ancestor (n : Fin (N + 1)) (g : H.Node n → ℝ) :
    (∑ i : H.Node 0,
      g (H.ancestor (Fin.zero_le n) i) / (H.deviceCount (H.ancestor (Fin.zero_le n) i) : ℝ)) =
      ∑ u : H.Node n, g u := by
  rw [H.sum_devices_eq_sum_subtreeDevices n]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hcongr :
      (∑ i ∈ H.subtreeDevices u,
        g (H.ancestor (Fin.zero_le n) i) /
          (H.deviceCount (H.ancestor (Fin.zero_le n) i) : ℝ)) =
        ∑ _i ∈ H.subtreeDevices u, g u / (H.deviceCount u : ℝ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [H.mem_subtreeDevices_iff.mp hi]
  rw [hcongr, Finset.sum_const, ← deviceCount_def, nsmul_eq_mul]
  exact mul_div_cancel₀ (g u) (H.cast_deviceCount_ne_zero u)

/-- Reciprocal subtree-size sum identity: summing `(deviceCount (ancestor i))⁻¹` across all devices
`i` yields the layer cardinality `H.layerCard n` ($C_n$). -/
theorem sum_inv_deviceCount_ancestor_eq_layerCard (n : Fin (N + 1)) :
    (∑ i : H.Node 0, ((H.deviceCount (H.ancestor (Fin.zero_le n) i) : ℝ))⁻¹) =
      (H.layerCard n : ℝ) := by
  have h := H.sum_div_deviceCount_ancestor n (fun _ ↦ (1 : ℝ))
  simpa [one_div, layerCard] using h

/-- Double-counting identity for subtree averages: averaging `f` over each device `i`'s layer-`n`
ancestor subtree and summing over all devices `i` recovers `∑ i, f i`. -/
theorem sum_inv_deviceCount_sum_subtreeDevices (n : Fin (N + 1)) (f : H.Node 0 → ℝ) :
    (∑ i : H.Node 0,
      ((H.deviceCount (H.ancestor (Fin.zero_le n) i) : ℝ))⁻¹ *
        ∑ j ∈ H.subtreeDevices (H.ancestor (Fin.zero_le n) i), f j) =
      ∑ i : H.Node 0, f i := by
  have h := H.sum_div_deviceCount_ancestor n (fun u ↦ ∑ j ∈ H.subtreeDevices u, f j)
  rw [← H.sum_devices_eq_sum_subtreeDevices n f] at h
  simpa [div_eq_inv_mul] using h

end Combinatorics

end Hierarchy

end Papers.arxiv_2505_08145
